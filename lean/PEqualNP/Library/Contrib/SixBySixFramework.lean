import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-!
Six-by-six circuit lower-bound evaluators and their soundness proofs.
BoundedNot counts unary NOT gates. Unrestricted permits them at every step.
The evaluators share their wire and frontier representation and the convertible
operations and lemmas used to check bit masks and enumerate predecessor states.
-/
/-
SPDX-License-Identifier: Apache-2.0
Root extension and cut bank adapted from grayboywilliams and bose317. Duplicate-line transport follows bose317 (PR 172871) and Golubian (PR 167767).
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Library.Contrib.SixBySixFramework.BoundedNot
open Bool renaming rec → AA, false → AB, true → AC, false_and → BD, and_eq_true → BJ, or_eq_false_iff → BN, toNat_true → BO, or_false → CD, and_true → CE, and_self → CF
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BC, and_zero → BT, le_succ_of_le → BZ, zero_or → CA, xor_assoc → CC, mul → CG, beq_refl → CH, pow → CI
open List renaming append_nil → AE, range → AF, rec → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, getD_cons_zero → AZ, getD_cons_succ → BA, append_of_mem → BB, any_eq_false → BE, contains_iff_mem → BF, getElem?_eq_none → BG, mem_append_right → BH, mem_flatMap → BK, reverse_nil → BL, perm_middle → BM, toFinset_cons → BV, mem_singleton → BW, mem_toFinset → BX, getElem?_map → CB
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BP, notMem_empty → BQ, empty_subset → BR, image_insert → BS, insert_comm → BU, mem_filter → BY
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ab:=Finset
lemma ac:(AB=AC)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=AC)=(a=AC\/b=AC):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=AC)↔(a=AC/\b=AC):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=AC)=(a=AC/\b=AC):=BJ a b
lemma ag:(!AC)=AB:=rfl
lemma ah:(!AB)=AC:=rfl
lemma ai(b:Bool):(AC&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(AC||b)=AC:=Bool.true_or b
lemma ak(b:Bool):(AB||b)=b:=Bool.false_or b
lemma al(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma an(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ao{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ap(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma aq(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ar{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma au{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=BX
lemma aw{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma aF{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma ba{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bb{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=BY
lemma bc{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bd(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma be(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bf(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bg(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bh{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bj(b:Bool):(b&&AB)=AB:=Bool.and_false b
lemma bk{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bl{α:Type*}{l:List α}{p:α->Bool}:(l.all p=AC)↔∀x∈l,p x=AC:=List.all_eq_true
lemma bm{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=AC↔a∈l:=BF
lemma bn{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bo{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bp{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bq{α:Type*}{l:List α}{p:α->Bool}:l.any p=AC↔∃x∈l,p x=AC:=List.any_eq_true
lemma br{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bs{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bt{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=AC:=List.mem_filter
lemma bu{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bv{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bw{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bx{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma bz{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma bL{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma bR{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ca{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cb(b:Bool):((!b)=AC)=(b=AB):=Bool.not_eq_true' b
lemma cc{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cd(x:ℕ):x&&&x=x:=Nat.and_self x
lemma ce(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma cf(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cg(i:ℕ):(0:ℕ).testBit i=AB:=Nat.zero_testBit i
lemma ch{α:Type*}(l:List α):[]++l=l:=rfl
lemma ci{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cj{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma ck(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cl{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cm{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cn{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma co{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cp{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma cq{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma cr{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma cs{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma ct{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma cu{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma cv{b:Bool}:b=AB↔b≠AC:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ab α) (uop:α->ab α) (goal:α)
def l7:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l7 k (nu - 1) (insert z av))
def n9:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n9 u (un - 1) (insert z d) av)
def X1 (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q1 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,X1 bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q1 bop uop AB s z s'/\i9 nu zs s') \/
   (0 < nu/\q1 bop uop AC s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma I2 {k e d:ℕ} {o:ab α} (h:l7 bop uop goal k e o) (g:e<=d):l7 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma L6 {k n c nu2:ℕ} {f:ab α} (h:l7 bop uop goal k c f) (e:k<=n) (d:c<=nu2):l7 bop uop goal n nu2 f:=by
 have i:l7 bop uop goal k nu2 f:=I2 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma I3 {k nu:ℕ} {f e:ab α} (h:l7 bop uop goal k nu f) (c:f ⊆ e):l7 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bx z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bx z c)⟩)
lemma At {u un:ℕ} {d j i:ab α} (h:n9 bop uop u un d j) (f:i ⊆ j):n9 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Hh {u un m f:ℕ} {d r:ab α} (p:n9 bop uop u un d r) (s:l7 bop uop goal m f r):l7 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using I2 (I3 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Gr {u un:ℕ} {c d:ab α} (h:n9 bop uop u un c d):n9 bop uop (u+1) un c d:=inl h
lemma Gu {u un:ℕ} {d g:ab α} (h:n9 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):n9 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bx z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Gv {u un:ℕ} {d m:ab α} (h:n9 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):n9 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bx z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Gk {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:n9 bop uop u un h s) (p:q1 bop uop e s z m):n9 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ ci;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bp _ (by simp);have q:b ∈ s:=c ▸ bp _ (by simp);simpa using At (Gu o l q j i) (bx z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bp _ (by simp);simpa using At (Gv o l i) (bx z d)
lemma Gl {d c:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal d g s) (i:d<=c):i9 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Hd {k nu:ℕ} {l:ab α} (h:l7 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,i9 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BZ d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BZ d,t,sub,g⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases ba.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (ba.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:=({a,b}:ab α) ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inl ⟨⟨{a,b},c,⟨a,b,a0,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BP f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BZ d,t,sub,Gl g (by omega)⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases ba.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (ba.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:={a} ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inr ⟨v,⟨{a},c,⟨a,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BP f] using g
lemma Gc {nu:ℕ} {j:W α} {s:ab α} (h:i9 bop uop goal nu j s):l7 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact ct goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bp _ (by simp),
     b,c ▸ bp _ (by simp),o,z,l,I3 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bx z (c ▸ ci);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bp _ (by simp),z,l,I3 m e⟩)
lemma q6 {nu:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bo _ j);have i:=l f;rw[bn e] at i;have m:=bz ({a,b}:ab α) c;have o:=cl a {b};simp only[bw] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bo _ j);have i:=l f;rw[bn e] at i;have m:=bz ({a}:ab α) c;simp only[bw,aF] at m ⊢;omega
lemma Wr (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:i9 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases ba.mp c with rfl | c
    . rcases g a b w l i with q | p
      . exact ⟨a,bp _ (by simp),q⟩
      . exact ⟨b,bp _ (by simp),p⟩
    . exact ⟨w,bo _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases ba.mp c with rfl | c
    . exact ⟨a,bp _ (by simp),f a w l i⟩
    . exact ⟨w,bo _ c,i⟩
lemma Ws (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:i9 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩ | ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases ba.mp f with rfl | f
    . rcases d a b w m j with q | p
      . exact ⟨a,bp _ (by simp),q⟩
      . exact ⟨b,bp _ (by simp),p⟩
    . exact ⟨w,bo _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma Az (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:i9 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bo _ m);have l:=q6 f;rw[bn e] at l;have o:=bz ({a,b}:ab α) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bn e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases ba.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bp _ (by simp),ha⟩
      . exact ⟨b,bp _ (by simp),y⟩
    . exact ⟨w,bo _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bo _ m);have l:=q6 f;rw[bn e] at l;have o:=bz ({a}:ab α) c;simp only[bw,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def Q1 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,X1 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n4:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (Q1 bop uop AB ls s z s'/\n4 nu z zs s') \/
   (0 < nu/\Q1 bop uop AC ls s z s'/\n4 (nu - 1) z zs s')
variable {bop uop goal}
lemma o7 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:n4 bop uop goal nu p j s):i9 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma Wy {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:n4 bop uop goal nu m i s) (l:s.card=i.length+1):n4 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bo _ q);have o:=q6 (o7 f);rw[bn e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bz ({a,b}:ab ℕ) c;have h1:=cl a {b};simp only[bw] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bn e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bo _ q);have o:=q6 (o7 f);rw[bn e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bz ({a}:ab ℕ) c;rw[j] at l;simp only[bw,aF] at t l;omega
lemma Yc {o m:aa} {s0 s1 i4:ab ℕ} {c j:ℕ} (h1:q1 bop uop o s0 c s1) (h2:q1 bop uop m s1 j i4) (b2:¬ Q1 bop uop m c s1 j i4):(∃ d2 ⊆ s0,q1 bop uop o d2 c i4)\/(j < c/\∃ sm,q1 bop uop m s0 j sm/\q1 bop uop o sm c i4):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bL _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=co (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bL _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BP z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bo _ t)
 have d:r1=A2 ∪ Q:=by
  ext x
  have c1:x ∈ insert c r1<->x ∈ insert c (A2 ∪ Q):=by
   have:insert c r1=A2 ∪ insert c Q:=by rw[<- a1,s,<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=c
  . subst hx;simp[r,f,a0]
  . simpa[ba,hx] using c1
 by_cases q:j ∈ s0
 . left;have p:j ∉ r1:=fun t=>g (a1 ▸ AM t);have y:j ∈ A1:=(Finset.mem_union.mp (l ▸ q)).resolve_right p;refine ⟨A1 ∪ Q,?_,A1,insert j Q,b0,?_,?_,?_⟩
   . rw[l,d];exact AN ci
   . intro t;exact i (l ▸ (AN (d ▸ ci)) t)
   . ext x;simp only[AX,ba];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl y
       . exact inr h
   . rw[b1,e,BU]
 . right
   refine ⟨d1,insert j (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AX];tauto
   . intro t;rcases ba.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ ci)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BU]
def M6:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\M6 xs ys)
 | _,_=>False
lemma Wx (c:W ℕ) {e d:W ℕ} (h:M6 e d):M6 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma Yq:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ M6 m h:=by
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
   rcases o with r | ⟨rfl,l⟩
   . exact Nat.find_min c r ⟨yt,succ.inj g,p⟩
   . exact e yt (succ.inj g) p l
def u9 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q1 bop uop AB s0 z sm/\u9 bop uop un zs sm s) \/
   (0 < un/\q1 bop uop AC s0 z sm/\u9 bop uop (un - 1) zs sm s)
lemma Xk {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:u9 bop uop d p f l) (s:u9 bop uop e q l j):u9 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma Yd {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:u9 bop uop un p f e) (g:q1 bop uop c e z d):u9 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply Xk h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma Wj {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:u9 bop uop d p f j) (r:i9 bop uop goal e q j):i9 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma Wu {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:u9 bop uop un p r s):n9 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   n9 bop uop u d f o->u9 bop uop c p o l ->
   n9 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Gk q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Gk q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma Wn:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),u9 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\u9 bop uop c L e d/\q1 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ch] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨AB,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨AC,0,e,by simp only[BO];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma Xi {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ i9 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,i9 bop uop goal o ys l3)->¬ M6 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->u9 bop uop h m s0 s->i9 bop uop goal f l s->n4 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    q1 bop uop p s z2 c ->
    i9 bop uop goal i l c ->
    Q1 bop uop p (m.getLastD 0) s z2 c /\
    n4 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:Q1 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,i4,hz,hs,s1⟩;exact ⟨A,m0,i4,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      Wn d.reverse h z1 s0 s (hp ▸ b0)
     rcases Yc o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:n9 bop uop d.reverse.length e1 d3 l3 :=
        At (Wu p0 a0) e4
       have a2:i9 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BO];omega,q,by simpa using e⟩⟩
       have l1:l7 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Gc a2
       have h0:l7 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        I2 (Hh k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Hd h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:i9 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:i9 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BO];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BO];omega,d1,by simpa using h1⟩⟩
       have e3:i9 bop uop goal o ys s0 :=
        Gl (Wj a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:M6 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact Wx d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':u9 bop uop (h+p.toNat) (m++[z2]) s0 c:=Yd b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y AB f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y AC (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma He {k nu:ℕ} {g:ab ℕ} (h:l7 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,n4 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Hd h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i9 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,i9 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  Yq t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=Xi y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma aL {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma We {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=AC) (d:(L.drop c).all f=AC):L.all f=AC :=
 aL L f c e d
lemma b7 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aN {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma U8 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=bs g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma aT {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aw] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BB e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BB i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma j5 (a b:ℕ):land a b=a&&&b:=rfl
lemma j2 (a b:ℕ):lor a b=a|||b:=rfl
lemma x7 (a b:ℕ):xor a b=a^^^b:=rfl
lemma o3 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=AC then t else f:=by cases c<;>rfl
def d9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma W1 (x l:ℕ):d9 x l=(x/64^l) % 64:=by
 unfold d9;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma q8 (x:ℕ):d9 x 0=x % 64:=by rw[W1];simp
lemma q7 (x l:ℕ):d9 x (l+1)=d9 (x/64) l:=by rw[W1,W1,Nat.div_div_eq_div_mul,ce,cf]
lemma B6 (x y l:ℕ):d9 (x&&&y) l=d9 x l&&&d9 y l:=by unfold d9;apply ao;intro r;simp only[al,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma A4 (x y l:ℕ):d9 (x|||y) l=d9 x l|||d9 y l:=by unfold d9;apply ao;intro r;simp only[al,an,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Aw:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d9 x l+d9 y l < 64)->x+y < 64^L/\∀ l < L,d9 (x+y) l=d9 x l+d9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using o);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using j);have h0:x % 64+y % 64 < 64:=by simpa[q8] using c 0 (AH L)
  have d:∀ l < L,d9 (x/64) l+d9 (y/64) l < 64:=fun l h=>by
   simpa[q7] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[ce,cf]
    omega
  . cases l with
    | zero=>rw[q8,q8,q8,f]
    | succ l=>rw[q7,q7,q7,g];exact e l (cs h)
lemma p6:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d9 y l<=d9 x l)->x - y < 64^L/\∀ l < L,d9 (x - y) l=d9 x l - d9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using m);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using q);have h0:y % 64<=x % 64:=by simpa[q8] using g 0 (AH L)
  have c:∀ l < L,d9 (y/64) l<=d9 (x/64) l:=fun l e=>by
   simpa[q7] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,d9 b l<=d9 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cc (by simpa[ce,cf] using v);have hb':b/64 < 64^k:=cc (by simpa[ce,cf] using t);have hhd:b % 64<=a % 64:=by simpa[q8] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[q7] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[q8,q8,q8,f]
  | succ l=>rw[q7,q7,q7,j];exact d l (cs e)
def j7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*j7 L
def m2 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m2 K rest
lemma C9:∀ (L x:ℕ),x < 64^L->(x&&&j7 L=j7 L<->∀ l < L,32<=d9 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[j7]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using j)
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
  rw[d];unfold j7;have t:(32+64*j7 L) % 64=32:=by omega
  have y:(32+64*j7 L)/64=j7 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[q8];exact z
    | succ l=>rw[q7];exact m l (cs p)
  . intro h;exact ⟨by simpa[q8] using h 0 (AH L),
     fun l p=>by simpa[q7] using h (l+1) (AY p)⟩
lemma V2 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):m2 K c < 64^c.length/\∀ l < c.length,d9 (m2 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[m2],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (bR _ m));have i:32+K - p.2 < 64:=by omega
  unfold m2;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,ce,cf];omega
  . cases l with
    | zero=>rw[q8];simp only[AZ];omega
    | succ l =>
     rw[q7];have f:((32+K - p.2)+64*m2 K d)/64=m2 K d:=by omega
     rw[f];simpa[BA] using e l (cs h)
lemma y5 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Cl {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma W2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yy {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xr {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma Ye {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma Yz {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zc {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma w3 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def t6:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*t6 n
lemma Gb (L l:ℕ) (e:l < L):d9 (t6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold t6;cases l with
  | zero=>rw[q8];omega
  | succ l =>
   rw[q7];have c:(1+64*t6 L)/64=t6 L:=by omega
   rw[c];exact d l (cs e)
lemma Wm (L:ℕ):j7 L=32*t6 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold j7 t6;rw[c];omega
lemma Xx (L:ℕ):shiftRight (j7 L) 5=t6 L:=by
 change (j7 L)>>>5=t6 L;rw[Nat.shiftRight_eq_div_pow,Wm];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma If (x y l:ℕ):d9 (x^^^y) l=d9 x l^^^d9 y l:=by unfold d9;apply ao;intro r;simp only[al,aq,BC];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Xs:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,d9 x l=d9 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cc (by simpa[ce,cf] using e);have hy':y/64 < 64^L:=cc (by simpa[ce,cf] using d);have h0:x % 64=y % 64:=by simpa[q8] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[q7] using c (l+1) (AY h))
  omega
lemma Zd {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Zo {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cr.mp o with rfl | rfl <;>
 rcases cr.mp m with rfl | rfl <;>
 rcases cr.mp l with rfl | rfl <;>
 rcases cr.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma V4 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cc (by simpa[ce,cf] using e);have hy':y/2 < 2^k:=cc (by simpa[ce,cf] using d);have hih:=g (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,an]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,al,aq,an]
   have f:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[f,f,f,an,al,aq,an];cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have c:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=i (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) c)
  (lt_of_le_of_lt (le_max_right a b) c)
 omega
lemma K5 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact V4 (a&&&b) a
lemma Ba (a b:ℕ):a&&&b<=b:=by rw[bg];exact K5 b a
lemma Cc {a b:ℕ} (h:∀ r,a.testBit r=AC->b.testBit r=AC):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact V4 a b
end BitPacked
section MaskOps
def g1 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def j8 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma aP (M a b:ℕ):g1 M a b=g1 M b a:=by simp[g1,bg,be,Finset.pair_comm]
lemma D2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G3 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L5 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma Q2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Gw {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:j8 c o (a&&&c)) (p:j8 c o (b&&&c)) (q:z ∈ g1 M a b):j8 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ g1 c t s):=by
 simp only[g1,bb,ba,bc] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[D2] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bg,D2];simpa[cd] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,bf,cd];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,cd];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
     . rw[G3] at l f ⊢;rcases r with j | i | e
       . left;rw[j,CA];exact p
       . rw[i,be,Q2 (by rw[bf,cd])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,ck];exact inr (inr e)
         . rw[g,Q2 (by rw[bf,cd])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              bb.mpr ⟨by simp,l,f⟩⟩
lemma Gx {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:j8 c h (a&&&c)) (i:z ∈ g7 M a):j8 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ g7 c o):=by
 simp only[g7,bb,bc] at i;rcases i with ⟨rfl,_⟩;rw[L5 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,bb.mpr ⟨ct _,l,j⟩⟩
def i2 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma D1 (c w:ℕ):i2 c w=AC<->(w&&&c=0\/w&&&c=c):=by unfold i2;simp
lemma Bt {d x y:ℕ} {c:ab ℕ} (h:j8 d c y):j8 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma V0 {c a b z:ℕ} {h:ab ℕ} (d:i2 c a=AC) (e:j8 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):j8 c h (z&&&c):=by
 rcases (D1 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[D2,g];exact inl (by simp)
 . rw[G3,g,CA];exact e
 . rw[D2,f,bg,bf,cd];exact e
 . rw[G3,f,be,Q2 (by rw[bf,cd])];exact inr (inl rfl)
lemma Ar {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),i9 (g1 M) (g7 M) f nu zs s->(∀ w ∈ s,j8 d t (w&&&d))->∃ m,m+(s.filter (fun w=>i2 d w=AC)).card<=zs.length/\l7 (g1 d) (g7 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:i2 d f=AB:=by cases h:i2 d f;rfl;exact ((D1 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>i2 d w=AC)=∅:=by ext x;simp only[bb,bc,BQ,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (ct _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,j8 d t (w&&&d))->∀ w ∈ insert z c,j8 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (ba.mp hw).elim (fun he=>he ▸ inr (inr (bL _ _))) (fun k1=>Bt (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bo _ hm);have e:∀ w ∈ c,j8 d t (w&&&d):=fun w hw=>p w (hs ▸ bo _ hw);have o:=p a (hs ▸ bp _ (by simp));have a1:=p b (hs ▸ bp _ (by simp))
    have g:(s.filter (fun w=>i2 d w=AC)).card <= (c.filter (fun w=>i2 d w=AC)).card+(if i2 d a=AC then 1 else 0)+(if i2 d b=AC then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bz (({a,b}:ab ℕ).filter (fun w=>i2 d w=AC)) (c.filter (fun w=>i2 d w=AC))
     have k2:(({a,b}:ab ℕ).filter (fun w=>i2 d w=AC)).card <= (if i2 d a=AC then 1 else 0)+(if i2 d b=AC then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (cl _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>i2 d w=AC)).card=(c.filter (fun w=>i2 d w=AC)).card+(if i2 d z=AC then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bn (fun hm=>d2 (bb.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[g1] using (bb.mp hz).1
    have v:i2 d a=AC->i2 d b=AC->i2 d z=AC:=fun j l=>by
     rw[D1] at j l ⊢;rcases d3 with rfl | rfl
     . rw[D2];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[G3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:i2 d a=AC\/i2 d b=AC\/i2 d z=AC
    . have i:j8 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact V0 j a1 d3
       . exact V0 l o (d3.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be])))
       . exact ((D1 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:i2 d a<;>cases l:i2 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cv.mpr j,cv.mpr l,cv.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Gw t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bo _ hm);have e:∀ w ∈ c,j8 d t (w&&&d):=fun w hw=>p w (hs ▸ bo _ hw);have o:=p a (hs ▸ bp _ (by simp));have e3:z=M^^^a:=bc.mp (bb.mp hz).1
    have q:i2 d z=i2 d a:=by
     rw[e3,Bool.eq_iff_iff,D1,D1,L5 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CC] using congrArg (d^^^·) h0;left;simpa[<- CC] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>i2 d w=AC)).card <= (c.filter (fun w=>i2 d w=AC)).card+(if i2 d a=AC then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bz (if i2 d a=AC then {a} else ∅) (c.filter (fun w=>i2 d w=AC));split_ifs at hu ⊢<;>simp only[bw,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>i2 d w=AC)).card=(c.filter (fun w=>i2 d w=AC)).card+(if i2 d a=AC then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bn (fun hm=>d2 (bb.mp hm).1);simp
    by_cases j:i2 d a=AC
    . have i:j8 d t (z&&&d):=((D1 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,I2 r (by omega)⟩
    . rcases Gx c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(ba.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,I2 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def B2:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*B2 l
lemma By (l:W aa) (i:ℕ):(B2 l).testBit i=l.getD i AB:=by
 induction l generalizing i with
 | nil=>simp[B2]
 | cons b l c =>
  cases i with
  | zero=>simp only[B2,Nat.testBit_zero,AZ];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BA,<- c i];congr 1;simp only[B2];cases b
   . simp
   . simp;omega
lemma Y9 (w p:ℕ):beq (land w (CI 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def u7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CG 2 ih)) (CG 2 ih) (beq (land w (CI 2 pq.1)) 0)) d
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CG 2 ih)) (CG 2 ih) (beq (land w (CI 2 pq.2)) 0)) d
lemma iC (c:W (ℕ×ℕ)) (w:ℕ):u7 c w=B2 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CG 2 (u7 e w))) (CG 2 (u7 e w)) (beq (land w (CI 2 d.1)) 0)=_;rw[Y9,f,br,B2];cases w.testBit d.1<;>simp
lemma iB (c:W (ℕ×ℕ)) (w:ℕ):u6 c w=B2 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CG 2 (u6 e w))) (CG 2 (u6 e w)) (beq (land w (CI 2 d.2)) 0)=_;rw[Y9,f,br,B2];cases w.testBit d.2<;>simp
lemma Ht {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r AB=if h:r < l.length then f l[r] else AB:=by simp only[cm,CB];by_cases h:r < l.length<;>simp[h]
lemma w5 (c:W (ℕ×ℕ)) (w r:ℕ):(u7 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else AB:=by rw[iC,By,Ht]
lemma w4 (c:W (ℕ×ℕ)) (w r:ℕ):(u6 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else AB:=by rw[iB,By,Ht]
lemma bB (c:W (ℕ×ℕ)) (a b:ℕ):u7 c (a&&&b)=u7 c a&&&u7 c b:=by apply ao;intro r;rw[al,w5,w5,w5];split_ifs<;>simp
lemma bS (c:W (ℕ×ℕ)) (a b:ℕ):u7 c (a|||b)=u7 c a|||u7 c b:=by apply ao;intro r;rw[an,w5,w5,w5];split_ifs<;>simp
lemma aZ (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a&&&b)=u6 c a&&&u6 c b:=by apply ao;intro r;rw[al,w4,w4,w4];split_ifs<;>simp
lemma bM (c:W (ℕ×ℕ)) (a b:ℕ):u6 c (a|||b)=u6 c a|||u6 c b:=by apply ao;intro r;rw[an,w4,w4,w4];split_ifs<;>simp
lemma bC {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=AC) (a:ℕ):u7 c (M^^^a)=(2^c.length - 1)^^^u7 c a:=by
 apply ao;intro r;rw[aq,ap,w5,w5];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
lemma bA {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=AC) (a:ℕ):u6 c (M^^^a)=(2^c.length - 1)^^^u6 c a:=by
 apply ao;intro r;rw[aq,ap,w4,w4];by_cases d:r < c.length
 . simp[d,f _ (bv d)]
 . simp[d]
def Q8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ce (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v4 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ce (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ce (p,q)).map fun q=>(p,q))
lemma Be (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ v4 M c d<->g ∈ Q8 M c d:=by
 simp only[v4,Q8,bh,BK,ar,bt];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Ce (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Bo (M c:ℕ) (e:W ℕ):∀ f ∈ v4 M c e,M.testBit f.1=AC/\c.testBit f.1=AC/\M.testBit f.2=AC/\c.testBit f.2=AB:=by intro f d;rw[Be] at d;simp only[Q8,BK,ar,bt,af,cb] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
end Encoding
structure N where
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
structure j1 where
 ls:ℕ
 pz:ℕ
 ws:W N
 deriving DecidableEq
inductive b8 where
 | nil:b8
 | cons:N->ℕ->ℕ->ℕ->ℕ->b8->b8
section FastEval
lemma i7 {α}(a b:α):(if True then a else b)=a:=rfl
lemma k7 {α}(a b:α):(if AB=AC then a else b)=b:=rfl
def U3 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Df {α:Type}(n:ℕ)(f:ℕ->α):U3 n f=f n:=rfl
lemma i1 (x y:aa):AA y AC x=(x||y):=by cases x<;>rfl
lemma bK (x y:aa):(if x=AC then AC else y)=(x||y):=by cases x<;>rfl
lemma Bp {c t:aa}(h:AA AB t c=AC):c=AC/\t=AC:=by cases c<;>simp_all
lemma Ze {c t:aa}(e:c=AC)(d:t=AC):AA AB t c=AC:=by rw[e];exact d
def m7 (a b c d:ℕ):aa:=AA (AA (AA (AA AC AB (ble d a)) AC (beq c a)) AC (beq b a)) AC (beq a 0)
def E1 (a b c:ℕ):aa:=AA (AA (AA AC AB (ble c a)) AC (beq b a)) AC (beq a 0)
lemma bE (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):m7 c a b s=AC:=by unfold m7;simp only[o3];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=AB:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma aS (c a s:ℕ)(h:c=0\/c=a\/c < s):E1 c a s=AC:=by unfold E1;simp only[o3];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=AB:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma W4 (c a b s:ℕ):m7 c a b s=AC<->c=0\/a=c\/b=c\/c < s:=by unfold m7;simp only[o3];by_cases i:beq c 0=AC;{simp[beq_eq.mp i]};{simp only[i,k7];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=AC;{simp[beq_eq.mp h]};{simp only[h,k7];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=AC;{simp[beq_eq.mp g]};{simp only[g,k7];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=AC:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def f9 (b:aa)(a:N):ℕ:=AA a.s0 a.s1 b
def c6 (c:aa)(b:W N):ℕ:=AG 0 (fun d _ a=>lor (f9 c d) a) b
lemma G5 (d:aa):c6 d []=0:=rfl
lemma v3 (d:aa)(w:N)(c:W N):c6 d (w::c)=(f9 d w)|||c6 d c:=rfl
lemma B7 (d:aa)(c e:W N):c6 d (c++e)=c6 d c|||c6 d e:=by induction c with | nil=>simp[G5] | cons x xs f=>simp[v3,f,bd]
lemma Q0 (d:aa)(l:W N):c6 d l.reverse=c6 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[ay,B7,c,v3,v3,G5,ck,be]
lemma n6 (d:aa)(c:W N)(r:ℕ):(c6 d c).testBit r=c.any (fun w=>(f9 d w).testBit r):=by induction c with | nil=>simp[G5] | cons w c e=>simp[v3,e]
def c4 (b:W N):ℕ:=AG 0 (fun c _ a=>lor c.s0 a) b
def d7 (b:W N):ℕ:=AG 0 (fun c _ a=>lor c.s1 a) b
def M8 (a:aa):W N->W ℕ | []=>[] | _::tl=>let d:=M8 a tl;match tl,d with | [],_=>[0] | w2::_,i4::_=>lor (f9 a w2) i4::d | _,[]=>[0]
lemma Zt (d:aa):∀ c:W N,M8 d c=match c with | []=>[] | _::e=>c6 d e::M8 d e:=by intro c;induction c with | nil=>rfl | cons _ e f =>{cases e with | nil=>rfl | cons w2 tl2 =>{conv_lhs =>{unfold M8};simp only[f];rfl}}
lemma m9 (c:W N):c4 c=c6 AB c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s0 (c4 c)=lor w.s0 (c6 AB c);rw[d]
lemma M2 (c:W N):d7 c=c6 AC c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s1 (d7 c)=lor w.s1 (c6 AC c);rw[d]
def j3:W N->ℕ | []=>0 | w::tl=>lor w.tt (j3 tl)
lemma P2 {w:N}{c:W N}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=AC):(j3 c).testBit r=AC:=by induction c with | nil=>cases e | cons x tl f =>{simp only[j3,j2,an,ad];rcases aw.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Hl {w:N}{e:W N}(d:w ∈ e):w.tt<=j3 e :=
 Cc (fun _ c=>P2 d c)
lemma Yg {x:ℕ}{w:N}{f:W N}(e:w ∈ f):lor x w.tt<=lor x (j3 f) :=
 Cc fun r h=>by
  simp only[j2,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (P2 e d)
lemma Yh {a b:N}{g:W N}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=j3 g :=
 Cc fun r h=>by
  simp only[j2,an,ad] at h
  rcases h with f | e
  . exact P2 d f
  . exact P2 c e
def g5:W N->ℕ | []=>0 | w::tl=>w.s1|||g5 tl
def d6:W N->ℕ | []=>0 | w::tl=>(w.s1&&&g5 tl)|||d6 tl
lemma V8 (c d:W N):g5 (c++d)=g5 c|||g5 d:=by induction c with | nil=>simp[g5] | cons w tl e=>simp[g5,e,bd]
lemma Bx (d c:W N):d6 (d++c)=(g5 d&&&g5 c)|||d6 d|||d6 c:=by induction d with | nil=>simp[g5,d6] | cons w e f=>simp only[ca,d6,g5,V8,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (g5 e).testBit r<;>cases (g5 c).testBit r<;>cases (d6 e).testBit r<;>cases (d6 c).testBit r<;>rfl
lemma Bs (l:W N):g5 l.reverse=g5 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,V8,c];simp[g5,be]
lemma B5 (c:W N):g5 c=d7 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||g5 d=lor w.s1 (d7 d);rw[e];rfl
lemma Hz (l:W N):d6 l.reverse=d6 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Bx,Bs,c];simp only[g5,d6,ck,BT];rw[bg,be]
lemma Bv (c:W N)(r:ℕ):(g5 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[g5] | cons w tl d=>simp[g5,d]
lemma K4 (i:W N)(r:ℕ):(d6 i).testBit r=AB->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=AC->t.s1.testBit r=AC->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[d6,an,al,BN,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl | d<;>rcases aw.mp j with rfl | c;{rfl};{exfalso;have m:(g5 q).testBit r=AC:=by{rw[Bv,bq];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(g5 q).testBit r=AC:=by{rw[Bv,bq];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def z4 (d:W N)(a b:ℕ)(f:ℕ->ℕ->aa):aa:=AG (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma D3 (c:W N):∀ s d k,z4 c s d k=k (s|||g5 c) (d|||(s&&&g5 c)|||d6 c):=by induction c with | nil=>intro s d k;simp[z4,g5,d6] | cons w e f =>{intro s d k;change z4 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[g5,j2,bd]};{simp only[g5,d6,j2,j5];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g5 e).testBit r<;>cases (d6 e).testBit r<;>rfl}}
def k6 (a:ℕ)(b:N):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def C0 (a:ℕ)(b:N):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def n2 (d:ℕ):W N->ℕ | []=>0 | w::tl=>C0 d w|||n2 d tl
lemma Hk (c:ℕ)(d e:W N):n2 c (d++e)=n2 c d|||n2 c e:=by induction d with | nil=>simp[n2] | cons w tl f=>simp[n2,f,bd]
lemma Yf (c:ℕ)(l:W N):n2 c l.reverse=n2 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[ay,Hk,d];simp[n2,be]
lemma Yk (c:ℕ)(d:W N)(r:ℕ):(n2 c d).testBit r=d.any (fun w=>(C0 c w).testBit r):=by induction d with | nil=>simp[n2] | cons w tl e=>simp[n2,e]
def n1 (b:ℕ)(e:W N)(a:ℕ)(f:ℕ->aa):aa:=AG f (fun d _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Bw (c:ℕ)(e:W N):∀ d k,n1 c e d k=(e.all (k6 c)&&k (d|||n2 c e)):=by induction e with | nil=>intro d k;simp[n1,n2] | cons w f g =>{intro d k;change AA (motive:=fun _=>aa) (AA AB (n1 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n1 c f (lor d w.a0) k) (n1 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[o3,g,all_cons,k6,C0,n2,j2,bd];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def k9 (a:ℕ)(c:W N):aa:=z4 c 0 0 fun _ e=>let b:=xor a e;n1 b c 0 fun d=>beq d a
lemma L9 (c:ℕ)(d:W N):k9 c d=(d.all (k6 (c^^^d6 d))&&beq (n2 (c^^^d6 d) d) c):=by unfold k9;rw[D3,Bw];simp
def z5 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) AC (beq (lor f d) b)) AC (beq (lor e c) b)) AC (beq (lor e d) b)
def d4 (c b a:W N):W N:=c.reverse++(b.reverse++a)
def J7 (d:ℕ)(b:W N):aa:=AG AB (fun c _ a=>AA a AC (beq d c.tt)) b
lemma W9 (z:ℕ)(c:W N):J7 z c=(c.map N.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>aa) (J7 z d) AC (beq z x.tt)=_;rw[o3,e,br,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def w8 (a b:ℕ)(c:W N):aa:=AA (AA (AA AC AB (J7 b c)) AB (beq b a)) AB (beq b 0)
def I6 (b:ℕ)(a:W N):aa:=AA (AA AC AB (J7 b a)) AB (beq b 0)
def J0 (a c:ℕ)(b:W N):aa:=AA (AA AC AB (J7 c b)) AB (beq c a)
lemma Hu {c z:ℕ}{d:W N}(g:z≠0)(f:z≠c)(e:z ∉ d.map N.tt):w8 c z d=AC:=by unfold w8;simp only[o3,W9];have l:beq z 0=AB:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=AB:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map N.tt).contains z=AB:=by{cases h:(d.map N.tt).contains z;{rfl};{exact absurd (bm.mp h) e}};simp only[l,j,i,k7]
lemma Wv {c z:ℕ}{d:W N}(h:w8 c z d=AC):I6 z d=AC:=by unfold w8 at h;unfold I6;simp only[o3] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J7 z d<;>simp_all
lemma Xe {c z:ℕ}{d:W N}(h:w8 c z d=AC):J0 c z d=AC:=by unfold w8 at h;unfold J0;simp only[o3] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J7 z d<;>simp_all
def Dx (c a:W N)(d:W N->aa):aa:=AG (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma bT (d:W N):∀ c k,Dx d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change Dx d (x::c) k=_;rw[e];simp
def n7 (a:ℕ)(b:W N):aa:=AG AB (fun c d _=>AG (beq c.tt a) (fun _ _ _=>AB) d) b
lemma I8 (c:ℕ)(d:W N):n7 c d=(d.map N.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[n7];rfl | cons _ _=>simp[n7]}
def A6 (d:aa)(a b:ℕ)(f:W N):aa:=AG AB (fun c h _=>AG (AA (AA AB (beq c.tt b) d) AC (beq c.tt a)) (fun g e _=>AG (AA (beq (lor c.tt g.tt) a) AC (beq (land c.tt g.tt) a)) (fun _ _ _=>AB) e) h) f
def x5 (k:aa)(g a b:ℕ)(n:W N):aa:=AG AB (fun d o _=>AG (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e l _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h m _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _=>AB) m) l) o) n
def Z0 (b:W N):ℕ:=AG 0 (fun _ _ a=>succ a) b
lemma C3 (c:W N):Z0 c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change Z0 _+1=_+1;rw[d]
def t9 (a g d c e f b:ℕ)(j k:N)(n:N->aa):aa:=AD AB (fun g _=>AD AB (fun d _=>AD AB (fun c _=>AD AB (fun e _=>AD AB (fun f _=>AD AB (fun b _=>AD AB (fun l _=>AD AB (fun m _=>AD AB (fun h _=>AD AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def u5 (a g d c e f b:ℕ)(j k:N)(n:N->aa):aa:=AD AB (fun g _=>AD AB (fun d _=>AD AB (fun c _=>AD AB (fun e _=>AD AB (fun f _=>AD AB (fun b _=>AD AB (fun l _=>AD AB (fun m _=>AD AB (fun h _=>AD AB (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def a8:W N->b8 | []=>.nil | w::tl=>.cons w (d7 tl) (c4 tl) (d6 tl) (lor w.tt (j3 tl)) (a8 tl)
def Ci (b:b8):W N:=b8.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Hi (c:W N):Ci (a8 c)=c:=by induction c with | nil=>rfl | cons w d e=>change w::Ci (a8 d)=w::d;rw[e]
def W6 (h:W N)(b c a f:ℕ)(d:b8)(i:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AG i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Cw (b:W N)(c:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=Dx b [] fun a=>W6 a 0 0 0 0 .nil c
def D4 (j:ℕ)(h:W N)(b c a f:ℕ)(e:b8)(i:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AG i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) AB (beq j d.tt)) h b c a f e
def R8 (a:ℕ)(c:b8):aa:=b8.rec AB (fun e _ _ _ d _ b=>AA AB (AA b AC (beq a e.tt)) (beq (land a d) a)) c
def P6 (k:ℕ)(f e:W N)(c:b8)(m:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=b8.rec (D4 k e 0 0 0 0 .nil fun h g a j b=>D4 k f h g a j b m) (fun l d i a j _ _=>D4 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>D4 k f h g a' j' b m) c
def y6 (b:ℕ)(e f:N)(d c:W N)(a:b8)(g:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AA (AA (AA (AA (P6 b d c a g) AB (R8 b a)) AB (beq b f.tt)) AB (beq b e.tt)) AB (beq b 0)
def y7 (b c:ℕ)(f g:N)(e d:W N)(a:b8)(h:ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AA (AA (AA (AA (P6 c e d a h) AB (R8 c a)) AB (beq c g.tt)) AB (beq c f.tt)) AB (beq c b)
lemma Zx (d:W N):∀ c k,W6 d (d7 c) (c4 c) (d6 c) (j3 c) (a8 c) k=k (d7 (d.reverse++c)) (c4 (d.reverse++c)) (d6 (d.reverse++c)) (j3 (d.reverse++c)) (a8 (d.reverse++c)):=by induction d with | nil=>intro _ _;rfl | cons w e f =>{intro c k;have g:lor (d6 c) (land w.s1 (d7 c))=d6 (w::c):=by{rw[<- B5];change d6 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||d6 c;exact be _ _};change W6 e (d7 (w::c)) (c4 (w::c)) (lor (d6 c) (land w.s1 (d7 c))) (j3 (w::c)) (a8 (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma I9 (c:W N)(k:ℕ->ℕ->ℕ->ℕ->b8->aa):Cw c k=k (d7 c) (c4 c) (d6 c) (j3 c) (a8 c):=by unfold Cw;rw[bT];simp only[AE];change W6 c.reverse (d7 []) (c4 []) (d6 []) (j3 []) (a8 []) k=_;rw[Zx];simp only[List.reverse_reverse,AE]
lemma Hn (z:ℕ)(d:W N):∀ c k,D4 z d (d7 c) (c4 c) (d6 c) (j3 c) (a8 c) k=(!(d.map N.tt).contains z&&k (d7 (d.reverse++c)) (c4 (d.reverse++c)) (d6 (d.reverse++c)) (j3 (d.reverse++c)) (a8 (d.reverse++c))):=by induction d with | nil=>intro _ _;simp[D4] | cons w e f =>{intro c k;have g:lor (d6 c) (land w.s1 (d7 c))=d6 (w::c):=by{rw[<- B5];change d6 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||d6 c;exact be _ _};change AA (motive:=fun _=>aa) (D4 z e (d7 (w::c)) (c4 (w::c)) (lor (d6 c) (land w.s1 (d7 c))) (j3 (w::c)) (a8 (w::c)) k) AB (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,br,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma Cf (z:ℕ)(c:W N):R8 z (a8 c)=(c.map N.tt).contains z:=by induction c with | nil=>rfl | cons x d j =>{change AA (motive:=fun _=>aa) AB (AA (R8 z (a8 d)) AC (beq z x.tt)) (beq (land z (lor x.tt (j3 d))) z)=_;rw[j,br,AK];cases h:beq (land z (lor x.tt (j3 d))) z;{dsimp only;cases f:(List.map N.tt (x::d)).contains z;{simp only[br,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bm.mp f);have m:land w.tt (lor x.tt (j3 d))=w.tt:=ao fun r=>by{rw[j5,al];cases e:w.tt.testBit r;{simp};{have i:=P2 (c:=x::d) l e;simp only[j3,j2] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma Au (z:ℕ)(e f c:W N)(k:ℕ->ℕ->ℕ->ℕ->b8->aa):P6 z e f (a8 c) k=(!((e.map N.tt).contains z||(f.map N.tt).contains z)&&k (d7 (d4 e f c)) (c4 (d4 e f c)) (d6 (d4 e f c)) (j3 (d4 e f c)) (a8 (d4 e f c))):=by have p:∀ m o d q l,m=d7 c->o=c4 c->d=d6 c->q=j3 c->l=a8 c->(D4 z f m o d q l fun i j t r h=>D4 z e i j t r h k)=(!((e.map N.tt).contains z||(f.map N.tt).contains z)&&k (d7 (d4 e f c)) (c4 (d4 e f c)) (d6 (d4 e f c)) (j3 (d4 e f c)) (a8 (d4 e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Hn];simp only[Hn,d4];cases (e.map N.tt).contains z<;>cases (f.map N.tt).contains z<;>simp};unfold P6;cases c with | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl | cons w g =>{dsimp only[a8];have s:lor (d6 g) (land w.s1 (d7 g))=d6 (w::g):=by{rw[<- B5];change d6 g|||(w.s1&&&g5 g)=(w.s1&&&g5 g)|||d6 g;exact be _ _};exact p (lor w.s1 (d7 g)) (lor w.s0 (c4 g)) (lor (d6 g) (land w.s1 (d7 g))) (lor w.tt (j3 g)) (a8 (w::g)) rfl rfl s rfl rfl}
lemma Gi (z:ℕ){g d e c:W N}{a b:N}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map N.tt).contains z=(beq z a.tt||beq z b.tt||(d.map N.tt).contains z||(e.map N.tt).contains z||(c.map N.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>rfl
lemma P4 (z:ℕ){f d e c:W N}{a b:N}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->b8->aa):y6 z a b d e (a8 c) k=(I6 z f&&k (d7 (d4 d e c)) (c4 (d4 d e c)) (d6 (d4 d e c)) (j3 (d4 d e c)) (a8 (d4 d e c))):=by unfold y6 I6;rw[Cf,Au,W9,Gi z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>simp
lemma P5 (f z:ℕ){g d e c:W N}{a b:N}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->b8->aa):y7 f z a b d e (a8 c) k=(J0 f z g&&k (d7 (d4 d e c)) (c4 (d4 d e c)) (d6 (d4 d e c)) (j3 (d4 d e c)) (a8 (d4 d e c))):=by unfold y7 J0;rw[Cf,Au,W9,Gi z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map N.tt).contains z<;>cases (e.map N.tt).contains z<;>cases (c.map N.tt).contains z<;>simp
def t7 (b:ℕ)(e:b8)(a:ℕ)(f:ℕ->aa):aa:=b8.rec f (fun d _ _ _ _ _ c a=>AA (AA AB (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Hr (c:ℕ)(e:b8):∀ d k,t7 c e d k=n1 c (Ci e) d k:=by induction e with | nil=>intro _ _;rfl | cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>aa) (AA AB (t7 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (t7 c f (lor d w.a0) k) (t7 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def Q5 (a:ℕ)(c:b8):aa:=b8.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (t7 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Gj (c:ℕ)(d:W N)(h:d6 d=c):k9 c d=beq (d7 d) c:=by rw[L9,h,Nat.xor_self];have g:d.all (k6 0)=AC:=bl.mpr fun w _=>by{simp[k6]};have f:∀ l:W N,n2 0 l=d7 l:=fun l=>by{induction l with | nil=>rfl | cons w tl e=>simp only[n2,C0,j5,Nat.zero_and,CH,↓reduceIte,e];rfl};rw[g,f d];simp
lemma Yp (c:ℕ)(e:W N):Q5 c (a8 e)=k9 c e:=by cases e with | nil=>unfold Q5 a8;rw[L9];simp[n2] | cons w d =>{unfold Q5;dsimp only[a8];have h:lor (d6 d) (land w.s1 (d7 d))=d6 (w::d):=by{rw[<- B5];change d6 d|||(w.s1&&&g5 d)=(w.s1&&&g5 d)|||d6 d;exact be _ _};rw[h];cases g:beq (d6 (w::d)) c;{change t7 (xor c (d6 (w::d))) (a8 (w::d)) 0 (fun f=>beq f c)=_;rw[Hr,Hi,Bw,L9];simp};{exact (Gj c (w::d) (beq_eq.mp g)).symm}}
def P3 (d j e h:ℕ)(g f:W N)(i:b8):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=n1 a g p fun t=>n1 a f t fun u=>t7 a i u fun v=>beq v d;AA (AA AB (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);b8.rec (z4 g e 0 fun n k=>z4 f n k fun o l=>b o l) (fun s c _ q _ _ _=>z4 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>z4 f n k fun o l=>b o l) i
lemma Im (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,j5];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c}
lemma y9 (w:N)(c:W N):lor (d6 c) (land w.s1 (d7 c))=d6 (w::c):=by rw[<- B5];change d6 c|||(w.s1&&&g5 c)=(w.s1&&&g5 c)|||d6 c;exact be _ _
lemma Hy (h f:ℕ)(d e c:W N)(g:ℕ):(n1 h d g fun l=>n1 h e l fun j=>t7 h (a8 c) j fun i=>beq i f)=((d4 d e c).all (k6 h)&&beq (g|||n2 h (d4 d e c)) f):=by simp only[d4,Hr,Hi,Bw,all_append,all_reverse,Hk,Yf,bd,Bool.and_assoc]
lemma U9 (c f e:ℕ)(d:W N)(g:ℕ->aa)(i:f=d7 d)(m:e=d6 d)(l:∀ h,h=c^^^d6 d->g h=(d.all (k6 h)&&beq (n2 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=k9 c d:=by subst i m;cases j:beq (d6 d) c;{rw[L9,x7,l _ rfl]};{exact (Gj c d (beq_eq.mp j)).symm}
lemma Fx (g:ℕ)(f:N)(d e c:W N):P3 g f.s0 f.s1 f.a0 d e (a8 c)=k9 g (f::d4 d e c):=by
 let i (h:ℕ):aa :=
  let s c0:=n1 h d c0 fun c1=>n1 h e c1 fun z=>t7 h (a8 c) z fun y=>beq y g
  AA (AA AB (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^d6 (f::d4 d e c)->i h=((f::d4 d e c).all (k6 h)&&beq (n2 h (f::d4 d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Hy,Im,k6,C0,all_cons,n2];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=g5 c->t=d6 c ->
   (((f.s1|||l)|||g5 d)|||g5 e)=d7 (f::d4 d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&g5 d)|||d6 d)|||(((f.s1|||l)|||g5 d)&&&g5 e)|||d6 e)=d6 (f::d4 d e c):=by
  rintro _ _ rfl rfl;rw[<- B5];simp only[d4,d6,g5,Bx,V8,Hz,Bs];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (g5 d).testBit r<;>cases (g5 e).testBit r<;>cases (g5 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (g5 d).testBit r<;>cases (d6 d).testBit r<;>cases (g5 e).testBit r<;>cases (d6 e).testBit r<;>cases (g5 c).testBit r<;>cases (d6 c).testBit r<;>rfl
 unfold P3;cases c with
 | nil=>dsimp only[a8];rw[D3,D3];have ⟨a,b⟩:=m 0 0 rfl rfl;exact U9 g _ _ (f::d4 d e []) i (by simpa[ck] using a) (by simpa[ck,BT,CA] using b) o
 | cons w j=>dsimp only[a8];rw[D3,D3];have v:lor w.s1 (d7 j)=g5 (w::j):=(B5 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (y9 w j);exact U9 g _ _ (f::d4 d e (w::j)) i a b o
def U7 (c o d n:ℕ)(b:N)(g f:W N)(e:b8):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA AB (n1 a g (lor i b.s0) fun k=>n1 a f k fun l=>t7 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (n1 a g (lor i b.a0) fun k=>n1 a f k fun l=>t7 a e l fun m=>beq m c) (n1 a g (lor i b.s1) fun k=>n1 a f k fun l=>t7 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA AB (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);b8.rec (z4 g (lor d b.s1) (land d b.s1) fun s p=>z4 f s p fun t q=>h t q) (fun w j _ u _ _ _=>z4 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>z4 f s p fun t q=>h t q) e
lemma Fy (i:ℕ)(f c:N)(e g d:W N):U7 i f.s0 f.s1 f.a0 c e g (a8 d)=k9 i (f::c::d4 e g d):=by
 let j (h:ℕ):aa :=
  let z c0:=AA
   (AA AB (n1 h e (lor c0 c.s0) fun t=>n1 h g t fun s=>t7 h (a8 d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (n1 h e (lor c0 c.a0) fun t=>n1 h g t fun s=>t7 h (a8 d) s fun q=>beq q i)
    (n1 h e (lor c0 c.s1) fun t=>n1 h g t fun s=>t7 h (a8 d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA AB (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^d6 (f::c::d4 e g d)->j h=((f::c::d4 e g d).all (k6 h)&&beq (n2 h (f::c::d4 e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Hy,Im,k6,C0,all_cons,n2];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bd]
 have o:∀ m pd,m=g5 d->pd=d6 d ->
   ((((f.s1|||c.s1)|||m)|||g5 e)|||g5 g)=d7 (f::c::d4 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&g5 e)|||d6 e)|||((((f.s1|||c.s1)|||m)|||g5 e)&&&g5 g)|||d6 g)=d6 (f::c::d4 e g d):=by
  rintro _ _ rfl rfl;rw[<- B5];simp only[d4,d6,g5,Bx,V8,Hz,Bs];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g5 e).testBit r<;>cases (g5 g).testBit r<;>cases (g5 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (g5 e).testBit r<;>cases (d6 e).testBit r<;>cases (g5 g).testBit r<;>cases (d6 g).testBit r<;>cases (g5 d).testBit r<;>cases (d6 d).testBit r<;>rfl
 unfold U7;cases d with
 | nil=>dsimp only[a8];rw[D3,D3];have ⟨a,b⟩:=o 0 0 rfl rfl;exact U9 i _ _ (f::c::d4 e g []) j (by simpa[j2,ck] using a) (by simpa[j2,j5,ck,BT,CA] using b) p
 | cons w l=>dsimp only[a8];rw[D3,D3];have hp:lor w.s1 (d7 l)=g5 (w::l):=(B5 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (y9 w l);exact U9 i _ _ (f::c::d4 e g (w::l)) j a b p
def U5 (a:ℕ)(c:ℕ->ℕ->aa)(d:aa)(f g:ℕ)(e:b8):aa:=b8.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def U4 (a:ℕ)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(c:ℕ)(h:b8):aa:=b8.rec (e c) (fun d _ _ _ _ i b=>AA (AA (U5 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Ao (a:ℕ)(d:aa)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(h:b8):aa:=b8.rec d (fun c _ _ _ _ i b=>AA (AA (U4 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma bG (c:ℕ)(g:ℕ->ℕ->aa)(d:aa)(f e:ℕ)(h:W N):U5 c g d f e (a8 h)=match h.filter (fun w=>!k6 c w) with | []=>g f e | _::_=>d:=by induction h with | nil=>rfl | cons w i j=>change AA (motive:=fun _=>aa) (AA d (U5 c g d f e (a8 i)) (beq (land c w.a0) 0)) (U5 c g d f e (a8 i)) (beq (land c w.s0) 0)=_;have l:(!k6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma bF (c:ℕ)(i:ℕ->aa)(g:ℕ->ℕ->aa)(f:aa)(e:ℕ)(j:W N):U4 c i g f e (a8 j)=match j.filter (fun w=>!k6 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by induction j with | nil=>rfl | cons w h l =>{change AA (motive:=fun _=>aa) (AA (U5 c g f e w.tt (a8 h)) (U4 c i g f e (a8 h)) (beq (land c w.a0) 0)) (U4 c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have m:(!k6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,bG,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!k6 c w)<;>rfl}
lemma Ir (c:ℕ)(i:aa)(g:ℕ->aa)(f:ℕ->ℕ->aa)(e:aa)(l:W N):Ao c i g f e (a8 l)=match l.filter (fun w=>!k6 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by induction l with | nil=>rfl | cons w h o =>{change AA (motive:=fun _=>aa) (AA (U4 c g f e w.tt (a8 h)) (Ao c i g f e (a8 h)) (beq (land c w.a0) 0)) (Ao c i g f e (a8 h)) (beq (land c w.s0) 0)=_;have p:(!k6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,bF,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!k6 c w) with | nil=>rfl | cons a m=>cases m<;>rfl}
def I7 (a:ℕ)(b:b8):aa:=b8.rec AB (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma L2 (c:ℕ){d:W N}(h:d.length=1):I7 c (a8 d)=n7 c d:=by cases d with | nil=>simp at h | cons a e =>{cases e with | nil=>rfl | cons _ _=>simp at h}
def G6 (k:aa)(g a b:ℕ)(l:b8):aa:=b8.rec AB (fun d _ _ _ _ o _=>b8.rec (AA (AA AB (beq d.tt b) k) AC (beq d.tt a)) (fun e _ _ _ _ m _=>b8.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA AB (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) AC (beq (land d.tt i) a)) AC (beq (lor j e.tt) a)) AC (beq (land j e.tt) a)) AC (beq c b)) AC (beq f b)) k) AC (beq c a)) AC (beq f a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun h _ _ _ _ n _=>b8.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) AC (beq (lor (land e.tt h.tt) d.tt) a)) AC (beq (land (lor d.tt h.tt) e.tt) a)) AC (beq (lor (land d.tt h.tt) e.tt) a)) AC (beq (land c h.tt) a)) AC (beq (lor f h.tt) a)) AC (beq (lor c h.tt) a)) AC (beq (land f h.tt) a)) AC (beq h.tt a)) AC (beq e.tt a)) AC (beq d.tt a)) (fun _ _ _ _ _ _ _=>AB) n) m) o) l
lemma Q4 (h:aa)(f d e:ℕ)(g:W N):G6 h f d e (a8 g)=x5 h f d e g:=by cases g with | nil=>rfl | cons a t =>{cases t with | nil=>rfl | cons b j =>{cases j with | nil=>rfl | cons c i=>cases i<;>rfl}}
lemma Zl (f d e:ℕ){g:W N}(h:g.length=3):x5 AB f d e g=x5 AC f d e g:=by cases g with | nil=>simp at h | cons a t =>{cases t with | nil=>simp at h | cons b j =>{cases j with | nil=>simp at h | cons c i =>{cases i with | nil=>rfl | cons _ _=>simp at h}}}
def V9 (m i c x y:ℕ)(f:aa)(g:ℕ->ℕ->ℕ->b8->aa)(h:ℕ->ℕ->ℕ->b8->aa)(b:N)(t:W N)(q r:ℕ)(n:b8):aa:=let a:=xor m b.tt;AA AB (let d:=sub y b.c;AA AB (AA AB (AA AB (AA AB (AA AB (P6 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD AB (fun a _=>AD AB (fun v _=>AD AB (fun u _=>let s:N:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA AB (let j:=sub d b.c;AA AB (AA AB (AD AB (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) AC (AA AB (AD AB (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA AC AB (R8 a n))) (AA AC AB (beq a b.tt))) (AA AC AB (beq a m))) (AA AC AB (beq a 0))) (beq (land d c) c)) (E1 x b.tt a)
def M0 (i h g f n p:ℕ)(b:aa)(c d:ℕ->ℕ->ℕ->b8->aa)(q:b8)(a:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) AC (V9 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def w9 (f g e d h i:ℕ)(a:aa)(b c:ℕ->ℕ->ℕ->b8->aa)(j:b8):aa:=M0 f g e d h i a b c j [] 0
abbrev h9:=N->N->ℕ->ℕ->W N->W N->b8->ℕ->aa
abbrev q4:=N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->b8->ℕ->aa
abbrev H1:=N->N->W N->W N->b8->ℕ->aa
def F2 (i:ℕ)(m n:h9)(q:N)(h g f:ℕ)(j:W N)(l:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) AC (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) AC (AA AB (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def N6 (k h:ℕ)(n:h9)(q:N)(d j i:ℕ)(l:W N)(m:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) AC (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) AB (ble (lor d r) h)) m o p
def W8 (j:ℕ)(m:h9)(p:N)(i h g:ℕ)(k:W N)(l:b8)(n:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) AC (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def N5 (i l:ℕ)(p k:h9)(m:N)(f h g:ℕ)(j:W N)(o:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) AC (AA (AA (AA AB (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) AB (ble (land f e.tt) l)) AB (ble e.tt l))) (AA (W8 i k m f h g j d (e::c) (lor a e.s1)) (AA (W8 i k m f h g j d (e::c) (lor a e.s1)) AC (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def qd (i l:ℕ)(o k:h9)(n:N)(e h g:ℕ)(j:W N)(m:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) AC (AA (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AB (ble (lor e c.tt) l)) (AA (AA AB (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) AC (AA AB (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def qc (i k:ℕ)(l o:h9)(n:N)(e h g:ℕ)(j:W N)(m:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) AC (AA AB (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) AC (AA (AA (AA (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) AB (ble (land e c.tt) k)) AB (ble c.tt k)) (AA AB (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Du (f:ℕ)(g h:h9)(k:b8)(c:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) AC (F2 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Dv (e f:ℕ)(g h:h9)(l:b8)(i:W N)(k:ℕ):aa:=b8.rec (fun _ _=>AB) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) AC (AA (AA (qc e f g h b b.tt b.lo b.hi d c [] a) (qd e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (F2 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Dw (f e:ℕ)(i h:h9)(l:b8)(g:W N)(k:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) AC (AA (N5 f e i h a a.tt a.lo a.hi d c [] b) (N6 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble m e)) l g k
def X3 (a e:ℕ)(c d:h9)(g:b8):aa:=AA (b8.rec AB (fun f _ _ _ _ b _=>AA (Dv a e c d g [] 0) (AA (Dw a e c d b [f] f.s1) AC (F2 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Du a c d g [] 0) (beq e 0)
def n5 (e g:h9)(i:N)(f:W N)(m:b8)(k:W N)(l:ℕ):aa:=b8.rec (fun _ _=>AB) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) AC (g i h b d f a c (lor i.tt h.tt))) AC (e i h b d f a c (land i.tt h.tt))) m k l
def Fi (j:ℕ)(h f:h9)(i:N)(e:W N)(n:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) AC (AA (AA (f i g d b e c a (lor i.tt g.tt)) AB (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) AC (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Fh (i:ℕ)(e j:h9)(h:N)(g:W N)(n:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) AC (j h f d b g c a (lor h.tt f.tt))) AC (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) AB (ble (land h.tt f.tt) i)) AB (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def p5 (g:ℕ)(c:h9)(i:N)(h:W N)(m:b8)(k:W N)(l:ℕ):aa:=b8.rec (fun _ _=>AB) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) AC (AA (c i f b e h a d (lor i.tt f.tt)) AB (ble (lor i.tt f.tt) g))) AB (ble (lor i.tt n) g)) m k l
def G9 (c:h9)(k:N)(f:W N)(l:b8)(i:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) AC (c k g b e f a d (lor k.tt g.tt))) l i j
def o4 (j:ℕ)(h d:h9)(i:N)(f:W N)(n:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) AC (AA (AA (h i g c e f b a (land i.tt g.tt)) AB (ble (land i.tt g.tt) j)) AB (ble g.tt j))) (AA (G9 d i f a (g::b) (lor c g.s1)) AC (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def E3 (b d:h9)(j:b8)(e:W N)(i:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) AC (n5 b d g c f [] a)) j e i
def S7 (f:ℕ)(b c:h9)(k:b8)(h:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) AC (AA (AA (Fh f b c g e d [] a) (Fi f b c g e d [] a) (ble g.tt f)) (n5 b c g e d [] a) (beq g.tt f))) k h j
def E4 (f:ℕ)(g e:h9)(k:b8)(h:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) AC (AA (o4 f g e c d b [] a) (p5 f e c d b [] a) (ble c.tt f))) AB (ble l f)) k h j
def w6 (d:ℕ)(a b:h9)(f:b8):aa:=AA (b8.rec AB (fun e _ _ _ _ c _=>AA (S7 d a b f [] 0) (AA (E4 d a b c [e] e.s1) AC (n5 a b e [] c [] 0)) (beq e.tt d)) f) (E3 a b f [] 0) (beq d 0)
def C8 (g j:q4)(k:N)(h:W N)(p:b8)(m:W N)(o n:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) AC (j k i c f b e h a d (lor k.tt i.tt))) AC (g k i c f b e h a d (land k.tt i.tt))) p m o n
def O3 (l:ℕ)(j i:q4)(k:N)(h:W N)(q:b8)(n:W N)(p o:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) AC (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) AB (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) AC (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def O2 (k:ℕ)(g l:q4)(j:N)(i:W N)(q:b8)(n:W N)(p o:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) AC (l j h f c e b i d a (lor j.tt h.tt))) AC (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) AB (ble (land j.tt h.tt) k)) AB (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def H3 (i:ℕ)(d:q4)(k:N)(j:W N)(p:b8)(m:W N)(o n:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) AC (AA (d k h c g b f j a e (lor k.tt h.tt)) AB (ble (lor k.tt h.tt) i))) AB (ble (lor k.tt q) i)) p m o n
def H0 (d:q4)(n:N)(i:W N)(o:b8)(k:W N)(m l:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) AC (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def H2 (l:ℕ)(j e:q4)(k:N)(i:W N)(q:b8)(n:W N)(p o:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) AC (AA (AA (j k h d g c f i b a (land k.tt h.tt)) AB (ble (land k.tt h.tt) l)) AB (ble h.tt l))) (AA (H0 e k i a (h::b) (lor d h.s1) (lor c h.s0)) AC (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def H4 (c e:q4)(i:b8)(a:W N)(k j:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) AC (C8 c e g d f [] b a)) i a k j
def N7 (g:ℕ)(c d:q4)(j:b8)(a:W N)(l k:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) AC (AA (AA (O2 g c d h f e [] b a) (O3 g c d h f e [] b a) (ble h.tt g)) (C8 c d h f e [] b a) (beq h.tt g))) j a l k
def H5 (g:ℕ)(h f:q4)(j:b8)(a:W N)(l k:ℕ):aa:=b8.rec (fun _ _ _=>AB) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) AC (AA (H2 g h f d e c [] b a) (H3 g f d e c [] b a) (ble d.tt g))) AB (ble m g)) j a l k
def w7 (d:ℕ)(a b:q4)(e:b8):aa:=AA (b8.rec AB (fun f _ _ _ _ c _=>AA (N7 d a b e [] 0 0) (AA (H5 d a b c [f] f.s1 f.s0) AC (C8 a b f [] c [] 0 0)) (beq f.tt d)) e) (H4 a b e [] 0 0) (beq d 0)
def z6 (j t:ℕ)(m n p q:h9)(l:N)(f i h:ℕ)(g:W N)(k:b8)(r:W N)(s:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) AC (AA (AA (AA AB (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA AB (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) AC (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def J6 (k h r:ℕ)(m o:h9)(s:N)(b j i:ℕ)(g:W N)(l:b8)(p:W N)(q:ℕ):aa:=b8.rec (fun _ _=>AB) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) AC (AA (AA (AA AB (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) AB (ble (lor b f.tt) h))) AB (ble (lor b t) h)) l p q
def aQ (j q:ℕ)(l n:h9)(r:N)(f i h:ℕ)(g:W N)(k:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) AC (AA (AA AB (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def E0 (j k o:ℕ)(q m s n:h9)(l:N)(d i h:ℕ)(g:W N)(p:b8)(t:W N)(u:ℕ):aa:=b8.rec (fun _ _=>AB) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) AC (AA (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) AC (AA (AA (AA AB (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) AC (AA (AA (s l e b a g f c (land d e.tt)) AB (ble (land d e.tt) k)) AB (ble e.tt k))) (beq e.tt o))) (AA (aQ j o m n l d i h g c (e::f) (lor b e.s1)) AC (AA (AA AB (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Db (f e j k:ℕ)(i g m h:h9)(p:b8)(l:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) AC (AA (AA (AA (N5 f e i g a a.tt a.lo a.hi d b [] c) (N6 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (E0 f e j i g m h a a.tt a.lo a.hi d b [] c) (J6 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (E0 f e k i g m h a a.tt a.lo a.hi d b [] c) (J6 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) AB (ble q e)) p l o
def Da (e k l:ℕ)(f g i j:h9)(o:b8)(h:W N)(n:ℕ):aa:=b8.rec (fun _ _=>AB) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) AC (AA (AA (F2 e f g b b.tt b.lo b.hi d c [] a) (z6 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (z6 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Co (e q m n:ℕ)(k l o p:h9)(r:b8):aa:=AA (b8.rec AB (fun d _ _ _ _ j _=>AA (w6 q (fun d h b a g f c i=>AA (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA AB (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Db e q m n k l o p j [d] d.s1) AC (AA (AA (F2 e k l d d.tt d.lo d.hi [] j [] 0) (z6 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (z6 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Da e m n k l o p r [] 0) (beq q 0)
def Cz (g e h:ℕ)(l j k f:h9)(o:b8)(i:W N)(n:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) AC (AA (AA (E0 g e h l j k f a a.tt a.lo a.hi d b [] c) (J6 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (o4 e k f a d b [] c) (p5 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) AB (ble p e)) o i n
def Cy (i h:ℕ)(j k f g:h9)(n:b8)(e:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) AC (AA (z6 i h j k f g d d.tt d.lo d.hi b c [] a) (n5 f g d b c [] a) (beq d.tt h))) n e m
def Cn (h p g:ℕ)(n o l m:h9)(q:b8):aa:=AA (b8.rec AB (fun d _ _ _ _ j _=>AA (w6 p (fun d k c a f e b i=>AA (AA (AA AB (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA AB (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Cz h p g n o l m j [d] d.s1) AC (AA (z6 h g n o l m d d.tt d.lo d.hi [] j [] 0) (n5 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Cy h g n o l m q [] 0) (beq p 0)
def Y8 (g:ℕ)(l m:H1)(q:N)(j f i:ℕ)(h:W N)(k:b8)(o:W N)(p:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) AC (AA AB (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) AC (AA AB (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Dk (j h:ℕ)(m:H1)(q:N)(e i p:ℕ)(k:W N)(l:b8)(n:W N)(o:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) AC (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) AB (ble (lor e r) h)) l n o
def Cm (h:ℕ)(k:H1)(p:N)(o g n:ℕ)(i:W N)(j:b8)(l:W N)(m:ℕ):aa:=b8.rec (fun _ _=>AB) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) AC (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Dj (g l:ℕ)(o k:H1)(n:N)(i e j:ℕ)(h:W N)(m:b8)(q:W N)(r:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) AC (AA (AA (AA AB (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) AB (ble (land i a.tt) l)) AB (ble a.tt l))) (AA (Cm g k n i e j h b (a::c) (lor d a.s0)) AC (AA AB (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Dm (f e:ℕ)(h g:H1)(j:b8)(b:W N)(k:ℕ):aa:=b8.rec (fun _ _=>AB) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) AC (AA (Dj f e h g a a.tt a.lo a.hi d c [] b) (Dk f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) AB (ble l e)) j b k
def Dl (e:ℕ)(f g:H1)(i:b8)(a:W N)(j:ℕ):aa:=b8.rec (fun _ _=>AB) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) AC (Y8 e f g d d.tt d.lo d.hi b c [] a)) i a j
def Q6 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->b8->aa):H1:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA AB (y6 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;t9 b m e g h f (xor f h) k l fun i=>AD AB (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def Q7 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->b8->aa):H1:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA AB (y7 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;u5 b n e g h f (xor f h) l m fun i=>AD AB (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Bf (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->b8->aa)(p:b8):aa:=let m:=Q6 b g c s a;let n:=Q7 r b g c s a;AA (b8.rec AB (fun d _ _ _ _ k _=>AA (w7 o (fun d l _ _ i f j h e q=>AA AB (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA AB (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Dm b o m n k [d] d.s0) AC (Y8 b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Dl b m n p [] 0) (beq o 0)
def R2 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA AB (y6 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;t9 a p e i j f (xor f j) l m fun d=>AD AB (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def R5 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA AB (y7 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;u5 a q e i j f (xor f j) m n fun d=>AD AB (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Bz (n f b:ℕ)(i:ℕ->ℕ->ℕ->b8->aa)(a0 b0 a:N)(j:ℕ)(p o:W N)(h:b8)(v x q z e:ℕ):aa:=let c:=sub x a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (y6 v a0 b0 p o h fun r u l c0 y=>t9 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (U7 n d e g a p o h)) (z5 n j d g a.s0 a.a0)) (beq (land c f) f)
def Cd (s n f b:ℕ)(i:ℕ->ℕ->ℕ->b8->aa)(b0 c0 a:N)(j:ℕ)(p o:W N)(h:b8)(w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA AB (let d:=land q e;let g:=xor e d;AA AB (AA AB (y7 s w b0 c0 p o h fun r v l d0 z=>u5 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD AB (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (U7 n d e g a p o h)) (z5 n j d g a.s0 a.a0)) (beq (land c f) f)
def Hw (f d c:ℕ)(b:ℕ->ℕ->ℕ->b8->aa)(k l:N)(z y:W N)(u:b8)(x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA AB (let g:=land p h;AA AB (y6 x k l z y u fun r w o d0 b0=>t9 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Ib (u f d c:ℕ)(b:ℕ->ℕ->ℕ->b8->aa)(k l:N)(a0 z:W N)(v:b8)(y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA AB (let g:=land p h;AA AB (y7 u y k l a0 z v fun r x o e0 c0=>u5 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD AB (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def L1 (f b a b0:ℕ)(o:aa)(l:ℕ->ℕ->ℕ->b8->aa)(k:ℕ->ℕ->ℕ->b8->aa)(t:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA AB (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA AB (Hw f b a l p q n m h s c g j d) o) AC (AA AB (Bz f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) AC (AA AB (Bz f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) AC (AA AB (y6 s p q n m h fun y x u c0 a0=>let v:=land g d;t9 a s g j v d (xor d v) p q fun r=>AD AB (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def L4 (h f b a c0:ℕ)(p:aa)(m:ℕ->ℕ->ℕ->b8->aa)(l:ℕ->ℕ->ℕ->b8->aa)(u:ℕ->ℕ->ℕ->ℕ->b8->aa):h9:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA AB (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA AB (Ib h f b a m q r o n i t c g k d) p) AC (AA AB (Cd h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) AC (AA AB (Cd h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) AC (AA AB (y7 h t q r o n i fun z y v d0 b0=>let w:=land g d;u5 a t g k w d (xor d w) q r fun s=>AD AB (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Cr (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->b8->aa)(m:ℕ->ℕ->ℕ->ℕ->b8->aa)(f:ℕ->ℕ->ℕ->b8->aa)(d:ℕ->ℕ->ℕ->ℕ->b8->aa)(j:b8):aa:=let n:=R2 c b i d;let o:=R5 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=L1 e c b i AB a f d;let q:=L4 h e c b i AB a f d;AD AB (fun s _=>Ao s (AA (w9 h e c g k i AC l a j) AC (w6 k p q j)) (fun r=>AA (w9 h e c g k i AC l a j) AC (Cn e k r n o p q j)) (fun r v=>Co e k r v n o p q j) (X3 e k n o j) j) (add (xor e t) 1)) (AA (w9 h e c g k i AC l a j) AC (w6 k (L1 e c b i AC a f d) (L4 h e c b i AC a f d) j)) (beq g e)
def Cp (g f b x:ℕ)(k:ℕ->ℕ->ℕ->b8->aa):h9:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA AB (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA AB (AA AB (y6 t q r n m j fun y s u z w=>t9 b t i o d e h q r fun l=>AD AB (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (P3 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def Cu (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->b8->aa):h9:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA AB (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA AB (AA AB (y7 p u r s n m j fun z t v a0 x=>u5 b u i o d e h r s fun l=>AD AB (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (P3 g d e h n m j)) (AA (beq (lor a h) g) AC (beq (lor a d) g))) (beq (land c f) f)
def V6 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->b8->aa)(f0:ℕ->ℕ->ℕ->b8->aa)(t0:b8):aa:=let b0 (k0:aa) (m n:N) (x r w q:ℕ) (p o:W N) (e:b8) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:N->ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=AA (y6 v m n p o e fun g l b g0 f=>t9 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (y7 j0 v m n p o e fun g l b g0 f=>u5 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA AB (let z:=sub c n.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD AB (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) AC (AA AB (let y:=sub c m.c;AA AB (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD AB (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) AC (let s:=lor x r;AA AB (let u:=xor j i;AA AB (AA AB (d0 u fun d g l b g0 f=>AD AB (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (P3 h i j u p o e)) (AA (beq (lor s u) h) AC (beq (lor s i) h))) (beq (lor s j) h));w7 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA AB (b0 AB m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA AB (b0 AC m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Cq (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->b8->aa)(d:ℕ->ℕ->ℕ->b8->aa)(j:b8):aa:=AA (w9 g e c f i h AB a a j) AC (AA (X3 e i (Cp e c b h d) (Cu g e c b h d) j) (V6 g e c b i h a d j) (beq f e))
def X2 (s0 y e m l0:ℕ)(s t0:aa)(k0:ℕ->ℕ->ℕ->b8->aa)(l:ℕ->ℕ->ℕ->ℕ->b8->aa)(h:ℕ->ℕ->ℕ->ℕ->b8->aa)(u0:aa)(t u:N)(x0 v0:ℕ)(q0 p0:W N)(j0:b8)(m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:N->ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (y6 m0 t u q0 p0 j0 fun c g b c0 d=>t9 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (y7 s0 m0 t u q0 p0 j0 fun c g b c0 d=>u5 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=b8.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD AB (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA AB (k0 a.tt i (lor a.s0 q) f) (Q5 y f)) s) (add i 1)) (beq (land i e) e)) AC (AA AB (let w:=sub p u.c;AA AB (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=b8.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD AB (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) AC (AA AB (let v:=sub p t.c;AA AB (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=b8.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD AB (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) AC (AA AB (z fun a c g b c0 d=>AD AB (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def R3 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->b8->aa)(f:ℕ->ℕ->ℕ->b8->aa)(g:ℕ->ℕ->ℕ->ℕ->b8->aa)(h:ℕ->ℕ->ℕ->ℕ->b8->aa)(o:b8):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (w9 j s a x n i AC (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) AC (w6 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA AB (X2 j s a b p m w f g h AB q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA AB (X2 j s a b p m w f g h AC q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def K9 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->b8->aa)(d:ℕ->ℕ->ℕ->ℕ->b8->aa)(b1:b8):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:N) (z q:ℕ) (t s:W N) (l:b8) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:N->ℕ->ℕ->ℕ->ℕ->b8->aa):aa:=let r0:=xor h0 g0;AA (y6 x i j t s l fun f k c k0 g=>t9 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (y7 u0 x i j t s l fun f k c k0 g=>u5 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA AB (let p:=sub (sub e i.c) j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=b8.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD AB (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) AC (AA AB (let b0:=sub e j.c;AA AB (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=b8.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD AB (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) AC (AA AB (let a0:=sub e i.c;AA AB (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=b8.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD AB (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) AC (AA AB (e0 fun b f k c k0 g=>AD AB (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));w7 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA AB (i0 AB i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA AB (i0 AC i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure hW where
 fTight:ℕ->ℕ->ℕ->b8->aa
 fMono :ℕ->ℕ->ℕ->ℕ->b8->aa
 fD0   :ℕ->ℕ->ℕ->b8->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->b8->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->b8->aa
def g8 (e b g i f:ℕ):ℕ->hW:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>G6 AB e b g d,fun _ _ _ _ d=>G6 AB e b g d,fun _ _ _ d=>G6 AC e b g d,fun _ _ _ _ d=>G6 AC e b g d,fun _ _ _ _ d=>G6 AC e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA AB (Bf e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA AB (K9 e i f c j m k l h.fTight h.fMono d) (beq a i)) AC (AA AB (I7 b d) (beq m 1)),fun k l a d=>Cq e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Cr e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (R3 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) AC (AA AB (I7 b d) (beq m 1))⟩)
def f7 (m j l o n:ℕ)(k:ℕ)(nb:aa)(ls pz:ℕ)(ws:W N):aa:=AD (n7 j ws) (fun g _=>AD (A6 nb j l ws) (fun h _=>AD (x5 nb m j l ws) (fun i _=>let d:=g8 m j l o n (succ i);let c:=Z0 ws;let b:=succ (succ (succ i));AA (AA AB (Cw ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) AC (n7 j ws)) h) g) k
def C1 (a:ℕ)(e d:aa)(b c:ℕ)(f:W N):W j1:=if e then (if beq (c6 AB f) a then [⟨b,c,f⟩] else []) else if d then (if k9 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def p7 (x c b:ℕ)(n:aa)(a d e0 z:ℕ)(a0:W N)(g h:N)(f0 g0 t:ℕ)(d0 y:W N)(e:aa):W j1:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !m7 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then J0 x k a0 else I6 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:N:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (c6 n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then C1 c AB (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||z5 c f i o g.s0 g.a0) then C1 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||z5 c f i o h.s0 h.a0) then C1 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then C1 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def G4 (h i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N)(a:N)(sa:ℕ)(j:W N) :
  W N->W N->ℕ->W j1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=f9 d b
  let r:=d4 j k g
  p7 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  p7 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  G4 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def p4 (g i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N):W N->W N->ℕ->W j1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=f9 d a
  G4 g i f d e sz ls pz ws a sa h rest [] preCut ++
  p4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J1 (i e a:ℕ)(b m p q:ℕ)(r:W N)(d:N)(f:ℕ)(s k:W N):W j1:=let g:=xor i d.tt;if !E1 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !w8 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:N:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (c6 AB k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def t8 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W N):W N->W N->ℕ->W j1
 | [],_,_=>[]
 | a::post,i,e =>
  J1 h j g f sz ls pz ws a e (i.reverse++post) post ++
  t8 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def C2 (d e b g:ℕ)(c:aa×j1):W (aa×j1):=let f:=Z0 c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (c6 AB c.2.ws) e then (p4 d e b AB a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AB,s)) else [] else (p4 d e b AC a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AC,s))++(t8 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(AB,s))
lemma Ie {α:Type}(c:aa)(l:W α)(f:α->aa):(if c=AC then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma Zq (d:ℕ)(e g:aa)(i h:ℕ)(c:W N)(f:j1->aa):(C1 d e g i h c).any f=if e then (beq (c6 AB c) d&&f ⟨i,h,c⟩) else if g then (k9 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold C1;cases e<;>cases g<;>cases beq (c6 AB c) d<;>cases k9 d c<;>simp
lemma Ax (f a b:N)(d e c:W N):c6 AB (f::a::b::d4 d e c)=lor (c4 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[d4,m9,v3,B7,Q0,f9,j2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c6 AB d).testBit r<;>cases (c6 AB e).testBit r<;>cases (c6 AB c).testBit r<;>rfl
lemma V1 (f a:N)(d e c:W N):c6 AB (f::a::d4 d e c)=lor (lor (lor (lor (c4 d) (c4 e)) (c4 c)) f.s0) a.s0:=by
 simp only[d4,m9,v3,B7,Q0,f9,j2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c6 AB d).testBit r<;>cases (c6 AB e).testBit r<;>cases (c6 AB c).testBit r<;>rfl
lemma F9 {x:N}{c m r:W N}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[ca,cj] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma v9 {c a b z:ℕ}(h:m7 c a b z=AC)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (W4 ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma M5 {c a b z:ℕ}(h:c < z):m7 c a b z=AC:=(W4 ..).mpr (inr (inr (inr h)))
lemma Io {c a b z:ℕ}(h:b=c):m7 c a b z=AC:=(W4 ..).mpr (inr (inr (inl h)))
lemma Wk (q v i:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W N)(a:N)(l:W N)(P:j1->aa):∀ j g,(G4 q v i d e sz ls pz ws a (f9 d a) l j g (lor (c6 d l) (c6 d g))).any P=AC<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(p7 q v i d e sz ls pz ws a b (f9 d a) (f9 d b) (lor (c6 d l) (c6 d (o++g))) (d4 l (o++g) c) c t).any P=AC:=by have z:∀ (p m:W N) (b:N),lor (lor (c6 d p) (c6 d m)) (f9 d b)=lor (c6 d p) (c6 d (b::m)):=fun p m b=>by{change (c6 d p|||c6 d m)|||f9 d b=c6 d p|||(f9 d b|||c6 d m);rw[bd,be (c6 d m) (f9 d b)]};intro j;induction j with | nil=>intro _;simp only[G4,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[G4,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,AB,by simpa using h1⟩};{exact⟨[],b,c,rfl,AC,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases F9 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma F4 (p r j:ℕ)(d:aa)(i sz ls pz:ℕ)(ws:W N)(P:j1->aa):∀ l f,(p4 p r j d i sz ls pz ws l f (c6 d f)).any P=AC<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(p7 p r j d i sz ls pz ws a b (f9 d a) (f9 d b) (lor (c6 d (m++f)) (c6 d g)) (d4 (m++f) g c) c o).any P=AC:=by have q:∀ (x:N) (v:W N),lor (c6 d v) (f9 d x)=c6 d (x::v):=fun x v=>be _ _;have h0:∀ f:W N,c6 d f=lor (c6 d f) (c6 d []):=fun f=>by{change c6 d f=c6 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[p4,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[p4,any_append,ad,q,ih (a::f)];rw[h0 f,Wk];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases F9 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[cj] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma Y0 (x:N)(c:W N):lor (d7 c) x.s1=d7 (x::c):=be _ _
lemma N1 (x:N)(c:W N):lor (c4 c) x.s0=c4 (x::c):=be _ _
lemma C5 (p m:W N)(x:N):lor (lor (d7 p) (d7 m)) x.s1=lor (d7 p) (d7 (x::m)):=by change (d7 p|||d7 m)|||x.s1=d7 p|||(x.s1|||d7 m);rw[bd,be (d7 m) x.s1]
lemma C4 (p m:W N)(x:N):lor (lor (c4 p) (c4 m)) x.s0=lor (c4 p) (c4 (x::m)):=by change (c4 p|||c4 m)|||x.s0=c4 p|||(x.s0|||c4 m);rw[bd,be (c4 m) x.s0]
lemma X9 (p:W N):d7 p=lor (d7 p) (d7 []):=by change d7 p=d7 p|||0;simp
lemma X8 (p:W N):c4 p=lor (c4 p) (c4 []):=by change c4 p=c4 p|||0;simp
lemma cZ (a:N):a.s1=d7 [a]:=by change a.s1=a.s1|||0;simp
lemma cY (a:N):a.s0=c4 [a]:=by change a.s0=a.s0|||0;simp
lemma J2 {x y:ℕ}(h:ble x y=AB):y < x:=by by_contra d;rw[ble_eq.mpr (co d)] at h;cases h
lemma D7 {x y:ℕ}(h:y < x):ble x y=AB:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma n8 {x y:ℕ}(h:x≠y):beq x y=AB:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma R1 {x y:ℕ}(h:x<=y):ble (sub x 1) y=AC:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev f8 (d:ℕ)(a:aa)(b c:N):N:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma F5 (e c d i f m l j:ℕ)(g:W N)(h:g.length=m+3):(g8 e c d i f m).fTight l j (c4 g) (a8 g)=f7 e c d i f (m+2) AB l j g/\(g8 e c d i f m).fTight l j (c4 g) (a8 g)=f7 e c d i f (m+2) AC l j g:=by cases m with | zero =>{change G6 AB e c d (a8 g)=x5 AB e c d g/\G6 AB e c d (a8 g)=x5 AC e c d g;rw[Q4];exact⟨rfl,Zl e c d h⟩} | succ m =>{have r:n7 c g=AB:=by{rw[I8];cases g with | nil=>simp at h | cons _ q =>{cases q with | nil=>simp at h | cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=AC:=beq_eq.mpr (by omega);constructor<;>(unfold f7;dsimp only;rw[I9,C3,r,o,p])}
lemma F8 (g c e i f m r q:ℕ)(d:W N)(h:d.length<=m+2):(g8 g c e i f m).fMono r q d.length (c4 d) (a8 d)=f7 g c e i f (m+2) AB r q d:=by cases m with | zero=>exact Q4 AB g c e d | succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);unfold f7;dsimp only;rw[I9,C3,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=AC:=beq_eq.mpr l;change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))) AC (n7 c d);rw[j];dsimp only;rw[L2 c l];cases n7 c d<;>rfl};{have j:beq d.length 1=AB:=n8 l;have t:n7 c d=AB:=by{rw[I8];cases d with | nil=>rfl | cons _ s =>{cases s with | nil=>exact absurd rfl l | cons _ _=>simp}};rw[t]}}
lemma Q3 (f c d i e m q p:ℕ)(g:W N)(h:g.length=m+2):(g8 f c d i e m).fD0 q p (c4 g) (a8 g)=f7 f c d i e (m+2) AC q p g:=by cases m with | zero=>exact Q4 AC f c d g | succ m =>{have s:n7 c g=AB:=by{rw[I8];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);have o:beq g.length (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f7;dsimp only;rw[I9,C3,s,l,j,o]}
lemma Bu (g c d i f m r q:ℕ)(e:W N)(h:e.length=m+1):(g8 g c d i f m).fD1 r q (c4 e) (d6 e) (a8 e)=f7 g c d i f (m+2) AC r q e:=by cases m with | zero=>exact Q4 AC g c d e | succ m =>{have t:n7 c e=AB:=by{rw[I8];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);have j:beq e.length (succ (succ (succ m)))=AB:=n8 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=AC:=beq_eq.mpr (by omega);unfold f7;dsimp only;rw[I9,C3,t,o,l,j,p]}
lemma Ia (g c e i f m t s:ℕ)(d:W N)(h:d.length<=m):(g8 g c e i f m).fD2 t s d.length (c4 d) (a8 d)=f7 g c e i f (m+2) AC t s d:=by cases m with | zero=>exact Q4 AC g c e d | succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=AC:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=AB:=n8 (by omega);have l:beq d.length (succ (succ (succ m)))=AB:=n8 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=AB:=n8 (by omega);unfold f7;dsimp only;rw[I9,C3,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=AC:=beq_eq.mpr q;change AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ AC (AA (motive:=fun _=>aa) AB (I7 c (a8 d)) (beq d.length 1))) AC (n7 c d);rw[p];dsimp only;rw[L2 c q];cases n7 c d<;>rfl};{have p:beq d.length 1=AB:=n8 q;have y:n7 c d=AB:=by{rw[I8];cases d with | nil=>rfl | cons _ v =>{cases v with | nil=>exact absurd rfl q | cons _ _=>simp}};rw[y]}}
lemma B4 (o:ℕ)(k2:W N)(y v:q4):let S1 p m:=lor (d7 p) (d7 m);let S0 p m:=lor (c4 p) (c4 m);let Hit a b e c d:=(m7 o a.tt b.tt (land a.tt b.tt)=AC/\y a b (S1 e c) (d7 d) (S0 e c) (c4 d) e c (a8 d) (land a.tt b.tt)=AC)\/(m7 o a.tt b.tt (lor a.tt b.tt)=AC/\v a b (S1 e c) (d7 d) (S0 e c) (c4 d) e c (a8 d) (lor a.tt b.tt)=AC);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(w7 o y v (a8 k2)=AC->Ex)/\((k2.map N.tt).Nodup->Ex->w7 o y v (a8 k2)=AC):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases F9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases F9 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(C8 y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[C8,a8,d2] | cons b d ih =>{intro c o0;unfold C8 at ih ⊢;dsimp only[a8];rw[i1,i1,ad,ad,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) o0];have hp:∀ t,m7 o a.tt b.tt t=AC:=fun t=>(W4 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(O3 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[O3,a8,d2] | cons b d ih =>{intro c g l e1;unfold O3 at ih ⊢;dsimp only[a8];rw[i1,ad,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) g l e1];apply or_congr_left;simp only[o3,bK,Hit,S1,S0];by_cases e4:beq b.tt o=AC;{simp only[e4,i7,ad,Io (beq_eq.mp e4),true_and]};{simp only[e4,k7];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[k7,M5 (J2 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (v9 i g l e2) (Nat.not_lt.mpr (le_trans (K5 a.tt b.tt) e1));exact h2}};{simp only[i7,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (v9 i g l e2) (Nat.not_lt.mpr (le_trans (K5 a.tt b.tt) e1))};{exact absurd (v9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(O2 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[O2,a8,d2] | cons b d ih =>{intro c g l e3;unfold O2 at ih ⊢;dsimp only[a8];rw[i1,i1,ad,ad,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:m7 o a.tt b.tt (lor a.tt b.tt)=AC:=M5 (lt_of_lt_of_le e3 (V4 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[o3];by_cases e4:beq b.tt o=AC;{simp only[e4,i7,Io (beq_eq.mp e4),true_and]};{simp only[e4,k7];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[k7];cases l1:ble (land a.tt b.tt) o;{simp only[k7,M5 (J2 l1),true_and]};{simp only[i7,ac,false_iff];rintro⟨i,_⟩;exact absurd (v9 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[i7,ac,false_iff];rintro⟨i,_⟩;exact absurd (v9 i g l e2) (Nat.not_lt.mpr (le_trans (Ba a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(H3 o v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->H3 o v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold H3;simp only[a8];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (j3 d))) o;{simp only[c3,i1,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[o3] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,k7] at h1;exact inr ⟨M5 (J2 q),h1⟩};{simp only[q,i7,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[C5,C4] at h2;exact inr (ih1 h2)}};{simp only[c3,o3,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (v9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (K5 a.tt c2.tt) e1))};{exact v9 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (j3 d))) o=AB:=D7 (lt_of_lt_of_le m0 (Yg b2));simp only[c3,i1,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[o3];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (v9 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (K5 a.tt b.tt) e1))};{simp only[D7 (v9 i g l (b1 b (by simp))),k7];exact h2}};{right;dsimp only[S1,S0];rw[C5,C4];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(H0 v a e (a8 f) c (S1 e c) (S0 e c)=AC<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (d7 d) (S0 e (m1++c)) (c4 d) e (m1++c) (a8 d) (lor a.tt b.tt)=AC):=by{intro a e f;induction f with | nil=>intro c _;simp only[H0,a8,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold H0 at ih ⊢;dsimp only[a8];rw[i1,ad];dsimp only[S1,S0];rw[C5,C4,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases F9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(H2 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->H2 o y v a e (a8 f) c (S1 e c) (S0 e c)=AC):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:N,m7 o a.tt x.tt (lor a.tt x.tt)=AC:=fun x=>M5 (lt_of_lt_of_le e3 (V4 a.tt x.tt));unfold H2;simp only[a8];constructor;{intro h;cases c3:ble (lor b.tt (j3 d)) o;{simp only[c3,i1,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[o3] at h1;cases p2:ble b.tt o;{simp only[p2,k7] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,k7] at h1;exact inl ⟨M5 (J2 l1),h1⟩};{simp only[l1,i7,ac] at h1}};{simp only[p2,i7,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[C5,C4] at h3;exact inr (ih1 h3)}};{simp only[c3,i1,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[C5,C4] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (j3 d)) o;{simp only[i1,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[o3];have s1:=v9 i g l (b1 b (by simp));simp only[D7 (lt_of_lt_of_le s1 (Ba a.tt b.tt)),D7 s1,k7];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[C5,C4];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Hl b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (d7 j) (S0 e (m1++c)) (c4 j) e (m1++c) (a8 j) (lor a.tt c2.tt)=AC:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (v9 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Ba a.tt c2.tt) hble_b'))};{exact h2}};simp only[i1,ad];rcases F9 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[C5,C4];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(H4 y v (a8 f) r (d7 r) (c4 r)=AC<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[H4,a8,d1] | cons a a1 ih=>intro r o0;unfold H4 at ih ⊢;dsimp only[a8];rw[i1,ad,b0,Y0,N1,ih (a::r) o0,X9 r,X8 r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(N7 o y v (a8 f) r (d7 r) (c4 r)=AC<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[N7,a8,d1] | cons a a1 ih =>{intro r g;unfold N7 at ih ⊢;dsimp only[a8];rw[i1,ad,b0,Y0,N1,ih (a::r) g,X9 r,X8 r,o3];apply or_congr_left;by_cases h4:beq a.tt o=AC;{simp only[h4,i7];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,k7];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (J2 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(H5 o y v (a8 f) r (d7 r) (c4 r)=AC->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->H5 o y v (a8 f) r (d7 r) (c4 r)=AC):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold H5;simp only[a8];constructor;{intro h;cases c3:ble (lor a2.tt (j3 a0)) o;{simp only[c3,i1,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[X9 r,X8 r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (J2 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[Y0,N1] at h2;exact inr (ih1 h2)}};{simp only[c3,o3,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (j3 a0)) o=AB:=by{apply D7;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (v9 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (K5 r1.tt c2.tt) (Hl k0))};{exact lt_of_lt_of_le (v9 i g (b1 r1 k0) (b1 c2 k3)) (Yh k0 k3)}};simp only[c3,i1,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with i4 | s0;{left;rw[X9 r,X8 r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (J2 q)).2 (fun z hz=>b1 z (by simp[hz])) i4};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) i4}};{right;rw[Y0,N1];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold w7;rw[o3];by_cases h0:beq o 0=AC;{simp only[h0,i7];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,k7];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[a8];rw[o3];by_cases h4:beq a.tt o=AC;{simp only[h4,i7];rw[i1,ad,<- r0,b0,cZ,cY];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,k7];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma u8 (j:ℕ)(p o:h9)(z:W N):w6 j p o (a8 z)=w7 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (a8 z):=by let v:q4:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:q4:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,n5 p o a c (a8 d) m e=C8 v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[n5,C8,a8] at f ⊢;rw[f]};have hL:∀ a c d m e i,Fi j p o a c (a8 d) m e=O3 j v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Fi,O3,a8] at f ⊢;rw[f]};have hG:∀ a c d m e i,Fh j p o a c (a8 d) m e=O2 j v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Fh,O2,a8] at f ⊢;rw[f]};have a3:∀ a c d m e i,p5 j o a c (a8 d) m e=H3 j r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[p5,H3,a8] at f ⊢;rw[f]};have y:∀ a c d m e i,G9 o a c (a8 d) m e=H0 r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[G9,H0,a8] at f ⊢;rw[f]};have a4:∀ a c d m e i,o4 j p o a c (a8 d) m e=H2 j v r a c (a8 d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[o4,H2,a8] at f ⊢;rw[f,y]};have a2:∀ d c e i,E3 p o (a8 d) c e=H4 v r (a8 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[E3,H4,a8] at f ⊢;rw[f,hF]};have a1:∀ d c e i,S7 j p o (a8 d) c e=N7 j v r (a8 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[S7,N7,a8] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,E4 j p o (a8 d) c e=H5 j v r (a8 d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[E4,H5,a8] at f ⊢;rw[f,a4,a3]};unfold w6 w7;cases beq j 0;{cases z with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma F6 (e c d:aa):AA (motive:=fun _=>aa) e (AA e AC d) c=AA (motive:=fun _=>aa) e AC (AA AB d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Gz (d b c:aa):AA (motive:=fun _=>aa) (AA d AC c) d b=AA (motive:=fun _=>aa) d AC (AA c AB b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev k5 (d:ℕ)(c:aa)(e:h9):h9:=fun a b p1 s1 pre mid post tt=>AA AB (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev A7 (e d:ℕ)(c:aa)(g f:h9):h9:=fun a b p1 s1 pre mid post tt=>AA (AA (k5 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev x6 (d e f:ℕ)(c:aa)(g h:h9):h9:=fun a b p1 s1 pre mid post tt=>AA (AA (k5 d c g a b p1 s1 pre mid post tt) (AA (k5 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (k5 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma R6 (v:ℕ)(a:N)(r j o i:h9)(f d m:W N)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(n5 r j a f (a8 d) m h=n5 o i a f (a8 d) m h)/\(p5 v j a f (a8 d) m h=p5 v i a f (a8 d) m h)/\(o4 v r j a f (a8 d) m h=o4 v o i a f (a8 d) m h):=by have cF:∀ d m h,n5 r j a f (a8 d) m h=n5 o i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[n5,a8] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,p5 v j a f (a8 d) m h=p5 v i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[p5,a8] at l ⊢;rw[l,z]};have y:∀ d m h,G9 j a f (a8 d) m h=G9 i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[G9,a8] at l ⊢;rw[l,z]};have a1:∀ d m h,o4 v r j a f (a8 d) m h=o4 v o i a f (a8 d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[o4,a8] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma L7 (c j:ℕ)(l h:h9)(a:N)(e d m:W N)(f:ℕ):(F2 c l h a a.tt a.lo a.hi e (a8 d) m f=n5 (k5 c AB l) (k5 c AC h) a e (a8 d) m f)/\(N6 c j h a a.tt a.lo a.hi e (a8 d) m f=p5 j (k5 c AC h) a e (a8 d) m f)/\(N5 c j l h a a.tt a.lo a.hi e (a8 d) m f=o4 j (k5 c AB l) (k5 c AC h) a e (a8 d) m f):=by have r:∀ d m f,F2 c l h a a.tt a.lo a.hi e (a8 d) m f=n5 (k5 c AB l) (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[F2,n5,a8,k5] at i ⊢;rw[i,F6]};have p:∀ d m f,N6 c j h a a.tt a.lo a.hi e (a8 d) m f=p5 j (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[N6,p5,a8,k5] at i ⊢;rw[i,F6,Gz]};have o:∀ d m f,W8 c h a a.tt a.lo a.hi e (a8 d) m f=G9 (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[W8,G9,a8,k5] at i ⊢;rw[i,F6]};have q:∀ d m f,N5 c j l h a a.tt a.lo a.hi e (a8 d) m f=o4 j (k5 c AB l) (k5 c AC h) a e (a8 d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[N5,o4,a8,k5] at i ⊢;rw[i,o,F6,F6]};exact⟨r d m f,p d m f,q d m f⟩
lemma W3 (c f:ℕ)(i h:h9)(m:W N):X3 c f i h (a8 m)=w6 f (k5 c AB i) (k5 c AC h) (a8 m):=by have r:∀ d e j,Du c i h (a8 d) e j=E3 (k5 c AB i) (k5 c AC h) (a8 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Du,E3,a8] at l ⊢;rw[l,(L7 c f i h a _ g [] _).1]};have p:∀ d e j,Dv c f i h (a8 d) e j=S7 f (k5 c AB i) (k5 c AC h) (a8 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dv,S7,a8] at l ⊢;rw[l,(L7 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Dw c f i h (a8 d) e j=E4 f (k5 c AB i) (k5 c AC h) (a8 d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Dw,E4,a8] at l ⊢;rw[l,(L7 c f i h a _ g [] _).2.1,(L7 c f i h a _ g [] _).2.2]};unfold X3 w6;cases beq f 0;{cases m with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(L7 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Bl (h j v:ℕ)(hA r z p:h9)(a:N)(f d m:W N)(i:ℕ):let o:h9:=fun x b y s e c q t=>AA (k5 h AB hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:h9:=fun x b y s e c q t=>AA (k5 h AC r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(z6 h v hA r z p a a.tt a.lo a.hi f (a8 d) m i=n5 o l a f (a8 d) m i)/\(J6 h j v r p a a.tt a.lo a.hi f (a8 d) m i=p5 j l a f (a8 d) m i)/\(E0 h j v hA r z p a a.tt a.lo a.hi f (a8 d) m i=o4 j o l a f (a8 d) m i):=by intro o l;have hF:∀ d m i,z6 h v hA r z p a a.tt a.lo a.hi f (a8 d) m i=n5 o l a f (a8 d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[z6,n5,a8,o,l,k5] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[i1,Bool.or_assoc]};have a0:∀ d m i,E0 h j v hA r z p a a.tt a.lo a.hi f (a8 d) m i=o4 j o l a f (a8 d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[E0,o4,a8,o,l,k5] at ih ⊢;rw[ih];cases ble (lor b.tt (j3 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[i1,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Id (e h j o:ℕ)(r l y t:h9)(ws:W N):Co e h j o r l y t (a8 ws)=w6 h (x6 e j o AB r y) (x6 e j o AC l t) (a8 ws):=by set s:=x6 e j o AB r y;set m:=x6 e j o AC l t;have v:∀ a c d f,(beq a.tt j=AB->beq a.tt o=AB->F2 e r l a a.tt a.lo a.hi c (a8 d) [] f=n5 s m a c (a8 d) [] f/\N6 e h l a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\N5 e h r l a a.tt a.lo a.hi c (a8 d) [] f=o4 h s m a c (a8 d) [] f)/\(beq a.tt j=AB->beq a.tt o=AC->z6 e j r l y t a a.tt a.lo a.hi c (a8 d) [] f=n5 s m a c (a8 d) [] f/\J6 e h j l t a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\E0 e h j r l y t a a.tt a.lo a.hi c (a8 d) [] f=o4 h s m a c (a8 d) [] f)/\(beq a.tt j=AC->z6 e o r l y t a a.tt a.lo a.hi c (a8 d) [] f=n5 s m a c (a8 d) [] f/\J6 e h o l t a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\E0 e h o r l y t a a.tt a.lo a.hi c (a8 d) [] f=o4 h s m a c (a8 d) [] f):=fun a c d f=>⟨fun i p=>let z:=L7 e h r l a c d [] f;let hc:=R6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,x6];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,x6];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Bl e h j r l y t a c d [] f;let hc:=R6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,x6];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,x6];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Bl e h o r l y t a c d [] f;let hc:=R6 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,x6];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,x6];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Da e j o r l y t (a8 d) c f=E3 s m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Da,E3,a8] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Db e h j o r l y t (a8 d) c f=E4 h s m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Db,E4,a8] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Co w6;cases beq h 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Ic (e h i:ℕ)(t r o l:h9)(y:W N):Cn e h i t r o l (a8 y)=w6 h (A7 e i AB t o) (A7 e i AC r l) (a8 y):=by set p:=A7 e i AB t o;set m:=A7 e i AC r l;have s:∀ a c d f,(beq a.tt i=AB->z6 e i t r o l a a.tt a.lo a.hi c (a8 d) [] f=n5 p m a c (a8 d) [] f/\J6 e h i r l a a.tt a.lo a.hi c (a8 d) [] f=p5 h m a c (a8 d) [] f/\E0 e h i t r o l a a.tt a.lo a.hi c (a8 d) [] f=o4 h p m a c (a8 d) [] f)/\(beq a.tt i=AC->n5 o l a c (a8 d) [] f=n5 p m a c (a8 d) [] f/\p5 h l a c (a8 d) [] f=p5 h m a c (a8 d) [] f/\o4 h o l a c (a8 d) [] f=o4 h p m a c (a8 d) [] f):=fun a c d f=>⟨fun j=>let z:=Bl e h i t r o l a c d [] f;let hc:=R6 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,A7];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,A7];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>R6 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,A7];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,A7];rw[j])⟩;have a1:∀ d c f,Cy e i t r o l (a8 d) c f=E3 p m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Cy,E3,a8] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Cz e h i t r o l (a8 d) c f=E4 h p m (a8 d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Cz,E4,a8] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Cn w6;cases beq h 0;{cases y with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma Gs (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->b8->aa)(ws:W N):Bf v h l f y pz e (a8 ws)=w7 y (fun a b _ _ r i c s j z=>AA AB (Q6 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA AB (Q7 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (a8 ws):=by let dA:=Q6 h l f pz e;let dO:=Q7 v h l f pz e;let fA:q4:=fun a b _ _ r i c s j z=>AA AB (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:q4:=fun a b _ _ r i c s j z=>AA AB (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,Y8 h dA dO a a.tt a.lo a.hi c (a8 d) m o=C8 fA fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Y8,C8,a8] at p ⊢;rw[p]};have a3:∀ a c d m t o,Dk h y dO a a.tt a.lo a.hi c (a8 d) m o=H3 y fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Dk,H3,a8] at p ⊢;rw[p,F6,Gz]};have a0:∀ a c d m t o,Cm h dO a a.tt a.lo a.hi c (a8 d) m o=H0 fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Cm,H0,a8] at p ⊢;rw[p,F6]};have a4:∀ a c d m t o,Dj h y dA dO a a.tt a.lo a.hi c (a8 d) m o=H2 y fA fO a c (a8 d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Dj,H2,a8] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Dl h dA dO (a8 d) c o=H4 fA fO (a8 d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Dl,H4,a8] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Dm h y dA dO (a8 d) c o=H5 y fA fO (a8 d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Dm,H5,a8] at p ⊢;rw[p,a4,a3]};unfold Bf w7;cases beq y 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[a8];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Hj (o p m j y v:ℕ)(e:aa)(g f:ℕ->ℕ->ℕ->b8->aa):∀ l i,M0 o p m j y v e g f (a8 l) i (c4 i)=AC<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=AC/\V9 o p m y v e g f a (d++i) (c4 (d++i)) (c4 c) (a8 c)=AC:=by intro l;induction l with | nil=>intro i;simp only[M0,a8,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a tl z =>{intro i;unfold M0 at z ⊢;dsimp only[a8];rw[F6,i1,ad,N1,z (a::i)];constructor;{rintro (h1 | ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Bp h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases F9 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[cj] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (Ze r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma Ho (d m f ls t:ℕ)(g:aa)(j i:ℕ->ℕ->ℕ->b8->aa){ws e c:W N}{a:N}(h:ws=e.reverse++a::c):V9 d m f ls t g j i a e (c4 e) (c4 c) (a8 c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (c4 e) (c4 c)) a.a0;let r:=e.reverse++c;let v:N:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;E1 ls a.tt q&&beq (land p f) f&&w8 d q ws&&((beq o m&&j q p (c4 (v::r)) (a8 (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (c4 (v::a::r)) (a8 (v::a::r))))):=by
 have hc:(ws.map N.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map N.tt).contains (xor d a.tt)||(c.map N.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,br,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map N.tt).contains (xor d a.tt)<;>cases (c.map N.tt).contains (xor d a.tt)<;>rfl
 unfold V9 w8;dsimp only;rw[Cf,Au,W9,hc];simp only[d4,BL,ch,List.map_nil,List.contains_nil,CD];cases E1 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map N.tt).contains (xor d a.tt)<;>cases (c.map N.tt).contains (xor d a.tt)<;>simp only[BD,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (d7 (e.reverse++c))=d7 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (c4 (e.reverse++c))=c4 (a::(e.reverse++c)):=rfl
   have s:lor (d6 (e.reverse++c)) (land a.s1 (d7 (e.reverse++c)))=d6 (a::(e.reverse++c)):=by
    rw[<- B5];change d6 _|||(a.s1&&&g5 _)=(a.s1&&&g5 _)|||d6 _;exact be _ _
   have hq:lor a.tt (j3 (e.reverse++c))=j3 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA AB c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[i1,a3];have a4:∀ (w:N) (l:W N),lor w.s0 (c4 l)=c4 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (c4 e) (c4 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (c4 e) (c4 c)) a.a0) a.s0) m<;>simp only[ai,BD,ak,CD,CE,bj,Bool.or_comm]<;>rfl
lemma B8 {d e c:W N}:lor (lor (d7 d) (d7 e)) (d7 c)=d7 (d4 d e c):=by simp only[d4,M2,B7,Q0,j2,bd]
lemma A0 {d e c:W N}:lor (lor (c4 d) (c4 e)) (c4 c)=c4 (d4 d e c):=by simp only[d4,m9,B7,Q0,j2,bd]
def l9 (b:ℕ)(a:aa)(c d:N):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def l8 (c b:ℕ)(a:aa)(e f:N)(d:W N):aa:=if a then J0 c (f8 b a e f).tt d else I6 (f8 b a e f).tt d
lemma G7 (c t:aa):AA AB t c=(c&&t):=by cases c<;>rfl
lemma Rb (j i h g f e d c:aa)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma D0 (w:N)(r:W N):b8.cons w (d7 r) (c4 r) (d6 r) (lor w.tt (j3 r)) (a8 r)=a8 (w::r):=rfl
lemma Hs (w x:N)(r:W N):lor (lor (d6 r) (land x.s1 (d7 r))) (land w.s1 (lor x.s1 (d7 r)))=d6 (w::x::r):=by change lor (lor (d6 r) (land x.s1 (d7 r))) (land w.s1 (d7 (x::r)))=_;rw[y9,y9]
lemma Za (w a b:N)(r:W N):lor (lor (lor (d6 r) (land b.s1 (d7 r))) (land a.s1 (lor b.s1 (d7 r)))) (land w.s1 (lor a.s1 (lor b.s1 (d7 r))))=d6 (w::a::b::r):=by change lor (lor (lor (d6 r) (land b.s1 (d7 r))) (land a.s1 (d7 (b::r)))) (land w.s1 (d7 (a::b::r)))=_;rw[y9,y9,y9]
lemma J3 {f d e c:W N}{a b:N}(h:f=d.reverse++a::(e.reverse++b::c)):(d4 d e c).length+2=f.length:=by rw[h];unfold d4;simp only[length_append,List.length_reverse,aF];omega
lemma G0 (c x:N)(r:W N):b8.cons c (lor x.s1 (d7 r)) (lor x.s0 (c4 r)) (lor (d6 r) (land x.s1 (d7 r))) (lor c.tt (lor x.tt (j3 r))) (b8.cons x (d7 r) (c4 r) (d6 r) (lor x.tt (j3 r)) (a8 r))=a8 (c::x::r):=by simp only[a8,y9];rfl
lemma Bj (c a b:N)(r:W N):b8.cons c (lor a.s1 (lor b.s1 (d7 r))) (lor a.s0 (lor b.s0 (c4 r))) (lor (lor (d6 r) (land b.s1 (d7 r))) (land a.s1 (lor b.s1 (d7 r)))) (lor c.tt (lor a.tt (lor b.tt (j3 r)))) (b8.cons a (lor b.s1 (d7 r)) (lor b.s0 (c4 r)) (lor (d6 r) (land b.s1 (d7 r))) (lor a.tt (lor b.tt (j3 r))) (b8.cons b (d7 r) (c4 r) (d6 r) (lor b.tt (j3 r)) (a8 r)))=a8 (c::a::b::r):=by have e:lor (d6 r) (land b.s1 (d7 r))=d6 (b::r):=y9 b r;have d:lor (d6 (b::r)) (land a.s1 (lor b.s1 (d7 r)))=d6 (a::b::r):=y9 a (b::r);simp only[e,d];rfl
lemma Gm {c:ℕ}{w x:N}{r:W N}(h:beq (lor (lor (c4 r) w.s0) x.s0) c=AC):c4 (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||c4 _)=(c4 _|||_)|||x.s0;rw[be x.s0 (c4 _),<- bd,be _ (c4 _)]
lemma Hf {f c d g e m l j i:ℕ}{r:W N}(p:r.length=i)(hle:i<=m+3):AA ((g8 f c d g e m).fMono l j i (c4 r) (a8 r)) ((g8 f c d g e m).fTight l j (c4 r) (a8 r)) (beq i (succ (succ (succ m))))=f7 f c d g e (m+2) AB l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact F8 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (F5 f c d g e m l j r (by omega)).1}
lemma Cb {f c d g e m l j i:ℕ}{r:W N}(p:r.length=i)(hle:i<=m+1):AA ((g8 f c d g e m).fD2 l j i (c4 r) (a8 r)) ((g8 f c d g e m).fD1 l j (c4 r) (d6 r) (a8 r)) (beq (succ (succ i)) (succ (succ (succ m))))=f7 f c d g e (m+2) AC l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Ia f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Bu f c d g e m l j r (by omega)}
lemma De (j e:ℕ)(d:aa){ws f g c:W N}{a b:N}(s:ws=f.reverse++a::(g.reverse++b::c))(k:N->ℕ->ℕ->ℕ->ℕ->b8->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (y6 t a b f g (a8 c) fun v y p q o=>t9 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (y7 j t a b f g (a8 c) fun v y p q o=>u5 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(l8 j e d a b ws&&k (f8 e d a b) (d7 (d4 f g c)) (c4 (d4 f g c)) (d6 (d4 f g c)) (j3 (d4 f g c)) (a8 (d4 f g c))):=by cases d;{simp only[l8,f8,t9,k7];rw[P4 _ s]};{simp only[l8,f8,u5,i7];rw[P5 _ _ s]}
lemma Gq (l:ℕ)(i:W N)(y v:q4)(P:aa->N->N->W N->aa)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (d7 d) (d7 e)) (d7 c) (lor (c4 d) (c4 e)) (c4 c) d e (a8 c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (d4 d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:aa,m7 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=AC/\P f a b (d4 d e c)=AC;(w7 l y v (a8 i)=AC->Ex)/\((i.map N.tt).Nodup->Ex->w7 l y v (a8 i)=AC):=by intro Ex;have ⟨h1,h2⟩:=B4 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩ | ⟨j,q⟩;{exact⟨AB,j,(h AB d a e b c g).symm.trans p⟩};{exact⟨AC,j,(h AC d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h AB d a e b c g).trans m⟩};{exact inr ⟨j,(h AC d a e b c g).trans m⟩}}
def Q9 (c d e f a n k:ℕ)(b:aa)(i j:N)(l m:W N):aa:=let h:=f8 a b i j;let g:=l9 k b i j;beq (lor (c4 m) h.s0) f&&beq (land g a) a&&l8 c a b i j l&&f7 c d e f a (n+2) AB h.tt g (h::m)
def M3 (f b d e a m p o:ℕ)(h:aa)(i j:N)(q n:W N):aa:=let g:=f8 a h i j;let c:=l9 o h i j;let l:=lor (c4 n) g.s0;let k:=l8 f a h i j q;beq (land c a) a&&((beq l e&&k&&f7 f b d e a (m+2) AB g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&f7 f b d e a (m+2) AB g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&f7 f b d e a (m+2) AB g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&f7 f b d e a (m+2) AB g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def I4 (e f g b a o m:ℕ)(c:aa)(j k:N)(n l:W N):aa:=let d:=f8 a c j k;let h:=l9 m c j k;let i:=d7 l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&k9 b (d::l)&&l8 e a c j k n&&f7 e f g b a (o+2) AC d.tt h (d::l)
def B9 (f d g b a o p:ℕ)(h:aa)(i j:N)(q m:W N):aa:=let c:=f8 a h i j;let e:=l9 p h i j;let l:=d7 m;let n:=lor (c4 m) c.s0;let k:=l8 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&k9 b (c::m)&&k&&f7 f d g b a (o+2) AC c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&f7 f d g b a (o+2) AC c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&f7 f d g b a (o+2) AC c.tt (sub e j.c) (c::j::m)))
def q9 (c d e f a n k:ℕ)(b:aa)(i j:N)(l m:W N):aa:=let h:=f8 a b i j;let g:=l9 k b i j;beq (lor (d7 m) h.s1) f&&beq (land g a) a&&l8 c a b i j l&&f7 c d e f a (n+2) AC h.tt g (h::m)
def p3 (g d f b a p q:ℕ)(k h:aa)(i j:N)(r m:W N):aa:=let c:=f8 a h i j;let e:=l9 q h i j;let o:=d7 m;let n:=lor o c.s1;let l:=l8 g a h i j r;beq (land e a) a&&((beq n b&&l&&f7 g d f b a (p+2) AC c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&z5 b o c.s0 c.a0 i.s0 i.a0&&k9 b (c::i::m)&&l&&f7 g d f b a (p+2) AC c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&z5 b o c.s0 c.a0 j.s0 j.a0&&k9 b (c::j::m)&&l&&f7 g d f b a (p+2) AC c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&f7 g d f b a (p+2) AC c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def X0 (f b e c a n p o:ℕ)(h:aa)(i j:N)(q l:W N):aa:=let g:=f8 a h i j;let d:=l9 o h i j;let m:=lor (d7 l) g.s1;let k:=l8 f a h i j q;beq (land d a) a&&((beq m c&&k&&f7 f b e c a (n+2) AC g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&f7 f b e c a (n+2) AC g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&f7 f b e c a (n+2) AC g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then k9 c (g::i::j::l)&&f7 f b e c a (n+2) AC g.tt (sub (sub d i.c) j.c) (g::i::j::l) else f7 f b e c a (n+2) AC g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Bm {l f i g c m r:ℕ}(d:aa){s h j e:W N}{a b:N}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA AB ((if d then Q7 l g c (shiftRight c 5) r (g8 l f i g c m).fTight else Q6 g c (shiftRight c 5) r (g8 l f i g c m).fTight) a b h j (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c4 h) (c4 j)) (c4 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=Q9 l f i g c m r d a b s (d4 h j e):=by have hr:=J3 o;have p:=(F5 l f i g c m (f8 c d a b).tt (l9 r d a b) (f8 c d a b::d4 h j e) (by simp;omega)).1;cases d;{simp only[Q9,l8,l9,f8,Q6,k7] at p ⊢;rw[A0];cases t:beq (lor (c4 (d4 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[P4 _ o];dsimp only[t9,Nat.add];have q:c4 (f8 c AB a b::d4 h j e)=g:=(be _ _).trans (beq_eq.mp t);simp only[f8,k7] at q;rw[q] at p;rw[D0,p];simp};{simp only[Q9,l8,l9,f8,Q7,i7] at p ⊢;rw[A0];cases t:beq (lor (c4 (d4 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[P5 _ _ o];dsimp only[u5,Nat.add];have q:c4 (f8 c AC a b::d4 h j e)=g:=(be _ _).trans (beq_eq.mp t);simp only[f8,i7] at q;rw[q] at p;rw[D0,p];simp}
lemma P9 {j f i l c m p:ℕ}(d:aa){t g h e:W N}{a b:N}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA AB ((if d then R5 j c (shiftRight c 5) p (g8 j f i l c m).fD1 else R2 c (shiftRight c 5) p (g8 j f i l c m).fD1) a b (lor (d7 g) (d7 h)) (d7 e) g h (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (d7 g) (d7 h)) (d7 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=q9 j f i l c m p d a b t (d4 g h e):=by have hr:=J3 o;have r:=y9 (f8 c d a b) (d4 g h e);have s:lor (f8 c d a b).s0 (c4 (d4 g h e))=c4 (f8 c d a b::d4 g h e):=rfl;have q:=Bu j f i l c m (f8 c d a b).tt (l9 p d a b) (f8 c d a b::d4 g h e) (by simp;omega);cases d;{simp only[q9,l8,l9,f8,R2,k7] at r s q ⊢;rw[B8];cases beq (lor (d7 (d4 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[P4 _ o];dsimp only[t9,Nat.add];rw[r,s,D0,q];simp};{simp only[q9,l8,l9,f8,R5,i7] at r s q ⊢;rw[B8];cases beq (lor (d7 (d4 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[P5 _ _ o];dsimp only[u5,Nat.add];rw[r,s,D0,q];simp}
lemma F7 {g d e f c m pz:ℕ}(h i:aa){ws o p j:W N}{a b:N}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=AC->c4 ws=f):(if i then L4 g f c (shiftRight c 5) pz h (g8 g d e f c m).fTight (g8 g d e f c m).fD0 (g8 g d e f c m).fD1 else L1 f c (shiftRight c 5) pz h (g8 g d e f c m).fTight (g8 g d e f c m).fD0 (g8 g d e f c m).fD1) a b (lor (d7 o) (d7 p)) (d7 j) o p (a8 j) (if i then lor a.tt b.tt else land a.tt b.tt)=p3 g d e f c m pz h i a b ws (d4 o p j):=by have hrl:=J3 a3;set w:=f8 c i a b;set r:=d4 o p j;set l:=l9 pz i a b;have a1:=Fy f w a o p j;have a0:=Fy f w b o p j;have a4:=y9 w r;have b1:lor w.s0 (c4 r)=c4 (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (c4 r))=c4 (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (c4 r))=c4 (w::b::r):=rfl;have z:=Bu g d e f c m w.tt l (w::r) (by simp;omega);have y:=Q3 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=Q3 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=D0 w r;have s:=G0 w a r;have q:=G0 w b r;have t:=Bj w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(l8 g c i a b ws&&(g8 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (a8 (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&l8 g c i a b ws&&f7 g d e f c (m+2) AC w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:c4 (w::a::b::r)=f:=by{rw[m9,Ax,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(F5 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,p3,l8,l9,f8,L1,Bz,Hw,k7] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[B8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,G7,P4 _ a3,t9,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Rb _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,p3,l8,l9,f8,L4,Cd,Ib,i7] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[B8];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,G7,P5 _ _ a3,u5,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Rb _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma Bg {l f i j c m s:ℕ}(d:aa){v g h e:W N}{a b:N}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA AB ((if d then Cu l j c (shiftRight c 5) s (g8 l f i j c m).fD0 else Cp j c (shiftRight c 5) s (g8 l f i j c m).fD0) a b (lor (d7 g) (d7 h)) (d7 e) g h (a8 e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (d7 g) (d7 h)) (d7 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=I4 l f i j c m s d a b v (d4 g h e):=by have hr:=J3 r;have q:=Fx j (f8 c d a b) g h e;have t:lor (f8 c d a b).s0 (c4 (d4 g h e))=c4 (f8 c d a b::d4 g h e):=rfl;have p:=D0 (f8 c d a b) (d4 g h e);have o:=Q3 l f i j c m (f8 c d a b).tt (l9 s d a b) (f8 c d a b::d4 g h e) (by simp;omega);cases d;{simp only[I4,l8,l9,f8,Cp,k7] at q t p o ⊢;rw[B8,q,P4 _ r];simp only[t9,t,p,o,i1,G7];ac_rfl};{simp only[I4,l8,l9,f8,Cu,i7] at q t p o ⊢;rw[B8,q,P5 _ _ r];simp only[u5,t,p,o,i1,G7];ac_rfl}
lemma Gy {e d f g c m ls pz:ℕ}{t:W N}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:aa,m7 ls a.tt b.tt (f8 c h a b).tt=AC/\B9 e d f g c m pz h a b t (d4 q s i)=AC;(V6 e g c (shiftRight c 5) ls pz (g8 e d f g c m).fTight (g8 e d f g c m).fD0 (a8 t)=AC->Ex)/\((t.map N.tt).Nodup->Ex->V6 e g c (shiftRight c 5) ls pz (g8 e d f g c m).fTight (g8 e d f g c m).fD0 (a8 t)=AC):=by unfold V6;apply Gq ls t _ _ (fun h a b r=>B9 e d f g c m pz h a b t r);intro h q a s b i a2;have:=J3 a2;set w:=f8 c h a b;set r:=d4 q s i;set p:=l9 pz h a b;set fr:=l8 e c h a b t;have a3:∀ (x:N) (px:ℕ),AA AB (AA AB (fr&&(g8 e d f g c m).fTight w.tt px g (a8 (w::x::r))) (beq (land px c) c)) (beq (lor (lor (c4 r) w.s0) x.s0) g)=(beq (lor (lor (c4 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&f7 e d f g c (m+2) AC w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (c4 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(F5 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Gm hb] at hf;rw[hf];simp};have a1:=Fx g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=Q3 e d f g c m w.tt p (w::r) (by simp;omega);have v:=D0 w r;have l:=G0 w a r;have j:=G0 w b r;have h0:lor w.s0 (c4 r)=c4 (w::r):=rfl;have y:=De e c h a2;cases h;{simp only[B9,w,r,p,fr,l8,l9,f8,k7] at a1 a0 z o v l j h0 y ⊢;rw[B8,A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,y,v,l,j];rw[h0,a0,z,a1,o];simp only[G7];ac_rfl};{simp only[B9,w,r,p,fr,l8,l9,f8,i7] at a1 a0 z o v l j h0 y ⊢;rw[B8,A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,y,v,l,j];rw[h0,a0,z,a1,o];simp only[G7];ac_rfl}
lemma Gh {f d e g c m ls pz:ℕ}{j:W N}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:aa,m7 ls a.tt b.tt (f8 c h a b).tt=AC/\M3 f d e g c m j.length pz h a b j (d4 v y l)=AC;(K9 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (g8 f d e g c m).fTight (g8 f d e g c m).fMono (a8 j)=AC->Ex)/\((j.map N.tt).Nodup->Ex->K9 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (g8 f d e g c m).fTight (g8 f d e g c m).fMono (a8 j)=AC):=by unfold K9;apply Gq ls j _ _ (fun h a b r=>M3 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=J3 a3;set w:=f8 c h a b;set r:=d4 v y l;set i:=l9 pz h a b;set fr:=l8 f c h a b j;have hD:AA AB (fr&&(g8 f d e g c m).fMono w.tt i (sub j.length 1) g (a8 (w::r))) (beq (lor (c4 r) w.s0) g)=(beq (lor (c4 r) w.s0) g&&fr&&f7 f d e g c (m+2) AB w.tt i (w::r)):=by{cases hb:beq (lor (c4 r) w.s0) g;simp;have hm:c4 (w::r)=g:=(be _ _).trans (beq_eq.mp hb);have hf:=F8 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:N) (px:ℕ),AA AB (AA AB (fr&&AA ((g8 f d e g c m).fMono w.tt px j.length g (a8 (w::x::r))) ((g8 f d e g c m).fTight w.tt px g (a8 (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (c4 r) w.s0) x.s0) g)=(beq (lor (lor (c4 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&f7 f d e g c (m+2) AB w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (c4 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Gm hb,Hf (by simp;omega) b0];simp};have s:AA AB (AA AB (fr&&AA ((g8 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (c4 (w::a::b::r)) (a8 (w::a::b::r))) ((g8 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (c4 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&f7 f d e g c (m+2) AB w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Hf (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=D0 w r;have p:=G0 w a r;have o:=G0 w b r;have q:=Bj w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (c4 r)))=c4 (w::a::b::r):=rfl;have a0:=De f c h a3;cases h;{simp only[M3,w,r,i,fr,l8,l9,f8,k7] at hD a2 a1 s z p o q t a0 ⊢;rw[A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[M3,w,r,i,fr,l8,l9,f8,i7] at hD a2 a1 s z p o q t a0 ⊢;rw[A0];cases beq (land (sub pz _) c) c;simp;simp only[ai,i1,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Ca {f d e i c m o pz:ℕ}(g:aa){ws p q l:W N}{a b:N}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=l9 pz g a b;let r5:=g8 f d e i c m;AA AB (X2 f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (d7 p) (d7 q)) (d7 l) p q (a8 l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=X0 f d e i c m o pz g a b ws (d4 p q l):=by have hrl:=J3 a2;set w:=f8 c g a b;set r:=d4 p q l;set j:=l9 pz g a b;set fr:=l8 f c g a b ws;have hD:=Ia f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Cb f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Cb f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((g8 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (c4 (w::a::b::r)) (a8 (w::a::b::r))) ((g8 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (c4 (w::a::b::r)) (d6 (w::a::b::r)) (a8 (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA AB ((g8 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (c4 (w::a::b::r)) (a8 (w::a::b::r))) (Q5 i (a8 (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then k9 i (w::a::b::r)&&f7 f d e i c (m+2) AC w.tt (sub (sub j a.c) b.c) (w::a::b::r) else f7 f d e i c (m+2) AC w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[k7];exact Cb (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[Yp,G7,Q3 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[X0,X2];rw[B8];cases beq (land j c) c;simp;simp only[ai,i1,De f c g a2];have a1:=D0 w r;have t:=G0 w a r;have s:=G0 w b r;have v:=Bj w a b r;have b2:lor w.s0 (c4 r)=c4 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (c4 r))=c4 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (c4 r))=c4 (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (c4 r)))=c4 (w::a::b::r):=rfl;have a4:=Hs w a r;have a3:=Hs w b r;have y:=Za w a b r;dsimp only[w,r,j,fr,f8] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[G7];ac_rfl
lemma Zu (d:aa){e f c:W N}:lor (lor (c6 d e) (c6 d f)) (c6 d c)=c6 d (d4 e f c):=by cases d;rw[<- m9,<- m9,<- m9,<- m9];exact A0;rw[<- M2,<- M2,<- M2,<- M2];exact B8
lemma I0 (t m j:ℕ)(d:aa)(f p ls pz:ℕ)(ws v y s:W N)(a b:N)(q:aa)(P:j1->aa):(p7 t m j d f p ls pz ws a b (f9 d a) (f9 d b) (lor (c6 d v) (c6 d y)) (d4 v y s) s q).any P=AC<->let w:=f8 j q a b;let o:=l9 pz q a b;let r:=d4 v y s;let z:=c6 d r;let bD:=lor z (f9 d w);m7 ls a.tt b.tt w.tt=AC/\beq (land o j) j=AC/\l8 t j q a b ws=AC/\((ble (sub p 1) f=AC/\beq bD m=AC/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=AC/\(if d&&beq p f then k9 m (w::r)=AC/\P ⟨w.tt,o,w::r⟩=AC else P ⟨w.tt,o,w::r⟩=AC))\/(ble p f=AC/\beq (land (sub o a.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d a)) m)=AC/\(!(d&&beq (succ p) f)||z5 m z w.s0 w.a0 a.s0 a.a0)=AC/\(if d&&beq p f then beq (c6 AB (w::a::r)) m=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC else if d&&beq (succ p) f then k9 m (w::a::r)=AC/\P ⟨w.tt,sub o a.c,w::a::r⟩=AC else P ⟨w.tt,sub o a.c,w::a::r⟩=AC))\/(ble p f=AC/\beq (land (sub o b.c) j) j=AC/\((d&&beq p f)||beq (lor bD (f9 d b)) m)=AC/\(!(d&&beq (succ p) f)||z5 m z w.s0 w.a0 b.s0 b.a0)=AC/\(if d&&beq p f then beq (c6 AB (w::b::r)) m=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC else if d&&beq (succ p) f then k9 m (w::b::r)=AC/\P ⟨w.tt,sub o b.c,w::b::r⟩=AC else P ⟨w.tt,sub o b.c,w::b::r⟩=AC))\/(ble (succ p) f=AC/\beq (land (sub (sub o a.c) b.c) j) j=AC/\(if d&&beq (succ p) f then beq (c6 AB (w::a::b::r)) m=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC else if d&&beq (succ (succ p)) f then k9 m (w::a::b::r)=AC/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=AC))):=by dsimp only;unfold p7;have h1:∀ (c:aa) (l:W j1),(if !c then [] else l).any P=AC<->c=AC/\l.any P=AC:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:aa) (i h:ℕ) (l:W N),(if c then C1 m e g i h l else []).any P=AC<->c=AC/\(if e then beq (c6 AB l) m=AC/\P ⟨i,h,l⟩=AC else if g then k9 m l=AC/\P ⟨i,h,l⟩=AC else P ⟨i,h,l⟩=AC):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[Zq]};cases q<;>(simp only[f8,l9,l8,ac,↓reduceIte,h1,any_append,ad,h2,Zu];cases d<;>simp only[f9,ac,↓reduceIte,BD,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Gf {h d f o c m q p:ℕ}{i j l e:W N}{a b:N}(g:aa)(r:i.length=m+4):(m7 q a.tt b.tt (f8 c g a b).tt=AC/\Q9 h d f o c m p g a b i (d4 j l e)=AC)<->(p7 h o c AB (succ (succ (succ m))) i.length q p i a b (f9 AB a) (f9 AB b) (lor (c6 AB j) (c6 AB l)) (d4 j l e) e g).any (fun s=>f7 h d f o c (m+2) AB s.ls s.pz s.ws)=AC:=by rw[I0];dsimp only;simp only[Q9,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),D7 (by omega:succ (succ (succ m)) < i.length),D7 (by omega:succ (succ (succ m)) < succ i.length),f9,m9,ac,↓reduceIte,BD,ah,aj,true_and,false_and,or_false,af];tauto
lemma Gp {h d f l c m r q:ℕ}{o i j e:W N}{a b:N}(g:aa)(p:o.length<=m+3):(m7 r a.tt b.tt (f8 c g a b).tt=AC/\M3 h d f l c m o.length q g a b o (d4 i j e)=AC)<->(p7 h l c AB (succ (succ (succ m))) o.length r q o a b (f9 AB a) (f9 AB b) (lor (c6 AB i) (c6 AB j)) (d4 i j e) e g).any (fun s=>f7 h d f l c (m+2) AB s.ls s.pz s.ws)=AC:=by rw[I0];dsimp only;simp only[M3,R1 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,f9,m9,ac,↓reduceIte,BD,ah,aj,ak,true_and,af,ad];tauto
lemma Ha {i d g o c m q p:ℕ}{e j l f:W N}{a b:N}(h:aa)(r:succ e.length < m+3):(m7 q a.tt b.tt (f8 c h a b).tt=AC/\X0 i d g o c m e.length p h a b e (d4 j l f)=AC)<->(p7 i o c AC (succ (succ (succ m))) e.length q p e a b (f9 AC a) (f9 AC b) (lor (c6 AC j) (c6 AC l)) (d4 j l f) f h).any (fun s=>f7 i d g o c (m+2) AC s.ls s.pz s.ws)=AC:=by rw[I0];dsimp only;simp only[X0,R1 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),n8 (by omega:e.length≠succ (succ (succ m))),n8 (by omega:succ e.length≠succ (succ (succ m))),f9,M2,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma I1 {g c d j e m p:ℕ}{i f:aa}{a b:N}{o r:W N}(h:q9 g c d j e m p f a b o r=AC):p3 g c d j e m p i f a b o r=AC:=by unfold q9 at h;unfold p3;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma Xw {g c d i e m o:ℕ}{f:aa}{a b:N}{l r:W N}(h:I4 g c d i e m o f a b l r=AC):B9 g c d i e m o f a b l r=AC:=by unfold I4 at h;unfold B9;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Bq {h d f i c m o z:ℕ}(e:aa){q j l g:W N}{a b:N}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=g8 h d f i c m;let t:=shiftRight c 5;A7 i z e (if e then R5 h c t o p.fD1 else R2 c t o p.fD1) (if e then L4 h i c t o AB p.fTight p.fD0 p.fD1 else L1 i c t o AB p.fTight p.fD0 p.fD1) a b (lor (d7 j) (d7 l)) (d7 g) j l (a8 g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (q9 h d f i c m o e a b q (d4 j l g)) (p3 h d f i c m o AB e a b q (d4 j l g)) (beq b.tt z)) (p3 h d f i c m o AB e a b q (d4 j l g)) (beq a.tt z):=by have y:=@P9 h d f i c m o e q j l g a b r s;have v:=@F7 h d f i c m o AB e q j l g a b r s (by simp);cases e;{simp only[k7] at y v ⊢;dsimp only[A7,k5];rw[y,v]};{simp only[i7] at y v ⊢;dsimp only[A7,k5];rw[y,v]}
lemma Br {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W N}{a b:N}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=g8 h d f i c m;let t:=shiftRight c 5;x6 i v1 z e (if e then R5 h c t o q.fD1 else R2 c t o q.fD1) (if e then L4 h i c t o AB q.fTight q.fD0 q.fD1 else L1 i c t o AB q.fTight q.fD0 q.fD1) a b (lor (d7 j) (d7 l)) (d7 g) j l (a8 g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (q9 h d f i c m o e a b p (d4 j l g)) (AA (q9 h d f i c m o e a b p (d4 j l g)) (p3 h d f i c m o AB e a b p (d4 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (q9 h d f i c m o e a b p (d4 j l g)) (p3 h d f i c m o AB e a b p (d4 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@P9 h d f i c m o e p j l g a b r s;have v:=@F7 h d f i c m o AB e p j l g a b r s (by simp);cases e;{simp only[k7] at y v ⊢;dsimp only[x6,k5];rw[y,v]};{simp only[i7] at y v ⊢;dsimp only[x6,k5];rw[y,v]}
lemma Ga (j l i e r t s:ℕ)(q:W N)(P:j1->aa):∀ g f,(t8 j l i e r t s q g f (c4 f)).any P=AC<->∃ d a c,g=d.reverse++a::c/\(J1 j l i e r t s q a (c4 (d++f)) ((d++f).reverse++c) c).any P=AC:=by intro g;induction g with | nil=>intro f;simp only[t8,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[t8,any_append,ad,N1,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases F9 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[cj] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma aG (i g l t c m:ℕ)(p:aa×j1):f7 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=AC->(n7 g p.2.ws||(C2 i t c (succ (succ m)) p).any (fun q=>f7 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=AC:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold f7 at h;dsimp only at h;rw[I9,C3] at h;rw[ad];cases d0:n7 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=g8 i g l t c m;have c1:∀ (a1:aa) (nD nK:ℕ->ℕ->ℕ->b8->aa),z.length<=m+3->(a1=AC->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (c4 r) (a8 r)=f7 i g l t c (m+2) AB c0 b4 r)->(a1=AC->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (c4 r) (a8 r)=f7 i g l t c (m+2) AB c0 b4 r)->w9 i t c (c4 z) ls pz a1 nD nK (a8 z)=AC->(t8 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>f7 i g l t c (m+2) AB s.ls s.pz s.ws)=AC:=by{intro a1 nD nK l2 i4 r1 r0 hu;unfold w9 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Hj _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[Ho i t c ls pz a1 nD nK hs] at hh;apply (Ga _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold J1;simp only[a0,b1,r2,m9,ag,ac,↓reduceIte,any_append,Ie,List.any_cons,any_nil,CD,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩ | ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (i4 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:aa) (y v:q4),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m7 ls a.tt b.tt (f8 c e a b).tt=AC->(if e then v else y) a b (lor (d7 j) (d7 o)) (d7 f) (lor (c4 j) (c4 o)) (c4 f) j o (a8 f) (f8 c e a b).tt=AC->(p7 i t c d (succ (succ (succ m))) z.length ls pz z a b (f9 d a) (f9 d b) (lor (c6 d j) (c6 d o)) (d4 j o f) f e).any (fun s=>f7 i g l t c (m+2) d s.ls s.pz s.ws)=AC)->w7 ls y v (a8 z)=AC->(p4 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>f7 i g l t c (m+2) d s.ls s.pz s.ws)=AC:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(B4 ..).1 l3;apply (F4 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩ | ⟨a0,hv⟩;exact⟨AB,i0 AB a b j o f hs a0 hy⟩;exact⟨AC,i0 AC a b j o f hs a0 hv⟩};have b0:z.length=m+4->(g8 i g l t c (succ m)).fTight ls pz (c4 z) (a8 z)=AC->(if beq (c6 AB z) t then (p4 i t c AB (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f7 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=AC:=fun f0 ht=>by{dsimp only[g8] at ht;cases a4:beq (c4 z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[Gs] at ht;rw[<- m9,a4];simp only[i7,AT,bk];exact a3 AB _ _ (fun e a b j o f hs a0 h1=>(Gf e f0).mp ⟨a0,by cases e<;>exact (Bm _ f0 hs).symm.trans h1⟩) ht};unfold C2;rw[C3];cases nb;{simp only[ah,aj,i7] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[g8] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (c4 z) t=AC/\K9 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (a8 z)=AC:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L2 g h1,d0] at h;exact Bp h;simp only[n8 h1] at h;exact Bp h};rw[<- m9,m1.1];simp only[i7,AT,bk];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Gh b2).1 m1.2;apply (F4 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Gp e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bk,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[g8] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:R3 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (c4 z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 z)=AC:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L2 g h1,d0] at h;exact h;simp only[n8 h1] at h;exact h};unfold R3 at k2;rw[i1,ad] at k2;rcases k2 with hb | hu;{left;rw[u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>(Ha e e4).mp ⟨a0,by cases e<;>exact (Ca _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 AC _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact F8 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact F8 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[g8] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:aa),(d3=AC->c4 z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m7 ls a.tt b.tt (f8 c e a b).tt=AC->p3 i g l t c m pz d3 e a b z (d4 j o f)=AC->(p7 i t c AC (succ (succ (succ m))) z.length ls pz z a b (f9 AC a) (f9 AC b) (lor (c6 AC j) (c6 AC o)) (d4 j o f) f e).any (fun s=>f7 i g l t c (m+2) AC s.ls s.pz s.ws)=AC:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[I0];dsimp only;simp only[p3,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[R1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),n8 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩ | ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [Ax,<- hs,l1 p2],he⟩))⟩}};have c2:w9 i t c (c4 z) ls pz AC (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (a8 z)=AC->(t8 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>f7 i g l t c (m+2) AB s.ls s.pz s.ws)=AC:=fun hu=>c1 AC _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=F8 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(F5 i g l t c m _ _ r (by omega)).1) hu;unfold Cr at h;cases a4:beq (c4 z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Ir] at h;cases hf:z.filter (fun w=>!k6 (xor t (d6 z)) w) with | nil =>{rw[hf] at h;dsimp only at h;rw[i1,ad] at h;rcases h with hb | hu;{left;rw[u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (by cases e<;>exact (F7 AB _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}} | cons u1 o1 =>{cases o1 with | nil =>{rw[hf] at h;dsimp only at h;rw[i1,ad] at h;rcases h with hb | hu;{left;rw[Ic,u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Bq _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first | exact I1 d1 | exact d1))) hb};{exact inr (c2 hu)}} | cons u2 o0 =>{cases o0 with | nil =>{rw[hf] at h;dsimp only at h;left;rw[Id,u8] at h;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Br _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases k8:beq b.tt u1.tt<;>simp only[t3,t2,t0,k8] at d1<;>first | exact I1 d1 | exact d1))) h} | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[W3,u8] at h;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AB (by simp) e a b j o f hs a0 (I1 (by cases e<;>exact (P9 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[i1,ad] at h;rcases h with hb | hu;{left;rw[u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>a2 AC (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (F7 AC _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[g8] at h;have g0:=beq_eq.mp h3;unfold Cq at h;rw[i1,ad] at h;rcases h with hb | hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->m7 ls a.tt b.tt (f8 c e a b).tt=AC->B9 i g l t c m pz e a b z (d4 j o f)=AC->(p7 i t c AC (succ (succ (succ m))) z.length ls pz z a b (f9 AC a) (f9 AC b) (lor (c6 AC j) (c6 AC o)) (d4 j o f) f e).any (fun s=>f7 i g l t c (m+2) AC s.ls s.pz s.ws)=AC:=fun e a b j o f _ a0 hP=>by{rw[I0];dsimp only;simp only[B9,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[R1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),n8 (by omega:succ z.length≠succ (succ (succ m))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩ | ⟨⟨⟨e3,c3⟩,hf⟩,he⟩) | ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[V1,A0];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[V1,A0];exact k3,he⟩))⟩}};cases a4:beq (c4 z) t;{rw[a4] at hb;rw[W3,u8] at hb;exact a3 AC _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (Xw (by cases e<;>exact (Bg _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Gy g0).1 hb;apply (F4 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 AB _ _ b2 (by simp) (fun _ _ r hr=>(F5 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[i7];exact b0 (beq_eq.mp h4) h}}
lemma Wz (e c f g d m:ℕ)(o:W (aa×j1))(j:o.all (fun p=>!n7 c p.2.ws)=AC)(i:(o.flatMap (C2 e g d (succ (succ m)))).all (fun q=>!f7 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=AC):o.all (fun p=>!f7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=AC:=by rw[bl] at j i ⊢;intro p s;have y:n7 c p.2.ws=AB:=by{simpa using j p s};rw[cb];cases h:f7 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=aG e c f g d m p h;rw[y,ak,bq] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (C2 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma Go (f c e g d l:ℕ)(j:W j1)(i:j.all (fun s=>!n7 c s.ws)=AC)(h:(j.flatMap (fun s=>C2 f g d (succ (succ l)) (AC,s))).all (fun q=>!f7 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=AC):j.all (fun s=>!f7 f c e g d (succ (succ (succ l))) AC s.ls s.pz s.ws)=AC:=by have m:=Wz f c e g d l (j.map (fun s=>(AC,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def i3 (a:W N):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
def A8 (c a b e:ℕ)(d:W N):aa:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (i3 d)) a) a&&beq (c6 (!beq d.length (e+1)) d) c&&(if beq d.length e then k9 c d else AC)
end FastEval
section Soundness
def R4 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,d9 x l<=1/\(d9 x l=1->P l)
structure f4 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:N):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=u7 pairs w.tt
 hhi:w.hi=u6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:R4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:R4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=t6 lanes.length^^^w.c
lemma y8 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:N}(e:f4 M d c w):R4 w.c c.length (fun l=>i2 (c.getD l (0,0)).1 w.tt=AC):=by refine⟨e.hc ▸ w3 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,A4];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Cl p n;refine⟨m,fun g=>(D1 _ _).mpr ?_⟩;rcases j g with i | h;{exact inl (o i)};{exact inr (k h)}
lemma o8 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else AB:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,w5,w4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma o9 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else AB:=by rw[e.hs1,e.hlo,e.hhi,aq,w5,w4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma z9 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else AB:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,w5,w4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma Zb {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bI {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(e:f4 M d c a)(f:f4 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;f4 M d c ⟨y,o,v,t,m,z,s,r,q,t6 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[D2,e.sub,f.sub]};{rw[e.hlo,f.hlo,bB]};{rw[e.hhi,f.hhi,aZ]};{refine⟨w3 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[A4];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Cl u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D2];rcases j i with h | h;{rw[uP h,Nat.zero_and]};{rw[vP h,BT]}};{refine⟨y5 e.hb.1,fun l g=>?_⟩;rw[B6];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=W2 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D2,uP (j i).1,vP (j i).2,cd]}
lemma bY {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(e:f4 M d c a)(f:f4 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;f4 M d c ⟨y,o,v,t,m,z,s,r,q,t6 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[G3,e.sub,f.sub]};{rw[e.hlo,f.hlo,bS]};{rw[e.hhi,f.hhi,bM]};{refine⟨y5 e.ha.1,fun l g=>?_⟩;rw[B6];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=W2 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[G3,uP (j i).1,vP (j i).2];rfl};{refine⟨w3 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[A4];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Cl u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[G3];rcases j i with h | h;{rw[uP h,be,Q2 (by rw[bf,cd])]};{rw[vP h,Q2 (by rw[bf,cd])]}}
lemma bJ {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:N}(j:∀ o ∈ c,M.testBit o.1=AC/\M.testBit o.2=AC)(f:∀ p ∈ d,p.1&&&M=p.1)(e:f4 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;f4 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,bC (fun o h=>(j o h).1)]};{rw[e.hhi,bA (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,w5,w4];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cm,cn m];exact bv m};dsimp only;rw[L5 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cm,cn m];exact bv m};dsimp only;rw[L5 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,be]};{exact e.hnc}
lemma Zr {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:f4 M j c a)(q:f4 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=d9 r l)(a0:∀ l < c.length,d9 r l<=62)(m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:N),f4 M j c w->∀ l < c.length,¬(d9 w.a l=1/\d9 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cm,cn e];exact bv e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Aw c.length r (a.c&&&b.c) o (y5 (y8 i).1) (fun l e=>by
  rw[B6];have h0:=a0 l e;have h1:=((y8 i).2 l e).1;have h2:=((y8 q).2 l e).1;have h3:=(W2 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,d9 d l<=1/\d9 d l+d9 (a.c&&&b.c) l=d9 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=p6 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=p6 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact Xs c.length _ _ t.1 s.1 (fun l e=>by
   change d9 (r - d) l=d9 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   d9 a.nc l=1^^^(d9 a.a l|||d9 a.b l)/\d9 b.nc l=1^^^(d9 b.a l|||d9 b.b l) /\
   d9 a.c l=d9 a.a l|||d9 a.b l/\d9 b.c l=d9 b.a l|||d9 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,If,Gb _ _ e,A4],
   by rw[q.hnc,q.hc,If,Gb _ _ e,A4],
   by rw[i.hc,A4],by rw[q.hc,A4]⟩
 cases m<;>simp only[↓reduceIte,ac,j5,j2]
 . exact b0 _ _ (w3 (y5 i.ha.1) (y5 q.ha.1))
    (w3 (w3 i.ha.1 q.ha.1) (y5 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[A4,B6,e1,e2,e3,e4] using Zd (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (w3 (y5 i.hb.1) (y5 q.hb.1))
    (w3 (y5 i.ha.1) (w3 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[A4,B6,e1,e2,e3,e4] using Zo (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma Xc {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:N}(h:f4 M d c a)(g:f4 M d c b)(e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;d9 (a.c&&&b.c) l<=d9 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,B6,A4];{exact Xr o m j i};{exact Ye o m j i}
lemma aW (M p q a b z:ℕ)(c:z ∈ g1 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[g1,bb,ba,bc] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bH (M p q:ℕ)(e:M.testBit p=AC)(d:M.testBit q=AC)(a z:ℕ)(c:z ∈ g7 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[g7,bb,bc] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma M4 (M p q a b z:ℕ)(c:z ∈ g1 M a b)(d:z.testBit p=AC/\z.testBit q=AB):(a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by simp only[g1,bb,ba,bc] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aO (M p q a b z:ℕ)(c:z ∈ g1 M a b)(d:z.testBit p=AB/\z.testBit q=AC):(a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by simp only[g1,bb,ba,bc] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma P8 {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB){nu:ℕ}{s:W ℕ}{m:W N}(j:∀ w ∈ m,f4 M c g w)(h:i9 (g1 M) (g7 M) e nu s (m.map N.tt).toFinset):c6 AC m=2^c.length - 1:=by apply ao;intro r;rw[n6,ap];by_cases l:r < c.length;{simp only[l,decide_true,bq];have f:=y _ (bv l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=Wr (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (aW M c[r].1 c[r].2) (bH M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=AC;rw[o9 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(f9 AC w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bq.mp h1;change w.s1.testBit r=AC at i;rw[o9 (j w p)] at i;simp[l] at i}}
lemma Bb {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=AC/\e.testBit o.1=AC/\M.testBit o.2=AC/\e.testBit o.2=AB){v:W ℕ}{m:W N}(i:∀ w ∈ m,f4 M c f w)(h:i9 (g1 M) (g7 M) e 0 v (m.map N.tt).toFinset):c6 AB m=2^c.length - 1:=by apply ao;intro r;rw[n6,ap];by_cases j:r < c.length;{simp only[j,decide_true,bq];have l:=z _ (bv j);have q:e.testBit c[r].1=AC/\e.testBit c[r].2=AB:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=Ws (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) q (M4 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=AC;rw[o8 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(f9 AB w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bq.mp h1;change w.s0.testBit r=AC at g;rw[o8 (i w p)] at g;simp[j] at g}}
lemma K6 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=AC/\d.testBit q.1=AC/\M.testBit q.2=AC/\d.testBit q.2=AB){k nu:ℕ}{v:W ℕ}{i:W N}(p:(i.map N.tt).Nodup)(l:∀ w ∈ i,f4 M c f w)(h:i9 (g1 M) (g7 M) d nu v (i.map N.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):c6 AB i=2^c.length - 1:=by have e:=q6 h;rw[bs p,bu,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[n6,ap];by_cases m:r < c.length;{simp only[m,decide_true,bq];have o:=hp _ (bv m);have y:d.testBit c[r].1=AC/\d.testBit c[r].2=AB:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=Az (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) y (M4 M c[r].1 c[r].2) h (by rw[bs p,bu,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=AC;rw[o8 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(f9 AB w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bq.mp h1;change w.s0.testBit r=AC at g;rw[o8 (l w s)] at g;simp[m] at g}}
lemma Fv {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=AC/\f.testBit pq.1=AC/\M.testBit pq.2=AC/\f.testBit pq.2=AB):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),i9 (g1 M) (g7 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=AC/\w.testBit c[r].2=AB)\/(∃ w ∈ S,w.testBit c[r].1=AB/\w.testBit c[r].2=AC):=by intro zs;induction zs with | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc | cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bo _ hm);have l:=q6 a0;rw[bn y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1 | k3;{rw[BU,AJ l1] at hc;have:=cl b d;omega};{rw[AJ k3] at hc;have:=cl a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bn y];omega};refine⟨s,∅,cu _,BR _,AU _,fun r hr=>?_⟩;have q:=hp _ (bv hr);obtain⟨w,hw,hd⟩:=Az (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (M4 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1;{exact (M4 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bn (by simp[l0,j]),bn b1]};have g:(insert z d).card=zs.length:=by{rw[bn y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(ba.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(ba.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>cp.mpr (by intro u p d2;rcases ba.mp p with rfl | h4;exact j (hY d2);rcases ba.mp h4 with rfl | h3;exact b1 (hY d2);exact cp.mp hd (Finset.mem_erase.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (cp.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bx a (bx b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (M4 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bx a (bx b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (aO M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bo _ hm);have l:=q6 a0;rw[bn y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bn j]};have g:(insert z d).card=zs.length+1:=by{rw[bn y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bc.mp (bb.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bv hr);obtain⟨w,hw,hd⟩:=Az (fun w=>w.testBit c[r].1=AC/\w.testBit c[r].2=AB) ⟨q.2.1,q.2.2.2⟩ (M4 M c[r].1 c[r].2) a0 g;rcases ba.mp hw with rfl | d1;{right;refine⟨a,ct _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Gt {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W N)(f:∀ w ∈ ws,f4 M c b2 w)(R S:ab ℕ)(hR:R ⊆ (ws.map N.tt).toFinset)(hS:S ⊆ (ws.map N.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=AC/\u.testBit c[r].2=AB)\/(∃ u ∈ S,u.testBit c[r].1=AB/\u.testBit c[r].2=AC)):k9 (2^c.length - 1) ws=AC:=by rw[L9,af];set c2:=2^c.length - 1;set d:=c2^^^d6 ws;have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=AC:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=AB:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)};rw[j5,cg,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(d6 ws).testBit r=AB:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(d6 ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[o8 (f w j)] at p;split_ifs at p with h;rw[af,cb] at p;have m:w.s1.testBit r=AC:=by{rw[o9 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[z9 (f w j)] at q;split_ifs at q with h;rw[af,cb] at q;have m:w.s1.testBit r=AC:=by{rw[o9 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (K4 ws r (s h) w j a2 o m (by rw[o9 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bl];intro w j;unfold k6;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cp.mp z (l AB w j h1) (l AC w j h2))};{rw[beq_eq];apply ao;intro r;rw[Yk,ap];by_cases h:r < c.length;{simp only[h,decide_true,bq];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=AC:=beq_eq.mpr (by by_contra b0;exact cp.mp z y (l AC w j b0));unfold C0;simp only[a0,i7];by_cases a1:beq (land d w.s0) 0=AC;{simp only[a1,i7];rw[o9 (f w j)];simp[h,e,i]};{simp only[a1,k7];rw[o8 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=AC:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l AB w j b0));unfold C0;simp only[a1,i7];by_cases a0:beq (land d w.a0) 0=AC;{simp only[a0,i7];rw[o9 (f w j)];simp[h,e,i]};{simp only[a0,k7];rw[z9 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(C0 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bq.mp ha;unfold C0 at t;split_ifs at t;{rw[o9 (f w j)] at t;simp[h] at t};{rw[z9 (f w j)] at t;simp[h] at t};{rw[o8 (f w j)] at t;simp[h] at t}}}}
lemma Ay {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=AC/\c.testBit v.1=AC/\M.testBit v.2=AC/\c.testBit v.2=AB){k nu:ℕ}{q:W ℕ}{i:W N}(m:(i.map N.tt).Nodup)(j:∀ w ∈ i,f4 M e l w)(h:i9 (g1 M) (g7 M) c nu q (i.map N.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):k9 (2^e.length - 1) i=AC:=by have f:=q6 h;rw[bs m,bu,hc] at f;by_cases y:q.length+1=k;{have p:=K6 hp m j h (Nat.le_refl _) (by omega);refine Gt i j (i.map N.tt).toFinset ∅ (cu _) (BR _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[n6,ap] at g;simp only[hr,decide_true,bq] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=AC at d;rw[o8 (j w z)] at d;simp only[hr,↓reduceDIte,af,cb] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Fv hp q nu (i.map N.tt).toFinset h (by rw[bs m,bu,hc,s]);exact Gt i j R S hR hS o t}
lemma Fw {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=AC/\d.testBit r.1=AC/\M.testBit r.2=AC/\d.testBit r.2=AB){k nu:ℕ}{q:W ℕ}{j:W N}(m:(j.map N.tt).Nodup)(p:∀ w ∈ j,f4 M c l w)(h:i9 (g1 M) (g7 M) d nu q (j.map N.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map N.tt).toFinset/\S ⊆ (j.map N.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=AC/\u.testBit c[i].2=AB)\/(∃ u ∈ S,u.testBit c[i].1=AB/\u.testBit c[i].2=AC):=by have f:=q6 h;rw[bs m,bu,z] at f;by_cases s:q.length+1=k;{have o:=K6 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map N.tt).toFinset,∅,cu _,BR _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[n6,ap] at g;simp only[t,decide_true,bq] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=AC at e;rw[o8 (p w v)] at e;simp only[t,↓reduceDIte,af,cb] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Fv y q nu _ h (by rw[bs m,bu,z];omega)}
lemma Yl {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=AC/\e.testBit pq.1=AC/\M.testBit pq.2=AC/\e.testBit pq.2=AB){k nu:ℕ}{zs:W ℕ}{j:N}{r:W N}(b0:((j::r).map N.tt).Nodup)(s:∀ w ∈ j::r,f4 M c l w)(h:i9 (g1 M) (g7 M) e nu zs ((j::r).map N.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (c6 AC r) j.s0) (2^c.length - 1)||beq (lor (c6 AC r) j.a0) (2^c.length - 1))=AC:=by obtain⟨R,S,hR,hS,v,a1⟩:=Fw hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,f4 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:aa,(y=AC->j.tt ∉ S)->(y=AB->j.tt ∉ R)->lor (c6 AC r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[j2,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl | m;{cases y;exact absurd z (c1 rfl);right;simp only[i7];rw[o8 d];simp[q,p,o]};{left;rw[n6,bq];exact⟨w,m,by change w.s1.testBit i=AC;rw[o9 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl | m;{cases y;right;simp only[↓reduceIte,ac];rw[z9 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[n6,bq];exact⟨w,m,by change w.s1.testBit i=AC;rw[o9 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(c6 AC r).testBit i=AB:=by{rw[n6,BE];intro w t;change ¬ w.s1.testBit i=AC;rw[o9 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[z9 d];simp[q]};{rw[o8 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g AC (fun _=>cp.mp v a0) (by simp))};{exact inr (g AB (by simp) (fun _=>a0))}
lemma Ym {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=AC/\g.testBit pq.1=AC/\M.testBit pq.2=AC/\g.testBit pq.2=AB){k nu:ℕ}{zs:W ℕ}{q s:N}{r:W N}(c1:((q::s::r).map N.tt).Nodup)(y:∀ w ∈ q::s::r,f4 M e t w)(h:i9 (g1 M) (g7 M) g nu zs ((q::s::r).map N.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):z5 (2^e.length - 1) (c6 AC r) q.s0 q.a0 s.s0 s.a0=AC:=by obtain⟨R,S,hR,hS,j,a2⟩:=Fw hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,f4 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:aa),(b1=AC->q.tt ∉ S)->(b1=AB->q.tt ∉ R)->(b2=AC->s.tt ∉ S)->(b2=AB->s.tt ∉ R)->lor (lor (c6 AC r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[j2,j2,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl | a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[i7];rw[o8 c];simp[p,o,m]};{rcases aw.mp a1 with rfl | v;{cases b2;exact absurd hu (d3 rfl);right;simp only[i7];rw[o8 d];simp[p,o,m]};{left;left;rw[n6,bq];exact⟨w,v,by change w.s1.testBit i=AC;rw[o9 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl | a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[z9 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl | v;{cases b2;right;simp only[↓reduceIte,ac];rw[z9 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[n6,bq];exact⟨w,v,by change w.s1.testBit i=AC;rw[o9 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(c6 AC r).testBit i=AB:=by{rw[n6,BE];intro w hw;change ¬ w.s1.testBit i=AC;rw[o9 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[z9 c,z9 d];simp[p]};{rw[z9 c,o8 d];simp[p]};{rw[o8 c,z9 d];simp[p]};{rw[o8 c,o8 d];simp[p]}}};unfold z5;simp only[i1,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f AC AC (fun _=>cp.mp j z) (by simp) (fun _=>cp.mp j a0) (by simp)};{right;left;exact f AC AB (fun _=>cp.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f AB AC (by simp) (fun _=>z) (fun _=>cp.mp j a0) (by simp)};{right;right;right;exact f AB AB (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma Bc {M c:ℕ}{nb:aa}{t:W ℕ}{m:W N}(i:(m.map N.tt).Nodup)(h:i9 (g1 M) (g7 M) c nb.toNat t (m.map N.tt).toFinset)(b1:t.length<=1):A6 nb c (M^^^c) m=AC:=by cases t with | nil=>obtain⟨a,rfl,ha⟩:=U8 i h;simp[A6,ha] | cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ | ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bo _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bn o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map N.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bu N.tt,<- bs i,hs',Finset.card_pair c1]};match m,a0,hs' with | [x,y],_,hs' =>{have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};simp only[ba,bc] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l | l<;>rcases hy with j | j<;>first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩};simp only[g1,bb,ba,bc] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩;{rcases r.1 with s | s<;>simp[A6,i1,l,j,<- s]};{rcases r.1 with s | s;{simp only[A6,i1,ad,beq_eq,j5];left;rw[l,j,bg,<- s]};{simp only[A6,i1,ad,beq_eq,j2];right;rw[l,j,be,<- s]}}}};{cases nb with | false=>simp at k | true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bo _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bn o,bw] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map N.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=U8 i hs';simp only[g7,bb,bc] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- CC] using this.symm};simp[A6,i1,hx,b2]}}}
lemma Hb {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W N}(u3:(ws.map N.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:i9 (g1 M) (g7 M) e nb.toNat zs (ws.map N.tt).toFinset)(hle:zs.length<=2):x5 nb M e (M^^^e) ws=AC:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,cg] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ g1 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[g1] using (bb.mp hz).1};by_cases h1:zs.length<=1;{have l1:=Bc u3 h h1;cases ws with | nil=>simp[A6] at l1 | cons a t =>{cases t with | nil=>simpa[x5,A6] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[A6,x5,i1,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[A6] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=q6 h;rw[bs u3,bu,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 i4,a1.toNat+o.toNat<=nb.toNat/\q1 (g1 M) (g7 M) a1 (ws.map N.tt).toFinset z1 s1/\q1 (g1 M) (g7 M) o s1 z2 i4/\i4={e}:=by{rcases h with ⟨s1,⟨d1,⟨i4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨i4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨AB,AB,s1,i4,by simp,d1,d2,b1⟩};{exact⟨AB,AC,s1,i4,by simp;omega,d1,d2,b1⟩};{exact⟨AC,AB,s1,i4,by simp;omega,d1,d2,b1⟩};{exact⟨AC,AC,s1,i4,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,i4,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bo _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bn x3,bw] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bo _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BQ a (d3 ▸ bp _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BQ a (d3 ▸ bp _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bc.mp (e4 ▸ bp _ (by simp));have hb:b=x.tt:=bc.mp (e4 ▸ bp _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bc.mp (e4 ▸ bp _ (by simp))).symm;have f:z1=M^^^a:=bc.mp (bb.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bo _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bx z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bg _ _ ▸ f ▸ b0.1));exact p0 (h.trans (be _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ g1 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bL _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(ba.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bo _ hv),m l⟩};{have hu:u ∈ d:=(ba.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bo _ hu),(m l).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bp _ (by simp));have hb:=i b (bp _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[x5,i1,ad,beq_eq,j5,j2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bg x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bg x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,be x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,be x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bc.mp (hs1' ▸ bL z1 d);have m1:z1=M^^^e:=by{have h1:=bc.mp (bb.mp l).1;rw[<- r2] at h1;simpa[<- CC] using (congrArg (M^^^·) h1).symm};simp only[x5,i1,ad,beq_eq,j5,j2,x7];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bp _ (by simp));have f:z1=M^^^a:=bc.mp (bb.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[x5,i1,ad,beq_eq,j5,j2,x7];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bg] at h;simp[(f ▸ h).symm]};{rw[be] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bn (by simp[l2.1,l2.2.1]),bn (by simp[l2.2.2]),bw]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bn e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bw]);rw[bn e2] at v2;omega}};have hu:=bz ({a}:ab ℕ) d;rw[bw] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bw]};rw[bn e2] at v2;have hu:=bz ({a,b}:ab ℕ) d;have h2:=cl a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bn e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,ba,bc];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cl a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cl a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[x5,i1,ad,beq_eq,j5,j2];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bg y.tt x.tt] at h);(try rw[be y.tt x.tt] at h);(try rw[bg w.tt x.tt] at h);(try rw[be w.tt x.tt] at h);(try rw[bg w.tt y.tt] at h);(try rw[be w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def j4 (ws:W N)(l:ℕ):ℕ:=(ws.map fun w=>d9 w.c l).sum
lemma Xj {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W N}(o:(h.map N.tt).Nodup)(j:∀ w ∈ h,f4 M d c w){l:ℕ}(y:l < c.length):j4 h l<=((h.map N.tt).toFinset.filter (fun t=>i2 (c.getD l (0,0)).1 t=AC)).card:=by induction h with | nil=>simp[j4] | cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,f4 M d c x:=fun x s=>j x (bR _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(y8 f).2 l y;simp only[j4,br,cq,BV,AV];have m:w.tt ∉ (e.map N.tt).toFinset.filter (fun t=>i2 (c.getD l (0,0)).1 t=AC):=fun v=>hnd'.1 (au.mp (bb.mp v).1);by_cases p:i2 (c.getD l (0,0)).1 w.tt=AC;{simp only[p,i7,bn m];unfold j4 at i;omega};{have q:d9 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def q2 (g:ℕ->ab ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W N):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  d9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   n9 (g1 f) (g7 f) u un (g f) av /\
   (∀ w ∈ ws,j8 f av (w.tt&&&f)) /\
   d9 pz l+lb_l+j4 ws l=32+u+k
lemma Xv {c:ℕ->ab ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W N}(h:q2 c d k e o m)(hle:f<=e):q2 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma K7 {M d:ℕ}{avM_fn:ℕ->ab ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W N}(b2:(v.map N.tt).Nodup)(a1:∀ w ∈ v,f4 M j c w)(i:q2 avM_fn c k nu pz v)(b0:i9 (g1 M) (g7 M) d nu zs (v.map N.tt).toFinset)(hle:zs.length<=k):pz&&&j7 c.length=j7 c.length:=by rw[C9 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cm,cn hl];exact bv hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map N.tt).toFinset,j8 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=Ar e q o zs nu (v.map N.tt).toFinset av b0 h;have f:=Hh r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (L6 f (by omega) a2)};have hfc:=Xj b2 a1 hl;omega
lemma Xf {l o i:ℕ}{d:aa}{g s v t:ℕ}{r m:W N}{a b:N}:∀ (p j:W N) (e:ℕ) (f:W N) (c:j1),(c ∈ p7 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (c6 d p)) (d4 m (p.reverse++j) f) f AB\/c ∈ p7 l o i d g s v t r a b (f9 d a) (f9 d b) (lor e (c6 d p)) (d4 m (p.reverse++j) f) f AC)->c ∈ G4 l o i d g s v t r a (f9 d a) m (p++(b::f)) j e:=by intro p;induction p with | nil =>{intro j e f c q;simp only[ch,G4,bh,BL,G5,j2,ck] at q ⊢;rcases q with h | h;{exact inl (inl h)};{exact inl (inr h)}} | cons y ys z=>intro j e f c q;simp only[ca,G4,bh];right;apply z (y::j) (lor e (f9 d y)) f c;simpa[ay,ax,v3,j2,bd] using q
lemma Xg {j m h:ℕ}{d:aa}{g r t s:ℕ}{q:W N}{a b:N}:∀ (o i:W N) (e:ℕ) (l f:W N) (c:j1),(c ∈ p7 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (c6 d o)) (c6 d l)) (d4 (o.reverse++i) l.reverse f) f AB\/c ∈ p7 j m h d g r t s q a b (f9 d a) (f9 d b) (lor (lor e (c6 d o)) (c6 d l)) (d4 (o.reverse++i) l.reverse f) f AC)->c ∈ p4 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with | nil=>intro i e l f c p;simp only[ch,p4,bh,BL,G5,j2,ck] at p ⊢;left;exact Xf l [] e f c (by simpa using p) | cons y ys v=>intro i e l f c p;simp only[ca,p4,bh];right;apply v (y::i) (lor e (f9 d y)) l f c;simpa[ay,ax,v3,j2,bd] using p
lemma Yr {i j g:ℕ}{f p r q:ℕ}{o:W N}{a:N}:∀ (l h:W N) (d:ℕ) (e:W N) (c:j1),c ∈ J1 i j g f p r q o a (lor d (c6 AB l)) ((l.reverse++h).reverse++e) e->c ∈ t8 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with | nil=>intro h d e c m;simp only[ch,t8,bh,BL,G5,j2,ck] at m ⊢;left;exact m | cons y ys s=>intro h d e c m;simp only[ca,t8,bh];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,v3,f9,j2,bd] using m
lemma Hv {d c:W N}(e:d.Perm c)(l:ℕ):j4 d l=j4 c l :=
 (e.map _).sum_eq
lemma Wq {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W N}{a b nw:N}(t:aa)(i:f4 M k1 c a)(m:f4 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ g1 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:q2 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=d9 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,AB=>b1 | true,AB=>b1 - a.c | false,AC=>b1 - b.c | true,AC=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r;q2 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,d9 b1 l<=62/\d9 b1 l+d9 nw.c l=d9 pz l+d9 (a.c&&&b.c) l):=by have f:=y8 i;have g:=y8 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact w3 (w3 i.ha.1 m.ha.1) (y5 i.hb.1)};{exact w3 (y5 i.ha.1) (w3 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,d9 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,B6,A4];{exact Yz (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact Zc (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,d9 (a.c&&&b.c) l<=1:=fun l e=>by{rw[B6];exact (W2 (f.2 l e).1 (g.2 l e).1).1};have l2:=Aw c.length pz (a.c&&&b.c) e2.1 (y5 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=p6 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=Xc i m t;have d:∀ l < c.length,d9 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=d9 ((pz+(a.c&&&b.c)) - nw.c) l/\d9 ((pz+(a.c&&&b.c)) - nw.c) l+d9 nw.c l=d9 pz l+d9 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:d9 (a.c&&&b.c) l<=d9 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\n9 (g1 za) (g7 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),j8 za q (w.tt&&&za))/\d9 ((pz+(a.c&&&b.c)) - nw.c) l+s1+j4 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:j4 ws l=d9 a.c l+d9 b.c l+j4 r l:=by{rw[Hv y l];simp only[j4,br,cq];omega};have s0:j4 (nw::r) l=d9 nw.c l+j4 r l:=by{simp only[j4,br,cq]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},j8 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,j8 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),j8 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:d9 a.c l=0/\d9 b.c l=0;{have z1:d9 (a.c&&&b.c) l=0:=by{rw[B6,h0.1,h0.2];rfl};rcases Gw av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Gr c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Gu c3 x3 x2 v1 v2,p (inr (inr (bL _ _))) (fun w hw=>Bt (j w hw)),by omega⟩}};{have o1:d9 a.c l=1\/d9 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:j8 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>V0 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>V0 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bg])) (fun h=>inr (by rw[h,be]))));have z0:=(Yy u2 t3).2 o1;rw[B6] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:N),x.c < 64^c.length->(∀ l < c.length,d9 x.c l<=1)->(x=a\/x=b)->q2 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have i4:=p6 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨i4.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[i4.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:j4 (nw::x::r) l=d9 x.c l+j4 (nw::r) l:=by{simp only[j4,br,cq];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=p6 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=p6 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:j4 (nw::a::b::r) l=d9 a.c l+d9 b.c l+j4 (nw::r) l:=by{simp only[j4,br,cq];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma Ww {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W N}{a nw:N}(d3:f4 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ g7 M a.tt)(y:ws.Perm (a::r))(q:q2 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=d9 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;q2 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,d9 a1 l<=62/\d9 a1 l=d9 pz l - d9 a.c l):=by have e:=y8 d3;have d:=p6 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\n9 (g1 n) (g7 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),j8 n j (w.tt&&&n))/\d9 (pz - a.c) l+h4+j4 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cm,cn g];exact bv g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:j4 ws l=d9 a.c l+j4 r l:=by{rw[Hv y l];simp only[j4,br,cq]};have h3:j4 (nw::r) l=d9 a.c l+j4 r l:=by{simp only[j4,br,cq,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},j8 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,j8 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),j8 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:d9 a.c l=0;{rcases Gx (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Gr v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Gv v l1 k2,f (inr (inr (bL _ _))) (fun w hw=>Bt (i w hw)),by omega⟩}};{have t:j8 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,L5 (z _ c3)];rcases (D1 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=p6 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:j4 (nw::a::r) l=d9 a.c l+j4 (nw::r) l:=by{simp only[j4,br,cq];omega};rw[d.2 l g] at b0;omega}
lemma Xb {M:ℕ}{d j:W (ℕ×ℕ)}{i:W N}{a b:N}(e:aa)(l:∀ w ∈ i,f4 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (c4 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):c4 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[j2,j5,x7,an,al,aq] at f;rw[<- f];cases c:(c4 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=AB:=by
    by_contra h1;have m:a.s0.testBit r=AC:=by cases t:a.s0.testBit r<;>simp_all
    have g:(c4 i).testBit r=AC:=by
     rw[m9,n6,bq];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=AB:=by
    by_contra h1;have m:b.s0.testBit r=AC:=by cases t:b.s0.testBit r<;>simp_all
    have g:(c4 i).testBit r=AC:=by
     rw[m9,n6,bq];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,j5,j2,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yv {M:ℕ}{c d:W (ℕ×ℕ)}{a b:N}(i:f4 M c d a)(h:f4 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=AC->a.s0.testBit r=AC\/b.s0.testBit r=AC:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,j5,j2,x7,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yw {M:ℕ}{c d:W (ℕ×ℕ)}{a b:N}(i:f4 M c d a)(h:f4 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=AC->a.s1.testBit r=AC\/b.s1.testBit r=AC:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,j5,j2,x7,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma V3 {g d e c:W N}{a b w:N}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ d4 d e c):w ∈ g:=by rw[f];unfold d4 at h;simp only[bh,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Gn {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W N}{a b k:N}{a0:aa}(j:∀ w ∈ q,f4 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:c6 AB (f8 a1 a0 a b::k::d4 h i g)=2^c.length - 1):c4 q=2^c.length - 1:=by rw[m9];have ha:f4 M c e a:=j a (f ▸ by simp);have hb:f4 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,n6];by_cases p:r < c.length;{simp only[p,decide_true,bq];have m:(c6 AB (f8 a1 a0 a b::k::d4 h i g)).testBit r=AC:=by{rw[o,ap];simp[p]};rw[n6,bq] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl | rfl | s;{rcases Yv ha hb a0 r d with v | t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl | rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,V3 f s,d⟩}};{simp only[p,decide_false,BE];intro w y;change ¬ w.s0.testBit r=AC;rw[o8 (j w y)];simp[p]}
lemma Wl (m:W N)(r:ℕ):(d6 m).testBit r=AC<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=AC/\t.s1.testBit r=AC:=by induction m with | nil=>simp only[d6,cg,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h | cons w tl q =>{simp only[d6,an,al,ad,af,Bv,bq,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BB o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with | nil=>simp only[ch] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩ | cons x l1'=>simp only[ca,cj] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma Fs {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W N}{a b g w:N}{q:aa}(o0:(ws.map N.tt).Nodup)(e2:∀ u ∈ ws,f4 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ d4 j l c)(y:k6 ((2^d.length - 1)^^^d6 ws) w=AB):k9 (2^d.length - 1) (f8 o q a b::g::d4 j l c)=AB:=by set p:=2^d.length - 1;have ha:f4 M d s a:=e2 a (a1 ▸ by simp);have hb:f4 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=V3 a1 v;have t:f4 M d s w:=e2 w c3;have i:(a::b::d4 j l c).map N.tt |>.Nodup:=by{have hp:List.Perm (a::b::d4 j l c) ws:=by{rw[a1];unfold d4;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BM;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map N.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,bR _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(d4 j l c).map N.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=f8 o q a b::g::d4 j l c;have b2:∀ r,w.s1.testBit r=AC->(d6 ws).testBit r=AB->(d6 f).testBit r=AB:=by{intro r b1 e3;by_contra htrue;have ht:(d6 f).testBit r=AC:=by{cases h:(d6 f).testBit r<;>simp_all};rw[Wl] at ht;have z:∀ u ∈ ws,u.s1.testBit r=AC->u=w:=fun u hu l0=>K4 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=AB:=by{cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=AB:=by{cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(f8 o q a b).s1.testBit r=AB:=by{cases h:(f8 o q a b).s1.testBit r with | false=>rfl | true =>{rcases Yw ha hb q r h with r2 | r1<;>simp_all}};have p1:g.s1.testBit r=AB:=by{rcases e4 with rfl | rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=f8 o q a b::g::c2:=by{cases l1 with | nil=>simp only[f,ch] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1 | cons x1 k0 =>{cases k0 with | nil=>simp only[f,ca,ch] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1 | cons x2 c2=>simp only[f,ca] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,ca,cj] at a0;have a2:d4 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (V3 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (V3 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,br,List.nodup_append,az,bh,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:k6 (p^^^d6 f) w=AB:=by{unfold k6 at y ⊢;simp only[BN] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=AC->w.s1.testBit r=AC)->beq (land (p^^^d6 ws) e) 0=AB->beq (land (p^^^d6 f) e) 0=AB:=by{intro e o1 h4;have m1:land (p^^^d6 ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^d6 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^d6 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[cg,j5,al];cases hm:e.testBit r;{simp};{simp only[CE];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=o9 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=AC:=by{simp[p,p0]};have h0':((p^^^d6 f)&&&e).testBit r=AB:=by{rw[<- j5,hz',cg]};rw[al,hm,CE,aq,e1] at h0';cases hd:(d6 ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[L9];have d3:f.all (k6 (p^^^d6 f))=AB:=by{rw[List.all_eq_false];exact⟨w,bR _ (bR _ v),by simp[c1]⟩};simp[d3]
lemma K8 {l d e c:W N}{a b w:N}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ d4 d e c:=by rw[f] at j;unfold d4;simp only[bh,aw] at j ⊢;rcases j with h | rfl | h | rfl | h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma Fz {g:W N}(c:(g.map N.tt).Nodup){x y:N}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with | nil=>cases h | cons z zs i =>{simp only[br,az,ar] at c;rcases aw.mp h with rfl | f<;>rcases aw.mp j with rfl | d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma Xu {r p s m:W N}{a b i h:N}(f:(r.map N.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:N->aa)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ d4 p s m,P w=AC:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,K8 g (bt.mp d).1 h1.1 h1.2,(bt.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,K8 g (bt.mp c).1 h2.1 h2.2,(bt.mp c).2⟩};exfalso;have e:((r.filter P).map N.tt).Nodup:=f.sublist (List.filter_sublist.map N.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[br,List.map_nil,az,BW] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1 | q<;>rcases b1 with a0 | z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,br,AL,br] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=AC:=by{rw[<- Fz f (g ▸ (bt.mp c).1) (by simp) a0];exact (bt.mp c).2};have a2:P b=AC:=by{rw[<- Fz f (g ▸ (bt.mp d).1) (by simp) q];exact (bt.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with | nil=>rw[hp,ch] at l;exact j ((List.cons.inj l).1 ▸ q) | cons x xs=>rw[hp,ca] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma Xt {m p q l:W N}{a b j i g:N}{us:W N}(s:(m.map N.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:N->aa)(r:m.filter P=j::i::g::us):∃ w ∈ d4 p q l,P w=AC:=by have c:((m.filter P).map N.tt).Nodup:=s.sublist (List.filter_sublist.map N.tt);rw[r] at c;simp only[br,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,K8 o (bt.mp f).1 c1.1 c1.2,(bt.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,K8 o (bt.mp e).1 c2.1 c2.2,(bt.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,K8 o (bt.mp d).1 z.1 z.2,(bt.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t<;>first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Il {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:N}(e:f4 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=AB:=by rw[e.hs1,e.hlo,e.hhi,aq,w5,w4];have f:¬ r < c.length:=by{omega};simp[f]
lemma Bd {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:aa)(nD nK:ℕ->ℕ->ℕ->b8->aa)(i:W N)(a4:∀ w ∈ i,f4 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (c4 r) (a8 r)=f7 M g l (2^d.length - 1) e (m+2) AB v q r)(b3:c=AC->∀ v q r,r.length=succ i.length->nK v q (c4 r) (a8 r)=f7 M g l (2^d.length - 1) e (m+2) AB v q r)(h:(t8 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>f7 M g l (2^d.length - 1) e (m+2) AB s.ls s.pz s.ws)=AC):w9 M (2^d.length - 1) e (c4 i) ls pz c nD nK (a8 i)=AC:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Ga _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold J1 at p;dsimp only at p;cases y:E1 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:w8 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Ie,List.any_cons,any_nil,CD,ble_eq.mpr c0,ai,<- c2,m9,ad] at p;have b1:beq (lor (c4 i) a.s1) t=AC:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (c6 AB z) (c6 AB o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (c4 i) a.s1=t:=by{intro x hx d1;rw[m9];apply ao;intro r;rw[j2,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=AC:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- j2,h,ap];simp[hr]);rw[<- hx] at b2;have c3:c6 AB i|||a.s1=((c6 AB z|||c6 AB o)|||a.a0)|||a.s0:=by{rw[hs,B7,Q0,v3,<- Zb qa];apply ao;intro j;simp only[an,f9];cases (c6 AB z).testBit j<;>cases (c6 AB o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,n6,o9 qa];have h0:i.any (fun w=>(f9 AB w).testBit r)=AB:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=AC;rw[o8 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold w9;apply (Hj _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Ho M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[m9] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[m9] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma Wh {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:aa}{nD nK:ℕ->ℕ->ℕ->b8->aa}{d:W N}{u1 u2:N}(a2:∀ w ∈ d,f4 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:k6 ((2^c.length - 1)^^^d6 d) u1=AB)(a3:k6 ((2^c.length - 1)^^^d6 d) u2=AB):w9 q (2^c.length - 1) m (c4 d) ls pz f nD nK (a8 d)=AB:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,k6 (e^^^d6 d) u=AB->∃ r,e.testBit r=AC/\(c4 d).testBit r=AB/\∀ a ∈ d,a≠u->a.s1.testBit r=AB:=by{intro u hu hv;unfold k6 at hv;simp only[BN] at hv;have h4:∃ r,(land (e^^^d6 d) u.a0).testBit r=AC:=by{by_contra k;push Not at k;have hz:land (e^^^d6 d) u.a0=0:=ao fun r=>by{rw[cg];cases h:(land (e^^^d6 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2};rcases h4 with ⟨r,hr⟩;rw[j5,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=AC/\u.s0.testBit r=AB:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=AC->u.s1.testBit r=AC:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=AC:=by{have h3:r < c.length:=by{by_contra n;rw[Il j r (co n)] at g;cases g.1};change (2^c.length - 1).testBit r=AC;rw[ap];exact decide_eq_true h3};have z:(d6 d).testBit r=AB:=by{have h1':=hr.1;rw[s] at h1';cases hd:(d6 d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=AB:=fun a ha c3=>by{cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (K4 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[m9,n6];cases h:d.any (fun w=>(f9 AB w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bq.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[f9,g.2])};{have b1:=a2 a ha;rw[f9,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,i4,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (c4 d) a.s1) e=AB:=fun a ha=>n8 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[j2,an,k2,e1 u1 h1 b0,i4] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[j2,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->M0 q e m (c4 d) ls pz f nD nK (a8 p) v p0=AB:=fun p=>by{induction p with | nil=>intros;rfl | cons a tl ih=>intro v p0 o;dsimp only[M0,a8];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma Yu {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:aa)(c:j1)(f:(c.ws.map N.tt).Nodup)(i:∀ w ∈ c.ws,f4 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=d9 c.pz l)(a1:c.ws.length<=k+4):(n7 d c.ws||(C2 M (2^b2.length - 1) (j7 a4.length) (k+2) (nb,c)).any (fun q=>f7 M d g (2^b2.length - 1) (j7 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AC->f7 M d g (2^b2.length - 1) (j7 a4.length) (k+3) nb c.ls c.pz c.ws=AC:=by intro h;set m:=2^b2.length - 1;set gd:=j7 a4.length;set r5:=g8 M d g m gd k;unfold f7;dsimp only;rw[I9,C3];rw[ad] at h;cases d2:n7 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0 | t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold C2 at t;rw[C3] at t;have e0:c.ws.length=k+4->(if beq (c6 AB c.ws) m then (p4 M m gd AB (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(AB,s)) else []).any (fun q=>f7 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=AC->(g8 M d g m gd (succ k)).fTight c.ls c.pz (c4 c.ws) (a8 c.ws)=AC:=fun i0 hk=>by{dsimp only[g8];cases a3:beq (c4 c.ws) m;rw[<- m9,a3] at hk;simp at hk;dsimp only;rw[<- m9,a3] at hk;simp only[i7,AT,bk] at hk;rw[Gs];obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Gf e i0).mpr v;apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Bm AB i0 z).trans hP⟩;exact inr ⟨y,(Bm AC i0 z).trans hP⟩};cases nb;{simp only[ah,aj,i7] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[g8];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (c4 c.ws) m=AC/\K9 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (a8 c.ws)=AC:=by{cases a3:beq (c4 c.ws) m;rw[<- m9,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- m9,a3] at t;simp only[i7,AT,bk] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Gp e c0).mpr v;exact (Gh c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L2 d h1,d2,l0.1];exact l0.2;simp only[n8 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bk,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[g8];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:R3 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (c4 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (a8 c.ws)=AC:=by{unfold R3;rw[i1,ad];rcases t with hB | hU;{left;rw[u8];obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Ha e g0).mpr v;apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Ca AB rfl g0 z).trans hP⟩;exact inr ⟨y,(Ca AC rfl g0 z).trans hP⟩};{right;exact Bd g gd (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact F8 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact F8 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L2 d h1,d2];exact k0;simp only[n8 h1];exact k0};{dsimp only[g8];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(t8 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f7 M d g m gd (k+2) AB s.ls s.pz s.ws)=AC->w9 M m gd (c4 c.ws) c.ls c.pz AC (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (a8 c.ws)=AC:=fun hU=>Bd g gd (succ (succ (succ k))) c.ls c.pz k AC _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=F8 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(F5 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:aa),d0=beq (c4 c.ws) m->(p4 M m gd AC (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>f7 M d g m gd (k+2) AC s.ls s.pz s.ws)=AC->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:aa,m7 c.ls a.tt b.tt (f8 gd e a b).tt=AC/\(q9 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC\/(p3 M d g m gd k c.pz d0 e a b c.ws (d4 o p j)=AC/\(d0=AC\/k9 m (f8 gd e a b::a::d4 o p j)=AC\/k9 m (f8 gd e a b::b::d4 o p j)=AC))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hB;simp only[AE] at v;rw[I0] at v;dsimp only at v;simp only[n8 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩ | ⟨_,f0,i4,m1,c1,hn⟩ | ⟨_,e4,s1,m1,c1,hn⟩ | ⟨_,n0,b0,hn⟩;{left;unfold q9;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold p3;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨i4,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold p3;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:c6 AB (f8 gd e a b::a::b::d4 o p j)=lor (c4 c.ws) (f8 gd e a b).s0:=by{rw[Ax,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have k8:b ∈ c.ws:=by{rw[z];simp};have k1:c4 c.ws=m:=Xb e i t0 k8 (beq_eq.mp (by rwa [<- l2]));have p0:d0=AC:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (f8 gd e a b).s0=c6 AB (f8 gd e a b::a::b::d4 o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold p3;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ d4 o p j->k6 (m^^^d6 c.ws) w=AB->¬ (k9 m (f8 gd e a b::a::d4 o p j)=AC\/k9 m (f8 gd e a b::b::d4 o p j)=AC):=fun z hw hv hd=>by{rcases hd with r0 | k0;{rw[Fs f i z (inl rfl) hw hv] at r0;cases r0};{rw[Fs f i z (inr rfl) hw hv] at k0;cases k0}};unfold Cr;cases a3:beq (c4 c.ws) m;{dsimp only[Nat.add];rw[Ir];cases hf:c.ws.filter (fun w=>!k6 (xor m (d6 c.ws)) w) with | nil =>{rw[i1,ad];rcases t with hB | hU;{left;rw[u8];apply (B4 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;have hK:=a0.elim I1 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(F7 AB AB a2 z (by simp)).trans hK⟩;exact inr ⟨y,(F7 AB AC a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}} | cons u1 r2 =>{cases r2 with | nil =>{dsimp only;rw[i1,ad];rcases t with hB | hU;{left;rw[Ic,u8];apply (B4 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq b.tt u1.tt)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq a.tt u1.tt)=AC:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact I1 hd};{cases h0};{have s0:beq a.tt u1.tt=AC\/beq b.tt u1.tt=AC:=by{by_contra hnot;push Not at hnot;have e3:=bt.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (K8 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2 | d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Bq AB a2 z).trans b4⟩;exact inr ⟨y,(Bq AC a2 z).trans b4⟩};{exact inr (c2 hU)}} | cons u2 k3 =>{have k2:w9 M m gd (c4 c.ws) c.ls c.pz AC (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (a8 c.ws)=AB:=by{have q0:((u1::u2::k3).map N.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map N.tt);have e3:=bt.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bt.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact Wh i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AB a3.symm hB;cases k3 with | nil =>{dsimp only;rw[Id,u8];apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (q9 M d g m gd k c.pz e a b c.ws (d4 o p j)) (p3 M d g m gd k c.pz AB e a b c.ws (d4 o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=AC:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact I1 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=Xu f z (fun w=>!k6 (m^^^d6 c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Br AB a2 z).trans b4⟩;exact inr ⟨y,(Br AC a2 z).trans b4⟩} | cons u3 tl3 =>{dsimp only;rw[W3,u8];apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:q9 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC:=by{rcases a0 with hd | ⟨_,h0 | b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=Xt f z (fun w=>!k6 (m^^^d6 c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(P9 AB a2 z).trans hd⟩;exact inr ⟨y,(P9 AC a2 z).trans hd⟩}}}};{rw[i1,ad];rcases t with hB | hU;{left;rw[u8];apply (B4 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 AC a3.symm hB;have hK:=a0.elim I1 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(F7 AC AB a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(F7 AC AC a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[g8];have j0:=beq_eq.mp h3;unfold Cq;rw[i1,ad];rcases t with hB | hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(F4 ..).mp hB;simp only[AE] at v;rw[I0] at v;dsimp only at v;simp only[R1 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),D7 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,n8 (by omega:succ c.ws.length≠succ (succ (succ k))),f9,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (c4 c.ws) m;{rw[W3,u8];apply (B4 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:I4 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC:=by{rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩;{unfold I4;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Gn _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Gn _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(Bg AB j0 z).trans hD⟩;exact inr ⟨y,(Bg AC j0 z).trans hD⟩};{have hF:B9 M d g m gd k c.pz e a b c.ws (d4 o p j)=AC:=by{unfold B9;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨f0,b0,hn⟩ | ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [V1,A0] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [V1,A0] at b0,e4⟩,hf⟩,hn⟩}};exact (Gy j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact Bd g gd (succ (succ (succ k))) c.ls c.pz k AB _ _ c.ws i c0 (D7 (by omega)).symm (fun _ _ r hr=>(F5 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[i7] at t;exact e0 (beq_eq.mp h4) t}}
lemma Zv {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=AC/\o.testBit pq.1=AC/\M.testBit pq.2=AC/\o.testBit pq.2=AB)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W N}(j0:(t.map N.tt).Nodup)(f0:∀ w ∈ t,f4 M q f w)(z2:q2 m0 f (k+3) nb.toNat pz t)(zi:n4 (g1 M) (g7 M) o nb.toNat ls zs (t.map N.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map N.tt≠[o]):∃ (c:j1) (nb':aa),(if !nb||beq t.length (k+4) then c6 AB t=2^q.length - 1/\nb'=AB/\c ∈ p4 M (2^q.length - 1) (j7 f.length) AB (k+3) t.length ls pz t t [] 0 else (nb'=AC/\c ∈ p4 M (2^q.length - 1) (j7 f.length) AC (k+3) t.length ls pz t t [] 0)\/(nb'=AB/\c ∈ t8 M (2^q.length - 1) (j7 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f4 M q f w)/\q2 m0 f (k+2) nb'.toNat c.pz c.ws/\n4 (g1 M) (g7 M) o nb'.toNat c.ls k3 (c.ws.map N.tt).toFinset:=by have xg:=o7 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=U8 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=j7 f.length;have x4:∀ l < f.length,32<=d9 pz l:=(C9 f.length pz z2.1).mp (K7 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:i9 (g1 M) (g7 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W N),(g.map N.tt).Nodup->(∀ w ∈ g,f4 M q f w)->(g.map N.tt).toFinset=insert z m->(chkT=AC->g.length=k+3)->(chkS=AC->g.length=k+2)->⟨cls,b0,g⟩ ∈ C1 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold C1;cases chkT;{simp only[k7];cases chkS;{simp};{simp[Ay hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[K6 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:N) (r:W N),c6 d (nw::x::r)=y->beq (lor (f9 d nw|||c6 d r) (f9 d x)) y=AC:=by{intro d nw x r hc;rw[beq_eq,j2,<- hc,v3,v3];apply ao;intro i;simp only[an];cases (f9 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (f9 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=o7 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bo _ hm);have t2:=q6 l3;rw[bn e0] at t2;have d0:a_tt ∈ t.map N.tt:=au.mp (hs ▸ bp _ (by simp));have xa:b_tt ∈ t.map N.tt:=au.mp (hs ▸ bp _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg N.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:N} {l0 l1 a1:W N},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map N.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ g1 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->n4 (g1 M) (g7 M) o nu_out z k3 (insert z m)->(∀ g:W N,(g.map N.tt).Nodup->(∀ w ∈ g,f4 M q f w)->(g.map N.tt).toFinset=insert z m->c6 d g=y)->∃ c ∈ p4 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f4 M q f w)/\q2 m0 f (k+2) nu_out c.pz c.ws/\n4 (g1 M) (g7 M) o nu_out c.ls k3 (c.ws.map N.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=o7 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BM;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BM (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map N.tt).Nodup:=(c3.map N.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map N.tt:=fun hm=>(az.mp s1).1 (bR _ hm);have t0:b.tt ∉ r.map N.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map N.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,f4 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=bb.mp hz';have qa:w8 M z t=AC:=Hu b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:m7 ls a.tt b.tt z=AC:=bE ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[ba,bc] at b1;exact b1.1.elim (fun h=>⟨AB,h⟩) (fun h=>⟨AC,h⟩)};let nw:N:=f8 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:f4 M q f nw:=by{have xn:shiftRight gd 5=t6 f.length:=Xx f.length;cases e<;>(simp only[nw,f8,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact bI d2 p0 | exact bY d2 p0)});have y2:∀ v,v ∈ r.map N.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have k8:(t.map N.tt).toFinset=insert a.tt (insert b.tt (r.map N.tt).toFinset):=by{ext x;simp[(c3.map N.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map N.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- k8,<- ze]};simp only[ba,AX,bc,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W N:=match s,k1 with | false,AB=>nw::r | true,AB=>nw::a::r | false,AC=>nw::b::r | true,AC=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,AB=>d1 | true,AB=>d1 - a.c | false,AC=>d1 - b.c | true,AC=>(d1 - a.c) - b.c;have m1:z ∉ r.map N.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map N.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,br,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,f4 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map N.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,br,BV,ba,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=Wq (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (Xv z2 zy) x4 s k1;have a2:q2 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bu N.tt,<- bs r1,e1,bn e0];omega};have c1:b0&&&gd=gd:=K7 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[C9 f.length d1 e2];intro l hl;have y0:=(C9 f.length b0 a2.1).mp c1 l hl;have e4:=y8 d2;have w0:=y8 p0;have xc:∀ j < f.length,31<=d9 d1 j:=fun j hj=>by{have hq:d9 d1 j+d9 nw.c j=d9 pz j+d9 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((y8 e3).2 j hj).1;omega};have hsub_le:d9 b0 l<=d9 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(p6 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(p6 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=p6 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=p6 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:c6 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d a1)=c6 d r:=by{simp[r,B7,bd]};have xf:⟨z,b0,g⟩ ∈ p7 M y gd d (k+3) t.length ls pz t a b (f9 d a) (f9 d b) (lor (lor 0 (c6 d l0)) (c6 d l1)) r a1 e:=by{unfold p7;have hpor':m7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AC:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[j5,j2,<- o0] using zw};have hfr':(if e then J0 M z t else I6 z t)=AC:=by{cases e<;>simp only[↓reduceIte,ac];exact Wv qa;exact Xe qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=Zr (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BT])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,f8] using h1};have r5:beq (land d1 gd) gd=AC:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:N)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (c6 d l0)) (c6 d l1)) (c6 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=f9 d nw|||c6 d r:=by{rw[k2,j2,be];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,k7,bh];have w2:∀ (x:N),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (f9 d nw|||c6 d r) (f9 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||z5 y (c6 d r) nw.s0 nw.a0 x.s0 x.a0) then C1 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=AC:=beq_eq.mpr c1;have i4:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||z5 y (c6 d r) nw.s0 nw.a0 x.s0 x.a0)=AC:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact Ym hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,i4,xl,Bool.or_true,CF,i7];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=AC:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have i4:beq (f9 d nw|||c6 d r) y=AC:=by{simpa[beq_eq,v3] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (c6 d r) nw.s0) y||beq (lor (c6 d r) nw.a0) y))=AC:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact Yl hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,i4,xm,CF,i7];exact t3 nu_out m b2 AB (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=AC:=beq_eq.mpr c1;simp only[r2,y1,CF,i7];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ p4 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ p4 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply Xg l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show d4 (l0.reverse++[]) l1.reverse a1=r from by simp[d4,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[ba,bc] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->n4 (g1 M) (g7 M) o nu_out z k3 (insert z m)->(∀ g:W N,(g.map N.tt).Nodup->(∀ w ∈ g,f4 M q f w)->(g.map N.tt).toFinset=insert z m->c6 d g=y)->∃ c ∈ p4 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,f4 M q f w)/\q2 m0 f (k+2) nu_out c.pz c.ws/\n4 (g1 M) (g7 M) o nu_out c.ls k3 (c.ws.map N.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=aT zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (aP M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=AC;{have zo:c6 AB t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Bb hp f0 xg;simp at zl};{exact K6 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:n4 (g1 M) (g7 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bu N.tt,<- bs j0,hs];have:=bz ({wa.tt,wb.tt}:ab ℕ) m;have:=cl wa.tt {wb.tt};simp at this;omega};exact Wy k0 (by rw[bn e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=AB) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Bb hp a0 (e1 ▸ o7 h4));exact⟨c,AB,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=AB:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=AC) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>P8 hp a0 (e1 ▸ l3));exact⟨c,AC,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:n4 (g1 M) (g7 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=o7 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bo _ hm);have t2:=q6 x1;rw[bn e0] at t2;have d0:a_tt ∈ t.map N.tt:=au.mp (hs ▸ bp _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=bb.mp hz;have z1:z=M^^^a.tt:=bc.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bu N.tt,<- bs j0,hs];have:=bz ({a.tt}:ab ℕ) m;rw[bw] at this;omega};have qa:w8 M z t=AC:=Hu b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:E1 ls a.tt z=AC:=aS ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bc.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BB zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BM};have v0:((a::r).map N.tt).Nodup:=(c3.map N.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map N.tt:=(az.mp v0).1;have r0:(r.map N.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,f4 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:N:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:f4 M q f nw:=by{subst z1;exact bJ (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map N.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have k8:(t.map N.tt).toFinset=insert a.tt (r.map N.tt).toFinset:=by{ext x;simp[(c3.map N.tt).mem_iff]};have he:v ∈ insert a.tt (r.map N.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- k8,<- hs]};simp only[ba,AX,bc,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=Ww (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map N.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map N.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,f4 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map N.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,br,BV,ba,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bu N.tt,<- bs i0,e1,bn e0];omega};have c1:b0&&&gd=gd:=K7 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[C9 f.length (pz - a.c) e2];intro l hl;have y0:=(C9 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=y8 d2;have zf:=p6 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:c6 AB g=y:=Bb hp a0 (e1 ▸ x1);have k2:lor (lor 0 (c6 AB l0)) (c6 AB a1)=c6 AB r:=by{simp[r,B7]};have xq:⟨z,b0,g⟩ ∈ J1 M y gd (k+3) t.length ls pz t a (lor 0 (c6 AB l0)) r a1:=by{unfold J1;simp only[show E1 ls a.tt (xor M a.tt)=AC from by simpa[x7,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=AC from beq_eq.mpr x2,show w8 M (xor M a.tt) t=AC from by simpa[x7,<- z1] using qa,ag,k7,bh];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:N)=nw from by simp[nw,z1],show lor (lor (lor 0 (c6 AB l0)) (c6 AB a1)) a.a0=f9 AB nw|||c6 AB r from by rw[k2,j2,be];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (f9 AB nw|||c6 AB r) y=AC from by simpa[beq_eq,v3] using q0]};{right;have r2:ble (succ t.length) (k+3)=AC:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=AC:=beq_eq.mpr c1;have i4:beq (lor (f9 AB nw|||c6 AB r) a.s0) y=AC:=a3 AB nw a r q0;simp only[r2,y1,i4,CF,i7,BW];rfl}};have zm:⟨z,b0,g⟩ ∈ t8 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ t8 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=Yr l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=AB:=n8 (by omega);exact⟨⟨z,b0,g⟩,AB,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma Hg {M a3:ℕ}{avM_fn:ℕ->ab ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=AC/\a3.testBit pq.1=AC/\M.testBit pq.2=AC/\a3.testBit pq.2=AB)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ l7 (g1 p.1) (g7 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W N),(i.map N.tt).Nodup->(∀ w ∈ i,f4 M b3 a4 w)->q2 avM_fn a4 k r.toNat pz i->n4 (g1 M) (g7 M) a3 r.toNat ls zs (i.map N.tt).toFinset->zs.length<=k->f7 M a3 (M^^^a3) (2^b3.length - 1) (j7 a4.length) k r ls pz i=AC:=by intro k;induction k with | zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=U8 e d;cases r<;>simp[f7,I8,hx]} | succ k ih =>{cases k with | zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact Bc e (o7 d) f};{exact Bc e (o7 d) f}} | succ k =>{cases k with | zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Hb e (fun w hw=>(o w hw).sub) c1 b2 (o7 d) f};{exact Hb e (fun w hw=>(o w hw).sub) c1 b2 (o7 d) f}} | succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=q6 (o7 d);rw[bs e,bu] at hc;omega};have q:∀ l < a4.length,32<=d9 pz l:=(C9 a4.length pz m.1).mp (K7 a0 e o m (o7 d) f);apply @Yu M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map N.tt=[a3];{left;simp[I8,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=Zv hp a0 e o m d f hg;unfold C2;simp only[C3];by_cases v:(!r||beq i.length (k+4))=AC;{simp only[v,i7] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (c6 AB i) (2^b3.length - 1)=AC:=beq_eq.mpr z;simp only[a1,i7,AT,bk,bq];exact⟨c,b1,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bk,ad,bq] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩;{left;exact⟨c,b1,ih AC c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih AB c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def D5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*D5 tt rest
def D6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*D6 tt rest
lemma Xm (e:ℕ)(c:W (ℕ×ℕ)):R4 (D5 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with | nil=>exact⟨by simp[D5],fun l g=>by simp at g⟩ | cons p d h =>{unfold D5;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,ce,cf];have:=h.1;omega};{cases l with | zero =>{rw[q8];simp only[AZ];have i:((if beq (land e p.1) 0 then 1 else 0)+64*D5 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,j5] using j} | succ l =>{rw[q7];have m:((if beq (land e p.1) 0 then 1 else 0)+64*D5 e d)/64=D5 e d:=by{omega};rw[m];simpa[BA] using h.2 l (cs g)}}}
lemma Xn (e:ℕ)(c:W (ℕ×ℕ)):R4 (D6 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with | nil=>exact⟨by simp[D6],fun l g=>by simp at g⟩ | cons p d h =>{unfold D6;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,ce,cf];have:=h.1;omega};{cases l with | zero =>{rw[q8];simp only[AZ];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*D6 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,j5] using j} | succ l =>{rw[q7];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*D6 e d)/64=D6 e d:=by{omega};rw[m];simpa[BA] using h.2 l (cs g)}}}
lemma R0 {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W N}(p:∀ w ∈ g,f4 M f c w)(h:g.length<=63):i3 g < 64^c.length/\∀ l < c.length,d9 (i3 g) l=j4 g l/\j4 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[i3,j4,W1],by simp[j4]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,f4 M f c x:=fun x r=>p x (bR _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=y8 m
  have j:=Aw c.length w.c (i3 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change d9 (w.c+i3 d) l=d9 w.c l+j4 d l /\
   d9 w.c l+j4 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
end
end PEqualNP.Library.Contrib.SixBySixFramework.BoundedNot
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Library.Contrib.SixBySixFramework.Unrestricted
open BoundedNot (W)
open BoundedNot renaming aa → ac, ab → ad, ac → ae, ad → af, ae → ag, af → ah, ag → ai, ah → aj, ai → ak, aj → an, ak → ao, al → ap, an → ar, ao → au, ap → aw, aq → ax, ar → ay, au → az, aw → bc, ax → bd, ay → be, az → bf, aF → bg, ba → bh, bb → bj, bc → bk, bd → bl, be → bm, bf → bn, bg → bo, bh → bp, bj → bs, bl → bt, bm → bu, bn → bv, bo → bw, bp → bx, bq → bz, br → ca, bs → cb, bt → cc, bu → cd, bv → ce, bw → cf, bx → cg, bz → ch, bL → ci, bR → cj, ca → ck, cb → cl, cc → cm, cd → cn, ce → co, cf → cp, cg → cq, ch → cr, ci → cs, cj → ct, ck → cu, cl → cw, cm → cz, cn → da, co → db, cp → dc, cq → dd, cr → de, cs → df, ct → dg, cu → dh, cv → dj, aL → o4, b7 → O, aN → hJ, U8 → T1, aT → Ni, j5 → i0, j2 → f5, x7 → t8, o3 → m3, d9 → a8, W1 → W3, q8 → n5, q7 → n4, B6 → u8, A4 → o2, Aw → Ch, p6 → m5, y5 → s4, Cl → Ed, W2 → W4, Yy → cE, Xr → Yg, Ye → aH, Yz → cG, Zc → eG, w3 → q5, If → V5, Xs → Ks, Zd → eH, Zo → fW, V4 → T5, K5 → G1, Ba → Cl, g1 → f0, g7 → g2, j8 → i9, aP → Mx, D2 → o8, G3 → q7, L5 → L9, Q2 → B0, Gw → Ko, Gx → Kp, i2 → f8, D1 → s8, Ht → Md, Q8 → M8, Ce → Dy, v4 → v6, Be → Cp, Bo → Mi, Cc → Dt, k7 → Y3, bK → iP, Bp → eI, Ze → eJ, m7 → j9, E1 → n2, bE → iJ, aS → hX, W4 → W8, f9 → c7, c6 → b5, G5 → B6, v3 → i4, B7 → k5, Q0 → l8, n6 → m6, c4 → Z, d7 → a6, m9 → i3, M2 → H5, z4 → t4, k6 → i6, C0 → x5, n1 → j3, k9 → h9, z5 → t7, d4 → a7, J7 → E8, W9 → I2, w8 → m2, I6 → E1, J0 → E3, Hu → Me, Wv → Xe, Xe → Xm, Dx → Jh, bT → mM, n7 → g8, I8 → H0, Z0 → Y7, C3 → x6, t9 → q1, u5 → q2, Ci → Eb, W6 → X6, Cw → En, D4 → y8, R8 → E7, P6 → D1, y6 → u4, y7 → u6, Gi → Ki, t7 → o3, Hr → Mb, Q5 → M0, P3 → C9, Im → Mw, U7 → F8, U5 → S7, U4 → S6, Ao → Ca, I7 → M7, h9 → f4, q4 → n3, H1 → C0, F2 → A0, N6 → I6, W8 → X8, N5 → I5, qd → q41, qc → q40, Du → Ez, Dv → Fa, Dw → Fb, X3 → Y2, n5 → k4, Fi → Jk, Fh → Jj, p5 → m4, G9 → B8, o4 → l5, E3 → z8, S7 → O8, E4 → z9, w6 → q6, C8 → y3, O3 → K7, O2 → K6, H3 → C5, H0 → B9, H2 → C4, H4 → C6, N7 → J9, H5 → C7, w7 → t1, z6 → t9, J6 → E6, aQ → hV, E0 → z6, Db → Es, Da → Er, Co → Eg, Cy → Ep, Cn → Ef, Y8 → Y6, Dk → Eu, Cm → Ee, Dj → Et, Dm → Ew, Dl → Ev, Q6 → M1, Q7 → M6, Bf → T4, R2 → N7, R5 → N9, Bz → Dl, Cd → Du, Hw → Mj, Ib → Mn, L1 → G4, L4 → G6, Cp → Ej, Cu → El, V6 → T9, X2 → Y1, C1 → v5, p7 → n1, Ie → V4, Zq → D9, Ax → Ci, V1 → F9, F9 → w3, v9 → q4, M5 → H9, Io → Nh, Y0 → I4, N1 → O2, C5 → x9, C4 → x8, X9 → Y5, X8 → Y4, cZ → yW, cY → yV, J2 → E5, D7 → x4, n8 → i5, R1 → X2, G7 → x0, f8 → e7, F6 → A6, Gz → Kr, k5 → h7, A7 → v8, x6 → r6, B8 → w4, A0 → u9, l9 → j5, l8 → j2, Rb → Nx, J3 → H7, Gm → Xr, Zu → gM, I0 → G0, i3 → g9, A8 → k9, R4 → N8, aW → iC, bH → iM, M4 → N5, aO → hQ, j4 → g5, Hv → Mh, V3 → Ct, K8 → G2, Fz → Kg, Xu → Yi, Xt → Yh, g5 → e5, j3 → g0, d6 → a9, a8 → T
open Bool renaming rec → AA, true → AB, false → AC, or_true → CA, and_true → CH
open Nat renaming land → AD, beq → AE, lor → AF, rec → AG, xor → AI, sub → AJ, succ → AK, ble → AQ, testBit_mod_two_pow → AX, testBit_div_two_pow → AY, zero_lt_succ → BF, succ_lt_succ → BG, xor_assoc → BL, testBit_shiftRight → BO, and_zero → BX, xor_self → BY, le_succ_of_le → CC, add → CF
open List renaming append_nil → AH, length_append → AL, contains_cons → AM, rec → AN, length_reverse → AO, toFinset_cons → AP, eq_nil_of_length_eq_zero → AR, map_append → AU, range → AV, reverse_nil → AZ, contains_reverse → BB, contains_append → BD, getD_cons_zero → BH, getD_cons_succ → BI, filter_sublist → BK, append_of_mem → BM, length → BN, getElem?_eq_none → BP, mem_flatMap → BQ, map_reverse → BR, filter_cons → BS, perm_middle → BT, mem_append_left → BU, mem_map_of_mem → BW, map_nil → BZ, getElem?_map → CD, contains_nil → CE, any_eq_false → CG
open Finset renaming insert_eq_of_mem → AS, disjoint_empty_right → AT, union_subset_union_right → AW, mem_image_of_mem → BA, filter_insert → BC, mem_union → BE, empty_subset → BJ, insert_erase → BV, insert_comm → CB
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
lemma al(b:Bool):(AC&&b)=AC:=Bool.false_and b
lemma br(b:Bool):(b||false)=b:=Bool.or_false b
lemma cv(x:ℕ):0|||x=x:=Nat.zero_or x
lemma cx{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cy{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma di(b:Bool):(b&&b)=b:=Bool.and_self b
open Nat (xor beq ble sub add succ)
open Nat renaming lor->oQ, land->aQ, shiftRight->rQ
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def j6:ℕ->ad α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>j6 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j6 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,j6 k (insert z av))
def k6:ℕ->ad α->ad α->Prop
 | 0,d,av=>av ⊆ d
 | u+1,d,av=>k6 u d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,k6 u (insert z d) av) \/
   (∃ a ∈ d,∃ z ∈ uop a,k6 u (insert z d) av)
def Nv (A:ad α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def t5 (s:ad α) (z:α) (s':ad α):Prop :=
 ∃ A d:ad α,Nv bop uop A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i8:W α->ad α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',t5 bop uop s z s'/\i8 zs s'
variable {bop uop goal}
lemma Ms {k n:ℕ} {av:ad α} (h:j6 bop uop goal k av) (d:k <= n) :
  j6 bop uop goal n av:=by
 induction d with
 | refl=>exact h
 | step _ ih=>exact inl ih
lemma T7 {k:ℕ} {av1 av2:ad α} (h:j6 bop uop goal k av1) (d:av1 ⊆ av2) :
  j6 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,f,z,hz,ih tail (cg z d)⟩)
  . exact inr (inr ⟨a,d ha,z,hz,ih tail (cg z d)⟩)
lemma Ce {u:ℕ} {d av1 av2:ad α}
  (h:k6 bop uop u d av1) (f:av2 ⊆ av1):k6 bop uop u d av2:=by
 induction u generalizing d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail⟩)
  . exact inr (inr ⟨a,ha,z,hz,ih tail⟩)
lemma Mg {u m:ℕ} {d av:ad α}
  (hr:k6 bop uop u d av) (hb:j6 bop uop goal m av) :
  j6 bop uop goal (u+m) d:=by
 induction u generalizing d with
 | zero=>simpa using T7 hb hr
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . exact inr (inr ⟨a,ha,z,hz,ih tail⟩)
lemma Kn {u:ℕ} {d av:ad α} (h:k6 bop uop u d av) :
 k6 bop uop (u+1) d av:=inl h
lemma Lk {u:ℕ} {d av:ad α} (h:k6 bop uop u d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (g:a≠b) (hz:z ∈ bop a b) :
  k6 bop uop (u+1) d (insert z av):=by
 induction u generalizing d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,g,z,hz,cg z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact inr (inr ⟨x,hx,w,hw,ih tail⟩)
lemma Ll {u:ℕ} {d av:ad α} (h:k6 bop uop u d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k6 bop uop (u+1) d (insert z av):=by
 induction u generalizing d with
 | zero =>
  exact inr (inr ⟨a,h ha,z,hz,cg z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact inr (inr ⟨x,hx,w,hw,ih tail⟩)
lemma Zx {u:ℕ} {g s s':ad α} {z:α}
  (hr:k6 bop uop u g s) (hs:t5 bop uop s z s') :
  k6 bop uop (u+1) g s':=by
 rcases hs with ⟨A,f,h,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cs;rcases h with ⟨a,b,i,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);exact Ce (Lk hr ha hb i hz) (cg z e)
 . have ha:a ∈ s:=d ▸ bx _ (by simp);exact Ce (Ll hr ha hz) (cg z e)
lemma Lv {k:ℕ} {av:ad α} (h:j6 bop uop goal k av) :
  ∃ zs:W α,zs.length <= k/\∃ s ⊆ av,i8 bop uop goal zs s:=by
 induction k generalizing av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with m | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,j⟩:=ih m;exact ⟨zs,CC f,s,hs,j⟩
  . obtain ⟨zs,f,t,ht,j⟩:=ih tail
    by_cases e:t ⊆ av
    . exact ⟨zs,CC f,t,e,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply e;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have g:z ∉ av:=fun hh=>e ((AS hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=cx.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) l
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z d,
       ⟨{a,b},d,inl ⟨a,b,n,rfl,hz⟩,fun hm=>g (hs hm),rfl,rfl⟩,?_⟩
      simpa[d,BV i] using j
  . obtain ⟨zs,f,t,ht,j⟩:=ih tail
    by_cases e:t ⊆ av
    . exact ⟨zs,CC f,t,e,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply e;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have g:z ∉ av:=fun hh=>e ((AS hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=cx.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) l
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z d,
       ⟨{a},d,inr ⟨a,rfl,hz⟩,fun hm=>g (hs hm),rfl,rfl⟩,?_⟩
      simpa[d,BV i] using j
lemma Xo {zs:W α} {s:ad α} (h:i8 bop uop goal zs s) :
  j6 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw[h];exact dg goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,f,i,_,d,rfl⟩,g⟩;have hb:=ih g;have e:insert z f ⊆ insert z s:=cg z (d ▸ cs);rcases i with ⟨a,b,j,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),j,z,hz,T7 hb e⟩)
  . exact inr (inr ⟨a,d ▸ bx _ (by simp),z,hz,T7 hb e⟩)
lemma u7 {zs:W α} {s:ad α} (h:i8 bop uop goal zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,i,e,rfl,rfl⟩,g⟩;have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=ch A d;rcases i with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=cw a {b};simp only[cf] at h1;simp only[bg];omega
  . simp only[cf,bg] at hu ⊢;omega
lemma Xh (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (d:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:W α} {s:ad α} (h:i8 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,g,_,rfl,rfl⟩,f⟩;obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
  . rcases g with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨a,bx _ (by simp),d a w hz hD⟩
  . exact ⟨w,bw _ hw,hD⟩
lemma Co (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i8 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,j,g,rfl,rfl⟩,f⟩;have e:z ∉ d:=fun hm=>g (bw _ hm);have ht:=u7 f;rw[bv e] at ht;have hu:=ch A d;rcases j with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=cw a {b};simp only[cf] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv e];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih f hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . simp only[cf,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def Dj (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop :=
 ∃ A d:ad ℕ,Nv bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ d/\s'=insert z d
def r3:ℕ->W ℕ->ad ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',Dj bop uop ls s z s'/\r3 z zs s'
variable {bop uop goal}
lemma A5 {ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:r3 bop uop goal ls zs s) :
  i8 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,f,_,hz,hs,hs'⟩,e⟩;exact ⟨s',⟨A,d,f,hz,hs,hs'⟩,ih e⟩
lemma bH {s0 s1 s2:ad ℕ} {z1 z2:ℕ}
  (h1:t5 bop uop s0 z1 s1) (h2:t5 bop uop s1 z2 s2)
  (t:¬ Dj bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0,t5 bop uop s' z1 s2) \/
  (z2 < z1/\∃ sm,t5 bop uop s0 z2 sm/\t5 bop uop sm z1 s2):=by
 rcases h1 with ⟨A1,r1,r,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,q,g,hs1',s⟩;have v:z1≠z2:=fun he=>g (hs1 ▸ he ▸ ci _ _)
 have m:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  t ⟨A2,r2,q,hc,g,hs1',s⟩
 have f:z1 ∉ A2:=fun hm=>m (inr (inl hm))
 have w:z2 < z1:=by
  have hle:z2 <= z1:=db (fun h=>m (inr (inr h)));omega
 have o:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ ci _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have p:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(BV o).symm;have l:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have u:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[l,f,p]
  . simpa[bh,hx] using u
 by_cases k:z2 ∈ s0
 . left;have j:z2 ∉ r1:=fun hm=>g (hs1 ▸ cy hm);have n:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ k)).resolve_right j;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,r,?_,?_,?_⟩
   . rw[hs0,d];exact AW cs
   . intro hm;exact i (hs0 ▸ (AW (d ▸ cs)) hm)
   . ext x;simp only[BE,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl n
       . exact inr h
   . rw[s,e,CB]
 . right
   refine ⟨w,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,q,k,?_,rfl⟩,
    ⟨A1,insert z2 Q,r,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[BE];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact v he
     . exact i (hs0 ▸ (AW (d ▸ cs)) hm')
   . rw[Finset.union_insert]
   . rw[s,e,CB]
def I1:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\I1 xs ys)
 | _,_=>False
lemma Xg (d:W ℕ) {xs ys:W ℕ} (h:I1 xs ys) :
  I1 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma bN:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ I1 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=AR e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[AR h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,Nat.succ.inj h,k⟩
   . exact f yt (Nat.succ.inj h) k hlex'
def n0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):W ℕ->ad ℕ->ad ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,t5 bop uop s0 z sm/\n0 bop uop zs sm s
lemma Yc {p q:W ℕ} {s0 s1 s2:ad ℕ}
  (h1:n0 bop uop p s0 s1) (h2:n0 bop uop q s1 s2) :
  n0 bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma bJ {p:W ℕ} {s0 s1 s2:ad ℕ} {z:ℕ}
  (h1:n0 bop uop p s0 s1) (h2:t5 bop uop s1 z s2) :
  n0 bop uop (p++[z]) s0 s2 :=
 Yc h1 ⟨s2,h2,rfl⟩
lemma Wz {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:n0 bop uop p s0 s1) (h2:i8 bop uop goal q s1) :
  i8 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Xx {p:W ℕ} {d s0 s:ad ℕ}
  (e:s0 ⊆ d) (h:n0 bop uop p s0 s) :
  k6 bop uop p.length d s:=by
 have h0:k6 bop uop 0 d s0:=e
 have go:∀ (p:W ℕ) (u:ℕ) (s1 s2:ad ℕ),
   k6 bop uop u d s1->n0 bop uop p s1 s2->k6 bop uop (u+p.length) d s2:=by
  intro p;induction p with
  | nil=>intro u s1 s2 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm,i,g⟩;have hr':=Zx hr i;have f:=ih (u+1) sm s2 hr' g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using f
 simpa using go p 0 s0 s h0 h
lemma Yb {t:ℕ} {z s0:ad ℕ} {e:W ℕ} (hs0:s0 ⊆ z)
  (v:∀ zs,zs.length < t->∀ s ⊆ z,¬ i8 bop uop goal zs s)
  (r:∀ ys,ys.length=t->(∃ s' ⊆ z,i8 bop uop goal ys s')->¬ I1 ys e) :
  ∀ (j:W ℕ) (h:W ℕ) (s:ad ℕ),
   h++j=e ->
   e.length=t ->
   n0 bop uop h s0 s ->
   i8 bop uop goal j s ->
   r3 bop uop goal (h.getLastD 0) j s:=by
 intro j;induction j with
 | nil=>intro h s _ _ _ zg;exact zg
 | cons z2 j ih =>
  intro h s g o l zg;rcases zg with ⟨f,w,k⟩
  have zk:Dj bop uop (h.getLastD 0) s z2 f:=by
   cases zc:h.reverse with
   | nil =>
    have hp:h=[]:=List.reverse_eq_nil_iff.mp zc;subst hp;rcases w with ⟨A,zo,zv,hz,hs,hs'⟩;exact ⟨A,zo,zv,inl rfl,hz,hs,hs'⟩
   | cons z1 prev_rev =>
    have hp:h=prev_rev.reverse++[z1]:=by
     have:=congrArg List.reverse zc;simpa using this
    have zm:h.getLastD 0=z1:=by rw[hp];simp
    rw[zm];by_contra zr
    have za:∃ d,n0 bop uop prev_rev.reverse s0 d/\t5 bop uop d z1 s:=by
     rw[hp] at l
     have go:∀ L i,n0 bop uop (L++[z1]) i s ->
       ∃ d,n0 bop uop L i d/\t5 bop uop d z1 s:=by
      intro L;induction L with
      | nil =>
       intro i hr;simp only[cr] at hr;unfold n0 at hr;rcases hr with ⟨sm,hs1,zp⟩;unfold n0 at zp;subst zp;exact ⟨i,rfl,hs1⟩
      | cons u us ihp =>
       intro i hr;change ∃ sm,t5 bop uop i u sm/\n0 bop uop (us++[z1]) sm s at hr;rcases hr with ⟨sm,zu,ze⟩;obtain ⟨d,zf,x⟩:=ihp sm ze;exact ⟨d,⟨sm,zu,zf⟩,x⟩
     exact go prev_rev.reverse s0 l
    obtain ⟨d,n,x⟩:=za;rcases bH x w zr with ⟨s',hs'sub,q⟩ | ⟨zw,sm,zi,zh⟩
    . have zj:k6 bop uop prev_rev.reverse.length z s' :=
       Ce (Xx hs0 n) hs'sub
      have p:i8 bop uop goal (z1::j) s':=⟨f,q,k⟩
      have zn:j6 bop uop goal (1+j.length) s':=by
       simpa[Nat.add_comm] using Xo p
      have zb:j6 bop uop goal (prev_rev.reverse.length+(1+j.length)) z :=
       Mg zj zn
      obtain ⟨zs',hzs'_le,s_w,zq,zd⟩:=Lv zb
      have zl:zs'.length < t:=by
       rw[<- g,hp] at o;simp only[AL,bg,List.length_nil] at o;omega
      exact v zs' zl s_w zq zd
    . let ys:=prev_rev.reverse++(z2::z1::j)
      have z0:i8 bop uop goal ys s0 :=
       Wz n ⟨sm,zi,⟨f,zh,k⟩⟩
      have y:ys.length=t:=by
       rw[<- g,hp] at o;simp only[ys,AL,bg,List.length_nil] at o ⊢;omega
      have zt:I1 ys e:=by
       have zx:e=prev_rev.reverse++(z1::z2::j):=by rw[<- g,hp];simp
       rw[zx];exact Xg prev_rev.reverse (inl zw)
      exact r ys y ⟨s0,hs0,z0⟩ zt
  have hreach':n0 bop uop (h++[z2]) s0 f:=bJ l w;have heq':(h++[z2])++j=e:=by simpa[bd] using g
  have hlast':(h++[z2]).getLastD 0=z2:=by simp
  have m:=ih (h++[z2]) f heq' o hreach' k;rw[hlast'] at m;exact ⟨f,zk,m⟩
lemma bO {k:ℕ} {g:ad ℕ} (h:j6 bop uop goal k g) :
  ∃ zs:W ℕ,zs.length <= k/\∃ s ⊆ g,r3 bop uop goal 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Lv h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t <= k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i8 bop uop goal zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  bN t (fun xs=>∃ s ⊆ g,i8 bop uop goal xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Yb hs e f zs [] s rfl d rfl n;simpa using p
end Por
section Lists
lemma f2 {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
end Lists
section BitPacked
def i7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*i7 L
def n7 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*n7 K rest
lemma D0:∀ (L x:ℕ),x < 64^L ->
  (x&&&i7 L=i7 L<->∀ l < L,32 <= a8 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[i7]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cm (by simpa[co,cp] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply au;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ap,d,AX,AX]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ap,h]
       . simp[hr]
     . apply au;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ap,d,AY,AY,<- ap,h]
   . rintro ⟨hlo,hhi⟩;apply au;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ap,d,AX,AX] at h1;simp only[hr,decide_true,ak] at h1;rw[ap];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ap,d,AY,AY] at h1;rw[hr',ap];exact h1
  rw[e];unfold i7;have hm:(32+64*i7 L) % 64=32:=by omega
  have hd:(32+64*i7 L)/64=i7 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[n5];exact h0
    | succ l=>rw[n4];exact i l (df hl)
  . intro h;exact ⟨by simpa[n5] using h 0 (BF L),
     fun l hl=>by simpa[n4] using h (l+1) (BG hl)⟩
lemma Km (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K <= 30) (h:∀ p ∈ d,1 <= p.2/\p.2 <= 19+K) :
  n7 K d < 64^d.length /\
  ∀ l < d.length,a8 (n7 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[n7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (cj _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold n7;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,co,cp];omega
  . cases l with
    | zero=>rw[n5];simp only[BH];omega
    | succ l =>
     rw[n4];have g:((32+K - p.2)+64*n7 K e)/64=n7 K e:=by omega
     rw[g];simpa[BI] using f l (df hl)
def m7:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m7 n
lemma Lp (L:ℕ):m7 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m7;rw[co,cp];omega
lemma T0 (L l:ℕ) (hl:l < L):a8 (m7 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m7
  cases l with
  | zero=>rw[n5];omega
  | succ l =>
   rw[n4];have d:(1+64*m7 L)/64=m7 L:=by omega
   rw[d];exact ih l (df hl)
lemma Wy (L:ℕ):i7 L=32*m7 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold i7 m7;rw[ih];omega
lemma Zz (L:ℕ):Nat.shiftRight (i7 L) 5=m7 L:=by
 change (i7 L)>>>5=m7 L;rw[Nat.shiftRight_eq_div_pow,Wy];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma Mf {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
end BitPacked
section MaskOps
lemma Xa {M M' f:ℕ} (z1:M'&&&M=M')
  (zc:f&&&M'≠0) (zb:f&&&M'≠M') :
  ∀ (zs:W ℕ) (s:ad ℕ) (av:ad ℕ),
   i8 (f0 M) (g2 M) f zs s ->
   (∀ w ∈ s,i9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f8 M' w=AB)).card <= zs.length /\
    j6 (f0 M') (g2 M') (f&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av y n;change s={f} at y;subst y
  have zf:f8 M' f=AC:=by
   cases h:f8 M' f
   . rfl
   . rcases (s8 M' f).mp h with h0 | h1
     . exact absurd h0 zc
     . exact absurd h1 zb
  have zg:({f}:ad ℕ).filter (fun w=>f8 M' w=AB)=∅:=by
   ext x;simp only[bj,bk,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dg _) with h0 | h1 | hm
  . exact absurd h0 zc
  . exact absurd h1 zb
  . exact hm
 | cons z zs ih =>
  intro s av y n;rcases y with ⟨s',⟨A,d,ze,zd,hs,rfl⟩,u⟩;have z2:z ∉ d:=fun hm=>zd (hs ▸ bw _ hm)
  have e:∀ w ∈ d,i9 M' av (w&&&M'):=fun w hw =>
   n w (hs ▸ bw _ hw)
  rcases ze with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have q:a ∈ s:=hs ▸ bx _ (by simp);have z0:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z0
    have g:(s.filter (fun w=>f8 M' w=AB)).card <=
      (d.filter (fun w=>f8 M' w=AB)).card +
      (if f8 M' a=AB then 1 else 0)+(if f8 M' b=AB then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=ch (({a,b}:ad ℕ).filter (fun w=>f8 M' w=AB))
      (d.filter (fun w=>f8 M' w=AB))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>f8 M' w=AB)).card <=
       (if f8 M' a=AB then 1 else 0)+(if f8 M' b=AB then 1 else 0):=by
      rw[BC,Finset.filter_singleton];split_ifs
      . exact le_trans (cw _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>f8 M' w=AB)).card =
      (d.filter (fun w=>f8 M' w=AB)).card+(if f8 M' z=AB then 1 else 0):=by
     rw[BC];split_ifs with hf
     . rw[bv (fun hm=>z2 (bj.mp hm).1)]
     . simp
    have r:f8 M' a=AB->f8 M' b=AB->f8 M' z=AB:=by
     intro j l;rw[s8] at j l ⊢;simp only[f0,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
     . rw[o8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[q7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:f8 M' a=AB\/f8 M' b=AB\/f8 M' z=AB
    . have i:i9 M' av (z&&&M'):=by
       rcases t with j | l | v
       . rcases (s8 M' a).mp j with h0 | h1
         . simp only[f0,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[o8,h0];left;simp
           . rw[q7,h0,cv];exact p
         . simp only[f0,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[o8,h1,bo,bn,cn];exact p
           . rw[q7,h1,bm,B0 (by rw[bn,cn])];right;left;rfl
       . rcases (s8 M' b).mp l with h0 | h1
         . simp only[f0,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[o8,h0];left;simp
           . rw[q7,h0,cu];exact k
         . simp only[f0,bj,bh,bk] at hz;rcases hz.1 with rfl | rfl
           . rw[o8,h1,bn,cn];exact k
           . rw[q7,h1,B0 (by rw[bn,cn])];right;left;rfl
       . rcases (s8 M' z).mp v with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,i9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:f8 M' a<;>cases l:f8 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have v:=r j l;simp only[j,l,v,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,v⟩:=t;have hfa':f8 M' a=AC:=dj.mpr j;have hfb':f8 M' b=AC:=dj.mpr l;have hfz':f8 M' z=AC:=dj.mpr v;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ko av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,i9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,i9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (ci _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cy hm))
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have za:z=M^^^a:=(bk.mp (bj.mp hz).1)
    have o:f8 M' z=f8 M' a:=by
     rw[za,Bool.eq_iff_iff,s8,s8,L9 z1];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BL] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BL] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>f8 M' w=AB)).card <=
      (d.filter (fun w=>f8 M' w=AB)).card+(if f8 M' a=AB then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=ch (if f8 M' a=AB then {a} else ∅)
      (d.filter (fun w=>f8 M' w=AB))
     split_ifs at hu ⊢<;>simp only[cf,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>f8 M' w=AB)).card =
      (d.filter (fun w=>f8 M' w=AB)).card+(if f8 M' a=AB then 1 else 0):=by
     rw[BC,o];split_ifs with hf
     . rw[bv (fun hm=>z2 (bj.mp hm).1)]
     . simp
    by_cases j:f8 M' a=AB
    . have i:i9 M' av (z&&&M'):=by
       rcases (s8 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,i9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hb'⟩
    . rcases Kp z1 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,i9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hb'⟩
      . have hinv':∀ w ∈ insert z d,i9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (ci _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cy hm))
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def A3:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*A3 l
lemma Dk (l:W ac) (i:ℕ):(A3 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[A3]
 | cons b l ih =>
  cases i with
  | zero=>simp only[A3,Nat.testBit_zero,BH];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BI,<- ih i];congr 1;simp only[A3];cases b
   . simp
   . simp;omega
def r9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=A3 (d.map fun pq=>w.testBit pq.1)
def r8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=A3 (d.map fun pq=>w.testBit pq.2)
lemma o9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r9 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[r9,Dk,Md]
lemma s9 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r8 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[r8,Dk,Md]
lemma iH (d:W (ℕ×ℕ)) (a b:ℕ):r9 d (a&&&b)=r9 d a&&&r9 d b:=by
 apply au;intro r;rw[ap,o9,o9,o9];split_ifs<;>simp
lemma iR (d:W (ℕ×ℕ)) (a b:ℕ):r9 d (a|||b)=r9 d a|||r9 d b:=by
 apply au;intro r;rw[ar,o9,o9,o9];split_ifs<;>simp
lemma iF (d:W (ℕ×ℕ)) (a b:ℕ):r8 d (a&&&b)=r8 d a&&&r8 d b:=by
 apply au;intro r;rw[ap,s9,s9,s9];split_ifs<;>simp
lemma iQ (d:W (ℕ×ℕ)) (a b:ℕ):r8 d (a|||b)=r8 d a|||r8 d b:=by
 apply au;intro r;rw[ar,s9,s9,s9];split_ifs<;>simp
lemma iI {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  r9 d (M^^^a)=(2^d.length - 1)^^^r9 d a:=by
 apply au;intro r;rw[ax,aw,o9,o9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (ce hr)]
 . simp[hr]
lemma iG {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  r8 d (M^^^a)=(2^d.length - 1)^^^r8 d a:=by
 apply au;intro r;rw[ax,aw,s9,s9]
 by_cases hr:r < d.length
 . simp[hr,hM _ (ce hr)]
 . simp[hr]
end Encoding
abbrev E := BoundedNot.N
abbrev f1 := BoundedNot.j1
abbrev X := BoundedNot.b8
section FastEval
def A4 (n:ℕ) (f:ℕ->ac):ac:=f n
lemma Ey (n:ℕ) (f:ℕ->ac):A4 n f=f n:=rfl
def j7 (x y:ac):ac:=AA (motive:=fun _=>ac) y AB x
lemma y0 (x y:ac):j7 x y=(x||y):=by cases x<;>rfl
lemma g4 (x y:ac):AA (motive:=fun _=>ac) y AB x=(x||y):=by cases x<;>rfl
lemma L0 {w:E}{c:W E}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=AB):(g0 c).testBit r=AB:=by induction c with | nil=>cases e | cons x tl f =>{simp only[g0,f5,ar,af];rcases bc.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Lw {w:E}{e:W E}(d:w ∈ e):w.tt<=g0 e :=
 Dt (fun _ c=>L0 d c)
lemma bE {x:ℕ}{w:E}{f:W E}(e:w ∈ f):oQ x w.tt<=oQ x (g0 f) :=
 Dt fun r h=>by
  simp only[f5,ar,af] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (L0 e d)
lemma bF {a b:E}{g:W E}(d:a ∈ g)(c:b ∈ g):oQ a.tt b.tt<=g0 g :=
 Dt fun r h=>by
  simp only[f5,ar,af] at h
  rcases h with f | e
  . exact L0 d f
  . exact L0 c e
lemma U6 (c d:W E):e5 (c++d)=e5 c|||e5 d:=by induction c with | nil=>simp[e5] | cons w tl e=>simp[e5,e,bl]
lemma Df (d c:W E):a9 (d++c)=(e5 d&&&e5 c)|||a9 d|||a9 c:=by induction d with | nil=>simp[e5,a9] | cons w e f=>simp only[ck,a9,e5,U6,f];apply au;intro r;simp only[ar,ap];cases w.s1.testBit r<;>cases (e5 e).testBit r<;>cases (e5 c).testBit r<;>cases (a9 e).testBit r<;>cases (a9 c).testBit r<;>rfl
lemma Dc (l:W E):e5 l.reverse=e5 l:=by induction l with | nil=>rfl | cons w tl c=>rw[be,U6,c];simp[e5,bm]
lemma s5 (c:W E):e5 c=a6 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||e5 d=oQ w.s1 (a6 d);rw[e];rfl
lemma Mm (l:W E):a9 l.reverse=a9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[be,Df,Dc,c];simp only[e5,a9,cu,BX];rw[bo,bm]
lemma Dd (c:W E)(r:ℕ):(e5 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[e5] | cons w tl d=>simp[e5,d]
lemma L4 (i:W E)(r:ℕ):(a9 i).testBit r=AC->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=AB->t.s1.testBit r=AB->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[a9,ar,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases bc.mp l with rfl | d<;>rcases bc.mp j with rfl | c;{rfl};{exfalso;have m:(e5 q).testBit r=AB:=by{rw[Dd,bz];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(e5 q).testBit r=AB:=by{rw[Dd,bz];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
lemma y6 (c:W E):∀ s d k,t4 c s d k=k (s|||e5 c) (d|||(s&&&e5 c)|||a9 c):=by induction c with | nil=>intro s d k;simp[t4,e5,a9] | cons w e f =>{intro s d k;change t4 e (oQ s w.s1) (oQ d (aQ s w.s1)) k=_;rw[f];congr 1;{simp only[e5,f5,bl]};{simp only[e5,a9,f5,i0];apply au;intro r;simp only[ar,ap];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (e5 e).testBit r<;>cases (a9 e).testBit r<;>rfl}}
def j4 (d:ℕ):W E->ℕ | []=>0 | w::tl=>x5 d w|||j4 d tl
lemma Lu (c:ℕ)(d e:W E):j4 c (d++e)=j4 c d|||j4 c e:=by induction d with | nil=>simp[j4] | cons w tl f=>simp[j4,f,bl]
lemma aI (c:ℕ)(l:W E):j4 c l.reverse=j4 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[be,Lu,d];simp[j4,bm]
lemma bI (c:ℕ)(d:W E)(r:ℕ):(j4 c d).testBit r=d.any (fun w=>(x5 c w).testBit r):=by induction d with | nil=>simp[j4] | cons w tl e=>simp[j4,e]
lemma De (c:ℕ)(e:W E):∀ d k,j3 c e d k=(e.all (i6 c)&&k (d|||j4 c e)):=by induction e with | nil=>intro d k;simp[j3,j4] | cons w f g =>{intro d k;change AA (motive:=fun _=>ac) (AA AC (j3 c f (oQ d w.s0) k) (beq (aQ c w.a0) 0)) (AA (j3 c f (oQ d w.a0) k) (j3 c f (oQ d w.s1) k) (beq (aQ c w.a0) 0)) (beq (aQ c w.s0) 0)=_;simp only[m3,g,all_cons,i6,x5,j4,f5,bl];cases beq (aQ c w.s0) 0<;>cases beq (aQ c w.a0) 0<;>simp}
lemma G9 (c:ℕ)(d:W E):h9 c d=(d.all (i6 (c^^^a9 d))&&beq (j4 (c^^^a9 d) d) c):=by unfold h9;rw[y6,De];simp
def v7 (d e:ℕ) (ws:W E):ac :=
 AN (motive:=fun _=>ac) AC
  (fun a t _=>AN (motive:=fun _=>ac)
   (j7 (AE a.tt d) (AE a.tt e))
   (fun b t2 _=>AN (motive:=fun _=>ac)
    (j7 (AE (AD a.tt b.tt) d) (AE (AF a.tt b.tt) d))
    (fun _ _ _=>AC) t2)
   t)
  ws
def x7 (f d e:ℕ) (ws:W E):ac :=
 AN (motive:=fun _=>ac) AC
  (fun a t _=>AN (motive:=fun _=>ac)
   (j7 (AE a.tt d) (AE a.tt e))
   (fun b t2 _=>AN (motive:=fun _=>ac)
    (A4 (AD a.tt b.tt) fun ab =>
     A4 (AF a.tt b.tt) fun aob =>
      j7 (AE a.tt d)
      (j7 (AE b.tt d)
      (j7 (AE ab d)
      (j7 (AE aob d)
      (j7 (AE ab e)
      (j7 (AE aob e)
       (A4 (AI f a.tt) fun na =>
       A4 (AI f b.tt) fun nb =>
        j7 (AE (AD na b.tt) d)
        (j7 (AE (AF na b.tt) d)
        (j7 (AE (AD a.tt nb) d)
           (AE (AF a.tt nb) d))))))))))
    (fun c t3 _=>AN (motive:=fun _=>ac)
     (A4 (AD a.tt b.tt) fun ab =>
      A4 (AF a.tt b.tt) fun aob =>
       j7 (AE a.tt d)
       (j7 (AE b.tt d)
       (j7 (AE c.tt d)
       (j7 (AE (AD ab c.tt) d)
       (j7 (AE (AF aob c.tt) d)
       (j7 (AE (AF ab c.tt) d)
       (j7 (AE (AD aob c.tt) d)
       (j7 (AE (AF (AD a.tt c.tt) b.tt) d)
       (j7 (AE (AD (AF a.tt c.tt) b.tt) d)
       (j7 (AE (AF (AD b.tt c.tt) a.tt) d)
         (AE (AD (AF b.tt c.tt) a.tt) d)))))))))))
     (fun _ _ _=>AC) t3)
    t2)
   t)
  ws
lemma Lq (c:W E):Eb (T c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::Eb (T d)=w::d;rw[e]
lemma gN (d:W E):∀ c k,
  X6 d (a6 c) (Z c) (a9 c) (g0 c) (T c) k =
  k (a6 (d.reverse++c)) (Z (d.reverse++c)) (a9 (d.reverse++c)) (g0 (d.reverse++c)) (T (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:oQ (a9 c) (aQ w.s1 (a6 c))=a9 (w::c):=by
   rw[<- s5];change a9 c|||(w.s1&&&e5 c)=(w.s1&&&e5 c)|||a9 c;exact bm _ _
  change X6 e (a6 (w::c)) (Z (w::c)) (oQ (a9 c) (aQ w.s1 (a6 c))) (g0 (w::c)) (T (w::c)) k=_;rw[g,f];simp only[be,bd,List.singleton_append]
lemma H1 (ws:W E) (k:ℕ->ℕ->ℕ->ℕ->X->ac) :
  En ws k=k (a6 ws) (Z ws) (a9 ws) (g0 ws) (T ws):=by
 unfold En;rw[mM];simp only[AH];change X6 ws.reverse (a6 []) (Z []) (a9 []) (g0 []) (T []) k=_;rw[gN];simp only[List.reverse_reverse,AH]
lemma Ly (z:ℕ) (d:W E):∀ c k,
  y8 z d (a6 c) (Z c) (a9 c) (g0 c) (T c) k =
  (!(d.map BoundedNot.N.tt).contains z&&k (a6 (d.reverse++c)) (Z (d.reverse++c)) (a9 (d.reverse++c)) (g0 (d.reverse++c)) (T (d.reverse++c))):=by
 induction d with
 | nil=>intro _ _;simp[y8]
 | cons w e f =>
  intro c k
  have g:oQ (a9 c) (aQ w.s1 (a6 c))=a9 (w::c):=by
   rw[<- s5];change a9 c|||(w.s1&&&e5 c)=(w.s1&&&e5 c)|||a9 c;exact bm _ _
  change AA (motive:=fun _=>ac)
   (y8 z e (a6 (w::c)) (Z (w::c)) (oQ (a9 c) (aQ w.s1 (a6 c))) (g0 (w::c)) (T (w::c)) k)
   AC (beq z w.tt)=_
  rw[g,f];simp only[be,bd,List.singleton_append,ca,AM];have hq:beq z w.tt=(z==w.tt):=rfl;rw[hq];cases z==w.tt<;>simp
lemma N4 (z:ℕ) (c:W E):E7 z (T c)=(c.map BoundedNot.N.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d ih =>
  change AA (motive:=fun _=>ac) AC (AA (E7 z (T d)) AB (beq z x.tt)) (beq (aQ z (oQ x.tt (g0 d))) z)=_;rw[ih,ca,AM]
  cases hq:beq (aQ z (oQ x.tt (g0 d))) z
  . dsimp only;cases hm:(List.map BoundedNot.N.tt (x::d)).contains z
    . simp only[ca,AM] at hm;exact hm.symm
    . exfalso;obtain ⟨w,hw,rfl⟩:=ay.mp (bu.mp hm)
      have hb:aQ w.tt (oQ x.tt (g0 d))=w.tt:=au fun r=>by
       rw[i0,ap];cases e:w.tt.testBit r
       . simp
       . have h1:=L0 (c:=x::d) hw e;simp only[g0,f5] at h1 ⊢;rw[ak];exact h1
      rw[beq_eq.mpr hb] at hq;cases hq
  . have f:beq z x.tt=(z==x.tt):=rfl;simp only[f];cases z==x.tt<;>simp
lemma K9 (z:ℕ) (f g e:W E) (k:ℕ->ℕ->ℕ->ℕ->X->ac) :
  D1 z f g (T e) k =
  (!((f.map BoundedNot.N.tt).contains z||(g.map BoundedNot.N.tt).contains z) &&
   k (a6 (a7 f g e)) (Z (a7 f g e)) (a9 (a7 f g e)) (g0 (a7 f g e)) (T (a7 f g e))):=by
 have h1:∀ s1 s0 d q sl,
   s1=a6 e->s0=Z e->d=a9 e->q=g0 e->sl=T e ->
   (y8 z g s1 s0 d q sl fun s1' s0' d' q' sl1=>y8 z f s1' s0' d' q' sl1 k) =
   (!((f.map BoundedNot.N.tt).contains z||(g.map BoundedNot.N.tt).contains z) &&
    k (a6 (a7 f g e)) (Z (a7 f g e)) (a9 (a7 f g e)) (g0 (a7 f g e)) (T (a7 f g e))):=by
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Ly];simp only[Ly,a7]
  cases (f.map BoundedNot.N.tt).contains z<;>cases (g.map BoundedNot.N.tt).contains z<;>simp
 unfold D1;cases e with
 | nil=>exact h1 0 0 0 0 .nil rfl rfl rfl rfl rfl
 | cons w tl =>
  dsimp only[T]
  have gd:oQ (a9 tl) (aQ w.s1 (a6 tl))=a9 (w::tl):=by
   rw[<- s5];change a9 tl|||(w.s1&&&e5 tl)=(w.s1&&&e5 tl)|||a9 tl;exact bm _ _
  exact h1 (oQ w.s1 (a6 tl)) (oQ w.s0 (Z tl)) (oQ (a9 tl) (aQ w.s1 (a6 tl))) (oQ w.tt (g0 tl)) (T (w::tl)) rfl rfl gd rfl rfl
lemma L3 (z:ℕ) {ws e f d:W E} {a b:E}
  (h:ws=e.reverse++a::(f.reverse++b::d)) (k:ℕ->ℕ->ℕ->ℕ->X->ac) :
  u4 z a b e f (T d) k =
  (E1 z ws&&k (a6 (a7 e f d)) (Z (a7 e f d)) (a9 (a7 e f d)) (g0 (a7 e f d)) (T (a7 e f d))):=by
 unfold u4 E1;rw[N4,K9,I2,Ki z h]
 cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (e.map BoundedNot.N.tt).contains z<;>cases (f.map BoundedNot.N.tt).contains z<;>cases (d.map BoundedNot.N.tt).contains z<;>simp
lemma L5 (g z:ℕ) {ws e f d:W E} {a b:E}
  (h:ws=e.reverse++a::(f.reverse++b::d)) (k:ℕ->ℕ->ℕ->ℕ->X->ac) :
  u6 g z a b e f (T d) k =
  (E3 g z ws&&k (a6 (a7 e f d)) (Z (a7 e f d)) (a9 (a7 e f d)) (g0 (a7 e f d)) (T (a7 e f d))):=by
 unfold u6 E3;rw[N4,K9,I2,Ki z h]
 cases beq z g<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (e.map BoundedNot.N.tt).contains z<;>cases (f.map BoundedNot.N.tt).contains z<;>cases (d.map BoundedNot.N.tt).contains z<;>simp
lemma Kj (d:ℕ) (ws:W E) (h:a9 ws=d):h9 d ws=beq (a6 ws) d:=by
 rw[G9,h,BY];have ha:ws.all (i6 0)=AB:=bt.mpr fun w _=>by simp[i6]
 have hv:∀ l:W E,j4 0 l=a6 l:=fun l=>by
  induction l with
  | nil=>rfl
  | cons w tl ih=>simp only[j4,x5,i0,Nat.zero_and,Nat.beq_refl,↓reduceIte,ih];rfl
 rw[ha,hv ws];simp
lemma bM (d:ℕ) (ws:W E) :
  M0 d (T ws)=h9 d ws:=by
 cases ws with
 | nil=>unfold M0 T;rw[G9];simp[j4]
 | cons w tl =>
  unfold M0;dsimp only[T]
  have hd:oQ (a9 tl) (aQ w.s1 (a6 tl))=a9 (w::tl):=by
   rw[<- s5];change a9 tl|||(w.s1&&&e5 tl)=(w.s1&&&e5 tl)|||a9 tl;exact bm _ _
  rw[hd];cases hq:beq (a9 (w::tl)) d
  . change o3 (xor d (a9 (w::tl))) (T (w::tl)) 0 (fun e=>beq e d)=_;rw[Mb,Lq,De,G9];simp
  . exact (Kj d (w::tl) (beq_eq.mp hq)).symm
lemma s6 (w:E) (tl:W E):oQ (a9 tl) (aQ w.s1 (a6 tl))=a9 (w::tl):=by
 rw[<- s5];change a9 tl|||(w.s1&&&e5 tl)=(w.s1&&&e5 tl)|||a9 tl;exact bm _ _
lemma Ml (h g:ℕ) (e f d:W E) (c0:ℕ) :
  (j3 h e c0 fun c1=>j3 h f c1 fun c2=>o3 h (T d) c2 fun c3=>beq c3 g) =
  ((a7 e f d).all (i6 h)&&beq (c0|||j4 h (a7 e f d)) g):=by
 simp only[a7,Mb,Lq,De,all_append,all_reverse,Lu,aI,bl,Bool.and_assoc]
lemma T2 (d s3 d3:ℕ) (ws:W E) (go:ℕ->ac) (hs:s3=a6 ws) (hd:d3=a9 ws)
  (hg:∀ h,h=d^^^a9 ws->go h=(ws.all (i6 h)&&beq (j4 h ws) d)) :
  AA (go (xor d d3)) (beq s3 d) (beq d3 d)=h9 d ws:=by
 subst hs hd;cases hq:beq (a9 ws) d
 . rw[G9,t8,hg _ rfl]
 . exact (Kj d ws (beq_eq.mp hq)).symm
lemma Cc (i:ℕ) (f:E) (e g d:W E) :
  C9 i f.s0 f.s1 f.a0 e g (T d)=h9 i (f::a7 e g d):=by
 let goF (h:ℕ):ac :=
  let go c0:=j3 h e c0 fun c1=>j3 h g c1 fun c2=>o3 h (T d) c2 fun c3=>beq c3 i
  AA (AA AC (go f.s0) (beq (aQ h f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (aQ h f.a0) 0)) (beq (aQ h f.s0) 0)
 have k:∀ h,h=i^^^a9 (f::a7 e g d)->goF h=((f::a7 e g d).all (i6 h)&&beq (j4 h (f::a7 e g d)) i):=fun h _=>by
  dsimp only[goF];simp only[Ml,Mw,i6,x5,all_cons,j4]
  by_cases hs0:h&&&f.s0=0<;>by_cases ha0:h&&&f.a0=0<;>simp[hs0,ha0]
 have j:∀ ps pd,ps=e5 d->pd=a9 d ->
   (((f.s1|||ps)|||e5 e)|||e5 g)=a6 (f::a7 e g d) /\
   (((pd|||(f.s1&&&ps))|||((f.s1|||ps)&&&e5 e)|||a9 e)|||(((f.s1|||ps)|||e5 e)&&&e5 g)|||a9 g)=a9 (f::a7 e g d):=by
  rintro _ _ rfl rfl;rw[<- s5];simp only[a7,a9,e5,Df,U6,Mm,Dc];constructor
  . apply au;intro r;simp only[ar];cases f.s1.testBit r<;>cases (e5 e).testBit r<;>cases (e5 g).testBit r<;>cases (e5 d).testBit r<;>rfl
  . apply au;intro r;simp only[ar,ap];cases f.s1.testBit r<;>cases (e5 e).testBit r<;>cases (a9 e).testBit r<;>cases (e5 g).testBit r<;>cases (a9 g).testBit r<;>cases (e5 d).testBit r<;>cases (a9 d).testBit r<;>rfl
 unfold C9;cases d with
 | nil=>dsimp only[T];rw[y6,y6];have ⟨a,b⟩:=j 0 0 rfl rfl;exact T2 i _ _ (f::a7 e g []) goF (by simpa[cu] using a) (by simpa[cu,BX,cv] using b) k
 | cons w tl=>dsimp only[T];rw[y6,y6];have hp:oQ w.s1 (a6 tl)=e5 (w::tl):=(s5 (w::tl)).symm;have ⟨a,b⟩:=j _ _ hp (s6 w tl);exact T2 i _ _ (f::a7 e g (w::tl)) goF a b k
lemma Cd (i:ℕ) (f c:E) (e g d:W E) :
  F8 i f.s0 f.s1 f.a0 c e g (T d)=h9 i (f::c::a7 e g d):=by
 let goF (h:ℕ):ac :=
  let go c0:=AA
   (AA AC (j3 h e (oQ c0 c.s0) fun c1=>j3 h g c1 fun c2=>o3 h (T d) c2 fun c3=>beq c3 i) (beq (aQ h c.a0) 0))
   (AA (j3 h e (oQ c0 c.a0) fun c1=>j3 h g c1 fun c2=>o3 h (T d) c2 fun c3=>beq c3 i)
    (j3 h e (oQ c0 c.s1) fun c1=>j3 h g c1 fun c2=>o3 h (T d) c2 fun c3=>beq c3 i) (beq (aQ h c.a0) 0))
   (beq (aQ h c.s0) 0)
  AA (AA AC (go f.s0) (beq (aQ h f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (aQ h f.a0) 0)) (beq (aQ h f.s0) 0)
 have k:∀ h,h=i^^^a9 (f::c::a7 e g d)->goF h=((f::c::a7 e g d).all (i6 h)&&beq (j4 h (f::c::a7 e g d)) i):=fun h _=>by
  dsimp only[goF];simp only[Ml,Mw,i6,x5,all_cons,j4]
  by_cases hs0:h&&&f.s0=0<;>by_cases ha0:h&&&f.a0=0<;>by_cases cs0:h&&&c.s0=0<;>by_cases ca0:h&&&c.a0=0<;>simp[hs0,ha0,cs0,ca0,bl]
 have j:∀ ps pd,ps=e5 d->pd=a9 d ->
   ((((f.s1|||c.s1)|||ps)|||e5 e)|||e5 g)=a6 (f::c::a7 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&ps))|||(((f.s1|||c.s1)|||ps)&&&e5 e)|||a9 e)|||((((f.s1|||c.s1)|||ps)|||e5 e)&&&e5 g)|||a9 g)=a9 (f::c::a7 e g d):=by
  rintro _ _ rfl rfl;rw[<- s5];simp only[a7,a9,e5,Df,U6,Mm,Dc];constructor
  . apply au;intro r;simp only[ar];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (e5 e).testBit r<;>cases (e5 g).testBit r<;>cases (e5 d).testBit r<;>rfl
  . apply au;intro r;simp only[ar,ap];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (e5 e).testBit r<;>cases (a9 e).testBit r<;>cases (e5 g).testBit r<;>cases (a9 g).testBit r<;>cases (e5 d).testBit r<;>cases (a9 d).testBit r<;>rfl
 unfold F8;cases d with
 | nil=>dsimp only[T];rw[y6,y6];have ⟨a,b⟩:=j 0 0 rfl rfl;exact T2 i _ _ (f::c::a7 e g []) goF (by simpa[f5,cu] using a) (by simpa[f5,i0,cu,BX,cv] using b) k
 | cons w tl=>dsimp only[T];rw[y6,y6];have hp:oQ w.s1 (a6 tl)=e5 (w::tl):=(s5 (w::tl)).symm;have ⟨a,b⟩:=j _ _ hp (s6 w tl);exact T2 i _ _ (f::c::a7 e g (w::tl)) goF a b k
lemma iL (d:ℕ) (k2:ℕ->ℕ->ac) (k3:ac) (v1 v2:ℕ) (ws:W E) :
  S7 d k2 k3 v1 v2 (T ws)=match ws.filter (fun w=>!i6 d w) with | []=>k2 v1 v2 | _::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA k3 (S7 d k2 k3 v1 v2 (T tl)) (beq (aQ d w.a0) 0)) (S7 d k2 k3 v1 v2 (T tl)) (beq (aQ d w.s0) 0)=_;have hc:(!i6 d w)=!(beq (aQ d w.s0) 0||beq (aQ d w.a0) 0):=rfl;rw[BS,ih,hc];cases beq (aQ d w.s0) 0<;>cases beq (aQ d w.a0) 0<;>simp
lemma iK (e:ℕ) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (v1:ℕ) (ws:W E) :
  S6 e k1 k2 k3 v1 (T ws)=match ws.filter (fun w=>!i6 e w) with | []=>k1 v1 | [d]=>k2 v1 d.tt | _::_::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA (S7 e k2 k3 v1 w.tt (T tl)) (S6 e k1 k2 k3 v1 (T tl)) (beq (aQ e w.a0) 0)) (S6 e k1 k2 k3 v1 (T tl)) (beq (aQ e w.s0) 0)=_;have hc:(!i6 e w)=!(beq (aQ e w.s0) 0||beq (aQ e w.a0) 0):=rfl;rw[BS,ih,iL,hc];cases beq (aQ e w.s0) 0<;>cases beq (aQ e w.a0) 0<;>simp
  cases tl.filter (fun w=>!i6 e w)<;>rfl
lemma Nq (e:ℕ) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (ws:W E) :
  Ca e k0 k1 k2 k3 (T ws)=match ws.filter (fun w=>!i6 e w) with | []=>k0 | [d]=>k1 d.tt | [d,j]=>k2 d.tt j.tt | _::_::_::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA (S6 e k1 k2 k3 w.tt (T tl)) (Ca e k0 k1 k2 k3 (T tl)) (beq (aQ e w.a0) 0)) (Ca e k0 k1 k2 k3 (T tl)) (beq (aQ e w.s0) 0)=_;have hc:(!i6 e w)=!(beq (aQ e w.s0) 0||beq (aQ e w.a0) 0):=rfl;rw[BS,ih,iK,hc];cases beq (aQ e w.s0) 0<;>cases beq (aQ e w.a0) 0<;>simp
  cases tl.filter (fun w=>!i6 e w) with
  | nil=>rfl
  | cons a l1=>cases l1<;>rfl
lemma Cy (d:ℕ) {ws:W E} (h:ws.length=1):M7 d (T ws)=g8 d ws:=by
 cases ws with
 | nil=>simp at h
 | cons a tl=>cases tl with | nil=>rfl | cons _ _=>simp at h
def E4 (f d e:ℕ) (sl:X):ac :=
 BoundedNot.b8.rec (motive:=fun _=>ac) AC
  (fun a _ _ _ _ t _ =>
   BoundedNot.b8.rec (motive:=fun _=>ac)
    (AA (beq a.tt e) AB (beq a.tt d))
    (fun b _ _ _ _ t2 _ =>
     BoundedNot.b8.rec (motive:=fun _=>ac)
      (let ab:=aQ a.tt b.tt;let aob:=oQ a.tt b.tt
       AA (AA (AA (AA (AA (AA
        (let na:=xor f a.tt;let nbw:=xor f b.tt
        AA (AA (AA (beq (oQ a.tt nbw) d) AB (beq (aQ a.tt nbw) d))
         AB (beq (oQ na b.tt) d)) AB (beq (aQ na b.tt) d))
        AB (beq aob e)) AB (beq ab e))
        AB (beq aob d)) AB (beq ab d)) AB (beq b.tt d)) AB (beq a.tt d))
      (fun c _ _ _ _ t3 _ =>
       BoundedNot.b8.rec (motive:=fun _=>ac)
        (let ab:=aQ a.tt b.tt;let aob:=oQ a.tt b.tt
         AA (AA (AA (AA (AA (AA (AA (AA (AA (AA
          (beq (aQ (oQ b.tt c.tt) a.tt) d) AB (beq (oQ (aQ b.tt c.tt) a.tt) d))
          AB (beq (aQ (oQ a.tt c.tt) b.tt) d)) AB (beq (oQ (aQ a.tt c.tt) b.tt) d))
          AB (beq (aQ aob c.tt) d)) AB (beq (oQ ab c.tt) d))
          AB (beq (oQ aob c.tt) d)) AB (beq (aQ ab c.tt) d))
          AB (beq c.tt d)) AB (beq b.tt d)) AB (beq a.tt d))
        (fun _ _ _ _ _ _ _=>AC) t3)
      t2)
    t) sl
lemma T8 (f d e:ℕ) (ws:W E) :
  E4 f d e (T ws)=x7 f d e ws:=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>rfl
  | cons b t2 =>
   cases t2 with
   | nil =>
    simp only[E4,x7,T,A4,j7,g4,i0,f5,t8]
   | cons c t3 =>
    cases t3 with
    | nil =>
     simp only[E4,x7,T,A4,j7,g4,i0,f5,t8]
    | cons _ _=>rfl
def U0 (g h d ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac)
  (a:E) (m:W E) (j i:ℕ) (f:X):ac :=
 let tt:=xor g a.tt
 AA AC
  (let e:=sub pz a.c
   AA AC
    (AA AC
     (AA AC
      (AA AC
       (AA AC
        (AA AC
         (D1 tt m [] f fun s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) AC (fun tt _ =>
          AG (motive:=fun _=>ac) AC (fun k _ =>
          AG (motive:=fun _=>ac) AC (fun l _ =>
           let nw:E:=⟨tt,k,l,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
           AG (motive:=fun _=>ac) AC
            (fun e _=>kX tt e (oQ a.a0 s0) (.cons nw s1 s0 dup (oQ tt q) slr))
            (add e 1))
          (add (xor h a.hi) 1)) (add (xor h a.lo) 1)) (add tt 1))
         (AA AB AC (E7 tt f)))
        (AA AB AC (beq tt a.tt)))
       (AA AB AC (beq tt g)))
      (AA AB AC (beq tt 0)))
     (beq (aQ e d) d))
    (n2 ls a.tt tt))
  (beq (oQ (oQ j i) a.a0) h)
def U1 (j i f kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac) (sl:X) (d:W E) (e6:ℕ):ac :=
 BoundedNot.b8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AC)
  (fun a _ g _ _ h ih e d =>
   AA (ih (a::e) (oQ d a.s0))
    (AA (ih (a::e) (oQ d a.s0)) AB (U0 j i f ls pz kX a e d g h))
    (beq (oQ kQ a.s1) i))
  sl d e6
def W9 (e f d kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac) (sl:X):ac :=
 U1 e f d kQ ls pz kX sl [] 0
def U2 (i e d kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->X->ac)
  (a:E) (m:W E) (l j:ℕ) (g:X):ac :=
 let tt:=xor i a.tt
 AA AC
  (let f:=sub pz a.c
   AA AC
    (let mkU (k:E->ℕ->ℕ->ℕ->ℕ->X->ac):ac :=
     AA AC
      (AA AC
       (AA AC
        (AA AC
         (D1 tt m [] g fun s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) AC (fun tt _ =>
          AG (motive:=fun _=>ac) AC (fun n _ =>
          AG (motive:=fun _=>ac) AC (fun o _ =>
           k ⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩ s1 s0 dup q slr)
          (add (xor e a.hi) 1)) (add (xor e a.lo) 1)) (add tt 1))
         (AA AB AC (E7 tt g)))
        (AA AB AC (beq tt a.tt)))
       (AA AB AC (beq tt i)))
      (AA AB AC (beq tt 0))
    AA
     (AA AC
      (let h:=sub f a.c
       AA AC
        (mkU fun nw s1 s0 dup q slr =>
         let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
         AG (motive:=fun _=>ac) AC
          (fun h _=>kX nw.tt h e (.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)))
          (add h 1))
        (beq (aQ h d) d))
      (beq (oQ kQ a.a0) e))
     AB
     (let lY:=oQ l j
      AA AC
       (AA AC
        (AA AC
         (mkU fun nw s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) AC
           (fun f _=>kY nw.tt f (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
           (add f 1))
         (C9 e a.a0 a.s1 a.s0 m [] g))
        (AA (beq (oQ lY a.s0) e) AB (beq (oQ lY a.a0) e)))
       (beq (oQ lY a.s1) e)))
    (beq (aQ f d) d))
  (n2 ls a.tt tt)
def U3 (j k e kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->X->ac) (sl:X) (g:W E) (U:ℕ):ac :=
 BoundedNot.b8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AC)
  (fun a f _ _ _ i ih h d =>
   AA (ih (a::h) (oQ d a.s1)) AB
    (U2 j k e kQ ls pz kX kY a h d f i))
  sl g U
def X0 (e f d kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->X->ac) (sl:X):ac :=
 U3 e f d kQ ls pz kX kY sl [] 0
def U4 (i h d sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->X->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->X->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->X->ac)
  (a:E) (l:W E) (k j:ℕ) (g:X):ac :=
 let tt:=xor i a.tt
 AA AC
  (let f:=sub pz a.c
   AA AC
    (AA AC
     (AA AC
      (AA AC
       (AA AC
        (D1 tt l [] g fun s1 s0 dup q slr =>
         AG (motive:=fun _=>ac) AC (fun tt _ =>
         AG (motive:=fun _=>ac) AC (fun m _ =>
         AG (motive:=fun _=>ac) AC (fun n _ =>
          let nw:E:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
          AA
           (let e:=sub f a.c
           AA AC
            (let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
             let ndup:=oQ adup (aQ nw.s1 as1)
             let nsl:=BoundedNot.b8.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)
             AG (motive:=fun _=>ac) AC (fun e _ =>
              AA
               (AA (kP tt e (succ sz) (oQ nw.s0 as0) nsl) (kZ tt e (oQ nw.s0 as0) ndup nsl) lX)
               (AA AC (kY tt e (oQ nw.s0 as0) nsl) (F8 h a.a0 a.s1 a.s0 a l [] g))
               kU) (add e 1))
            (beq (aQ e d) d))
           AB
           (AA AC
            (let ndup:=oQ dup (aQ nw.s1 s1)
            let nsl:=BoundedNot.b8.cons nw s1 s0 dup (oQ nw.tt q) slr
            AG (motive:=fun _=>ac) AC (fun f _ =>
             AA (kP tt f sz (oQ nw.s0 s0) nsl) (kZ tt f (oQ nw.s0 s0) ndup nsl) kU) (add f 1))
            (beq (oQ (oQ k j) a.s1) h)))
         (add (xor h a.hi) 1)) (add (xor h a.lo) 1)) (add tt 1))
        (AA AB AC (E7 tt g)))
       (AA AB AC (beq tt a.tt)))
      (AA AB AC (beq tt i)))
     (AA AB AC (beq tt 0)))
    (beq (aQ f d) d))
  (n2 ls a.tt tt)
def U5 (j k e sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->X->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->X->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->X->ac)
  (sl:X) (g:W E) (U:ℕ):ac :=
 BoundedNot.b8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AC)
  (fun a f _ _ _ i ih h d =>
   AA (ih (a::h) (oQ d a.s1)) AB
    (U4 j k e sz kU lX ls pz kY kZ kP a h d f i))
  sl g U
def X1 (e f d sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->X->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->X->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->X->ac)
  (sl:X):ac :=
 U5 e f d sz kU lX ls pz kY kZ kP sl [] 0
def Eq (h ls v1:ℕ) (hA hO kA kO:f4) (sl:X) (g:W E) (U:ℕ):ac :=
 BoundedNot.b8.rec (motive:=fun _=>W E->ℕ->ac) (fun _ _=>AC)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) AB
     (AA
      (AA (z6 h ls v1 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
       (E6 h ls v1 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
      (AA (l5 ls kA kO a2 f d [] e)
       (m4 ls kO a2 f d [] e) (ble a2.tt ls))
      (beq a2.tt v1)))
    AC (ble q ls))
  sl g U
def X4 (f e d kR kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac) (kY:ℕ->ℕ->ℕ->X->ac) (sl:X):ac :=
 AA
  (W9 f e d kQ ls pz kX sl)
  AB
  (AA
   (Y2 e ls (Ej e d kR pz kY) (El f e d kR pz kY) sl)
   (T9 f e d kR ls pz kX kY sl)
   (beq kQ e))
def X5 (f e d kR kQ dup ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac)
  (kY:ℕ->ℕ->ℕ->X->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->X->ac)
  (sl:X):ac :=
 let hA:=N7 d kR pz kZ
 let hO:=N9 f d kR pz kZ
 AA
  (X0 f e d kQ ls pz kX kY sl)
  AB
  (AA
   (let kA:=G4 e d kR pz AC kX kY kZ
    let kO:=G6 f e d kR pz AC kX kY kZ
    AG (motive:=fun _=>ac) AC (fun g _=>Ca g
     (q6 ls kA kO sl)
     (fun v1=>Ef e ls v1 hA hO kA kO sl)
     (fun v1 v2=>Eg e ls v1 v2 hA hO kA kO sl)
     (Y2 e ls hA hO sl)
     sl) (add (xor e dup) 1))
   (q6 ls
    (G4 e d kR pz AB kX kY kZ)
    (G6 f e d kR pz AB kX kY kZ) sl)
   (beq kQ e))
def I0 (h l d kR kT sz ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->X->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->X->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->X->ac)
  (sl:X):ac :=
 let kU:=beq (succ (succ sz)) kT
 let lX:=beq (succ (succ (succ sz))) kT
 AA
  (X1 h l d sz kU lX ls pz kY kZ kP sl)
  AB
  (q6 ls
   (fun a b j e i k g tt =>
    let f:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
    AA AC (Y1 h l d kR sz kU lX kY kZ kP AC a b j e i k g tt f (aQ a.lo b.lo) (aQ a.hi b.hi)) (beq (aQ f d) d))
   (fun a b j e i k g tt =>
    let f:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
    AA AC (Y1 h l d kR sz kU lX kY kZ kP AB a b j e i k g tt f (oQ a.lo b.lo) (oQ a.hi b.hi)) (beq (aQ f d) d))
   sl)
structure Nw where
 fTight:ℕ->ℕ->ℕ->X->ac
 fD0   :ℕ->ℕ->ℕ->X->ac
 fD1   :ℕ->ℕ->ℕ->ℕ->X->ac
 fD2   :ℕ->ℕ->ℕ->ℕ->X->ac
def f9 (e d g h f:ℕ):ℕ->Nw :=
 let kR:=rQ f 5
 AG (motive:=fun _=>Nw)
  ⟨fun _ _ _ sl=>E4 e d g sl,
   fun _ _ _ sl=>E4 e d g sl,
   fun _ _ _ _ sl=>E4 e d g sl,
   fun _ _ _ _ sl=>E4 e d g sl⟩
  (fun m ih =>
   let nk:=succ (succ m)
   let kT:=succ nk
   ⟨fun ls pz kQ sl=>AA AC (T4 e h f kR ls pz ih.fTight sl) (beq kQ h),
    fun ls pz kQ sl=>X4 e h f kR kQ ls pz ih.fTight ih.fD0 sl,
    fun ls pz kQ dup sl=>X5 e h f kR kQ dup ls pz ih.fTight ih.fD0 ih.fD1 sl,
    fun ls pz sz _ sl =>
     AA (I0 e h f kR kT sz ls pz ih.fD0 ih.fD1 ih.fD2 sl)
      AB (AA AC (M7 d sl) (beq sz 1))⟩)
def e8 (f d e h g:ℕ) (k ls pz:ℕ) (ws:W E):ac :=
 AG (motive:=fun _=>ac) (g8 d ws)
  (fun k0 _=>AG (motive:=fun _=>ac) (v7 d e ws)
   (fun k1 _=>AG (motive:=fun _=>ac) (x7 f d e ws)
    (fun m _ =>
     let r4:=f9 f d e h g (succ m)
     let sz:=Y7 ws
     let kT:=succ (succ (succ m))
     AA
      (AA AC
       (En ws fun _ kQ dup _ sl =>
        AA
         (AA
          (AA (r4.fD2 ls pz sz kQ sl) (r4.fD1 ls pz kQ dup sl) (beq (succ sz) kT))
          (r4.fD0 ls pz kQ sl) (beq sz kT))
         (r4.fTight ls pz kQ sl) (beq sz (succ kT)))
       (ble sz (succ kT)))
      AB (g8 d ws))
    k1) k0) k
def B4 (g h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W E) (a:E) (sa:ℕ) (i:W E) :
  W E->W E->ℕ->W f1
 | [],_,_=>[]
 | b::f,j,pmCut =>
  let sb:=c7 d b
  let r:=a7 i j f
  n1 g h e d kT sz ls pz ws a b sa sb pmCut r f AC ++
  n1 g h e d kT sz ls pz ws a b sa sb pmCut r f AB ++
  B4 g h e d kT sz ls pz ws a sa i f (b::j) (AF pmCut sb)
def q8 (f h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W f1
 | [],_,_=>[]
 | a::rest,g,preCut =>
  let sa:=c7 d a
  B4 f h e d kT sz ls pz ws a sa g rest [] preCut ++
  q8 f h e d kT sz ls pz ws rest (a::g) (AF preCut sa)
def v4 (g f e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W E) (a:E) (preCut:ℕ) (r k:W E):W f1 :=
 let tt:=AI g a.tt
 if !n2 ls a.tt tt then [] else
 let h:=AJ pz a.c
 if !AE (AD h e) e then [] else
 if !m2 g tt ws then [] else
 let l:=AI f a.lo
 let m:=AI f a.hi
 let nw:E:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let other:=AF preCut (b5 d k)
 let i:=AF other (if d then a.s1 else a.a0)
 (if AQ sz kT &&
   ((d&&AE sz kT)||AE i f) &&
   (!(d&&AE (AK sz) kT)||(AE (AF other a.a0) f||AE (AF other a.s0) f))
  then v5 f (d&&AE sz kT) (d&&AE (AK sz) kT) tt h (nw::r) else []) ++
 (let j:=AJ h a.c
  if AQ (AK sz) kT&&AE (AD j e) e
  then v5 f (d&&AE (AK sz) kT) (d&&AE (AK (AK sz)) kT) tt j (nw::a::r) else [])
def r7 (f h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W E):W E->W E->ℕ->W f1
 | [],_,_=>[]
 | a::post,g,preCut =>
  v4 f h e d kT sz ls pz ws a preCut (g.reverse++post) post ++
  r7 f h e d kT sz ls pz ws post (a::g) (AF preCut (c7 d a))
def j1 (e f d:ℕ) (nk:ℕ) (st0:f1):W f1 :=
 let sz:=Y7 st0.ws
 let kT:=AK nk
 if AE sz (AK kT) then
  if AE (b5 AC st0.ws) f then q8 e f d AC kT sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  q8 e f d AB kT sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  r7 e f d AB kT sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma Wu (q v i:ℕ)(d:ac)(e sz ls pz:ℕ)(ws:W E)(a:E)(l:W E)(P:f1->ac):∀ j g,(B4 q v i d e sz ls pz ws a (c7 d a) l j g (oQ (b5 d l) (b5 d g))).any P=AB<->∃ o b c,j=o.reverse++b::c/\∃ t:ac,(n1 q v i d e sz ls pz ws a b (c7 d a) (c7 d b) (oQ (b5 d l) (b5 d (o++g))) (a7 l (o++g) c) c t).any P=AB:=by have z:∀ (p m:W E) (b:E),oQ (oQ (b5 d p) (b5 d m)) (c7 d b)=oQ (b5 d p) (b5 d (b::m)):=fun p m b=>by{change (b5 d p|||b5 d m)|||c7 d b=b5 d p|||(c7 d b|||b5 d m);rw[bl,bm (b5 d m) (c7 d b)]};intro j;induction j with | nil=>intro _;simp only[B4,any_nil,ae,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[B4,any_append,af,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,AC,by simpa using h1⟩};{exact⟨[],b,c,rfl,AB,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,bd] using s,t,by simpa[bd] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases w3 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[bd] using y⟩}}}
lemma F6 (p r j:ℕ)(d:ac)(i sz ls pz:ℕ)(ws:W E)(P:f1->ac):∀ l f,(q8 p r j d i sz ls pz ws l f (b5 d f)).any P=AB<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:ac,(n1 p r j d i sz ls pz ws a b (c7 d a) (c7 d b) (oQ (b5 d (m++f)) (b5 d g)) (a7 (m++f) g c) c o).any P=AB:=by have q:∀ (x:E) (v:W E),oQ (b5 d v) (c7 d x)=b5 d (x::v):=fun x v=>bm _ _;have h0:∀ f:W E,b5 d f=oQ (b5 d f) (b5 d []):=fun f=>by{change b5 d f=b5 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[q8,any_nil,ae,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[q8,any_append,af,q,ih (a::f)];rw[h0 f,Wu];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,bd] using congrArg (a::·) e,o,by simpa[bd] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases w3 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[ct] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[bd] using t⟩}}}
lemma D3 (g d e i f m ls pz:ℕ) (ws:W E) (h:ws.length=m+3) :
  (f9 g d e i f m).fTight ls pz (Z ws) (T ws)=e8 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T8 g d e ws
 | succ m =>
  have hg:g8 d ws=AC:=by
   rw[H0];cases ws with
   | nil=>simp at h
   | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have j:ble ws.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have k:beq ws.length (succ (succ (succ (succ m))))=AB:=beq_eq.mpr (by omega);unfold e8;dsimp only;rw[H1,x6,hg,j,k]
lemma y5 (g d e i f m ls pz:ℕ) (ws:W E) (h:ws.length=m+2) :
  (f9 g d e i f m).fD0 ls pz (Z ws) (T ws)=e8 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T8 g d e ws
 | succ m =>
  have hg:g8 d ws=AC:=by
   rw[H0];cases ws with | nil=>simp at h | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have k:ble ws.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have j:beq ws.length (succ (succ (succ (succ m))))=AC:=i5 (by omega);have l:beq ws.length (succ (succ (succ m)))=AB:=beq_eq.mpr (by omega);unfold e8;dsimp only;rw[H1,x6,hg,k,j,l]
lemma D7 (g d e i f m ls pz:ℕ) (ws:W E) (h:ws.length=m+1) :
  (f9 g d e i f m).fD1 ls pz (Z ws) (a9 ws) (T ws)=e8 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T8 g d e ws
 | succ m =>
  have hg:g8 d ws=AC:=by
   rw[H0];cases ws with | nil=>simp at h | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have l:ble ws.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have k:beq ws.length (succ (succ (succ (succ m))))=AC:=i5 (by omega);have j:beq ws.length (succ (succ (succ m)))=AC:=i5 (by omega);have n:beq (succ ws.length) (succ (succ (succ m)))=AB:=beq_eq.mpr (by omega);unfold e8;dsimp only;rw[H1,x6,hg,l,k,j,n]
lemma G7 (g d e i f m ls pz:ℕ) (ws:W E) (h:ws.length<=m) :
  (f9 g d e i f m).fD2 ls pz ws.length (Z ws) (T ws)=e8 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T8 g d e ws
 | succ m =>
  have o:ble ws.length (succ (succ (succ (succ m))))=AB:=ble_eq.mpr (by omega);have l:beq ws.length (succ (succ (succ (succ m))))=AC:=i5 (by omega);have k:beq ws.length (succ (succ (succ m)))=AC:=i5 (by omega);have j:beq (succ ws.length) (succ (succ (succ m)))=AC:=i5 (by omega);unfold e8;dsimp only;rw[H1,x6,o,l,k,j];dsimp only
  by_cases h1:ws.length=1
  . have n:beq ws.length 1=AB:=beq_eq.mpr h1
    change AA (motive:=fun _=>ac) _ AB (AA (motive:=fun _=>ac) AC (M7 d (T ws)) (beq ws.length 1)) =
        AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (AA (motive:=fun _=>ac) AC (M7 d (T ws)) (beq ws.length 1))) AB (g8 d ws)
    rw[n];dsimp only;rw[Cy d h1]
    cases g8 d ws<;>rfl
  . have n:beq ws.length 1=AC:=i5 h1
    have hg:g8 d ws=AC:=by
     rw[H0];cases ws with
     | nil=>rfl
     | cons _ tl=>cases tl with | nil=>exact absurd rfl h1 | cons _ _=>simp
    rw[hg]
lemma v9 : ∀ (o:ℕ) (k2:W E) (y v:n3), let S1 p m:=oQ (a6 p) (a6 m)
  let S0 p m:=oQ (Z p) (Z m)
  let Hit a b e c d :=
   (j9 o a.tt b.tt (aQ a.tt b.tt)=AB /\
    y a b (S1 e c) (a6 d) (S0 e c) (Z d) e c (T d) (aQ a.tt b.tt)=AB) \/
   (j9 o a.tt b.tt (oQ a.tt b.tt)=AB /\
    v a b (S1 e c) (a6 d) (S0 e c) (Z d) e c (T d) (oQ a.tt b.tt)=AB)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (t1 o y v (T k2)=AB->Ex) /\
  ((k2.map BoundedNot.N.tt).Nodup->Ex->t1 o y v (T k2)=AB) := @BoundedNot.B4
lemma o7 (ls:ℕ) (hA hO:f4) (ws:W E) :
  q6 ls hA hO (T ws) =
  t1 ls (fun a b U s1 _ _ e h f tt=>hA a b U s1 e h f tt)
         (fun a b U s1 _ _ e h f tt=>hO a b U s1 e h f tt) (T ws):=by
 let fA:n3:=fun a b U s1 _ _ e h f tt=>hA a b U s1 e h f tt;let fO:n3:=fun a b U s1 _ _ e h f tt=>hO a b U s1 e h f tt
 have hF:∀ a e d m U e6,k4 hA hO a e (T d) m U=y3 fA fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[k4,y3,T] at ih ⊢;rw[ih]
 have hL:∀ a e d m U e6,Jk ls hA hO a e (T d) m U=K7 ls fA fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Jk,K7,T] at ih ⊢;rw[ih]
 have hG:∀ a e d m U e6,Jj ls hA hO a e (T d) m U=K6 ls fA fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Jj,K6,T] at ih ⊢;rw[ih]
 have n:∀ a e d m U e6,m4 ls hO a e (T d) m U=C5 ls fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[m4,C5,T] at ih ⊢;rw[ih]
 have i:∀ a e d m U e6,B8 hO a e (T d) m U=B9 fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[B8,B9,T] at ih ⊢;rw[ih]
 have o:∀ a e d m U e6,l5 ls hA hO a e (T d) m U=C4 ls fA fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[l5,C4,T] at ih ⊢;rw[ih,i]
 have l:∀ d e U e6,z8 hA hO (T d) e U=C6 fA fO (T d) e U e6:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[z8,C6,T] at ih ⊢;rw[ih,hF]
 have k:∀ d e U e6,O8 ls hA hO (T d) e U=J9 ls fA fO (T d) e U e6:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[O8,J9,T] at ih ⊢;rw[ih,hG,hL,hF]
 have j:∀ d e U e6,z9 ls hA hO (T d) e U=C7 ls fA fO (T d) e U e6:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[z9,C7,T] at ih ⊢;rw[ih,o,n]
 unfold q6 t1;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[T];cases beq a.tt ls;exact k (a::q) [] 0 0;dsimp only;rw[j q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact l ws [] 0 0
lemma O0 (ls:ℕ) (a:E) (gA1 gO1 gA2 gO2:f4) (f d m:W E) (U:ℕ)
  (h1:∀ b p s e c q t,gA1 a b p s e c q t=gA2 a b p s e c q t)
  (h2:∀ b p s e c q t,gO1 a b p s e c q t=gO2 a b p s e c q t) :
  (k4 gA1 gO1 a f (T d) m U=k4 gA2 gO2 a f (T d) m U) /\
  (m4 ls gO1 a f (T d) m U=m4 ls gO2 a f (T d) m U) /\
  (l5 ls gA1 gO1 a f (T d) m U=l5 ls gA2 gO2 a f (T d) m U):=by
 have cF:∀ d m U,k4 gA1 gO1 a f (T d) m U=k4 gA2 gO2 a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[k4,T] at ih ⊢;rw[ih,h1,h2]
 have cLN:∀ d m U,m4 ls gO1 a f (T d) m U=m4 ls gO2 a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[m4,T] at ih ⊢;rw[ih,h2]
 have cGNo:∀ d m U,B8 gO1 a f (T d) m U=B8 gO2 a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[B8,T] at ih ⊢;rw[ih,h2]
 have cGN:∀ d m U,l5 ls gA1 gO1 a f (T d) m U=l5 ls gA2 gO2 a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[l5,T] at ih ⊢;rw[ih,cGNo,h1,h2]
 exact ⟨cF d m U,cLN d m U,cGN d m U⟩
lemma G8 (e ls:ℕ) (hA hO:f4) (a:E) (f d m:W E) (U:ℕ) :
  (A0 e hA hO a a.tt a.lo a.hi f (T d) m U=k4 (h7 e AC hA) (h7 e AB hO) a f (T d) m U) /\
  (I6 e ls hO a a.tt a.lo a.hi f (T d) m U=m4 ls (h7 e AB hO) a f (T d) m U) /\
  (I5 e ls hA hO a a.tt a.lo a.hi f (T d) m U=l5 ls (h7 e AC hA) (h7 e AB hO) a f (T d) m U):=by
 have cF:∀ d m U,A0 e hA hO a a.tt a.lo a.hi f (T d) m U=k4 (h7 e AC hA) (h7 e AB hO) a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[A0,k4,T,h7] at ih ⊢;rw[ih,A6]
 have cLN:∀ d m U,I6 e ls hO a a.tt a.lo a.hi f (T d) m U=m4 ls (h7 e AB hO) a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[I6,m4,T,h7] at ih ⊢;rw[ih,A6,Kr]
 have cGNo:∀ d m U,X8 e hO a a.tt a.lo a.hi f (T d) m U=B8 (h7 e AB hO) a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[X8,B8,T,h7] at ih ⊢;rw[ih,A6]
 have cGN:∀ d m U,I5 e ls hA hO a a.tt a.lo a.hi f (T d) m U=l5 ls (h7 e AC hA) (h7 e AB hO) a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[I5,l5,T,h7] at ih ⊢;rw[ih,cGNo,A6,A6]
 exact ⟨cF d m U,cLN d m U,cGN d m U⟩
lemma W5 (e ls:ℕ) (hA hO:f4) (ws:W E) :
  Y2 e ls hA hO (T ws)=q6 ls (h7 e AC hA) (h7 e AB hO) (T ws):=by
 have j:∀ d f U,Ez e hA hO (T d) f U=z8 (h7 e AC hA) (h7 e AB hO) (T d) f U:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Ez,z8,T] at ih ⊢;rw[ih,(G8 e ls hA hO a _ g [] _).1]
 have i:∀ d f U,Fa e ls hA hO (T d) f U=O8 ls (h7 e AC hA) (h7 e AB hO) (T d) f U:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fa,O8,T] at ih ⊢;rw[ih,(G8 e ls hA hO a _ g [] _).1];rfl
 have h:∀ d f U,Fb e ls hA hO (T d) f U=z9 ls (h7 e AC hA) (h7 e AB hO) (T d) f U:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Fb,z9,T] at ih ⊢;rw[ih,(G8 e ls hA hO a _ g [] _).2.1,(G8 e ls hA hO a _ g [] _).2.2]
 unfold Y2 q6;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[T];cases beq a.tt ls;exact i (a::q) [] 0;dsimp only;rw[h q [a] a.s1,(G8 e ls hA hO a [] q [] 0).1]
 . exact j ws [] 0
lemma Cv (h ls v:ℕ) (hA hO kA kO:f4) (a:E) (f d m:W E) (U:ℕ) :
  let gA:f4:=fun x b pm s e c q t=>AA (h7 h AC hA x b pm s e c q t) (kA x b pm s e c q t) (beq b.tt v)
  let gO:f4:=fun x b pm s e c q t=>AA (h7 h AB hO x b pm s e c q t) (kO x b pm s e c q t) (beq b.tt v)
  (t9 h v hA hO kA kO a a.tt a.lo a.hi f (T d) m U=k4 gA gO a f (T d) m U) /\
  (E6 h ls v hO kO a a.tt a.lo a.hi f (T d) m U=m4 ls gO a f (T d) m U) /\
  (z6 h ls v hA hO kA kO a a.tt a.lo a.hi f (T d) m U=l5 ls gA gO a f (T d) m U):=by
 intro gA gO
 have hF:∀ d m U,t9 h v hA hO kA kO a a.tt a.lo a.hi f (T d) m U=k4 gA gO a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[t9,k4,T,gA,gO,h7] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[g4,Bool.or_assoc]
 have i:∀ d m U,z6 h ls v hA hO kA kO a a.tt a.lo a.hi f (T d) m U=l5 ls gA gO a f (T d) m U:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih =>
   intros;dsimp only[z6,l5,T,gA,gO,h7] at ih ⊢;rw[ih]
   cases ble (oQ b.tt (g0 g)) ls;cases beq b.tt v<;>cases ble b.tt ls<;>cases ble (aQ a.tt b.tt) ls<;>simp only[g4,Bool.or_assoc];rfl
 exact ⟨hF d m U,rfl,i d m U⟩
lemma Mp : ∀ (f ls v1 v2:ℕ) (hA hO kA kO:f4) (ws:W E), Eg f ls v1 v2 hA hO kA kO (T ws)=q6 ls (r6 f v1 v2 AC hA kA) (r6 f v1 v2 AB hO kO) (T ws) := @BoundedNot.Id
lemma Mo : ∀ (f ls v1:ℕ) (hA hO kA kO:f4) (ws:W E), Ef f ls v1 hA hO kA kO (T ws)=q6 ls (v8 f v1 AC hA kA) (v8 f v1 AB hO kO) (T ws) := @BoundedNot.Ic
lemma Kk (n f j kR ls pz:ℕ) (kX:ℕ->ℕ->ℕ->X->ac) (ws:W E) :
  T4 n f j kR ls pz kX (T ws) =
  t1 ls
   (fun a b _ _ k h e l i tt=>AA AC (M1 f j kR pz kX a b e l i tt) (beq (oQ (oQ k h) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) f))
   (fun a b _ _ k h e l i tt=>AA AC (M6 n f j kR pz kX a b e l i tt) (beq (oQ (oQ k h) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) f))
   (T ws):=by
 let dA:=M1 f j kR pz kX;let dO:=M6 n f j kR pz kX;let fA:n3:=fun a b _ _ k h e l i tt=>AA AC (dA a b e l i tt) (beq (oQ (oQ k h) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) f);let fO:n3:=fun a b _ _ k h e l i tt=>AA AC (dO a b e l i tt) (beq (oQ (oQ k h) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) f)
 have hF:∀ a e d m U e6,Y6 f dA dO a a.tt a.lo a.hi e (T d) m e6=y3 fA fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Y6,y3,T] at ih ⊢;rw[ih]
 have s:∀ a e d m U e6,Eu f ls dO a a.tt a.lo a.hi e (T d) m e6=C5 ls fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Eu,C5,T] at ih ⊢;rw[ih,A6,Kr]
 have o:∀ a e d m U e6,Ee f dO a a.tt a.lo a.hi e (T d) m e6=B9 fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Ee,B9,T] at ih ⊢;rw[ih,A6]
 have t:∀ a e d m U e6,Et f ls dA dO a a.tt a.lo a.hi e (T d) m e6=C4 ls fA fO a e (T d) m U e6:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Et,C4,T] at ih ⊢;rw[ih,o]
 have r:∀ d e U e6,Ev f dA dO (T d) e e6=C6 fA fO (T d) e U e6:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Ev,C6,T] at ih ⊢;rw[ih,hF]
 have p:∀ d e U e6,Ew f ls dA dO (T d) e e6=C7 ls fA fO (T d) e U e6:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Ew,C7,T] at ih ⊢;rw[ih,t,s]
 unfold T4 t1;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[T];cases beq a.tt ls;rfl;dsimp only;rw[p q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact r ws [] 0 0
lemma Lm (i j g kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac):∀ f e,
  U1 i j g kQ ls pz kX (T f) e (Z e)=AB <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   beq (oQ kQ a.s1) j=AB /\
   U0 i j g ls pz kX a (d++e) (Z (d++e)) (Z post1) (T post1)=AB:=by
 intro f;induction f with
 | nil=>intro e;simp only[U1,T,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold U1 at ih ⊢;dsimp only[T];rw[A6,g4,af,O2,ih (a::e)];constructor
  . rintro (h1 | ⟨d,a',post1,hr,hc,hh⟩)
    . obtain ⟨hc,hh⟩:=eI h1;exact ⟨[],a,tl,rfl,hc,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[be,bd] using hr,hc,by simpa[bd] using hh⟩
  . rintro ⟨d,a',post1,hr,hc,hh⟩;rcases w3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (eJ hc hh)
    . exact inr ⟨l3,a',post1,c1,hc,by simpa[bd] using hh⟩
lemma Lr (d i f ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->X->ac) {ws g e:W E} {a:E}
  (h:ws=g.reverse++a::e) :
  U0 d i f ls pz kX a g (Z g) (Z e) (T e) =
  (let tt:=xor d a.tt;let j:=sub pz a.c;let baseZ0:=oQ (oQ (Z g) (Z e)) a.a0
   let r:=g.reverse++e
   let nw:E:=⟨tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   beq baseZ0 i&&n2 ls a.tt tt&&beq (aQ j f) f&&m2 d tt ws &&
   kX tt j (Z (nw::r)) (T (nw::r))):=by
 have hc:(ws.map BoundedNot.N.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(g.map BoundedNot.N.tt).contains (xor d a.tt)||(e.map BoundedNot.N.tt).contains (xor d a.tt)):=by
  have k:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[k];rw[h];simp only[AU,BR,ca,BD,AM,BB]
  cases (xor d a.tt)==a.tt<;>cases (g.map BoundedNot.N.tt).contains (xor d a.tt)<;>cases (e.map BoundedNot.N.tt).contains (xor d a.tt)<;>rfl
 unfold U0 m2;dsimp only;rw[N4,K9,I2,hc];simp only[a7,AZ,cr,BZ,CE,br]
 cases beq (oQ (oQ (Z g) (Z e)) a.a0) i <;>
 cases n2 ls a.tt (xor d a.tt)<;>cases beq (aQ (sub pz a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (g.map BoundedNot.N.tt).contains (xor d a.tt)<;>cases (e.map BoundedNot.N.tt).contains (xor d a.tt) <;>
 simp only[al,ak,ao,an,ai,aj]
 . rfl
lemma Ln (i j g kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->X->ac):∀ f e,
  U3 i j g kQ ls pz kX kY (T f) e (a6 e)=AB <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   U2 i j g kQ ls pz kX kY a (d++e) (a6 (d++e)) (a6 post1) (T post1)=AB:=by
 intro f;induction f with
 | nil=>intro e;simp only[U3,T,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold U3 at ih ⊢;dsimp only[T];rw[g4,af,I4,ih (a::e)];constructor
  . rintro (hh | ⟨d,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[be,bd] using hr,by simpa[bd] using hh⟩
  . rintro ⟨d,a',post1,hr,hh⟩;rcases w3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,a',post1,c1,by simpa[bd] using hh⟩
lemma Ls (e g i kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->X->ac) {ws f d:W E} {a:E}
  (h:ws=f.reverse++a::d) :
  U2 e g i kQ ls pz kX kY a f (a6 f) (a6 d) (T d) =
  (let tt:=xor e a.tt;let j:=sub pz a.c;let lY:=oQ (a6 f) (a6 d)
   let r:=f.reverse++d
   let nw:E:=⟨tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   n2 ls a.tt tt&&beq (aQ j i) i&&m2 e tt ws &&
   ((beq (oQ lY a.s1) g&&(beq (oQ lY a.a0) g||beq (oQ lY a.s0) g) &&
    h9 g (nw::r)&&kY tt j (Z (nw::r)) (T (nw::r))) ||
   (beq (oQ kQ a.a0) g&&beq (aQ (sub j a.c) i) i &&
    kX tt (sub j a.c) g (T (nw::a::r))))):=by
 have hc:(ws.map BoundedNot.N.tt).contains (xor e a.tt)=(beq (xor e a.tt) a.tt||(f.map BoundedNot.N.tt).contains (xor e a.tt)||(d.map BoundedNot.N.tt).contains (xor e a.tt)):=by
  have l:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[l];rw[h];simp only[AU,BR,ca,BD,AM,BB]
  cases (xor e a.tt)==a.tt<;>cases (f.map BoundedNot.N.tt).contains (xor e a.tt)<;>cases (d.map BoundedNot.N.tt).contains (xor e a.tt)<;>rfl
 let nw0:E:=⟨xor e a.tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 have m:C9 g a.a0 a.s1 a.s0 f [] (T d)=h9 g (nw0::(f.reverse++d)):=by
  simpa[a7,nw0] using Cc g nw0 f [] d
 unfold U2 m2;dsimp only;simp only[N4,K9,I2,hc,m];simp only[a7,AZ,cr,BZ,CE,br]
 cases n2 ls a.tt (xor e a.tt)<;>cases beq (aQ (sub pz a.c) i) i <;>
 cases beq (xor e a.tt) 0<;>cases beq (xor e a.tt) e<;>cases beq (xor e a.tt) a.tt <;>
 cases (f.map BoundedNot.N.tt).contains (xor e a.tt)<;>cases (d.map BoundedNot.N.tt).contains (xor e a.tt) <;>
 simp only[al,ak,ao,an,ai,aj,g4,x0,bs,br]
 . have hs1:oQ a.s1 (a6 (f.reverse++d))=a6 (a::(f.reverse++d)):=rfl;have hs0:oQ a.s0 (Z (f.reverse++d))=Z (a::(f.reverse++d)):=rfl
   have k:oQ (a9 (f.reverse++d)) (aQ a.s1 (a6 (f.reverse++d)))=a9 (a::(f.reverse++d)):=by
    rw[<- s5];change a9 _|||(a.s1&&&e5 _)=(a.s1&&&e5 _)|||a9 _;exact bm _ _
   have hq:oQ a.tt (g0 (f.reverse++d))=g0 (a::(f.reverse++d)):=rfl;simp only[hs1,hs0,k,hq,nw0]
   cases beq (oQ (oQ (a6 f) (a6 d)) a.s1) g <;>
   cases beq (oQ (oQ (a6 f) (a6 d)) a.a0) g <;>
   cases beq (oQ (oQ (a6 f) (a6 d)) a.s0) g <;>
   cases h9 g (⟨xor e a.tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(f.reverse++d)) <;>
   cases beq (oQ kQ a.a0) g <;>
   cases beq (aQ (sub (sub pz a.c) a.c) i) i <;>
   simp only[bs,al,br,ao,CH,ak,CA]<;>rfl
lemma Lo (i j g sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->X->ac) (kZ kP:ℕ->ℕ->ℕ->ℕ->X->ac):∀ f e,
  U5 i j g sz kU lX ls pz kY kZ kP (T f) e (a6 e)=AB <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   U4 i j g sz kU lX ls pz kY kZ kP a (d++e) (a6 (d++e)) (a6 post1) (T post1)=AB:=by
 intro f;induction f with
 | nil=>intro e;simp only[U5,T,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold U5 at ih ⊢;dsimp only[T];rw[g4,af,I4,ih (a::e)];constructor
  . rintro (hh | ⟨d,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[be,bd] using hr,by simpa[bd] using hh⟩
  . rintro ⟨d,a',post1,hr,hh⟩;rcases w3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,a',post1,c1,by simpa[bd] using hh⟩
lemma Lt (e i g sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->X->ac) (kZ kP:ℕ->ℕ->ℕ->ℕ->X->ac)
  {ws f d:W E} {a:E} (h:ws=f.reverse++a::d) :
  U4 e i g sz kU lX ls pz kY kZ kP a f (a6 f) (a6 d) (T d) =
  (let tt:=xor e a.tt;let j:=sub pz a.c;let lY:=oQ (a6 f) (a6 d)
   let r:=f.reverse++d
   let nw:E:=⟨tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   n2 ls a.tt tt&&beq (aQ j g) g&&m2 e tt ws &&
   ((beq (oQ lY a.s1) i &&
    (if kU then kZ tt j (Z (nw::r)) (a9 (nw::r)) (T (nw::r))
    else kP tt j sz (Z (nw::r)) (T (nw::r)))) ||
   (beq (aQ (sub j a.c) g) g &&
    (if kU then h9 i (nw::a::r)&&kY tt (sub j a.c) (Z (nw::a::r)) (T (nw::a::r))
    else if lX then kZ tt (sub j a.c) (Z (nw::a::r)) (a9 (nw::a::r)) (T (nw::a::r))
    else kP tt (sub j a.c) (succ sz) (Z (nw::a::r)) (T (nw::a::r)))))):=by
 have hc:(ws.map BoundedNot.N.tt).contains (xor e a.tt)=(beq (xor e a.tt) a.tt||(f.map BoundedNot.N.tt).contains (xor e a.tt)||(d.map BoundedNot.N.tt).contains (xor e a.tt)):=by
  have m:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[m];rw[h];simp only[AU,BR,ca,BD,AM,BB]
  cases (xor e a.tt)==a.tt<;>cases (f.map BoundedNot.N.tt).contains (xor e a.tt)<;>cases (d.map BoundedNot.N.tt).contains (xor e a.tt)<;>rfl
 let nw0:E:=⟨xor e a.tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 have n:F8 i a.a0 a.s1 a.s0 a f [] (T d)=h9 i (nw0::a::(f.reverse++d)):=by
  simpa[a7,nw0] using Cd i nw0 a f [] d
 unfold U4 m2;dsimp only;rw[N4,K9,I2,hc,n];simp only[a7,AZ,cr,BZ,CE,br]
 cases n2 ls a.tt (xor e a.tt)<;>cases beq (aQ (sub pz a.c) g) g <;>
 cases beq (xor e a.tt) 0<;>cases beq (xor e a.tt) e<;>cases beq (xor e a.tt) a.tt <;>
 cases (f.map BoundedNot.N.tt).contains (xor e a.tt)<;>cases (d.map BoundedNot.N.tt).contains (xor e a.tt) <;>
 simp only[al,ak,ao,an,ai,aj]
 . have hs1:oQ a.s1 (a6 (f.reverse++d))=a6 (a::(f.reverse++d)):=rfl;have hs0:oQ a.s0 (Z (f.reverse++d))=Z (a::(f.reverse++d)):=rfl
   have l:oQ (a9 (f.reverse++d)) (aQ a.s1 (a6 (f.reverse++d)))=a9 (a::(f.reverse++d)):=by
    rw[<- s5];change a9 _|||(a.s1&&&e5 _)=(a.s1&&&e5 _)|||a9 _;exact bm _ _
   have k:oQ (a9 (a::(f.reverse++d))) (aQ a.s1 (a6 (a::(f.reverse++d))))=a9 (nw0::a::(f.reverse++d)):=by
    rw[<- s5];change a9 _|||(a.s1&&&e5 _)=(a.s1&&&e5 _)|||a9 _;exact bm _ _
   have hq:oQ a.tt (g0 (f.reverse++d))=g0 (a::(f.reverse++d)):=rfl;simp only[hs1,hs0,l,k,hq,g4,x0]
   cases kU<;>cases lX<;>cases beq (oQ (oQ (a6 f) (a6 d)) a.s1) i <;>
   cases beq (aQ (sub (sub pz a.c) a.c) g) g<;>simp only[al,ak,ao,↓reduceIte,ae]<;>rfl
lemma A9 (w:E) (r:W E):BoundedNot.b8.cons w (a6 r) (Z r) (a9 r) (oQ w.tt (g0 r)) (T r)=T (w::r):=rfl
lemma Mc (w x:E) (r:W E):oQ (oQ (a9 r) (aQ x.s1 (a6 r))) (aQ w.s1 (oQ x.s1 (a6 r)))=a9 (w::x::r):=by
 change oQ (oQ (a9 r) (aQ x.s1 (a6 r))) (aQ w.s1 (a6 (x::r)))=_;rw[s6,s6]
lemma cH (w a b:E) (r:W E) :
  oQ (oQ (oQ (a9 r) (aQ b.s1 (a6 r))) (aQ a.s1 (oQ b.s1 (a6 r)))) (aQ w.s1 (oQ a.s1 (oQ b.s1 (a6 r))))=a9 (w::a::b::r):=by
 change oQ (oQ (oQ (a9 r) (aQ b.s1 (a6 r))) (aQ a.s1 (a6 (b::r)))) (aQ w.s1 (a6 (a::b::r)))=_;rw[s6,s6,s6]
lemma G3 (nw x:E) (r:W E) :
  BoundedNot.b8.cons nw (oQ x.s1 (a6 r)) (oQ x.s0 (Z r)) (oQ (a9 r) (aQ x.s1 (a6 r))) (oQ nw.tt (oQ x.tt (g0 r)))
   (BoundedNot.b8.cons x (a6 r) (Z r) (a9 r) (oQ x.tt (g0 r)) (T r))=T (nw::x::r):=by simp only[T,s6];rfl
lemma Lx (nw a b:E) (r:W E) :
  BoundedNot.b8.cons nw (oQ a.s1 (oQ b.s1 (a6 r))) (oQ a.s0 (oQ b.s0 (Z r)))
   (oQ (oQ (a9 r) (aQ b.s1 (a6 r))) (aQ a.s1 (oQ b.s1 (a6 r)))) (oQ nw.tt (oQ a.tt (oQ b.tt (g0 r))))
   (BoundedNot.b8.cons a (oQ b.s1 (a6 r)) (oQ b.s0 (Z r)) (oQ (a9 r) (aQ b.s1 (a6 r))) (oQ a.tt (oQ b.tt (g0 r)))
    (BoundedNot.b8.cons b (a6 r) (Z r) (a9 r) (oQ b.tt (g0 r)) (T r)))=T (nw::a::b::r):=by
 have h1:oQ (a9 r) (aQ b.s1 (a6 r))=a9 (b::r):=s6 b r;have h2:oQ (a9 (b::r)) (aQ a.s1 (oQ b.s1 (a6 r)))=a9 (a::b::r):=s6 a (b::r);simp only[h1,h2];rfl
lemma Dn {g d e i f m ls pz sz:ℕ} {r:W E} (hl:r.length=sz) (hle:sz<=m+1) :
  AA ((f9 g d e i f m).fD2 ls pz sz (Z r) (T r))
       ((f9 g d e i f m).fD1 ls pz (Z r) (a9 r) (T r)) (beq (succ (succ sz)) (succ (succ (succ m)))) =
  e8 g d e i f (m+2) ls pz r:=by
 cases hk:beq (succ (succ sz)) (succ (succ (succ m)))
 . have:succ (succ sz)≠m+3:=fun h=>by rw[beq_eq.mpr h] at hk;cases hk
   rw[<- hl];exact G7 g d e i f m ls pz r (by omega)
 . have:=beq_eq.mp hk;exact D7 g d e i f m ls pz r (by omega)
lemma Nt (l f:ℕ) (e:ac) {ws g h d:W E} {a b:E}
  (p:ws=g.reverse++a::(h.reverse++b::d)) (k:E->ℕ->ℕ->ℕ->ℕ->X->ac) :
  (let j:=if e then oQ a.lo b.lo else aQ a.lo b.lo
   let n:=if e then oQ a.hi b.hi else aQ a.hi b.hi
   let i:=xor j n;let m:=aQ j i;let o:=xor i m
   let tt:=if e then oQ a.tt b.tt else aQ a.tt b.tt
   AA (u4 tt a b g h (T d) fun s1 s0 dup q slr=>q1 (rQ f 5) tt j n m i o a b fun nw=>k nw s1 s0 dup q slr)
    (u6 l tt a b g h (T d) fun s1 s0 dup q slr=>q2 (rQ f 5) tt j n m i o a b fun nw=>k nw s1 s0 dup q slr) e) =
  (j2 l f e a b ws &&
   k (e7 f e a b) (a6 (a7 g h d)) (Z (a7 g h d)) (a9 (a7 g h d)) (g0 (a7 g h d)) (T (a7 g h d))):=by
 cases e
 . simp only[j2,e7,q1,ae,↓reduceIte];rw[L3 _ p]
 . simp only[j2,e7,q2,↓reduceIte];rw[L5 _ _ p]
lemma Xt (ls:ℕ) (ws:W E) (y v:n3) (P:ac->E->E->W E->ac)
  (h:∀ g e a f b d,ws=e.reverse++a::(f.reverse++b::d) ->
   (if g then v else y) a b (oQ (a6 e) (a6 f)) (a6 d) (oQ (Z e) (Z f)) (Z d) e f (T d) (if g then oQ a.tt b.tt else aQ a.tt b.tt)=P g a b (a7 e f d)) :
  let Ex:=∃ e a f b d,ws=e.reverse++a::(f.reverse++b::d)/\∃ g:ac,j9 ls a.tt b.tt (if g then oQ a.tt b.tt else aQ a.tt b.tt)=AB/\P g a b (a7 e f d)=AB
  (t1 ls y v (T ws)=AB->Ex)/\((ws.map BoundedNot.N.tt).Nodup->Ex->t1 ls y v (T ws)=AB):=by
 intro Ex;have ⟨h1,h2⟩:=v9 ls ws y v;constructor
 . intro hr;obtain ⟨e,a,f,b,d,hs,hh⟩:=h1 hr;refine ⟨e,a,f,b,d,hs,?_⟩;rcases hh with ⟨hp,hy⟩ | ⟨hp,hv⟩
   . exact ⟨AC,hp,(h AC e a f b d hs).symm.trans hy⟩
   . exact ⟨AB,hp,(h AB e a f b d hs).symm.trans hv⟩
 . intro hnd ⟨e,a,f,b,d,hs,g,hp,hr⟩;apply h2 hnd;refine ⟨e,a,f,b,d,hs,?_⟩
   cases g
   . exact inl ⟨hp,(h AC e a f b d hs).trans hr⟩
   . exact inr ⟨hp,(h AB e a f b d hs).trans hr⟩
def M9 (g f h j d m pz:ℕ) (e:ac) (a b:E) (ws r:W E):ac :=
 let nw:=e7 d e a b;let i:=j5 pz e a b
 beq (oQ (Z r) nw.s0) j&&beq (aQ i d) d&&j2 g d e a b ws &&
 e8 g f h j d (m+2) nw.tt i (nw::r)
def E0 (h g i e d m pz:ℕ) (f:ac) (a b:E) (ws r:W E):ac :=
 let nw:=e7 d f a b;let j:=j5 pz f a b;let o1:=a6 r
 beq (oQ o1 nw.s1) e&&beq (aQ j d) d&&(beq (oQ o1 nw.s0) e||beq (oQ o1 nw.a0) e) &&
 h9 e (nw::r)&&j2 h d f a b ws&&e8 h g i e d (m+2) nw.tt j (nw::r)
def y7 (h e g f d m pz:ℕ) (j:ac) (a b:E) (ws r:W E):ac :=
 let nw:=e7 d j a b;let i:=j5 pz j a b;let o1:=a6 r;let b0:=oQ (Z r) nw.s0;let fr:=j2 h d j a b ws
 beq (aQ i d) d &&
 ((beq (oQ o1 nw.s1) f&&(beq (oQ o1 nw.s0) f||beq (oQ o1 nw.a0) f)&&h9 f (nw::r)&&fr&&e8 h e g f d (m+2) nw.tt i (nw::r)) ||
  (beq (oQ b0 a.s0) f&&beq (aQ (sub i a.c) d) d&&fr&&e8 h e g f d (m+2) nw.tt (sub i a.c) (nw::a::r)) ||
  (beq (oQ b0 b.s0) f&&beq (aQ (sub i b.c) d) d&&fr&&e8 h e g f d (m+2) nw.tt (sub i b.c) (nw::b::r)))
def n6 (g f h j d m pz:ℕ) (e:ac) (a b:E) (ws r:W E):ac :=
 let nw:=e7 d e a b;let i:=j5 pz e a b
 beq (oQ (a6 r) nw.s1) j&&beq (aQ i d) d&&j2 g d e a b ws &&
 e8 g f h j d (m+2) nw.tt i (nw::r)
def l9 (i f g e d m pz:ℕ) (j k:ac) (a b:E) (ws r:W E):ac :=
 let nw:=e7 d k a b;let h:=j5 pz k a b;let o1:=a6 r;let b1:=oQ o1 nw.s1;let fr:=j2 i d k a b ws
 beq (aQ h d) d &&
 ((beq b1 e&&fr&&e8 i f g e d (m+2) nw.tt h (nw::r)) ||
  (beq (oQ b1 a.s1) e&&beq (aQ (sub h a.c) d) d&&t7 e o1 nw.s0 nw.a0 a.s0 a.a0&&h9 e (nw::a::r)&&fr&&e8 i f g e d (m+2) nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (oQ b1 b.s1) e&&beq (aQ (sub h b.c) d) d&&t7 e o1 nw.s0 nw.a0 b.s0 b.a0&&h9 e (nw::b::r)&&fr&&e8 i f g e d (m+2) nw.tt (sub h b.c) (nw::b::r)) ||
  (j&&beq (aQ (sub (sub h a.c) b.c) d) d&&beq (oQ e nw.s0) e&&fr&&e8 i f g e d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)))
def X9 (g e f i d m sz pz:ℕ) (j:ac) (a b:E) (ws r:W E):ac :=
 let nw:=e7 d j a b;let h:=j5 pz j a b;let b1:=oQ (a6 r) nw.s1;let fr:=j2 g d j a b ws
 beq (aQ h d) d &&
 ((beq b1 i&&fr&&e8 g e f i d (m+2) nw.tt h (nw::r)) ||
  (beq (oQ b1 a.s1) i&&beq (aQ (sub h a.c) d) d&&fr&&e8 g e f i d (m+2) nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (oQ b1 b.s1) i&&beq (aQ (sub h b.c) d) d&&fr&&e8 g e f i d (m+2) nw.tt (sub h b.c) (nw::b::r)) ||
  (beq (aQ (sub (sub h a.c) b.c) d) d&&fr &&
   (if beq (succ (succ sz)) (succ (succ (succ m))) then h9 i (nw::a::b::r)&&e8 g e f i d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)
   else e8 g e f i d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r))))
lemma Cw {l g j h d m pz:ℕ} (e:ac) {ws i k f:W E} {a b:E}
  (hsz:ws.length=m+4) (n:ws=i.reverse++a::(k.reverse++b::f)) :
  AA AC ((if e then M6 l h d (rQ d 5) pz (f9 l g j h d m).fTight else M1 h d (rQ d 5) pz (f9 l g j h d m).fTight) a b i k (T f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (Z i) (Z k)) (Z f)) (aQ (if e then oQ a.lo b.lo else aQ a.lo b.lo) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi)))) h) =
  M9 l g j h d m pz e a b ws (a7 i k f):=by
 have hr:=H7 n;have hf:=D3 l g j h d m (e7 d e a b).tt (j5 pz e a b) (e7 d e a b::a7 i k f) (by simp;omega)
 cases e
 . simp only[M9,j2,j5,e7,M1,ae,↓reduceIte] at hf ⊢;rw[u9]
   cases h1:beq (oQ (Z (a7 i k f)) _) h;simp;cases beq (aQ _ d) d;simp
   rw[L3 _ n];dsimp only[q1,CF];have hm:Z (e7 d AC a b::a7 i k f)=h:=(bm _ _).trans (beq_eq.mp h1);simp only[e7,ae,↓reduceIte] at hm;rw[hm] at hf;rw[A9,hf];simp
 . simp only[M9,j2,j5,e7,M6,↓reduceIte] at hf ⊢;rw[u9]
   cases h1:beq (oQ (Z (a7 i k f)) _) h;simp;cases beq (aQ _ d) d;simp
   rw[L5 _ _ n];dsimp only[q2,CF];have hm:Z (e7 d AB a b::a7 i k f)=h:=(bm _ _).trans (beq_eq.mp h1);simp only[e7,↓reduceIte] at hm;rw[hm] at hf;rw[A9,hf];simp
lemma L7 {k g j l d m pz:ℕ} (e:ac) {ws h i f:W E} {a b:E}
  (hsz:ws.length=m+2) (n:ws=h.reverse++a::(i.reverse++b::f)) :
  AA AC ((if e then N9 k d (rQ d 5) pz (f9 k g j l d m).fD1 else N7 d (rQ d 5) pz (f9 k g j l d m).fD1) a b (oQ (a6 h) (a6 i)) (a6 f) h i (T f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (a6 h) (a6 i)) (a6 f)) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi))) l) =
  n6 k g j l d m pz e a b ws (a7 h i f):=by
 have hr:=H7 n;have hd:=s6 (e7 d e a b) (a7 h i f);have h0:oQ (e7 d e a b).s0 (Z (a7 h i f))=Z (e7 d e a b::a7 h i f):=rfl;have hf:=D7 k g j l d m (e7 d e a b).tt (j5 pz e a b) (e7 d e a b::a7 h i f) (by simp;omega)
 cases e
 . simp only[n6,j2,j5,e7,N7,ae,↓reduceIte] at hd h0 hf ⊢;rw[w4]
   cases beq (oQ (a6 (a7 h i f)) _) l;simp;cases beq (aQ _ d) d;simp
   rw[L3 _ n];dsimp only[q1,CF];rw[hd,h0,A9,hf];simp
 . simp only[n6,j2,j5,e7,N9,↓reduceIte] at hd h0 hf ⊢;rw[w4]
   cases beq (oQ (a6 (a7 h i f)) _) l;simp;cases beq (aQ _ d) d;simp
   rw[L5 _ _ n];dsimp only[q2,CF];rw[hd,h0,A9,hf];simp
lemma A7 {h e f g d m pz:ℕ} (i j:ac) {ws n o k:W E} {a b:E}
  (hsz:ws.length=m+2) (z0:ws=n.reverse++a::(o.reverse++b::k)) (zd:i=AB->Z ws=g) :
  (if j then G6 h g d (rQ d 5) pz i (f9 h e f g d m).fTight (f9 h e f g d m).fD0 (f9 h e f g d m).fD1
   else G4 g d (rQ d 5) pz i (f9 h e f g d m).fTight (f9 h e f g d m).fD0 (f9 h e f g d m).fD1)
   a b (oQ (a6 n) (a6 o)) (a6 k) n o (T k) (if j then oQ a.tt b.tt else aQ a.tt b.tt) =
  l9 h e f g d m pz i j a b ws (a7 n o k):=by
 have hrl:=H7 z0;set w:=e7 d j a b;set r:=a7 n o k;set l:=j5 pz j a b;have y:=Cd g w a n o k;have x:=Cd g w b n o k;have z1:=s6 w r;have za:oQ w.s0 (Z r)=Z (w::r):=rfl;have zc:oQ w.s0 (oQ a.s0 (Z r))=Z (w::a::r):=rfl;have zb:oQ w.s0 (oQ b.s0 (Z r))=Z (w::b::r):=rfl;have v:=D7 h e f g d m w.tt l (w::r) (by simp;omega);have u:=y5 h e f g d m w.tt (sub l a.c) (w::a::r) (by simp;omega);have t:=y5 h e f g d m w.tt (sub l b.c) (w::b::r) (by simp;omega);have z:=A9 w r;have q:=G3 w a r;have p:=G3 w b r;have s:=Lx w a b r
 have z2:(i&&(beq (aQ (sub (sub l a.c) b.c) d) d&&(beq (oQ g w.s0) g&&(j2 h d j a b ws&&(f9 h e f g d m).fTight w.tt (sub (sub l a.c) b.c) g (T (w::a::b::r)))))) =
   (i&&beq (aQ (sub (sub l a.c) b.c) d) d&&beq (oQ g w.s0) g&&j2 h d j a b ws&&e8 h e f g d (m+2) w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by
  cases zf:i;simp;cases ze:beq (oQ g w.s0) g;simp
  have hm:Z (w::a::b::r)=g:=by rw[i3,Ci,<- z0,zd zf];exact beq_eq.mp ze
  have hf:=D3 h e f g d m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega);rw[hm] at hf;rw[hf];ac_rfl
 cases j
 . simp only[w,r,l,l9,j2,j5,e7,G4,Dl,Mj,ae,↓reduceIte] at y x z1 za zc zb v u t z q p s z2 ⊢;rw[w4];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,g4,x0,L3 _ z0,q1,z,q,p,s,y,x,z1,za,zc,zb,v,u,t];exact Nx _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) z2
 . simp only[w,r,l,l9,j2,j5,e7,G6,Du,Mn,↓reduceIte] at y x z1 za zc zb v u t z q p s z2 ⊢;rw[w4];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,g4,x0,L5 _ _ z0,q2,z,q,p,s,y,x,z1,za,zc,zb,v,u,t];exact Nx _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) z2
lemma Cq {l g j k d m pz:ℕ} (e:ac) {ws h i f:W E} {a b:E}
  (hsz:ws.length=m+3) (q:ws=h.reverse++a::(i.reverse++b::f)) :
  AA AC ((if e then El l k d (rQ d 5) pz (f9 l g j k d m).fD0 else Ej k d (rQ d 5) pz (f9 l g j k d m).fD0) a b (oQ (a6 h) (a6 i)) (a6 f) h i (T f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (a6 h) (a6 i)) (a6 f)) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi))) k) =
  E0 l g j k d m pz e a b ws (a7 h i f):=by
 have hr:=H7 q;have p:=Cc k (e7 d e a b) h i f;have h0:oQ (e7 d e a b).s0 (Z (a7 h i f))=Z (e7 d e a b::a7 h i f):=rfl;have o:=A9 (e7 d e a b) (a7 h i f);have n:=y5 l g j k d m (e7 d e a b).tt (j5 pz e a b) (e7 d e a b::a7 h i f) (by simp;omega)
 cases e
 . simp only[E0,j2,j5,e7,Ej,ae,↓reduceIte] at p h0 o n ⊢;rw[w4,p,L3 _ q];simp only[q1,h0,o,n,g4,x0];ac_rfl
 . simp only[E0,j2,j5,e7,El,↓reduceIte] at p h0 o n ⊢;rw[w4,p,L5 _ _ q];simp only[q2,h0,o,n,g4,x0];ac_rfl
lemma Kq {f e g h d m ls pz:ℕ} {ws:W E} (hsz:ws.length=m+3) :
  let Ex:=∃ p a q b j,ws=p.reverse++a::(q.reverse++b::j)/\∃ i:ac,j9 ls a.tt b.tt (e7 d i a b).tt=AB/\y7 f e g h d m pz i a b ws (a7 p q j)=AB;
  (T9 f h d (rQ d 5) ls pz (f9 f e g h d m).fTight (f9 f e g h d m).fD0 (T ws)=AB->Ex) /\
  ((ws.map BoundedNot.N.tt).Nodup->Ex->T9 f h d (rQ d 5) ls pz (f9 f e g h d m).fTight (f9 f e g h d m).fD0 (T ws)=AB):=by
 unfold T9;apply Xt ls ws _ _ (fun i a b r=>y7 f e g h d m pz i a b ws r);intro i p a q b j z;have:=H7 z;set w:=e7 d i a b;set r:=a7 p q j;set o:=j5 pz i a b;set fr:=j2 f d i a b ws
 have z0:∀ (x:E) (px:ℕ),AA AC (AA AC (fr&&(f9 f e g h d m).fTight w.tt px h (T (w::x::r))) (beq (aQ px d) d)) (beq (oQ (oQ (Z r) w.s0) x.s0) h) =
   (beq (oQ (oQ (Z r) w.s0) x.s0) h&&beq (aQ px d) d&&fr&&e8 f e g h d (m+2) w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (oQ (oQ (Z r) w.s0) x.s0) h;simp;cases beq (aQ px d) d;simp
  have hf:=D3 f e g h d m w.tt px (w::x::r) (by simp;omega);rw[Xr hb] at hf;rw[hf];simp
 have y:=Cc h w p q j;have v:=z0 a (sub o a.c);have u:=z0 b (sub o b.c);have n:=y5 f e g h d m w.tt o (w::r) (by simp;omega);have s:=A9 w r;have l:=G3 w a r;have k:=G3 w b r;have h0:oQ w.s0 (Z r)=Z (w::r):=rfl;have t:=Nt f d i z
 cases i
 . simp only[y7,w,r,o,fr,j2,j5,e7,ae,↓reduceIte] at y v u n s l k h0 t ⊢;rw[w4,u9];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,g4,t,s,l,k];rw[h0,v,u,y,n];simp only[x0];ac_rfl
 . simp only[y7,w,r,o,fr,j2,j5,e7,↓reduceIte] at y v u n s l k h0 t ⊢;rw[w4,u9];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,g4,t,s,l,k];rw[h0,v,u,y,n];simp only[x0];ac_rfl
lemma Dm {g e f j d m sz pz:ℕ} (i:ac) {ws n o l:W E} {a b:E}
  (hsz:ws.length=sz) (hlt:succ sz < m+3) (y:ws=n.reverse++a::(o.reverse++b::l)) :
  (let e6:=j5 pz i a b;let r5:=f9 g e f j d m
   AA AC (Y1 g j d (rQ d 5) sz (beq (succ (succ sz)) (succ (succ (succ m)))) (beq (succ (succ (succ sz))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 i a b (oQ (a6 n) (a6 o)) (a6 l) n o (T l) (if i then oQ a.tt b.tt else aQ a.tt b.tt) e6 (if i then oQ a.lo b.lo else aQ a.lo b.lo) (if i then oQ a.hi b.hi else aQ a.hi b.hi)) (beq (aQ e6 d) d)) =
  X9 g e f j d m sz pz i a b ws (a7 n o l):=by
 have hrl:=H7 y;set w:=e7 d i a b;set r:=a7 n o l;set k:=j5 pz i a b;set fr:=j2 g d i a b ws;have hD:=G7 g e f j d m w.tt k (w::r) (by simp;omega);rw[(by change _=sz - 1;simp;omega:(w::r).length=sub sz 1)] at hD;have z2:=@Dn g e f j d m w.tt (sub k a.c) sz (w::a::r) (by simp;omega) (by omega);have z1:=@Dn g e f j d m w.tt (sub k b.c) sz (w::b::r) (by simp;omega) (by omega)
 have u:AA (AA ((f9 g e f j d m).fD2 w.tt (sub (sub k a.c) b.c) (succ sz) (Z (w::a::b::r)) (T (w::a::b::r))) ((f9 g e f j d m).fD1 w.tt (sub (sub k a.c) b.c) (Z (w::a::b::r)) (a9 (w::a::b::r)) (T (w::a::b::r))) (beq (succ (succ (succ sz))) (succ (succ (succ m))))) (AA AC ((f9 g e f j d m).fD0 w.tt (sub (sub k a.c) b.c) (Z (w::a::b::r)) (T (w::a::b::r))) (M0 j (T (w::a::b::r)))) (beq (succ (succ sz)) (succ (succ (succ m)))) =
   (if beq (succ (succ sz)) (succ (succ (succ m))) then h9 j (w::a::b::r)&&e8 g e f j d (m+2) w.tt (sub (sub k a.c) b.c) (w::a::b::r) else e8 g e f j d (m+2) w.tt (sub (sub k a.c) b.c) (w::a::b::r)):=by
  cases hc:beq (succ (succ sz)) (succ (succ (succ m)))
  . have:succ (succ sz)≠m+3:=fun h=>by rw[beq_eq.mpr h] at hc;cases hc
    simp only[ae,↓reduceIte];exact Dn (by simp;omega) (by omega)
  . have:=beq_eq.mp hc;simp only[↓reduceIte];rw[bM,x0,y5 g e f j d m _ _ _ (by simp;omega)]
 dsimp only[X9,Y1];rw[w4];cases beq (aQ k d) d;simp;simp only[ak,g4,Nt g d i y];have x:=A9 w r;have q:=G3 w a r;have p:=G3 w b r;have s:=Lx w a b r;have za:oQ w.s0 (Z r)=Z (w::r):=rfl;have zc:oQ w.s0 (oQ a.s0 (Z r))=Z (w::a::r):=rfl;have zb:oQ w.s0 (oQ b.s0 (Z r))=Z (w::b::r):=rfl;have v:oQ w.s0 (oQ a.s0 (oQ b.s0 (Z r)))=Z (w::a::b::r):=rfl;have z0:=Mc w a r;have z:=Mc w b r;have t:=cH w a b r;dsimp only[w,r,k,fr,e7] at hD z2 z1 u x q p s za zc zb v z0 z t ⊢;simp only[x,q,p,s,za,zc,zb,v,z0,z,t];rw[hD,z2,z1,u];simp only[x0];ac_rfl
lemma Kh {i e g l d m ls pz:ℕ} {ws j k f:W E} {a b:E} (h:ac)
  (heq4:ws.length=m+4) :
  (j9 ls a.tt b.tt (e7 d h a b).tt=AB/\M9 i e g l d m pz h a b ws (a7 j k f)=AB) <->
  (n1 i l d AC (succ (succ (succ m))) ws.length ls pz ws a b (c7 AC a) (c7 AC b) (oQ (b5 AC j) (b5 AC k)) (a7 j k f) f h).any
   (fun s=>e8 i e g l d (m+2) s.ls s.pz s.ws)=AB:=by
 rw[G0];dsimp only
 simp only[M9,ble_eq.mpr (by change ws.length - 1<=m+3;omega:sub ws.length 1<=succ (succ (succ m))),x4 (by omega:succ (succ (succ m)) < ws.length),x4 (by omega:succ (succ (succ m)) < succ ws.length),
  c7,i3,ae,↓reduceIte,al,aj,an,true_and,false_and,or_false,ah];tauto
lemma Li {i e g l d m ls pz:ℕ} {ws j k f:W E} {a b:E} (h:ac)
  (hlt2:succ ws.length < m+3) :
  (j9 ls a.tt b.tt (e7 d h a b).tt=AB/\X9 i e g l d m ws.length pz h a b ws (a7 j k f)=AB) <->
  (n1 i l d AB (succ (succ (succ m))) ws.length ls pz ws a b (c7 AB a) (c7 AB b) (oQ (b5 AB j) (b5 AB k)) (a7 j k f) f h).any
   (fun s=>e8 i e g l d (m+2) s.ls s.pz s.ws)=AB:=by
 rw[G0];dsimp only
 simp only[X9,X2 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  i5 (by omega:ws.length≠succ (succ (succ m))),i5 (by omega:succ ws.length≠succ (succ (succ m))),
  c7,H5,ae,↓reduceIte,ak,aj,an,ao,true_and,ah,af]
 cases beq (succ (succ ws.length)) (succ (succ (succ m)))<;>(simp only[ae,↓reduceIte,ah];tauto)
lemma D2 {i d e j f m pz:ℕ} {ws0f g:ac} {a b:E} {ws r:W E}
  (h:n6 i d e j f m pz g a b ws r=AB) :
  l9 i d e j f m pz ws0f g a b ws r=AB:=by
 unfold n6 at h;unfold l9;simp only[ah,af] at h ⊢;obtain ⟨⟨⟨hb,k⟩,hf⟩,he⟩:=h;exact ⟨k,inl (inl (inl ⟨⟨hb,hf⟩,he⟩))⟩
lemma Zy {i d e j f m pz:ℕ} {g:ac} {a b:E} {ws r:W E}
  (h:E0 i d e j f m pz g a b ws r=AB) :
  y7 i d e j f m pz g a b ws r=AB:=by
 unfold E0 at h;unfold y7;simp only[ah,af] at h ⊢;obtain ⟨⟨⟨⟨⟨hb,k⟩,h0⟩,hd⟩,hf⟩,he⟩:=h;exact ⟨k,inl (inl ⟨⟨⟨⟨hb,h0⟩,hd⟩,hf⟩,he⟩)⟩
lemma Da {i e g j d m pz v1:ℕ} (f:ac) {ws k l h:W E} {a b:E}
  (n:ws.length=m+2) (o:ws=k.reverse++a::(l.reverse++b::h)) :
  (let r5:=f9 i e g j d m;let lo:=rQ d 5
   v8 j v1 f (if f then N9 i d lo pz r5.fD1 else N7 d lo pz r5.fD1)
    (if f then G6 i j d lo pz AC r5.fTight r5.fD0 r5.fD1 else G4 j d lo pz AC r5.fTight r5.fD0 r5.fD1)
    a b (oQ (a6 k) (a6 l)) (a6 h) k l (T h) (if f then oQ a.tt b.tt else aQ a.tt b.tt)) =
  AA (AA (n6 i e g j d m pz f a b ws (a7 k l h))
   (l9 i e g j d m pz AC f a b ws (a7 k l h)) (beq b.tt v1))
   (l9 i e g j d m pz AC f a b ws (a7 k l h)) (beq a.tt v1):=by
 have hd:=@L7 i e g j d m pz f ws k l h a b n o;have hk:=@A7 i e g j d m pz AC f ws k l h a b n o (by simp)
 cases f
 . simp only[ae,↓reduceIte] at hd hk ⊢;dsimp only[v8,h7];rw[hd,hk]
 . simp only[↓reduceIte] at hd hk ⊢;dsimp only[v8,h7];rw[hd,hk]
lemma Db {i e g j d m pz v1 v2:ℕ} (f:ac) {ws k l h:W E} {a b:E}
  (n:ws.length=m+2) (o:ws=k.reverse++a::(l.reverse++b::h)) :
  (let r5:=f9 i e g j d m;let lo:=rQ d 5
   r6 j v1 v2 f (if f then N9 i d lo pz r5.fD1 else N7 d lo pz r5.fD1)
    (if f then G6 i j d lo pz AC r5.fTight r5.fD0 r5.fD1 else G4 j d lo pz AC r5.fTight r5.fD0 r5.fD1)
    a b (oQ (a6 k) (a6 l)) (a6 h) k l (T h) (if f then oQ a.tt b.tt else aQ a.tt b.tt)) =
  AA (AA (n6 i e g j d m pz f a b ws (a7 k l h))
   (AA (n6 i e g j d m pz f a b ws (a7 k l h)) (l9 i e g j d m pz AC f a b ws (a7 k l h)) (beq b.tt v1)) (beq a.tt v2))
   (AA (n6 i e g j d m pz f a b ws (a7 k l h)) (l9 i e g j d m pz AC f a b ws (a7 k l h)) (beq b.tt v2)) (beq a.tt v1):=by
 have hd:=@L7 i e g j d m pz f ws k l h a b n o;have hk:=@A7 i e g j d m pz AC f ws k l h a b n o (by simp)
 cases f
 . simp only[ae,↓reduceIte] at hd hk ⊢;dsimp only[r6,h7];rw[hd,hk]
 . simp only[↓reduceIte] at hd hk ⊢;dsimp only[r6,h7];rw[hd,hk]
lemma F7 (j k i:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W E) (P:f1->ac) :
  ∀ g f,(r7 j k i d kT sz ls pz ws g f (b5 d f)).any P=AB <->
  ∃ e a post1,g=e.reverse++a::post1 /\
   (v4 j k i d kT sz ls pz ws a (b5 d (e++f)) ((e++f).reverse++post1) post1).any P=AB:=by
 intro g;induction g with
 | nil=>intro f;simp only[r7,any_nil,ae,false_iff];rintro ⟨e,_,_,h,_⟩;cases e.reverse<;>simp at h
 | cons a tl ih =>
  intro f;simp only[r7,any_append,af];have hnc:oQ (b5 d f) (c7 d a)=b5 d (a::f):=by rw[i4,f5,bm]
  rw[hnc,ih (a::f)];constructor
  . rintro (h1 | ⟨e,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,by simpa using h1⟩
    . exact ⟨e++[a],a',post1,by simpa[be,bd] using hr,by simpa[bd] using hh⟩
  . rintro ⟨e,a',post1,hr,hh⟩;rcases w3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[ct] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (by simpa using hh)
    . exact inr ⟨l3,a',post1,c1,by simpa[bd] using hh⟩
lemma hY (j n p l g m:ℕ) (s0:f1) :
  e8 j n p l g (succ (succ (succ m))) s0.ls s0.pz s0.ws=AB ->
  (g8 n s0.ws||(j1 j l g (succ (succ m)) s0).any (fun q=>e8 j n p l g (succ (succ m)) q.ls q.pz q.ws))=AB:=by
 rcases s0 with ⟨ls,pz,ws⟩;intro h;unfold e8 at h;dsimp only at h;rw[H1,x6] at h;rw[af]
 cases zf:g8 n ws;swap;left;exact rfl
 right;rw[zf] at h;dsimp only at h
 cases zr:ble ws.length (succ (succ (succ (succ m))));rw[zr] at h;cases h
 rw[zr] at h;dsimp only at h;have hle4:ws.length<=m+4:=ble_eq.mp zr
 set r4:=f9 j n p l g m
 have u:∀ (d:ac) (y v:n3),
   (∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e)->j9 ls a.tt b.tt (e7 g f a b).tt=AB ->
    (if f then v else y) a b (oQ (a6 i) (a6 k)) (a6 e) (oQ (Z i) (Z k)) (Z e) i k (T e) (e7 g f a b).tt=AB ->
    (n1 j l g d (succ (succ (succ m))) ws.length ls pz ws a b (c7 d a) (c7 d b) (oQ (b5 d i) (b5 d k)) (a7 i k e) e f).any (fun s=>e8 j n p l g (m+2) s.ls s.pz s.ws)=AB) ->
   t1 ls y v (T ws)=AB ->
   (q8 j l g d (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e8 j n p l g (m+2) s.ls s.pz s.ws)=AB:=fun d y v zm zy=>by
  obtain ⟨i,a,k,b,e,hs,x1⟩:=(v9 ..).1 zy;apply (F6 ..).mpr;simp only[AH];refine ⟨i,a,k,b,e,hs,?_⟩;rcases x1 with ⟨o,hy⟩ | ⟨o,hv⟩;exact ⟨AC,zm AC a b i k e hs o hy⟩;exact ⟨AB,zm AB a b i k e hs o hv⟩
 unfold j1;dsimp only;rw[x6]
 cases h4:beq ws.length (succ (succ (succ (succ m))))
 . rw[h4] at h;simp only[ae,↓reduceIte,any_append,af];have hne4:ws.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
   have ze:ws.length<=m+3:=by omega
   cases h3:beq ws.length (succ (succ (succ m)))
   . rw[h3] at h;have hne3:ws.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
     cases h2:beq (succ ws.length) (succ (succ (succ m)))
     . rw[h2] at h;dsimp only[f9] at h;have hne2:succ ws.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
       have zj:succ ws.length < m+3:=by omega
       have zs:I0 j l g (rQ g 5) (succ (succ (succ m))) ws.length ls pz r4.fD0 r4.fD1 r4.fD2 (T ws)=AB:=by
        change AA (I0 j l g (rQ g 5) (succ (succ (succ m))) ws.length ls pz r4.fD0 r4.fD1 r4.fD2 (T ws)) AB (AA AC (M7 n (T ws)) (beq ws.length 1))=AB at h
        by_cases h1:ws.length=1;simp only[beq_eq.mpr h1,Cy n h1,zf] at h;exact h;simp only[i5 h1] at h;exact h
       unfold I0 at zs;rw[g4,af] at zs;rcases zs with hb | hu
       . left;rw[o7] at hb;exact u AB _ _ (fun f a b i k e hs o h1=>(Li f zj).mp ⟨o,by cases f<;>exact (Dm _ rfl zj hs).symm.trans h1⟩) hb
       . right;unfold X1 at hu;obtain ⟨i,a,e,hs,hh⟩:=(Lo ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
         simp only[AH] at hh;rw[Lt (h:=hs)] at hh;apply (F7 _ _ _ AB _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah,af] at hh;obtain ⟨⟨⟨o,r⟩,zg⟩,z2⟩:=hh
         unfold v4;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,V4,D9,
          ble_eq.mpr ze,ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
          i5 (by omega:ws.length≠succ (succ (succ m))),i5 (by omega:succ ws.length≠succ (succ (succ m))),
          ak,aj,an,ao]
         simp only[af,ah,and_true];rcases z2 with ⟨zi,hd⟩ | ⟨x,hk⟩
         . left;refine ⟨zi,?_⟩
           by_cases zh:succ (succ ws.length)=m+3
           . rw[beq_eq.mpr zh] at hd;simp only[↓reduceIte] at hd;rw[D7 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact hd
           . rw[i5 zh] at hd;simp only[ae,↓reduceIte] at hd;have zq:(⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(i.reverse++e)).length=ws.length:=by simp;omega
             rw[<- zq] at hd;rw[G7 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact hd
         . right;refine ⟨x,?_⟩
           by_cases zh:succ (succ ws.length)=m+3
           . rw[beq_eq.mpr zh] at hk ⊢;simp only[↓reduceIte,ah] at hk ⊢;rw[y5 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
           . rw[i5 zh] at hk ⊢;simp only[ae,↓reduceIte] at hk ⊢
             by_cases xa:succ (succ (succ ws.length))=m+3
             . rw[beq_eq.mpr xa] at hk;simp only[↓reduceIte] at hk;rw[D7 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
             . rw[i5 xa] at hk;simp only[ae,↓reduceIte] at hk;have zp:(⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e)).length=succ ws.length:=by simp;omega
               rw[<- zp] at hk;rw[G7 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
     . rw[h2] at h;have z0:ws.length=m+2:=by have:=beq_eq.mp h2;omega
       change X5 j l g (rQ g 5) (Z ws) (a9 ws) ls pz r4.fTight r4.fD0 r4.fD1 (T ws)=AB at h
       have t:∀ (ws0f:ac),(ws0f=AB->Z ws=l)->∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e) ->
         j9 ls a.tt b.tt (e7 g f a b).tt=AB->l9 j n p l g m pz ws0f f a b ws (a7 i k e)=AB ->
         (n1 j l g AB (succ (succ (succ m))) ws.length ls pz ws a b (c7 AB a) (c7 AB b) (oQ (b5 AB i) (b5 AB k)) (a7 i k e) e f).any (fun s=>e8 j n p l g (m+2) s.ls s.pz s.ws)=AB:=fun ws0f zx f a b i k e hs o hP=>by
        rw[G0];dsimp only;simp only[l9,ah,af] at hP;obtain ⟨r,z2⟩:=hP
        simp only[X2 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
         i5 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
         c7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and]
        rcases z2 with ((⟨⟨zv,hf⟩,he⟩ | ⟨⟨⟨⟨⟨zu,x⟩,zn⟩,z1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨zt,zd⟩,zn⟩,z1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨xd,zo⟩,hncab⟩,hf⟩,he⟩
        . exact ⟨o,r,hf,inl ⟨zv,he⟩⟩
        . exact ⟨o,r,hf,inr (inl ⟨x,zu,zn,z1,he⟩)⟩
        . exact ⟨o,r,hf,inr (inr (inl ⟨zd,zt,zn,z1,he⟩))⟩
        . exact ⟨o,r,hf,inr (inr (inr ⟨zo,by rwa [Ci,<- hs,zx xd],he⟩))⟩
       unfold X5 at h;rw[g4,af] at h;rcases h with hb | hu
       . left;cases z:beq (Z ws) l
         . rw[z] at hb;dsimp only[CF] at hb;rw[Nq] at hb
           cases hf:ws.filter (fun w=>!i6 (xor l (a9 ws)) w) with
           | nil =>
            rw[hf] at hb;dsimp only at hb;rw[o7] at hb;exact u AB _ _ (fun f a b i k e hs o h1=>t AC (by simp) f a b i k e hs o (by cases f<;>exact (A7 AC _ z0 hs (by simp)).symm.trans h1)) hb
           | cons u1 xc=>cases xc with
            | nil =>
             rw[hf] at hb;dsimp only at hb;rw[Mo,o7] at hb
             exact u AB _ _ (fun f a b i k e hs o h1=>t AC (by simp) f a b i k e hs o (by
              cases f<;>(have h1':=(Da _ z0 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h1'<;>first | exact D2 h1' | exact h1'))) hb
            | cons u2 xb=>cases xb with
             | nil =>
              rw[hf] at hb;dsimp only at hb;rw[Mp,o7] at hb
              exact u AB _ _ (fun f a b i k e hs o h1=>t AC (by simp) f a b i k e hs o (by
               cases f<;>(have h1':=(Db _ z0 hs).symm.trans h1;cases xh:beq a.tt u1.tt<;>cases xg:beq b.tt u2.tt<;>cases xf:beq a.tt u2.tt<;>cases xe:beq b.tt u1.tt<;>simp only[xh,xg,xf,xe] at h1'<;>first | exact D2 h1' | exact h1'))) hb
             | cons _ _ =>
              rw[hf] at hb;dsimp only at hb;rw[W5,o7] at hb;exact u AB _ _ (fun f a b i k e hs o h1=>t AC (by simp) f a b i k e hs o (D2 (by cases f<;>exact (L7 _ z0 hs).symm.trans h1))) hb
         . rw[z] at hb;rw[o7] at hb;exact u AB _ _ (fun f a b i k e hs o h1=>t AB (fun _=>beq_eq.mp z) f a b i k e hs o (by cases f<;>exact (A7 AB _ z0 hs (fun _=>beq_eq.mp z)).symm.trans h1)) hb
       . right;unfold X0 at hu;obtain ⟨i,a,e,hs,hh⟩:=(Ln ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
         simp only[AH] at hh;rw[Ls (h:=hs)] at hh;apply (F7 _ _ _ AB _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah,af] at hh;obtain ⟨⟨⟨o,r⟩,zg⟩,z2⟩:=hh
         unfold v4;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,V4,D9,
          ble_eq.mpr ze,ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
          i5 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
          ak,ai,ao]
         simp only[af,ah];rcases z2 with ⟨⟨⟨zi,zw⟩,z1⟩,hd⟩ | ⟨⟨qa,x⟩,hk⟩
         . left;rw[y5 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact ⟨⟨zi,zw⟩,z1,hd⟩
         . right
           have za:b5 AC (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e))=oQ (Z ws) a.a0:=by
            rw[hs,i4,i4,k5,l8,i3,k5,l8,i4];simp only[c7,f5];ac_rfl
           have zz:Z (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e))=l:=by
            rw[i3,za];exact beq_eq.mp qa
           have x2:=D3 j n p l g m (xor j a.tt) (sub (sub pz a.c) a.c)
            (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e)) (by simp;omega)
           rw[zz] at x2;rw[x2] at hk;exact ⟨x,by rw[za];exact qa,hk⟩
   . rw[h3] at h;have zl:=beq_eq.mp h3;change X4 j l g (rQ g 5) (Z ws) ls pz r4.fTight r4.fD0 (T ws)=AB at h;unfold X4 at h;rw[g4,af] at h;rcases h with hb | hu
     . left
       have zc:∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e) ->
         j9 ls a.tt b.tt (e7 g f a b).tt=AB->y7 j n p l g m pz f a b ws (a7 i k e)=AB ->
         (n1 j l g AB (succ (succ (succ m))) ws.length ls pz ws a b (c7 AB a) (c7 AB b) (oQ (b5 AB i) (b5 AB k)) (a7 i k e) e f).any (fun s=>e8 j n p l g (m+2) s.ls s.pz s.ws)=AB:=fun f a b i k e _ o hP=>by
        rw[G0];dsimp only;simp only[y7,ah,af] at hP;obtain ⟨r,z2⟩:=hP
        simp only[X2 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),
         beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),i5 (by omega:succ ws.length≠succ (succ (succ m))),
         c7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and]
        rcases z2 with (⟨⟨⟨⟨zi,zw⟩,z1⟩,hf⟩,he⟩ | ⟨⟨⟨zu,x⟩,hf⟩,he⟩) | ⟨⟨⟨zt,zd⟩,hf⟩,he⟩
        . exact ⟨o,r,hf,inl ⟨zi,(af ..).mpr zw,z1,he⟩⟩
        . exact ⟨o,r,hf,inr (inl ⟨x,by rw[F9,u9];exact zu,he⟩)⟩
        . exact ⟨o,r,hf,inr (inr (inl ⟨zd,by rw[F9,u9];exact zt,he⟩))⟩
       cases z:beq (Z ws) l
       . rw[z] at hb;rw[W5,o7] at hb;exact u AB _ _ (fun f a b i k e hs o h1=>zc f a b i k e hs o (Zy (by cases f<;>exact (Cq _ zl hs).symm.trans h1))) hb
       . rw[z] at hb;obtain ⟨i,a,k,b,e,hs,f,o,hP⟩:=(Kq zl).1 hb;apply (F6 ..).mpr;exact ⟨i,a,k,b,e,hs,f,by simpa using zc f a b i k e hs o hP⟩
     . right;unfold W9 at hu;obtain ⟨i,a,e,hs,_,hh⟩:=(Lm ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
       simp only[AH] at hh;rw[Lr (h:=hs)] at hh;apply (F7 _ _ _ AB _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah] at hh;obtain ⟨⟨⟨⟨zv,o⟩,r⟩,zg⟩,hd⟩:=hh
       unfold v4;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,D9,any_nil,
        ble_eq.mpr ze,x4 (by omega:succ (succ (succ m)) < succ ws.length),
        beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),i5 (by omega:succ ws.length≠succ (succ (succ m))),
        ak,al,aj,an,br]
       simp only[ah]
       have za:b5 AC (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(i.reverse++e))=oQ (oQ (Z i) (Z e)) a.a0:=by
        rw[i4,k5,l8,i3,i3];simp only[c7,f5];ac_rfl
       rw[D3 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact ⟨by rw[za];exact zv,hd⟩
 . rw[h4] at h;simp only[↓reduceIte];have zk:=beq_eq.mp h4;change AA AC (T4 j l g (rQ g 5) ls pz r4.fTight (T ws)) (beq (Z ws) l)=AB at h
   cases z:beq (Z ws) l;rw[z] at h;cases h
   rw[z] at h;dsimp only at h;rw[Kk] at h;rw[<- i3,z];simp only[↓reduceIte];exact u AC _ _ (fun f a b i k e hs o h1=>(Kh f zk).mp ⟨o,by cases f<;>exact (Cw _ zk hs).symm.trans h1⟩) h
lemma s7 (g d f i e k:ℕ) (L:W f1)
  (h1:L.all (fun s=>!g8 d s.ws)=AB)
  (h2:(L.flatMap (j1 g i e (k+2))).all
   (fun s=>!e8 g d f i e (k+2) s.ls s.pz s.ws)=AB) :
  L.all (fun s=>!e8 g d f i e (k+3) s.ls s.pz s.ws)=AB:=by
 rw[bt] at h1 h2 ⊢;intro s hs;have hg:g8 d s.ws=AC:=by simpa using h1 s hs
 rw[cl];cases h:e8 g d f i e (k+3) s.ls s.pz s.ws
 . rfl
 . exfalso;have j:=hY g d f i e k s h;rw[hg,ao,bz] at j;obtain ⟨c,hc,l⟩:=j;have:=h2 c (List.mem_flatMap.mpr ⟨s,hs,hc⟩);simp[l] at this
end FastEval
section Soundness
structure e9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:E):Prop where
 hsubw:w.tt&&&M=w.tt
 hlo:w.lo=r9 pairs w.tt
 hhi:w.hi=r8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:N8 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:N8 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m7 lanes.length^^^w.c
lemma n9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:E}
  (hw:e9 M e d w) :
  N8 w.c d.length (fun l=>f8 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ q5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o2];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ed i g;refine ⟨h1,fun he=>(s8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma l7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,ax,o9,s9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma k8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ax,o9,s9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma u5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ax,ap,ax,o9,s9];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma eF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:E}
  (hw:e9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply au;intro r;simp only[ar,ax,ap]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma iN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:e9 M e d a) (hb:e9 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m7 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[o8,ha.hsubw,hb.hsubw]
 . rw[ha.hlo,hb.hlo,iH]
 . rw[ha.hhi,hb.hhi,iF]
 . refine ⟨q5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o2];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ed u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[o8];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,BX]
 . refine ⟨s4 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[o8,uP (h2 he).1,vP (h2 he).2,cn]
lemma mN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:e9 M e d a) (hb:e9 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m7 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q7,ha.hsubw,hb.hsubw]
 . rw[ha.hlo,hb.hlo,iR]
 . rw[ha.hhi,hb.hhi,iQ]
 . refine ⟨s4 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o2];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ed u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q7];rcases h2 he with h | h
   . rw[uP h,bm,B0 (by rw[bn,cn])]
   . rw[vP h,B0 (by rw[bn,cn])]
lemma iO {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:E}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply au;intro r;have i:=congrArg (fun n=>n.testBit r) ha.hsubw;simp only[ap,ax] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,iI (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,iG (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply au;intro r;simp only[ax]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply au;intro r;simp only[ap,ax,aw,o9,s9]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply au;intro r;simp only[ax]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cz,da hl];exact ce hl
   dsimp only;rw[L9 (f _ g),hP he,BY]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cz,da hl];exact ce hl
   dsimp only;rw[L9 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bm]
 . exact ha.hnc
lemma gJ {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:E} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e9 M o e a) (hb:e9 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32 <= a8 pz l)
  (v:∀ l < e.length,a8 pz l <= 62)
  (r:ac) :
  (if r then AJ pz (AF (AD a.b b.nc) (AD b.b a.nc))
   else AJ pz (AF (AD a.a b.nc) (AD b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:E),e9 M o e w->∀ l < e.length,¬(a8 w.a l=1/\a8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cz,da hl];exact ce hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Mf (Lp _) (n9 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Mf (Lp _) (n9 hb).1;have x:a.c < 64^e.length:=(n9 ha).1;have hbc_lt:b.c < 64^e.length:=(n9 hb).1
 have j:=Ch e.length pz (a.c&&&b.c) m (s4 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((n9 ha).2 l hl).1;have:=((n9 hb).2 l hl).1;have:=(W4 (by omega:a8 a.c l <= 1) (by omega:a8 b.c l <= 1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,f5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=q5 (s4 ha.ha.1) (s4 hb.ha.1);have k:zc < 64^e.length:=q5 (q5 ha.ha.1 hb.ha.1) (s4 ha.hb.1)
   have f:∀ l < e.length,a8 d l <= 1/\a8 d l+a8 (a.c&&&b.c) l=a8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=eH h1 h2 h3 h4 h5 h6
    have t:a8 a.nc l=1^^^(a8 a.a l|||a8 a.b l):=by
     rw[ha.hnc,ha.hc,V5,T0 _ _ hl,o2]
    have s:a8 b.nc l=1^^^(a8 b.a l|||a8 b.b l):=by
     rw[hb.hnc,hb.hc,V5,T0 _ _ hl,o2]
    have z:a8 a.c l=a8 a.a l|||a8 a.b l:=by rw[ha.hc,o2]
    have y:a8 b.c l=a8 b.a l|||a8 b.b l:=by rw[hb.hc,o2]
    simpa[d,zc,o2,u8,t,s,z,y] using u
   have i:=m5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ks e.length _ _ i.1 h.1 (fun l hl=>by
    change a8 (pz - d) l=a8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=q5 (s4 ha.hb.1) (s4 hb.hb.1);have k:zc < 64^e.length:=q5 (s4 ha.ha.1) (q5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,a8 d l <= 1/\a8 d l+a8 (a.c&&&b.c) l=a8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=fW h1 h2 h3 h4 h5 h6
    have t:a8 a.nc l=1^^^(a8 a.a l|||a8 a.b l):=by
     rw[ha.hnc,ha.hc,V5,T0 _ _ hl,o2]
    have s:a8 b.nc l=1^^^(a8 b.a l|||a8 b.b l):=by
     rw[hb.hnc,hb.hc,V5,T0 _ _ hl,o2]
    have z:a8 a.c l=a8 a.a l|||a8 a.b l:=by rw[ha.hc,o2]
    have y:a8 b.c l=a8 b.a l|||a8 b.b l:=by rw[hb.hc,o2]
    simpa[d,zc,o2,u8,t,s,z,y] using u
   have i:=m5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ks e.length _ _ i.1 h.1 (fun l hl=>by
    change a8 (pz - d) l=a8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Xk {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:E}
  (ha:e9 M e d a) (hb:e9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a8 (a.c&&&b.c) l <= a8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,o2]
 . exact Yg h1 h2 h3 h4
 . exact aH h1 h2 h3 h4
lemma D6 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W E} (j:∀ w ∈ ws,e9 M d g w)
  (h:i8 (f0 M) (g2 M) e zs (ws.map BoundedNot.N.tt).toFinset) :
  b5 AB ws=2^d.length - 1:=by
 apply au;intro r;rw[m6,aw]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have f:=hp _ (ce hr);have k:e.testBit d[r].1≠e.testBit d[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,ht,hd⟩:=Xh (fun w=>w.testBit d[r].1≠w.testBit d[r].2)
    k (iC M d[r].1 d[r].2) (iM M d[r].1 d[r].2 f.1 f.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[k8 (j w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s1.testBit r=AB at i;rw[k8 (j w hw)] at i;simp[hr] at i
lemma A8 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k:ℕ} {zs:W ℕ} {ws:W E} (n:(ws.map BoundedNot.N.tt).Nodup)
  (l:∀ w ∈ ws,e9 M d g w)
  (h:i8 (f0 M) (g2 M) e zs (ws.map BoundedNot.N.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b5 AC ws=2^d.length - 1:=by
 have f:=u7 h;rw[cb n,cd,hc] at f;have j:zs.length=k:=by omega
 apply au;intro r;rw[m6,aw]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (ce hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Co (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (N5 M d[r].1 d[r].2) h (by rw[cb n,cd,hc,j])
   obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[l7 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(c7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[l7 (l w hw)] at i;simp[hr] at i
lemma Cb {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (s:ad ℕ),i8 (f0 M) (g2 M) j zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=AB/\w.testBit d[r].2=AC) \/
    (∃ w ∈ S,w.testBit d[r].1=AC/\w.testBit d[r].2=AB):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro s zj hc;rcases zj with ⟨s',⟨A,e,zl,zi,hs,rfl⟩,z0⟩;have t:z ∉ e:=fun hm=>zi (hs ▸ bw _ hm);have z1:=u7 z0;rw[bv t] at z1;rcases zl with ⟨a,b,zm,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases l:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases l with ha' | hb'
       . rw[CB,AS ha'] at hc;have:=cw b e;omega
       . rw[AS hb'] at hc;have:=cw a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv t];omega
      refine ⟨s,∅,dh _,BJ _,AT _,fun r hr=>?_⟩;have n:=hp _ (ce hr)
      obtain ⟨w,hw,hd⟩:=Co (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨n.2.1,n.2.2.2⟩ (N5 M d[r].1 d[r].2) z0 k
      rcases bh.mp hw with rfl | hw'
      . rcases N5 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at l;obtain ⟨i,o⟩:=l
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zm,i]),bv o]
      have k:(insert z e).card=zs.length:=by
       rw[bv t];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',m,q⟩:=ih (insert z e) z0 k
      have zg:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cx.mp hu).2)).resolve_left (cx.mp hu).1
      have zf:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cx.mp hu).2)).resolve_left (cx.mp hu).1
      by_cases za:z ∈ R'
      . have z2:z ∉ S':=dc.mp m za;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ cg a (cg b zg),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[dc];intro u hu zb;rcases bh.mp hu with rfl | ze
          . exact i (f zb)
          . rcases bh.mp ze with rfl | zd
            . exact o (f zb)
            . exact dc.mp m (cx.mp zd).2 zb
        . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
          . by_cases p:w=z
            . subst p;rcases N5 M d[r].1 d[r].2 a b w hz y with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[p,hw],y⟩
          . exact inr ⟨w,hw,v⟩
      . by_cases z2:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ cg a (cg b zf),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zc;rcases bh.mp hu with rfl | ze
            . exact i (g zc)
            . rcases bh.mp ze with rfl | zd
              . exact o (g zc)
              . exact Finset.disjoint_right.mp m (cx.mp zd).2 zc
          . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
            . exact inl ⟨w,hw,y⟩
            . by_cases p:w=z
              . subst p;rcases hQ M d[r].1 d[r].2 a b w hz v with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[p,hw],v⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),m,q⟩
  . have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AS hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv t];simp only[bg] at hc;omega
    have zh:z=M^^^a:=bk.mp (bj.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have n:=hp _ (ce hr)
    obtain ⟨w,hw,hd⟩:=Co (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨n.2.1,n.2.2.2⟩ (N5 M d[r].1 d[r].2) z0 k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dg _,?_⟩;rw[zh,ax,ax,n.1,n.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Kl {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W E) (h:∀ w ∈ ws,e9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map BoundedNot.N.tt).toFinset) (hS:S ⊆ (ws.map BoundedNot.N.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  h9 (2^e.length - 1) ws=AB:=by
 rw[G9,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^a9 ws
 have y:∀ w ∈ ws,AD d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply au;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cq,h0]
  obtain ⟨r,f⟩:=z2;rw[ap,ah] at f;have l:=f.2;rw[l7 (h w hw)] at l;split_ifs at l with hr;rw[ah,cl] at l;have j:w.s1.testBit r=AB:=by rw[k8 (h w hw)];simp[hr,l.1,l.2]
  have k:(a9 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ax,aw,hr,decide_true] at ho
   cases hd:(a9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[k8 (h w' hw')];simp[hr,g,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[k8 (h w' hw')];simp[hr,g,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,AD d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply au;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cq,h0]
  obtain ⟨r,f⟩:=z2;rw[ap,ah] at f;have m:=f.2;rw[u5 (h w hw)] at m;split_ifs at m with hr;rw[ah,cl] at m;have j:w.s1.testBit r=AB:=by rw[k8 (h w hw)];simp[hr,m.1,m.2]
  have k:(a9 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ax,aw,hr,decide_true] at ho
   cases hd:(a9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[k8 (h w' hw')];simp[hr,g,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=ay.mp (az.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[k8 (h w' hw')];simp[hr,g,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold i6;rw[af]
   by_cases h1:AD d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact dc.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply au;intro r;rw[bI,aw]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:AE (AD d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact dc.mp q hu (x w hw o))
       unfold x5;simp only[s,↓reduceIte]
       by_cases t:AE (AD d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[k8 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[l7 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:AE (AD d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x5;simp only[t,↓reduceIte]
       by_cases s:AE (AD d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[k8 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[u5 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x5 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x5 at n;split_ifs at n
       . rw[k8 (h w hw)] at n;simp[hr] at n
       . rw[u5 (h w hw)] at n;simp[hr] at n
       . rw[l7 (h w hw)] at n;simp[hr] at n
lemma Cj {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k:ℕ} {zs:W ℕ} {ws:W E} (m:(ws.map BoundedNot.N.tt).Nodup)
  (j:∀ w ∈ ws,e9 M f l w)
  (h:i8 (f0 M) (g2 M) d zs (ws.map BoundedNot.N.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  h9 (2^f.length - 1) ws=AB:=by
 have g:=u7 h;rw[cb m,cd,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=A8 hp m j h (Nat.le_refl _) (by omega);refine Kl ws j (ws.map BoundedNot.N.tt).toFinset ∅ (dh _) (BJ _) (AT _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m6,aw] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[l7 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cl] at e;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Cb hp zs (ws.map BoundedNot.N.tt).toFinset h (by rw[cb m,cd,hc,p])
   exact Kl ws j R S hR hS n q
lemma Lz {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k:ℕ} {zs:W ℕ} {nw:E} {r:W E} (z0:((nw::r).map BoundedNot.N.tt).Nodup)
  (s:∀ w ∈ nw::r,e9 M d p w)
  (h:i8 (f0 M) (g2 M) j zs ((nw::r).map BoundedNot.N.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (AE (AF (b5 AB r) nw.s0) (2^d.length - 1) ||
   AE (AF (b5 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=u7 h;rw[cb z0,cd,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map BoundedNot.N.tt).toFinset/\S ⊆ ((nw::r).map BoundedNot.N.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=A8 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map BoundedNot.N.tt).toFinset,∅,dh _,BJ _,AT _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m6,aw] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[l7 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cl] at n;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Cb hp zs _ h (by rw[cb z0,cd,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length <= i->(b5 AB r).testBit i=AC:=fun i hi=>by
  rw[m6];simp only[CG];intro w hw;change ¬ w.s1.testBit i=AB;rw[k8 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply au;intro i;rw[f5,ar,aw]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases bc.mp hw with rfl | f
       . right;rw[l7 e];simp[hi,m,l]
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[k8 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases bc.mp hw with rfl | f
       . exact absurd hu (dc.mp z1 v)
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[k8 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (db hi),ao];rw[l7 e];simp[hi]
 . right;apply au;intro i;rw[f5,ar,aw]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases bc.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[k8 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases bc.mp hw with rfl | f
       . right;rw[u5 e];simp[hi,m,l]
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[k8 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (db hi),ao];rw[u5 e];simp[hi]
lemma Ma {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k:ℕ} {zs:W ℕ} {nw kw:E} {r:W E} (z2:((nw::kw::r).map BoundedNot.N.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e9 M d s w)
  (h:i8 (f0 M) (g2 M) j zs ((nw::kw::r).map BoundedNot.N.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  t7 (2^d.length - 1) (b5 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=u7 h;rw[cb z2,cd,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map BoundedNot.N.tt).toFinset/\S ⊆ ((nw::kw::r).map BoundedNot.N.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=A8 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map BoundedNot.N.tt).toFinset,∅,dh _,BJ _,AT _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m6,aw] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[l7 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cl] at m;exact ⟨w.tt,az.mpr (ay.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Cb hp zs _ h (by rw[cb z2,cd,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length <= i->(b5 AB r).testBit i=AC:=fun i hi=>by
  rw[m6];simp only[CG];intro w hw;change ¬ w.s1.testBit i=AB;rw[k8 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   AF (AF (b5 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply au;intro i;rw[f5,f5,ar,ar,aw]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hR hu));rcases bc.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[l7 e];simp[hi,p,o]
      . rcases bc.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[l7 f];simp[hi,p,o]
        . left;left;rw[m6,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[k8 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp (hS hu));rcases bc.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[u5 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases bc.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[u5 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m6,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[k8 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (db hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[u5 e,u5 f];simp[hi]
    . rw[u5 e,l7 f];simp[hi]
    . rw[l7 e,u5 f];simp[hi]
    . rw[l7 e,l7 f];simp[hi]
 unfold t7;simp only[g4,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>dc.mp l z0) (by simp) (fun _=>dc.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>dc.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>dc.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Lj {M d:ℕ} {zs:W ℕ} {ws:W E}
  (g:(ws.map BoundedNot.N.tt).Nodup)
  (h:i8 (f0 M) (g2 M) d zs (ws.map BoundedNot.N.tt).toFinset) (s:zs.length <= 1) :
  v7 d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=T1 g h;simp[v7,y0,ha]
 | cons z zs =>
  have n:zs=[]:=AR (by simp only[bg] at s;omega);subst n;rcases h with ⟨s',⟨A,f,q,j,hs,rfl⟩,i⟩;change insert z f={d} at i;have l:z ∉ f:=fun hm=>j (hs ▸ bw _ hm)
  have p:f=∅:=by
   have hc:=congrArg Finset.card i;rw[bv l,cf] at hc;exact Finset.card_eq_zero.mp (by omega)
  subst p;have m:z=d:=Finset.singleton_injective (by simpa using i);subst m;rcases q with ⟨a,b,u,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map BoundedNot.N.tt).toFinset={a,b}:=by simpa using hs
    have k:ws.length=2:=by
     rw[<- cd BoundedNot.N.tt,<- cb g,hs',Finset.card_pair u]
    match ws,k,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have o:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=e ▸ by simp
      simp only[bh,bk] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp g).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[f0,bj,bh,bk] at hz;rcases o with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v7,y0,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v7,y0,af,beq_eq,i0];left;rw[h1,h2,bo,<- he]
       . simp only[v7,y0,af,beq_eq,f5];right;rw[h1,h2,bm,<- he]
  . have hs':(ws.map BoundedNot.N.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=T1 g hs';simp only[g2,bj,bk] at hz
    have t:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa[<- BL] using this.symm
    simp[v7,y0,hx,t]
lemma aE {M e:ℕ} {zs:W ℕ} {ws:W E}
  (x2:(ws.map BoundedNot.N.tt).Nodup) (zp:∀ w ∈ ws,w.tt&&&M=w.tt) (qa:e≠0) (zz:e≠M)
  (h:i8 (f0 M) (g2 M) e zs (ws.map BoundedNot.N.tt).toFinset) (hle:zs.length <= 2) :
  x7 M e (M^^^e) ws=AB:=by
 have l:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ap,ax,cq] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply au;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ap,ar,ax] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length <= 1
 . have zr:=Lj x2 h h1
   cases ws with
   | nil=>simp[v7] at zr
   | cons a t =>
    cases t with
    | nil=>simpa[x7,v7] using zr
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v7,y0,af,beq_eq] at zr;simp only[x7,Ey,y0,af,beq_eq];rcases zr with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v7] at zr
 . have zu:zs.length=2:=by omega
   have zb:=u7 h;rw[cb x2,cd,zu] at zb
   match zs,zu with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,d,zm,xh,hs0,rfl⟩,⟨s2,⟨A2,zg,zf,xg,hs1,rfl⟩,xf⟩⟩;change insert z2 zg={e} at xf;have xn:z2 ∉ zg:=fun hm=>xg (hs1 ▸ bw _ hm)
    have xo:zg=∅:=by
     have hc:=congrArg Finset.card xf;rw[bv xn,cf] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xo;have hz2g:z2=e:=Finset.singleton_injective (by simpa using xf);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zi:z1 ∉ d:=fun hm=>xh (hs0 ▸ bw _ hm)
    have zy:ws≠[]:=by
     intro he;subst he;simp only[BZ,List.toFinset_nil] at hs0
     rcases zm with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,zb,zy with
    | [x],_,_ =>
     have zk:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,z⟩
     . exfalso;have ha:a ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ (by simp);simp only[bk] at ha hb;exact zw (ha.trans hb.symm)
     . have xe:x.tt=a:=by
        have ha:a ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ (by simp);exact (bk.mp ha).symm
       have f:z1=M^^^a:=bk.mp (bj.mp z).1
       have zq:d ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:ad ℕ):=zk ▸ bw _ hu;simpa[xe] using this
       rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . exfalso;have zo:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ cg z1 zq;have hu:u=z1\/u=a:=by simpa using zo (by simp)
         have hv:v=z1\/v=a:=by simpa using zo (by simp)
         have o:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
           first | exact absurd rfl s | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
         have za:=l a (xe ▸ zp x (by simp));simp only[f0,bj,bh,bk] at j;rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases j.1 with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
         . rcases j.1 with h | h
           . exact qa (h.trans (bo _ _ ▸ f ▸ za.1))
           . exact zz (h.trans (bm _ _ ▸ f ▸ za.2))
       . have z0:z1=u:=bk.mp (hs1' ▸ ci z1 d)
         have m:e=M^^^z1:=by
          have:=bk.mp (bj.mp j).1
          rwa [<- z0] at this
         have xq:x.tt=e:=by rw[m,f,<- BL,BY,Nat.zero_xor,xe]
         simp[x7,y0,xq]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp x2).1
     have xd:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     simp only[x7,Ey,y0,af,beq_eq,i0,f5,t8]
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xd] at hu;simpa only[bh,bk] using hu
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,z⟩
     . have xb:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
        rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
         first | exact absurd rfl zw | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zj:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only[f0,bj,bh,bk] at z;rcases xb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact z.1
        . rcases z.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bm]
       rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . have zc:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ ci _ _;simpa using this
         have zd:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zc with rfl | rfl
          . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left s.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left s;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zh⟩:=zd;simp only[f0,bj,bh,bk] at j
         have ze:e=z1&&&w\/e=z1|||w:=by
          rcases zh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bo]
            . right;rw[h,bm]
         have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩<;>(apply au;intro r;simp only[ap,ar];cases p.testBit r<;>cases q.testBit r<;>rfl)
         rcases zj with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases ze with h | h
         . right;right;left;rw[h,(g x.tt y.tt).1]
         . left;rw[h,(g x.tt y.tt).2.1]
         . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
         . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
         . left;rw[h,(g x.tt y.tt).2.2.1]
         . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
         . right;left;rw[h,bm x.tt y.tt,(g y.tt x.tt).2.2.1]
         . right;right;right;left;rw[h,bm x.tt y.tt,(g y.tt x.tt).2.2.2,bm]
       . have z0:z1=u:=bk.mp (hs1' ▸ ci z1 d)
         have m:z1=M^^^e:=by
          have h1:=bk.mp (bj.mp j).1;rw[<- z0] at h1;have:=congrArg (M^^^·) h1;simpa[<- BL] using this.symm
         rcases zj with he | he
         . right;right;right;right;left;exact he.symm.trans m
         . right;right;right;right;right;left;exact he.symm.trans m
     . have zx:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bk.mp (bj.mp z).1;rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . have zc:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ ci _ _;simpa using this
         have zd:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zc with rfl | rfl
          . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left s.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left s;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zh⟩:=zd;simp only[f0,bj,bh,bk] at j
         have ze:e=z1&&&w\/e=z1|||w:=by
          rcases zh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bo]
            . right;rw[h,bm]
         rcases zx with rfl | rfl<;>rcases hw with rfl | rfl
         . exfalso;have za:=l x.tt (zp x (by simp));rcases ze with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
         . rcases ze with h | h
           . right;right;right;right;right;right;left;exact (f ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
         . rcases ze with h | h
           . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw[bm];exact (f ▸ h).symm
         . exfalso;have za:=l y.tt (zp y (by simp));rcases ze with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
       . have z0:z1=u:=bk.mp (hs1' ▸ ci z1 d)
         have m:e=M^^^z1:=by
          have h1:=bk.mp (bj.mp j).1
          rwa [<- z0] at h1
         have xp:a=e:=by rw[m,f,<- BL,BY,Nat.zero_xor]
         rcases zx with rfl | rfl
         . left;exact xp
         . right;left;exact xp
    | [x,y,w],_,_ =>
     have zt:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp x2;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xc:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zn:(A1 ∪ d).card=3:=by
      rw[<- xc,bv (by simp[zt.1,zt.2.1]),
        bv (by simp[zt.2.2]),cf]
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,_⟩
     . rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,_⟩
       . have zl:d.card=1:=by
          have xj:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair s]
          rw[bv zi] at xj;omega
         obtain ⟨c,xi⟩:=Finset.card_eq_one.mp zl;subst xi
         have o:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
          simp only[bh,bk] at h1 h2
          rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
           first | exact absurd rfl s | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
         have zv:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
          rw[xc];ext q;simp only[BE,bh,bk];tauto
         have xm:a≠c:=by
          intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw[this] at zn;have:=cw a {b};simp at this;omega
         have xl:b≠c:=by
          intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw[this] at zn;have:=cw a {b};simp at this;omega
         have x1:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          simp only[bh,bk] at ha hb hc'
          rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl zw
           | exact absurd rfl xm
           | exact absurd rfl xl
           | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
           | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
           | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
           | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
           | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
           | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         simp only[f0,bj,bh,bk] at z j
         have ze:e=z1&&&c\/e=z1|||c:=by
          rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bo]
            . right;rw[h,bm]
         simp only[x7,Ey,y0,af,beq_eq,i0,f5]
         have xa:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply au;intro k;simp only[ap,ar];
            cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
         rcases x1 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases z.1 with rfl | rfl<;>rcases ze with h | h
         all_goals
          try (rw[bo y.tt x.tt] at h)
          try (rw[bm y.tt x.tt] at h)
          try (rw[bo w.tt x.tt] at h)
          try (rw[bm w.tt x.tt] at h)
          try (rw[bo w.tt y.tt] at h)
          try (rw[bm w.tt y.tt] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.1] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw[(xa x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp[<- h]
       . exfalso;have xk:(insert z1 d).card=1:=by rw[hs1',cf]
         rw[bv zi] at xk;have hr0:d.card=0:=by omega
         have hu:=ch ({a,b}:ad ℕ) d;have h2:=cw a {b};simp at h2;omega
     . exfalso
       have zl:d.card <= 1:=by
        rcases zf with ⟨u,v,s,rfl,_⟩ | ⟨u,rfl,_⟩
        . have xj:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair s]
          rw[bv zi] at xj;omega
        . have xk:(insert z1 d).card=1:=by rw[hs1',cf]
          rw[bv zi] at xk;omega
       have hu:=ch ({a}:ad ℕ) d;rw[cf] at hu;omega
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
lemma Xw {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (k:(ws.map BoundedNot.N.tt).Nodup) (i:∀ w ∈ ws,e9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g5 ws l <= ((ws.map BoundedNot.N.tt).toFinset.filter (fun t=>f8 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[g5]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e9 M e d x:=fun x hx=>i x (cj _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n9 g).2 l hl;simp only[g5,ca,dd,AP,BC]
  have j:w.tt ∉ (f.map BoundedNot.N.tt).toFinset.filter (fun t=>f8 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (az.mp (bj.mp hm).1)
  by_cases hf:f8 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold g5 at iht;omega
  . have n:a8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def t6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k pz:ℕ) (ws:W E):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  a8 pz l <= 62 /\
  ∃ u:ℕ,∃ av:ad ℕ,
   k6 (f0 e) (g2 e) u (f e) av /\
   (∀ w ∈ ws,i9 e av (w.tt&&&e)) /\
   a8 pz l+lb_l+g5 ws l=32+u+k
lemma G5 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1 <= p.2/\¬ j6 (f0 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:W ℕ} {ws:W E}
  (z1:(ws.map BoundedNot.N.tt).Nodup) (y:∀ w ∈ ws,e9 M n d w)
  (j:t6 avM_fn d k pz ws)
  (z:i8 (f0 M) (g2 M) e zs (ws.map BoundedNot.N.tt).toFinset) (hle:zs.length <= k) :
  pz&&&i7 d.length=i7 d.length:=by
 rw[D0 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cz,da hl];exact ce hl
 obtain ⟨f,q,o,hlb1,z0⟩:=s _ v;obtain ⟨_,u,av,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map BoundedNot.N.tt).toFinset,i9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=ay.mp (az.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Xa f q o zs (ws.map BoundedNot.N.tt).toFinset av z i;have g:=Mg r x
 have hge_lb:(d.getD l (0,0)).2 <= u+m:=by
  by_contra hlt;exact z0 (Ms g (by omega))
 have hfc:=Xw z1 y hl;omega
lemma Xp {j l g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws k:W E} {a b:E} :
  ∀ (l1 i:W E) (e:ℕ) (f:W E) (c:f1),
   (c ∈ n1 j l g d kT sz ls pz ws a b (c7 d a) (c7 d b)
      (AF e (b5 d l1)) (a7 k (l1.reverse++i) f) f AC \/
    c ∈ n1 j l g d kT sz ls pz ws a b (c7 d a) (c7 d b)
      (AF e (b5 d l1)) (a7 k (l1.reverse++i) f) f AB) ->
   c ∈ B4 j l g d kT sz ls pz ws a (c7 d a) k (l1++(b::f)) i e:=by
 intro l1;induction l1 with
 | nil =>
  intro i e f c hc;simp only[cr,B4,bp,AZ,B6,f5,cu] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro i e f c hc;simp only[ck,B4,bp];right;apply ih (y::i) (AF e (c7 d y)) f c;simpa[be,bd,i4,f5,bl] using hc
lemma Xq {i j g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws:W E} {a b:E} :
  ∀ (l0 h:W E) (e:ℕ) (l1 f:W E) (c:f1),
   (c ∈ n1 i j g d kT sz ls pz ws a b (c7 d a) (c7 d b)
      (AF (AF e (b5 d l0)) (b5 d l1)) (a7 (l0.reverse++h) l1.reverse f) f AC \/
    c ∈ n1 i j g d kT sz ls pz ws a b (c7 d a) (c7 d b)
      (AF (AF e (b5 d l0)) (b5 d l1)) (a7 (l0.reverse++h) l1.reverse f) f AB) ->
   c ∈ q8 i j g d kT sz ls pz ws (l0++(a::(l1++(b::f)))) h e:=by
 intro l0;induction l0 with
 | nil =>
  intro h e l1 f c hc;simp only[cr,q8,bp,AZ,B6,f5,cu] at hc ⊢;left;exact Xp l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro h e l1 f c hc;simp only[ck,q8,bp];right;apply ih (y::h) (AF e (c7 d y)) l1 f c;simpa[be,bd,i4,f5,bl] using hc
lemma eC {i j g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws:W E} {a:E} :
  ∀ (l0 h:W E) (e:ℕ) (f:W E) (c:f1),
   c ∈ v4 i j g d kT sz ls pz ws a (AF e (b5 d l0)) ((l0.reverse++h).reverse++f) f ->
   c ∈ r7 i j g d kT sz ls pz ws (l0++(a::f)) h e:=by
 intro l0;induction l0 with
 | nil =>
  intro h e f c hc;simp only[cr,r7,bp,AZ,B6,f5,cu] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h e f c hc;simp only[ck,r7,bp];right;apply ih (y::h) (AF e (c7 d y)) f c;simpa[be,bd,i4,f5,bl] using hc
lemma Xf {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k pz:ℕ} {ws r:W E} {a b nw:E} (m:ac)
  (j:e9 M zh e a) (n:e9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f0 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:t6 y e (k+1) pz ws)
  (zl:∀ l < e.length,32 <= a8 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,AC=>z0
   | true,AC=>z0 - a.c
   | false,AB=>z0 - b.c
   | true,AB=>(z0 - a.c) - b.c
  let x2:=match z2,z1 with
   | false,AC=>nw::r
   | true,AC=>nw::a::r
   | false,AB=>nw::b::r
   | true,AB=>nw::a::b::r
  t6 y e k pz' x2 /\
  (z0 < 64^e.length/\∀ l < e.length,a8 z0 l <= 62 /\
   a8 z0 l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l):=by
 have g:=n9 j;have h:=n9 n;have zn:a.c&&&b.c < 64^e.length:=s4 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact q5 (q5 j.ha.1 n.ha.1) (s4 j.hb.1)
  . exact q5 (s4 j.ha.1) (q5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,a8 nw.c l <= 1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,o2]
  . exact cG h1 h2 h3 h4
  . exact eG h1 h2 h3 h4
 have zg:∀ l < e.length,a8 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (W4 h1 h2).1
 have zm:=Ch e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m5 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have x1:=Xk j n m
 have d:∀ l < e.length,a8 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= a8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a8 ((pz+(a.c&&&b.c)) - nw.c) l+a8 nw.c l=a8 pz l+a8 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zv:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:a8 (a.c&&&b.c) l <= a8 nw.c l:=by rw[zd];exact x1 l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u':ℕ,∃ av':ad ℕ,
    k6 (f0 zo) (g2 zo) u' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),i9 zo av' (w.tt&&&zo)) /\
    a8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g5 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,av,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g5 ws l=a8 a.c l+a8 b.c l+g5 r l:=by
   rw[Mh v l];simp only[g5,ca,dd];omega
  have hsum_nwr:g5 (nw::r) l=a8 nw.c l+g5 r l:=by
   simp only[g5,ca,dd]
  have ⟨_,_,zk⟩:=d l hl;have zy:=(g.2 l hl).1;have zx:=(h.2 l hl).1
  by_cases t:a8 a.c l=0/\a8 b.c l=0
  . rcases Ko av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,Kn zc,?_,?_⟩
      . intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have zz:a8 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(e.getD l (0,0)).1) av,Lk zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (ci _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cy hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cy hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cy hm))
      . have zz:a8 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:a8 a.c l=1\/a8 b.c l=1:=by omega
    have za:i9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zu | zt
     . rcases (s8 _ _).mp ((g.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[o8,h0];left;simp
         . rw[q7,h0,cv];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[o8,h1,bo,bn,cn];exact f b p
         . rw[q7,h1,bm,B0 (by rw[bn,cn])];right;left;rfl
     . rcases (s8 _ _).mp ((h.2 l hl).2 zt) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[o8,h0];left;simp
         . rw[q7,h0,cu];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[o8,h1,bn,cn];exact f a q
         . rw[q7,h1,B0 (by rw[bn,cn])];right;left;rfl
    refine ⟨u,av,zc,?_,?_⟩
    . intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(cE zy zx).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',av',hr',fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),heq'⟩
 . have zw:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zw.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zt:=(h.2 l hl).1;rw[zw.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),?_⟩
   have zi:g5 (nw::b::r) l=a8 b.c l+g5 (nw::r) l:=by
    simp only[g5,ca,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zu:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),?_⟩
   have zi:g5 (nw::a::r) l=a8 a.c l+g5 (nw::r) l:=by
    simp only[g5,ca,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m5 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zu:=(g.2 l hl).1;have zt:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have zi:g5 (nw::a::b::r) l=a8 a.c l+a8 b.c l+g5 (nw::r) l:=by
    simp only[g5,ca,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Xn {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W E} {a nw:E}
  (zd:e9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:t6 m d (k+1) pz ws)
  (i:∀ l < d.length,32 <= a8 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  t6 m d k pz' zh /\
  (z < 64^d.length/\∀ l < d.length,a8 z l <= 62/\a8 z l=a8 pz l - a8 a.c l):=by
 have g:=n9 zd
 have e:=m5 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u':ℕ,∃ av':ad ℕ,
    k6 (f0 z1) (g2 z1) u' (m z1) av' /\
    (∀ w ∈ (nw::a::r),i9 z1 av' (w.tt&&&z1)) /\
    a8 (pz - a.c) l+lb_l+g5 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cz,da hl];exact ce hl
  obtain ⟨_,u,av,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g5 ws l=a8 a.c l+g5 r l:=by
   rw[Mh v l];simp only[g5,ca,dd]
  have hsum_nwr:g5 (nw::r) l=a8 a.c l+g5 r l:=by
   simp only[g5,ca,dd,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:a8 a.c l=0
  . rcases Kp (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,Kn t,?_,by omega⟩;intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,Ll t ha' hz',?_,by omega⟩;intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (ci _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cy hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cy hm))
  . have hca1':a8 a.c l=1:=by omega
    have q:i9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,L9 (y _ zb)];rcases (s8 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,BY]
    refine ⟨u,av,t,?_,by omega⟩;intro w hw;simp only[bc] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only[bc] at hw ⊢;tauto),heq'⟩
 . have zf:=m5 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:g5 (nw::a::r) l=a8 a.c l+g5 (nw::r) l:=by
    simp only[g5,ca,dd];omega
   rw[e.2 l hl] at heq';omega
lemma Cg {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W E} {a b:E} (f:ac)
  (k:∀ w ∈ ws,e9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:AF (Z ws) (AD (if f then AF a.lo b.lo else AD a.lo b.lo)
   (AI (if f then AF a.lo b.lo else AD a.lo b.lo)
        (if f then AF a.hi b.hi else AD a.hi b.hi)))=2^e.length - 1) :
  Z ws=2^e.length - 1:=by
 apply au;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[f5,i0,t8,ar,ap,ax] at g;rw[<- g]
 cases d:(Z ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(Z ws).testBit r=AB:=by
     rw[i3,m6,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(Z ws).testBit r=AB:=by
     rw[i3,m6,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ap,ax] at m;rw[hb'.hs0,hb'.hs1,ap,ax] at l
   cases f<;>simp only[ae,↓reduceIte,i0,f5,ap,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma cC {M:ℕ} {d e:W (ℕ×ℕ)} {a b:E}
  (ha:e9 M d e a) (hb:e9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then AF a.lo b.lo else AD a.lo b.lo
   let h:=if f then AF a.hi b.hi else AD a.hi b.hi
   AI g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,f5,t8,ap,ar,ax] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Ww (ws:W E) (r:ℕ) :
  (a9 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[a9,cq,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[a9,ar,ap,af,ah,Dd,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BM f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cr] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ck,ct] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma Kf {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W E} {a b i w:E} {p:ac}
  (zt:(ws.map BoundedNot.N.tt).Nodup) (zh:∀ u ∈ ws,e9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ a7 k l d)
  (v:i6 ((2^e.length - 1)^^^a9 ws) w=AC) :
  h9 (2^e.length - 1) (e7 n p a b::i::a7 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:e9 M e q a:=zh a (z ▸ by simp)
 have hb:e9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=Ct z t;have s:e9 M e q w:=zh w zc
 have j:(a::b::a7 k l d).map BoundedNot.N.tt |>.Nodup:=by
  have hp:List.Perm (a::b::a7 k l d) ws:=by
   rw[z];unfold a7;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BT
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map BoundedNot.N.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ ay.mpr ⟨w,cj _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ ay.mpr ⟨w,t,rfl⟩);have z1:(a7 k l d).map BoundedNot.N.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e7 n p a b::i::a7 k l d
 have za:∀ r,w.s1.testBit r=AB->(a9 ws).testBit r=AC->(a9 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(a9 g).testBit r=AB:=by cases h:(a9 g).testBit r<;>simp_all
  rw[Ww] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>L4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg BoundedNot.N.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg BoundedNot.N.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e7 n p a b).s1.testBit r=AC:=by
   cases h:(e7 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases cC ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e7 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cr] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ck,cr] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ck] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ck,ct] at y;have z0:a7 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (Ct z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (Ct z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AU,ca,List.nodup_append,bf,bp,bc] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:i6 (o^^^a9 g) w=AC:=by
  unfold i6 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    AE (AD (o^^^a9 ws) f) 0=AC->AE (AD (o^^^a9 g) f) 0=AC:=by
   intro f zu zm;have zs:AD (o^^^a9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':AD (o^^^a9 g) f=0:=beq_eq.mp (by cases h:AE (AD (o^^^a9 g) f) 0<;>simp_all);apply zs;apply au;intro r;rw[cq,i0,ap]
   cases hm:f.testBit r
   . simp
   . simp only[CH];have z2:=zu r hm;have zv:r < e.length:=by have hs:=k8 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^a9 g)&&&f).testBit r=AC:=by rw[<- i0,hz',cq]
     rw[ap,hm,CH,ax,zg] at h0'
     cases hd:(a9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ax,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ap,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ax,ap] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G9]
 have zf:g.all (i6 (o^^^a9 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,cj _ (cj _ t),by simp[zb]⟩
 simp[zf]
lemma Yd {M i:ℕ} {d t:W (ℕ×ℕ)} (k e ls pz m:ℕ)
  (ws:W E) (v:∀ w ∈ ws,e9 M d t w) (hsz:ws.length=m+3)
  (h:(r7 M (2^d.length - 1) e AB (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e8 M i k (2^d.length - 1) e (m+2) s.ls s.pz s.ws)=AB) :
  W9 M (2^d.length - 1) e (Z ws) ls pz (f9 M i k (2^d.length - 1) e m).fTight (T ws)=AB:=by
 set q:=2^d.length - 1
 obtain ⟨g,a,f,hs,h1⟩:=(F7 _ _ _ AB _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold v4 at h1;dsimp only at h1
 cases l:n2 ls a.tt (xor M a.tt)
 . rw[l] at h1;simp at h1
 cases p:beq (aQ (sub pz a.c) e) e
 . rw[l,p] at h1;simp at h1
 cases u:m2 M (xor M a.tt) ws
 . rw[l,p,u] at h1;simp at h1
 simp only[l,p,u,ai,ae,↓reduceIte,any_append,D9,any_nil,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),x4 (by omega:succ (succ (succ m)) < succ ws.length),
  beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),i5 (by omega:succ ws.length≠succ (succ (succ m))),
  ak,al,aj,an,br,ah] at h1
 obtain ⟨o,hn⟩:=h1
 have n:b5 AC (⟨xor M a.tt,xor q a.lo,xor q a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(g.reverse++f))=oQ (oQ (Z g) (Z f)) a.a0:=by
  rw[i4,k5,l8,i3,i3];simp only[c7,f5];ac_rfl
 rw[n] at o
 have x:beq (oQ (Z ws) a.s1) q=AB:=by
  have qa:=v a (hs ▸ by simp)
  apply beq_eq.mpr;rw[i3];apply au;intro r;rw[f5,aw];by_cases hr:r < d.length
  . simp only[hr,decide_true]
    have y:(oQ (oQ (Z g) (Z f)) a.a0|||a.s0).testBit r=AB:=by
     rw[beq_eq.mp o,ar,aw];simp[hr]
    have ha0:b5 AC ws|||a.s1=((b5 AC g|||b5 AC f)|||a.a0)|||a.s0:=by
     rw[hs,k5,l8,i4,<- eF qa];apply au;intro j;simp only[ar,c7];cases (b5 AC g).testBit j<;>cases (b5 AC f).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
    rw[ha0];simpa[i3,f5] using y
  . simp only[hr,decide_false];rw[ar,m6,k8 qa];have h0:ws.any (fun w=>(c7 AC w).testBit r)=AC:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AB;rw[l7 (v w hw)];simp[hr]
    simp[h0,hr]
 have hlen_r:g.length+f.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
 unfold W9;apply (Lm ..).mpr;refine ⟨g,a,f,hs,x,?_⟩;simp only[AH];rw[Lr (h:=hs)];simp only[o,l,p,u,ak];rw[D3 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hn
lemma Ye {M f:ℕ} {e:W (ℕ×ℕ)} (g d ls pz m:ℕ)
  (ws:W E) (hsz:ws.length=m+2)
  (h:(r7 M (2^e.length - 1) d AB (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e8 M f g (2^e.length - 1) d (m+2) s.ls s.pz s.ws)=AB) :
  X0 M (2^e.length - 1) d (Z ws) ls pz
   (f9 M f g (2^e.length - 1) d m).fTight
   (f9 M f g (2^e.length - 1) d m).fD0 (T ws)=AB:=by
 set j:=2^e.length - 1
 obtain ⟨l,a,i,hs,h1⟩:=(F7 _ _ _ AB _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold v4 at h1;dsimp only at h1
 cases n:n2 ls a.tt (xor M a.tt)
 . rw[n] at h1;simp at h1
 cases p:beq (aQ (sub pz a.c) d) d
 . rw[n,p] at h1;simp at h1
 cases q:m2 M (xor M a.tt) ws
 . rw[n,p,q] at h1;simp at h1
 have hlen_r:l.length+i.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
 simp only[n,p,q,ai,ae,↓reduceIte,any_append,V4,D9,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  i5 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
  ak,ao] at h1
 simp only[af,ah] at h1;unfold X0;apply (Ln ..).mpr;refine ⟨l,a,i,hs,?_⟩;simp only[AH];rw[Ls (h:=hs)];simp only[n,p,q,ak,af,ah];rcases h1 with ⟨⟨w,x⟩,v,hd⟩ | ⟨r,o,hk⟩
 . left;refine ⟨⟨⟨w,x⟩,v⟩,?_⟩;rw[y5 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
 . right
   have k:b5 AC (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i))=oQ (Z ws) a.a0:=by
    rw[hs,i4,i4,k5,l8,i3,k5,l8,i4];simp only[c7,f5];ac_rfl
   rw[k] at o
   have t:Z (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i))=j:=by
    rw[i3,k];exact beq_eq.mp o
   have u:=D3 M f g j d m (xor M a.tt) (sub (sub pz a.c) a.c)
    (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i)) (by simp;omega)
   rw[t] at u;exact ⟨⟨o,r⟩,u.trans hk⟩
lemma Yf {M f:ℕ} {e:W (ℕ×ℕ)} (g d ls pz m:ℕ)
  (ws:W E) (hlt:succ ws.length < m+3)
  (h:(r7 M (2^e.length - 1) d AB (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e8 M f g (2^e.length - 1) d (m+2) s.ls s.pz s.ws)=AB) :
  X1 M (2^e.length - 1) d ws.length (beq (succ (succ ws.length)) (succ (succ (succ m)))) (beq (succ (succ (succ ws.length))) (succ (succ (succ m)))) ls pz
   (f9 M f g (2^e.length - 1) d m).fD0
   (f9 M f g (2^e.length - 1) d m).fD1
   (f9 M f g (2^e.length - 1) d m).fD2 (T ws)=AB:=by
 set n:=2^e.length - 1
 obtain ⟨l,a,i,hs,h1⟩:=(F7 _ _ _ AB _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold v4 at h1;dsimp only at h1
 cases j:n2 ls a.tt (xor M a.tt)
 . rw[j] at h1;simp at h1
 cases o:beq (aQ (sub pz a.c) d) d
 . rw[j,o] at h1;simp at h1
 cases r:m2 M (xor M a.tt) ws
 . rw[j,o,r] at h1;simp at h1
 have hlen_r:l.length+i.length+1=ws.length:=by have:=congrArg BN hs;simp only[AL,AO,bg] at this;omega
 simp only[j,o,r,ai,ae,↓reduceIte,any_append,V4,D9,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  i5 (by omega:ws.length≠succ (succ (succ m))),i5 (by omega:succ ws.length≠succ (succ (succ m))),
  ak,aj,an,ao] at h1
 simp only[af,ah,and_true] at h1;unfold X1;apply (Lo ..).mpr;refine ⟨l,a,i,hs,?_⟩;simp only[AH];rw[Lt (h:=hs)];simp only[j,o,r,ak,af,ah];rcases h1 with ⟨v,hd⟩ | ⟨t,hk⟩
 . left;refine ⟨v,?_⟩
   by_cases k:succ (succ ws.length)=m+3
   . rw[beq_eq.mpr k];simp only[↓reduceIte];rw[D7 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
   . rw[i5 k];simp only[ae,↓reduceIte];have q:(⟨xor M a.tt,xor n a.lo,xor n a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(l.reverse++i)).length=ws.length:=by simp;omega
     rw[<- q];rw[G7 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
 . right;refine ⟨t,?_⟩
   by_cases k:succ (succ ws.length)=m+3
   . rw[beq_eq.mpr k] at hk ⊢;simp only[↓reduceIte,ah] at hk ⊢;rw[y5 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
   . rw[i5 k] at hk ⊢;simp only[ae,↓reduceIte] at hk ⊢
     by_cases u:succ (succ (succ ws.length))=m+3
     . rw[beq_eq.mpr u];simp only[↓reduceIte];rw[D7 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
     . rw[i5 u];simp only[ae,↓reduceIte];have p:(⟨xor M a.tt,xor n a.lo,xor n a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i)).length=succ ws.length:=by simp;omega
       rw[<- p];rw[G7 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
lemma eE {M j:ℕ} {y z:W (ℕ×ℕ)} (g k:ℕ) (c:f1)
  (f:(c.ws.map BoundedNot.N.tt).Nodup) (i:∀ w ∈ c.ws,e9 M y z w)
  (_p:c.pz < 64^z.length) (_s:∀ l < z.length,32<=a8 c.pz l) (a1:c.ws.length<=k+4) :
  (g8 j c.ws||(j1 M (2^y.length - 1) (i7 z.length) (k+2) c).any (fun q=>e8 M j g (2^y.length - 1) (i7 z.length) (k+2) q.ls q.pz q.ws))=AB ->
  e8 M j g (2^y.length - 1) (i7 z.length) (k+3) c.ls c.pz c.ws=AB:=by
 intro h;set p:=2^y.length - 1;set gd:=i7 z.length;set r4:=f9 M j g p gd k;unfold e8;dsimp only;rw[H1,x6];rw[af] at h
 cases zm:g8 j c.ws;swap;rfl
 rw[zm] at h;rcases h with h0 | o;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold j1 at o;dsimp only at o;rw[x6] at o
 cases h4:beq c.ws.length (succ (succ (succ (succ k))))
 . rw[h4] at o;simp only[ae,↓reduceIte,any_append,af] at o;have hne4:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
   have hle3:c.ws.length<=k+3:=by omega
   cases h3:beq c.ws.length (succ (succ (succ k)))
   . have hne3:c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
     cases h2:beq (succ c.ws.length) (succ (succ (succ k)))
     . dsimp only[f9];have hne2:succ c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
       have zh:succ c.ws.length < k+3:=by omega
       have zo:I0 M p gd (rQ gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r4.fD0 r4.fD1 r4.fD2 (T c.ws)=AB:=by
        unfold I0;rw[g4,af];rcases o with hB | hU
        . left;rw[o7];obtain ⟨m,a,n,b,e,hs,d,s⟩:=(F6 ..).mp hB;simp only[AH] at s;obtain ⟨t,hP⟩:=(Li d zh).mpr s;apply (v9 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
          cases d;exact inl ⟨t,(Dm AC rfl zh hs).trans hP⟩;exact inr ⟨t,(Dm AB rfl zh hs).trans hP⟩
        . right;exact Yf g gd c.ls c.pz k c.ws zh hU
       by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,Cy j h1,zm];exact zo
       simp only[i5 h1];exact zo
     . dsimp only[f9];have x:c.ws.length=k+2:=by have:=beq_eq.mp h2;omega
       unfold X5;rw[g4,af];rcases o with hB | hU
       . left
         have zc:∀ (ws0f:ac),ws0f=beq (Z c.ws) p ->
           ∃ m a n b e,c.ws=m.reverse++a::(n.reverse++b::e)/\∃ d:ac,j9 c.ls a.tt b.tt (e7 gd d a b).tt=AB /\
            (n6 M j g p gd k c.pz d a b c.ws (a7 m n e)=AB \/
             (l9 M j g p gd k c.pz ws0f d a b c.ws (a7 m n e)=AB /\
             (ws0f=AB\/h9 p (e7 gd d a b::a::a7 m n e)=AB\/h9 p (e7 gd d a b::b::a7 m n e)=AB))):=fun ws0f zx=>by
          obtain ⟨m,a,n,b,e,hs,d,s⟩:=(F6 ..).mp hB;simp only[AH] at s;rw[G0] at s;dsimp only at s;simp only[i5 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),c7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and] at s;obtain ⟨t,zd,hf,zq⟩:=s;refine ⟨m,a,n,b,e,hs,d,t,?_⟩;rcases zq with ⟨_,zf,hn⟩ | ⟨_,zl,xc,zt,zb,hn⟩ | ⟨_,zk,xb,zt,zb,hn⟩ | ⟨_,zu,v,hn⟩
          . left;unfold n6;simp only[ah];exact ⟨⟨⟨zf,zd⟩,hf⟩,hn⟩
          . right;refine ⟨by unfold l9;simp only[ah,af];exact ⟨zd,inl (inl (inr ⟨⟨⟨⟨⟨xc,zl⟩,zt⟩,zb⟩,hf⟩,hn⟩))⟩,inr (inl zb)⟩
          . right;refine ⟨by unfold l9;simp only[ah,af];exact ⟨zd,inl (inr ⟨⟨⟨⟨⟨xb,zk⟩,zt⟩,zb⟩,hf⟩,hn⟩)⟩,inr (inr zb)⟩
          . right;have zr:b5 AC (e7 gd d a b::a::b::a7 m n e)=oQ (Z c.ws) (e7 gd d a b).s0:=by rw[Ci,<- hs]
            have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have zp:Z c.ws=p:=Cg d i zg ze (beq_eq.mp (by rwa [<- zr]));have zy:ws0f=AB:=by rw[zx,beq_eq.mpr zp]
            have h0eq':oQ p (e7 gd d a b).s0=b5 AC (e7 gd d a b::a::b::a7 m n e):=by rw[<- zp,<- zr]
            refine ⟨by unfold l9;simp only[ah,af];exact ⟨zd,inr ⟨⟨⟨⟨zy,zu⟩,by rw[h0eq'];exact v⟩,hf⟩,hn⟩⟩,inl zy⟩
         have z1:∀ {d a b m n e w},c.ws=m.reverse++a::(n.reverse++b::e)->w ∈ a7 m n e->i6 (p^^^a9 c.ws) w=AC ->
           ¬ (h9 p (e7 gd d a b::a::a7 m n e)=AB\/h9 p (e7 gd d a b::b::a7 m n e)=AB):=fun hs hw hv hd=>by
          rcases hd with hd1 | zo
          . rw[Kf f i hs (inl rfl) hw hv] at hd1;cases hd1
          . rw[Kf f i hs (inr rfl) hw hv] at zo;cases zo
         cases z0:beq (Z c.ws) p
         . dsimp only[CF];rw[Nq]
           cases hf:c.ws.filter (fun w=>!i6 (xor p (a9 c.ws)) w) with
           | nil =>
            rw[o7];apply (v9 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc AC z0.symm;have hK:=u.elim D2 And.left;refine ⟨m,a,n,b,e,hs,?_⟩
            cases d;exact inl ⟨t,(A7 AC AC x hs (by simp)).trans hK⟩;exact inr ⟨t,(A7 AC AB x hs (by simp)).trans hK⟩
           | cons u1 x2=>cases x2 with
            | nil =>
             dsimp only;rw[Mo,o7];apply (v9 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc AC z0.symm;refine ⟨m,a,n,b,e,hs,?_⟩
             have za:AA (AA (n6 M j g p gd k c.pz d a b c.ws (a7 m n e)) (l9 M j g p gd k c.pz AC d a b c.ws (a7 m n e)) (beq b.tt u1.tt)) (l9 M j g p gd k c.pz AC d a b c.ws (a7 m n e)) (beq a.tt u1.tt)=AB:=by
              rcases u with hd | ⟨hk,h0 | z2⟩
              . cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact D2 hd
              . cases h0
              . have xa:beq a.tt u1.tt=AB\/beq b.tt u1.tt=AB:=by
                 by_contra hnot;push Not at hnot;have zz:=cc.mp (hf ▸ (by simp:u1 ∈ [u1]));exact z1 hs (G2 hs zz.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using zz.2) z2
                rcases xa with ha1 | zf;rw[ha1];exact hk;rw[zf];cases beq a.tt u1.tt<;>exact hk
             cases d;exact inl ⟨t,(Da AC x hs).trans za⟩;exact inr ⟨t,(Da AB x hs).trans za⟩
            | cons u2 x1 =>
             obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc AC z0.symm
             cases x1 with
             | nil =>
              dsimp only;rw[Mp,o7];apply (v9 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
              have za:AA (AA (n6 M j g p gd k c.pz d a b c.ws (a7 m n e)) (AA (n6 M j g p gd k c.pz d a b c.ws (a7 m n e)) (l9 M j g p gd k c.pz AC d a b c.ws (a7 m n e)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (n6 M j g p gd k c.pz d a b c.ws (a7 m n e)) (l9 M j g p gd k c.pz AC d a b c.ws (a7 m n e)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=AB:=by
               rcases u with hd | ⟨hk,h0 | z2⟩
               . cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact D2 hd
               . cases h0
               . have qa:a.tt=u1.tt/\b.tt=u2.tt:=by by_contra hnot;obtain ⟨w,hw,hv⟩:=Yi f hs (fun w=>!i6 (p^^^a9 c.ws) w) hf hnot;exact z1 hs hw (by simpa using hv) z2
                 rw[beq_eq.mpr qa.1,beq_eq.mpr qa.2];exact hk
              cases d;exact inl ⟨t,(Db AC x hs).trans za⟩;exact inr ⟨t,(Db AB x hs).trans za⟩
             | cons u3 tl3 =>
              dsimp only;rw[W5,o7];apply (v9 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
              have hd:n6 M j g p gd k c.pz d a b c.ws (a7 m n e)=AB:=by
               rcases u with hd | ⟨_,h0 | z2⟩;exact hd;cases h0;obtain ⟨w,hw,hv⟩:=Yh f hs (fun w=>!i6 (p^^^a9 c.ws) w) hf;exact (z1 hs hw (by simpa using hv) z2).elim
              cases d;exact inl ⟨t,(L7 AC x hs).trans hd⟩;exact inr ⟨t,(L7 AB x hs).trans hd⟩
         . rw[o7];apply (v9 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc AB z0.symm;have hK:=u.elim D2 And.left;refine ⟨m,a,n,b,e,hs,?_⟩
           cases d;exact inl ⟨t,(A7 AB AC x hs (fun _=>beq_eq.mp z0)).trans hK⟩;exact inr ⟨t,(A7 AB AB x hs (fun _=>beq_eq.mp z0)).trans hK⟩
       . exact inr (Ye g gd c.ls c.pz k c.ws x hU)
   . dsimp only[f9];have zi:=beq_eq.mp h3;unfold X4;rw[g4,af];rcases o with hB | hU
     . left;obtain ⟨m,a,n,b,e,hs,d,s⟩:=(F6 ..).mp hB;simp only[AH] at s;rw[G0] at s;dsimp only at s;simp only[X2 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),x4 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,i5 (by omega:succ c.ws.length≠succ (succ (succ k))),c7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and,false_and,or_false] at s;obtain ⟨t,zd,hf,zq⟩:=s
       cases z0:beq (Z c.ws) p
       . rw[W5,o7];apply (v9 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
         have hD:E0 M j g p gd k c.pz d a b c.ws (a7 m n e)=AB:=by
          rcases zq with ⟨zf,zw,zb,hn⟩ | ⟨_,v,_⟩ | ⟨_,v,_⟩
          . unfold E0;simp only[ah];exact ⟨⟨⟨⟨⟨zf,zd⟩,zw⟩,zb⟩,hf⟩,hn⟩
          . exfalso;have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have h0:Z c.ws=p:=Cg d i zg ze (by
             apply au;intro r;rw[f5,ar,aw]
             by_cases hr:r < y.length
             . simp only[hr,decide_true];have h1:=congrArg (·.testBit r) (beq_eq.mp v);rw[F9,u9,aw,decide_eq_true hr] at h1
               have zj:(oQ (oQ (Z (a7 m n e)) (e7 gd d a b).s0) a.s0).testBit r=AB->((Z c.ws).testBit r||(e7 gd d a b).s0.testBit r)=AB:=by
                intro ht;rw[i3,hs,k5,l8,i4,k5,l8,i4];rw[i3,a7,k5,l8,k5,l8] at ht;simp only[f5,c7,ar,af] at ht ⊢;tauto
               exact zj h1
             . simp only[hr,decide_false];have zv:(Z c.ws).testBit r=AC:=by rw[i3,m6];exact List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AB;rw[l7 (i w hw)];simp[hr]
               have zs:(e7 gd d a b).s0.testBit r=AC:=by
                cases d<;>simp[(i a zg).hlo,(i b ze).hlo,o9,hr]
               rw[zv,zs];rfl)
            rw[beq_eq.mpr h0] at z0;cases z0
          . exfalso;have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have h0:Z c.ws=p:=Cg d i zg ze (by
             apply au;intro r;rw[f5,ar,aw]
             by_cases hr:r < y.length
             . simp only[hr,decide_true];have h1:=congrArg (·.testBit r) (beq_eq.mp v);rw[F9,u9,aw,decide_eq_true hr] at h1
               have zj:(oQ (oQ (Z (a7 m n e)) (e7 gd d a b).s0) b.s0).testBit r=AB->((Z c.ws).testBit r||(e7 gd d a b).s0.testBit r)=AB:=by
                intro ht;rw[i3,hs,k5,l8,i4,k5,l8,i4];rw[i3,a7,k5,l8,k5,l8] at ht;simp only[f5,c7,ar,af] at ht ⊢;tauto
               exact zj h1
             . simp only[hr,decide_false];have zv:(Z c.ws).testBit r=AC:=by rw[i3,m6];exact List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=AB;rw[l7 (i w hw)];simp[hr]
               have zs:(e7 gd d a b).s0.testBit r=AC:=by
                cases d<;>simp[(i a zg).hlo,(i b ze).hlo,o9,hr]
               rw[zv,zs];rfl)
            rw[beq_eq.mpr h0] at z0;cases z0
         cases d;exact inl ⟨t,(Cq AC zi hs).trans hD⟩;exact inr ⟨t,(Cq AB zi hs).trans hD⟩
       . apply (Kq zi).2 f;refine ⟨m,a,n,b,e,hs,d,t,?_⟩;unfold y7;simp only[ah,af];refine ⟨zd,?_⟩;rcases zq with ⟨zf,zw,zb,hn⟩ | ⟨zl,v,hn⟩ | ⟨zk,v,hn⟩
         . exact inl (inl ⟨⟨⟨⟨zf,(af ..).mp zw⟩,zb⟩,hf⟩,hn⟩)
         . exact inl (inr ⟨⟨⟨by rw[F9,u9] at v;exact v,zl⟩,hf⟩,hn⟩)
         . exact inr ⟨⟨⟨by rw[F9,u9] at v;exact v,zk⟩,hf⟩,hn⟩
     . exact inr (Yd g gd c.ls c.pz k c.ws i zi hU)
 . rw[h4] at o;simp only[↓reduceIte] at o;dsimp only[f9];have zn:=beq_eq.mp h4
   cases z0:beq (Z c.ws) p;rw[<- i3,z0] at o;simp at o
   dsimp only;rw[<- i3,z0] at o;simp only[↓reduceIte] at o;rw[Kk];obtain ⟨m,a,n,b,e,hs,d,s⟩:=(F6 ..).mp o;simp only[AH] at s;obtain ⟨t,hP⟩:=(Kh d zn).mpr s;apply (v9 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
   cases d;exact inl ⟨t,(Cw AC zn hs).trans hP⟩;exact inr ⟨t,(Cw AB zn hs).trans hP⟩
lemma gX {M zi:ℕ} {xd:ℕ->ad ℕ} {t:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ t,M.testBit pq.1=AB/\zi.testBit pq.1=AB /\
            M.testBit pq.2=AB/\zi.testBit pq.2=AC)
  (xh:∀ p ∈ f,p.1&&&M=p.1/\zi&&&p.1≠0/\zi&&&p.1≠p.1 /\
   1 <= p.2/\¬ j6 (f0 p.1) (g2 p.1) (zi&&&p.1) (p.2 - 1) (xd p.1))
  {k ls pz:ℕ} {zs:W ℕ} {ws:W E}
  (ya:(ws.map BoundedNot.N.tt).Nodup) (xz:∀ w ∈ ws,e9 M t f w)
  (xq:t6 xd f (k+3) pz ws)
  (ua:r3 (f0 M) (g2 M) zi ls zs (ws.map BoundedNot.N.tt).toFinset)
  (uv:zs.length <= k+3) (vc:ws.map BoundedNot.N.tt≠[zi]) :
  ∃ c ∈ j1 M (2^t.length - 1) (i7 f.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map BoundedNot.N.tt).Nodup/\(∀ w ∈ c.ws,e9 M t f w) /\
    t6 xd f (k+2) c.pz c.ws /\
    r3 (f0 M) (g2 M) zi c.ls zs' (c.ws.map BoundedNot.N.tt).toFinset:=by
 have uy:=A5 ua
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=T1 ya ua;exact absurd (by simp[hx]) vc
 | cons z zs' =>
  rcases ua with ⟨s',⟨A,m,vb,xu,xp,hs,rfl⟩,xk⟩;have y:=A5 xk;have xs:z ∉ m:=fun hm=>xp (hs ▸ bw _ hm);have hle':zs'.length <= k+2:=by simp only[bg] at uv;omega
  have yo:=u7 y;rw[bv xs] at yo
  have xm:∀ l < f.length,32 <= a8 pz l :=
   (D0 f.length pz xq.1).mp (G5 xh ya xz xq uy uv)
  let z2:=2^t.length - 1;let gd:=i7 f.length
  have zj:∀ (chkT chkS:ac) (cls zh:ℕ) (g:W E),
    (g.map BoundedNot.N.tt).Nodup->(∀ w ∈ g,e9 M t f w) ->
    (g.map BoundedNot.N.tt).toFinset=insert z m ->
    (chkT=AB->g.length=k+3)->(chkS=AB->g.length=k+2) ->
    ⟨cls,zh,g⟩ ∈ v5 z2 chkT chkS cls zh g:=by
   intro chkT chkS cls zh g hnc o z1 hT hS;unfold v5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Cj hp hnc o (z1 ▸ y) hle' (hS rfl);simp[hd,z2]
   . have h0:=A8 hp hnc o (z1 ▸ y) hle' (hT rfl);simp[h0,z2]
  rcases vb with ⟨a_tt,b_tt,un,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have xx:a_tt ∈ ws.map BoundedNot.N.tt:=az.mp (hs ▸ bx _ (by simp));have um:b_tt ∈ ws.map BoundedNot.N.tt:=az.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yi,rfl⟩:=ay.mp xx;obtain ⟨wb,yh,rfl⟩:=ay.mp um;have up:wa≠wb:=fun he=>un (congrArg BoundedNot.N.tt he)
    have go:∀ {d:ac} {a b:E} {l0 l1 u:W E},
      ws=l0++(a::(l1++(b::u))) ->
      (ws.map BoundedNot.N.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ m ->
      z ∈ f0 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ g:W E,(g.map BoundedNot.N.tt).Nodup->(∀ w ∈ g,e9 M t f w) ->
       (g.map BoundedNot.N.tt).toFinset=insert z m->b5 d g=z2) ->
      ∃ c ∈ q8 M z2 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map BoundedNot.N.tt).Nodup/\(∀ w ∈ c.ws,e9 M t f w) /\
        t6 xd f (k+2) c.pz c.ws /\
        r3 (f0 M) (g2 M) zi c.ls zs' (c.ws.map BoundedNot.N.tt).toFinset:=by
     intro d a b l0 l1 u xe yz hz' u3 ul;let r:=l0++l1++u
     have ze:ws.Perm (a::b::r):=by
      rw[xe];have U:(l0++(a::(l1++(b::u)))).Perm (a::(l0++(l1++(b::u)))):=BT
      have y4:(l0++(l1++(b::u))).Perm (b::(l0++l1++u)):=by
       simpa[bd] using (BT (l₁:=l0++l1) (a:=b) (l₂:=u))
      exact U.trans (y4.cons a)
     have xc:((a::b::r).map BoundedNot.N.tt).Nodup:=(ze.map BoundedNot.N.tt).nodup_iff.mp ya;have xg:a.tt ∉ r.map BoundedNot.N.tt:=fun hm=>(bf.mp xc).1 (cj _ hm);have yf:b.tt ∉ r.map BoundedNot.N.tt:=(bf.mp (bf.mp xc).2).1;have x2:(r.map BoundedNot.N.tt).Nodup:=(bf.mp (bf.mp xc).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xc).1 (by simp[he]);have ug:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e9 M t f a:=xz a (ze.mem_iff.mpr (by simp));have x1:e9 M t f b:=xz b (ze.mem_iff.mpr (by simp));have qa:∀ w ∈ r,e9 M t f w:=fun w hw=>xz w (ze.mem_iff.mpr (by simp[hw]));have z0:=bj.mp hz'
     have uk:m2 M z ws=AB :=
      Me z0.2.1 z0.2.2 (fun hm=>xp (az.mpr hm))
     have ui:j9 ls a.tt b.tt z=AB:=iJ ls a.tt b.tt z u3
     have us:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bk] at z0;rcases z0.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zv⟩:=us;let yn:=if e then a.lo|||b.lo else a.lo&&&b.lo;let ys:=if e then a.hi|||b.hi else a.hi&&&b.hi;let xy:=yn^^^ys;let ym:=yn&&&xy;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let ur:=xy^^^ym;let znc:=m7 f.length^^^zc;let nw:E:=⟨z,yn,ys,ym,xy,ur,za,zb,zc,znc⟩
     have zq:e9 M t f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zv yn ys xy ym ur za zb zc znc nw ⊢
      . subst zv;exact iN zg x1
      . subst zv;exact mN zg x1
     have zw:∀ v,v ∈ r.map BoundedNot.N.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map BoundedNot.N.tt).toFinset=insert a.tt (insert b.tt (r.map BoundedNot.N.tt).toFinset):=by
       ext x;simp[(ze.map BoundedNot.N.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map BoundedNot.N.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ m:=by
       rw[<- ye,<- yz]
      simp only[bh,BE,bk,az] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xg (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let n:ac:=decide (a.tt ∈ m);let zt:ac:=decide (b.tt ∈ m);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yb:=Xf (nw:=nw) e zg x1 zv rfl hz' ze xq xm n zt;have zk:=yb.1;have zl:=yb.2.1
     have yg:∃ g zh,
       g=(match n,zt with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r) /\
       zh=(match n,zt with | false,AC=>zd | true,AC=>zd - a.c | false,AB=>zd - b.c | true,AB=>(zd - a.c) - b.c) /\
       (g.map BoundedNot.N.tt).Nodup/\(∀ w ∈ g,e9 M t f w) /\
       (g.map BoundedNot.N.tt).toFinset=insert z m/\g.length <= k+3:=by
      have zz:z ∉ r.map BoundedNot.N.tt:=fun hm=>xs (zw z |>.mp hm).1;have xt:z≠a.tt:=fun he=>xp (yz ▸ by simp[he])
      have yv:z≠b.tt:=fun he=>xp (yz ▸ by simp[he])
      cases zy:n<;>cases yq:zt
      . have ha':a.tt ∉ m:=by simpa[n] using zy
        have hb':b.tt ∉ m:=by simpa[zt] using yq
        have q:((nw::r).map BoundedNot.N.tt).Nodup:=bf.mpr ⟨zz,x2⟩
        have zn:((nw::r).map BoundedNot.N.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length <= k+3:=by
         rw[<- cd BoundedNot.N.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::r,zd,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;exact qa w hw,zn,s⟩
      . have ha':a.tt ∉ m:=by simpa[n] using zy
        have hb':b.tt ∈ m:=by simpa[zt] using yq
        have q:((nw::b::r).map BoundedNot.N.tt).Nodup :=
         bf.mpr ⟨by simp[nw,yv,zz],bf.mpr ⟨yf,x2⟩⟩
        have zn:((nw::b::r).map BoundedNot.N.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length <= k+3:=by
         rw[<- cd BoundedNot.N.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact x1;exact qa w hw,zn,s⟩
      . have ha':a.tt ∈ m:=by simpa[n] using zy
        have hb':b.tt ∉ m:=by simpa[zt] using yq
        have q:((nw::a::r).map BoundedNot.N.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xt,zz],bf.mpr ⟨xg,x2⟩⟩
        have zn:((nw::a::r).map BoundedNot.N.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length <= k+3:=by
         rw[<- cd BoundedNot.N.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact zg;exact qa w hw,zn,s⟩
      . have ha':a.tt ∈ m:=by simpa[n] using zy
        have hb':b.tt ∈ m:=by simpa[zt] using yq
        have q:((nw::a::b::r).map BoundedNot.N.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xt,yv,zz],bf.mpr ⟨by simp[hab',xg],bf.mpr ⟨yf,x2⟩⟩⟩
        have zn:((nw::a::b::r).map BoundedNot.N.tt).toFinset=insert z m:=by
         ext v;simp only[ca,AP,bh,az,zw,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length <= k+3:=by
         rw[<- cd BoundedNot.N.tt,<- cb q,zn,bv xs];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,q,fun w hw=>by rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact zg;rcases bc.mp hw with rfl | hw;exact x1;exact qa w hw,zn,s⟩
     obtain ⟨g,zh,zu,zo,hnc,o,z1,s⟩:=yg;have hstep_inv':t6 xd f (k+2) zh g:=by rw[zu,zo];exact zk
     have zf:zh&&&gd=gd:=G5 xh hnc o hstep_inv' (z1 ▸ y) hle'
     have xl:zd&&&gd=gd:=by
      rw[D0 f.length zd zl];intro l hl;have yl:=(D0 f.length zh hstep_inv'.1).mp zf l hl
      have hsub_le:a8 zh l <= a8 zd l:=by
       rw[zo];have zr:=n9 zg;have xj:=n9 x1
       have uo:∀ j < f.length,31 <= a8 zd j:=by
        intro j hj;have hq:a8 zd j+a8 nw.c j=a8 pz j+a8 (a.c&&&b.c) j:=(yb.2.2 j hj).2;have:=xm j hj;have:=(n9 zq).2 j hj |>.1;omega
       cases n<;>cases zt
       . exact le_refl _
       . rw[(m5 f.length zd b.c zl xj.1 (fun j hj=>by
          have:=uo j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw[(m5 f.length zd a.c zl zr.1 (fun j hj=>by
          have:=uo j hj;have:=(zr.2 j hj).1;omega)).2 l hl];omega
       . have u1:=m5 f.length zd a.c zl zr.1 (fun j hj=>by
          have:=uo j hj;have:=(zr.2 j hj).1;omega)
         have v1:=m5 f.length (zd - a.c) b.c u1.1 xj.1 (fun j hj=>by
          rw[u1.2 j hj];have:=uo j hj;have:=(zr.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw[v1.2 l hl,u1.2 l hl];omega
      omega
     have xr:b5 d g=z2:=ul g hnc o z1
     have zp:AF (AF (AF 0 (b5 d l0)) (b5 d l1)) (b5 d u)=b5 d r:=by
      simp[r,k5,bl]
     have uq:⟨z,zh,g⟩ ∈ n1 M z2 gd d (k+3) ws.length ls pz ws a b (c7 d a) (c7 d b)
       (AF (AF 0 (b5 d l0)) (b5 d l1)) r u e:=by
      unfold n1
      have hpor':j9 ls a.tt b.tt (if e then AF a.tt b.tt else AD a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zv ⊢<;>simpa[i0,f5,<- zv] using ui
      have hfr':(if e then E3 M z ws else E1 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Xe uk
       . exact Xm uk
      have ux:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xh p hp).2.1 (by rw[h0,BX])
      have u2:(if e then AJ pz (AF (AD a.b b.nc) (AD b.b a.nc))
        else AJ pz (AF (AD a.a b.nc) (AD b.a a.nc)))=zd:=by
       have h1:=gJ ux zg x1 xq.1 xm (fun l hl=>(xq.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yc:AE (AD zd gd) gd=AB:=beq_eq.mpr xl;simp only[hpor',u2,yc,ai,ae,↓reduceIte]
      have xf:AF (AF (AF (AF 0 (b5 d l0)) (b5 d l1)) (b5 d u)) (if d then xy else ym) =
        c7 d nw|||b5 d r:=by
       rw[zp,f5,bm];cases d<;>rfl
      have xv:(⟨if e then AF a.tt b.tt else AD a.tt b.tt,
        if e then AF a.lo b.lo else AD a.lo b.lo,
        if e then AF a.hi b.hi else AD a.hi b.hi,
        AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)),
        AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi),
        AI (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)) (AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))),
        if e then AD a.a b.a else AF a.a b.a,
        if e then AF a.b b.b else AD a.b b.b,
        AF (if e then AD a.a b.a else AF a.a b.a) (if e then AF a.b b.b else AD a.b b.b),
        AI (Nat.shiftRight gd 5) (AF (if e then AD a.a b.a else AF a.a b.a) (if e then AF a.b b.b else AD a.b b.b))⟩:E)=nw:=by
       have uz:gd>>>5=m7 f.length:=Zz f.length
       cases e<;>simp only[↓reduceIte,ae] at zv ⊢<;>simp[nw,zv,yn,ys,xy,ym,ur,za,zb,zc,znc,uz]
      have ut:(if e then AF a.tt b.tt else AD a.tt b.tt)=z:=by
       cases e<;>simp[zv]
      have yt:AD (if e then AF a.lo b.lo else AD a.lo b.lo)
        (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yu:AI (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))
        (AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yr:AF (AF (AF (AF 0 (b5 d l0)) (b5 d l1)) (b5 d u))
        (if d then AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)
         else AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))) =
        c7 d nw|||b5 d r:=by
       cases e<;>simpa[yn,ys,xy,ym,i0,f5,t8] using xf
      rw[xv,ut,yr,zp,yu,yt];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases zy:n<;>cases yq:zt<;>simp only[zy,yq] at zu zo
      . subst zu;subst zo;left;left;left;have zm:AQ (AJ ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1 <= k+3;simp at s;omega);have zx:AE (c7 d nw|||b5 d r) z2=AB:=by simpa[beq_eq,i4] using xr
        have yx:(!(d&&AE ws.length (k+3))||(AE (AF (b5 d r) nw.s0) z2||AE (AF (b5 d r) nw.a0) z2))=AB:=by
         cases yd:d&&AE ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,uu⟩:=ag.mp yd;have hlen0':=beq_eq.mp uu;exact Lz hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,zx,yx,di,↓reduceIte]
        exact zj AC (d&&AE ws.length (k+3)) z zd (nw::r) hnc o z1 (by simp)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;left;right;have zm:AQ ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xb:AE (AD (AJ zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zx:AE (AF (c7 d nw|||b5 d r) (c7 d b)) z2=AB:=by
         rw[beq_eq,f5,<- xr,i4,i4];apply au;intro i;simp only[ar]
         cases (c7 d nw).testBit i<;>cases (b5 d r).testBit i<;>cases (c7 d b).testBit i<;>rfl
        have yw:(!(d&&AE (AK ws.length) (k+3))||t7 z2 (b5 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases yd:d&&AE (AK ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xw⟩:=ag.mp yd;have hlen1':=beq_eq.mp xw;exact Ma hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,xb,zx,yw,CA,di,↓reduceIte]
        exact zj (d&&AE ws.length (k+3)) (d&&AE (AK ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc o z1
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;left;left;right;have zm:AQ ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xb:AE (AD (AJ zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zx:AE (AF (c7 d nw|||b5 d r) (c7 d a)) z2=AB:=by
         rw[beq_eq,f5,<- xr,i4,i4];apply au;intro i;simp only[ar]
         cases (c7 d nw).testBit i<;>cases (b5 d r).testBit i<;>cases (c7 d a).testBit i<;>rfl
        have yw:(!(d&&AE (AK ws.length) (k+3))||t7 z2 (b5 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases yd:d&&AE (AK ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,xw⟩:=ag.mp yd;have hlen1':=beq_eq.mp xw;exact Ma hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,xb,zx,yw,CA,di,↓reduceIte]
        exact zj (d&&AE ws.length (k+3)) (d&&AE (AK ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc o z1
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;right;have zm:AQ (AK ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xb:AE (AD (AJ (AJ zd a.c) b.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zm,xb,di,↓reduceIte]
        exact zj (d&&AE (AK ws.length) (k+3)) (d&&AE (AK (AK ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc o z1
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yp:⟨z,zh,g⟩ ∈ q8 M z2 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yy:⟨z,zh,g⟩ ∈ q8 M z2 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::u)))) [] 0:=by
       apply Xq l0 [] 0 l1 u ⟨z,zh,g⟩;have v2:a7 (l0.reverse++[]) l1.reverse u=r:=by simp[a7,r]
       rw[v2]
       cases e
       . exact inl uq
       . exact inr uq
      rwa [<- xe] at yy
     exact ⟨⟨z,zh,g⟩,yp,zs',hle',hnc,o,hstep_inv',z1 ▸ xk⟩
    unfold j1;simp only[x6];split_ifs with yj hcut0
    . have hlen_t:ws.length=k+4:=beq_eq.mp yj
      have xi:∀ (g:W E),(g.map BoundedNot.N.tt).Nodup->(∀ w ∈ g,e9 M t f w) ->
        (g.map BoundedNot.N.tt).toFinset=insert z m->b5 AC g=z2:=by
       intro g hnc o z1
       have hwr:ws.length <= m.card+2:=by
        rw[<- cd BoundedNot.N.tt,<- cb ya,hs];have h1:=ch ({wa.tt,wb.tt}:ad ℕ) m;have h2:=cw wa.tt {wb.tt};simp at h2;omega
       have uw:g.length=k+3:=by
        rw[<- cd BoundedNot.N.tt,<- cb hnc,z1,bv xs];omega
       exact A8 hp hnc o (z1 ▸ y) hle' uw
      have xa:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases xu with h0 | hm | ud
       . exact inl h0
       . simp only[bh,bk] at hm;rcases hm with h | h
         . exact inr (inl h)
         . exact inr (inr (inl h))
       . exact inr (inr (inr ud))
      obtain ⟨l0,l1,u,xe | xe⟩:=Ni yi yh up
      . exact go xe hs hz xa xi
      . exact go xe (by rw[hs,Finset.pair_comm]) (Mx M wa.tt wb.tt ▸ hz) (by tauto) xi
    . exfalso;have h0:=A8 hp ya xz uy uv (beq_eq.mp yj);simp[h0] at hcut0
    . have xa:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases xu with h0 | hm | ud
       . exact inl h0
       . simp only[bh,bk] at hm;rcases hm with h | h
         . exact inr (inl h)
         . exact inr (inr (inl h))
       . exact inr (inr (inr ud))
      obtain ⟨l0,l1,u,xe | xe⟩:=Ni yi yh up
      . obtain ⟨c,hc,rest_ex⟩:=go xe hs hz xa (fun _ _ o z1=>D6 hp o (z1 ▸ y));exact ⟨c,BU _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go xe (by rw[hs,Finset.pair_comm]) (Mx M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ o z1=>D6 hp o (z1 ▸ y))
        exact ⟨c,BU _ hc,rest_ex⟩
  . have xx:a_tt ∈ ws.map BoundedNot.N.tt:=az.mp (hs ▸ bx _ (by simp));obtain ⟨a,ue,rfl⟩:=ay.mp xx;have z0:=bj.mp hz;have xo:z=M^^^a.tt:=bk.mp z0.1
    have uf:ws.length <= k+3:=by
     rw[<- cd BoundedNot.N.tt,<- cb ya,hs];have:=ch ({a.tt}:ad ℕ) m;rw[cf] at this;omega
    have uk:m2 M z ws=AB :=
     Me z0.2.1 z0.2.2 (fun hm=>xp (az.mpr hm))
    have uh:n2 ls a.tt z=AB:=hX ls a.tt z (by
     rcases xu with h0 | hm | ud
     . exact inl h0
     . exact inr (inl (bk.mp hm))
     . exact inr (inr ud))
    obtain ⟨l0,u,xe⟩:=BM ue;let r:=l0++u;have ze:ws.Perm (a::r):=by rw[xe];exact BT
    have yk:((a::r).map BoundedNot.N.tt).Nodup:=(ze.map BoundedNot.N.tt).nodup_iff.mp ya;have xg:a.tt ∉ r.map BoundedNot.N.tt:=(bf.mp yk).1;have x2:(r.map BoundedNot.N.tt).Nodup:=(bf.mp yk).2;have ug:ws.length=r.length+1:=by simpa using ze.length_eq
    have zg:e9 M t f a:=xz a ue;have qa:∀ w ∈ r,e9 M t f w:=fun w hw=>xz w (ze.mem_iff.mpr (by simp[hw]));let nw:E:=⟨z,z2^^^a.lo,z2^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
    have zq:e9 M t f nw:=by
     subst xo;exact iO (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xh p h).1) zg
    have zw:∀ v,v ∈ r.map BoundedNot.N.tt<->v ∈ m/\v≠a.tt:=by
     intro v
     have ye:(ws.map BoundedNot.N.tt).toFinset=insert a.tt (r.map BoundedNot.N.tt).toFinset:=by
      ext x;simp[(ze.map BoundedNot.N.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map BoundedNot.N.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ m:=by rw[<- ye,<- hs]
     simp only[bh,BE,bk,az] at he;constructor
     . intro hv;have uj:v≠a.tt:=fun h=>xg (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
       . exact absurd h1 uj
       . exact ⟨hr,uj⟩
     . rintro ⟨hv,uj⟩;rcases he.mpr (inr hv) with h1 | hr
       . exact absurd h1 uj
       . exact hr
    let n:ac:=decide (a.tt ∈ m);have yb:=Xn (nw:=nw) (fun p h=>(xh p h).1) zg xo rfl hz ze xq xm n;have zk:=yb.1;have zl:=yb.2.1;have zz:z ∉ r.map BoundedNot.N.tt:=fun hm=>xs (zw z |>.mp hm).1;have xt:z≠a.tt:=fun he=>xp (hs ▸ by simp[he])
    let g:=if n then nw::a::r else nw::r;let zh:=if n then (pz - a.c) - a.c else pz - a.c
    have q:(g.map BoundedNot.N.tt).Nodup:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . exact bf.mpr ⟨zz,x2⟩
     . exact bf.mpr ⟨by simp[nw,xt,zz],bf.mpr ⟨xg,x2⟩⟩
    have o:∀ w ∈ g,e9 M t f w:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . intro w hw;rcases bc.mp hw with rfl | hw;exact zq;exact qa w hw
     . intro w hw;rcases bc.mp hw with rfl | hw;exact zq;rcases bc.mp hw with rfl | hw;exact zg;exact qa w hw
    have z1:(g.map BoundedNot.N.tt).toFinset=insert z m:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . have ha':a.tt ∉ m:=by simpa[n] using zy
       ext v;simp only[ca,AP,bh,az,zw,nw];constructor
       . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
       . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ m:=by simpa[n] using zy
       ext v;simp only[ca,AP,bh,az,zw,nw];constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
       . rintro (rfl | hv);exact inl rfl
         by_cases h1:v=a.tt
         . exact inr (inl h1)
         . exact inr (inr ⟨hv,h1⟩)
    have s:g.length <= k+3:=by
     rw[<- cd BoundedNot.N.tt,<- cb q,z1,bv xs];omega
    have zf:zh&&&gd=gd:=G5 xh q o zk (z1 ▸ y) hle'
    have xl:(pz - a.c)&&&gd=gd:=by
     rw[D0 f.length (pz - a.c) zl];intro l hl;have yl:=(D0 f.length zh zk.1).mp zf l hl
     cases zy:n<;>simp only[zh,zy,↓reduceIte,ae] at yl
     . exact yl
     . have zr:=n9 zg
       have u1:=m5 f.length (pz - a.c) a.c zl zr.1
        (fun j hj=>by rw[(yb.2.2 j hj).2];have:=xm j hj;have:=(zr.2 j hj).1;omega)
       rw[u1.2 l hl] at yl;omega
    have xr:b5 AB g=z2:=D6 hp o (z1 ▸ y)
    have zp:AF (AF 0 (b5 AB l0)) (b5 AB u)=b5 AB r:=by
     simp[r,k5]
    have va:⟨z,zh,g⟩ ∈ v4 M z2 gd AB (k+3) ws.length ls pz ws a (AF 0 (b5 AB l0)) r u:=by
     unfold v4;have hpor':n2 ls a.tt (AI M a.tt)=AB:=by simpa[t8,<- xo] using uh
     have hpz0':AE (AD (AJ pz a.c) gd) gd=AB:=beq_eq.mpr xl;have hfr':m2 M (AI M a.tt) ws=AB:=by simpa[t8,<- xo] using uk
     simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
     have xv:(⟨AI M a.tt,AI z2 a.lo,AI z2 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:E)=nw:=by
      simp[nw,xo]
     have xf:AF (AF (AF 0 (b5 AB l0)) (b5 AB u)) a.s1=c7 AB nw|||b5 AB r:=by
      rw[zp,f5,bm];rfl
     rw[xv,xf,zp,show AI M a.tt=z from xo.symm]
     cases zy:n<;>simp only[g,zh,zy,↓reduceIte,ae] at q o z1 s zf xr ⊢
     . left;have zm:AQ ws.length (k+3)=AB:=ble_eq.mpr uf;have zx:AE (c7 AB nw|||b5 AB r) z2=AB:=by simpa[beq_eq,i4] using xr
       have yx:(!(AB&&AE (AK ws.length) (k+3))||(AE (AF (b5 AB r) a.a0) z2||AE (AF (b5 AB r) a.s0) z2))=AB:=by
        cases yd:AE (AK ws.length) (k+3)
        . simp
        . simp only[ak,ai,ao];have xw:=beq_eq.mp yd;simpa[nw] using Lz hp q o (z1 ▸ y) hle' (by simp;omega)
       simp only[zm,zx,yx,CA,di,↓reduceIte]
       exact zj (AB&&AE ws.length (k+3)) (AB&&AE (AK ws.length) (k+3)) z (pz - a.c) (nw::r) q o z1
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
     . right;have zm:AQ (AK ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xb:AE (AD (AJ (AJ pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zm,xb,di,↓reduceIte]
       exact zj (AB&&AE (AK ws.length) (k+3)) (AB&&AE (AK (AK ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) q o z1
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
        (fun h=>by have xn:=beq_eq.mp (ag.mp h).2;simp;omega)
    have uc:⟨z,zh,g⟩ ∈ r7 M z2 gd AB (k+3) ws.length ls pz ws ws [] 0:=by
     have yy:⟨z,zh,g⟩ ∈ r7 M z2 gd AB (k+3) ws.length ls pz ws (l0++(a::u)) [] 0:=by
      apply eC l0 [] 0 u ⟨z,zh,g⟩;simpa[r] using va
     rwa [<- xe] at yy
    unfold j1;simp only[x6]
    have ub:AE ws.length (k+4)=AC:=by
     cases hb:AE ws.length (k+4)
     . rfl
     . have:=beq_eq.mp hb;omega
    simp only[ub,ae,↓reduceIte];exact ⟨⟨z,zh,g⟩,List.mem_append_right _ uc,zs',hle',q,o,zk,z1 ▸ xk⟩
lemma cA {M d:ℕ} {avM_fn:ℕ->ad ℕ} {h:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  (y:d≠0) (v:d≠M)
  (hp:∀ pq ∈ h,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  (o:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ j6 (f0 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:W ℕ) (ws:W E),
   (ws.map BoundedNot.N.tt).Nodup->(∀ w ∈ ws,e9 M h e w) ->
   t6 avM_fn e k pz ws ->
   r3 (f0 M) (g2 M) d ls zs (ws.map BoundedNot.N.tt).toFinset ->
   zs.length <= k ->
   e8 M d (M^^^d) (2^h.length - 1) (i7 e.length) k ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws g _ _ f i;have u:zs=[]:=AR (by omega);subst u;obtain ⟨x,rfl,hx⟩:=T1 g f;simp[e8,H0,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws g _ _ f i;exact Lj g (A5 f) i
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws g n _ f i;exact aE g (fun w hw=>(n w hw).hsubw) y v (A5 f) i
   | succ k =>
    intro ls pz zs ws g n j f i
    have m:ws.length <= k+4:=by
     have hc:=u7 (A5 f);rw[cb g,cd] at hc;omega
    have s:∀ l < e.length,32 <= a8 pz l :=
     (D0 e.length pz j.1).mp (G5 o g n j (A5 f) i)
    apply @eE M d h e (M^^^d) k ⟨ls,pz,ws⟩
     g n j.1 s m
    rw[af]
    by_cases hg:ws.map BoundedNot.N.tt=[d]
    . left;simp[H0,hg]
    . right;rw[bz];obtain ⟨c,hc,zs',hle',hnc,t,r,q⟩:=gX hp o g n j f i hg;exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc t r q hle'⟩
def w8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AE (AD tt m) 0 then 1 else 0)+64*w8 tt rest
def w9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AE (AD tt m) m then 1 else 0)+64*w9 tt rest
lemma Xy (tt:ℕ) (d:W (ℕ×ℕ)) :
  N8 (w8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[w8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w8;have f:(if AE (AD tt p.1) 0 then 1 else 0) <= 1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,co,cp];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[n5];simp only[BH]
     have hm:((if AE (AD tt p.1) 0 then 1 else 0)+64*w8 tt e) % 64 =
       (if AE (AD tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[n4]
     have hd:((if AE (AD tt p.1) 0 then 1 else 0)+64*w8 tt e)/64 =
       w8 tt e:=by omega
     rw[hd];simpa[BI] using ih.2 l (df hl)
lemma Xz (tt:ℕ) (d:W (ℕ×ℕ)) :
  N8 (w9 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[w9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w9;have f:(if AE (AD tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,co,cp];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[n5];simp only[BH]
     have hm:((if AE (AD tt p.1) p.1 then 1 else 0)+64*w9 tt e) % 64 =
       (if AE (AD tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[n4]
     have hd:((if AE (AD tt p.1) p.1 then 1 else 0)+64*w9 tt e)/64 =
       w9 tt e:=by omega
     rw[hd];simpa[BI] using ih.2 l (df hl)
lemma Mv {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W E} (o:∀ w ∈ ws,e9 M h d w) (i:ws.length <= 63) :
  g9 ws < 64^d.length /\
  ∀ l < d.length,a8 (g9 ws) l=g5 ws l/\g5 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g9,g5,W3],by simp[g5]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e9 M h d x:=fun x hx=>o x (cj _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n9 k
  have j:=Ch d.length w.c (g9 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change a8 (w.c+g9 e) l=a8 w.c l+g5 e l /\
   a8 w.c l+g5 e l <= e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
end
end PEqualNP.Library.Contrib.SixBySixFramework.Unrestricted
