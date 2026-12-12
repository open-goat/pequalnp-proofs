import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Witness-pair reduction and cover DAGs inspired by odinfree, PR #219029, Apache-2.0.
Cover and proof contributions: gbw and bose317.
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.L_meta_133967_aux
open Bool renaming rec → AA, false_and → BF, noConfusion → BM, or_eq_false_iff → BN, toNat_true → BO, or_false → CB, and_true → CC, and_self → CD
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BE, and_zero → BT, le_succ_of_le → BX, zero_or → BY, xor_assoc → CA, mul → CE, beq_refl → CF, pow → CG
open List renaming append_nil → AE, range → AF, rec → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, mem_flatMap → AZ, getD_cons_zero → BA, getD_cons_succ → BB, filter_sublist → BC, append_of_mem → BD, any_eq_false → BG, length_pos_of_mem → BH, getElem?_eq_none → BI, mem_append_right → BJ, reverse_nil → BK, perm_middle → BL, toFinset_cons → BV, mem_singleton → BW, getElem?_map → BZ
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BP, notMem_empty → BQ, empty_subset → BR, image_insert → BS, insert_comm → BU
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev aa:=Bool
abbrev ab:=Finset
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
variable {α:Type} [DecidableEq α] (bop:α->α->ab α) (uop:α->ab α) (goal:α)
def h8:ℕ->ℕ->ab α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>h8 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,h8 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,h8 k (nu - 1) (insert z av))
def j9:ℕ->ℕ->ab α->ab α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>j9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,j9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,j9 u (un - 1) (insert z d) av)
def An (isU:aa) (A:ab α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def m5 (isU:aa) (s:ab α) (z:α) (s':ab α):Prop:=∃ A d:ab α,An bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def f9:ℕ->W α->ab α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (m5 bop uop false s z s'/\f9 nu zs s') \/
   (0 < nu/\m5 bop uop true s z s'/\f9 (nu - 1) zs s')
variable {bop uop goal}
lemma H2 {k e d:ℕ} {o:ab α} (h:h8 bop uop goal k e o) (g:e<=d):h8 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f | ⟨a,m,b,q,l,z,j,c⟩ | ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma L9 {k n c nu2:ℕ} {f:ab α} (h:h8 bop uop goal k c f) (e:k<=n) (d:c<=nu2):h8 bop uop goal n nu2 f:=by
 have i:h8 bop uop goal k nu2 f:=H2 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma R6 {k nu:ℕ} {f e:ab α} (h:h8 bop uop goal k nu f) (c:f ⊆ e):h8 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g | ⟨a,o,b,p,m,z,l,d⟩ | ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bw z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bw z c)⟩)
lemma En {u un:ℕ} {d j i:ab α} (h:j9 bop uop u un d j) (f:i ⊆ j):j9 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e | ⟨a,p,b,q,o,z,m,c⟩ | ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Pb {u un m f:ℕ} {d r:ab α} (p:j9 bop uop u un d r) (s:h8 bop uop goal m f r):h8 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using H2 (R6 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e | ⟨a,o,b,j,l,z,i,c⟩ | ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Ok {u un:ℕ} {c d:ab α} (h:j9 bop uop u un c d):j9 bop uop (u+1) un c d:=inl h
lemma Oo {u un:ℕ} {d g:ab α} (h:j9 bop uop u un d g) {a b z:α} (s:a ∈ g) (r:b ∈ g) (o:a≠b) (p:z ∈ bop a b):j9 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bw z h⟩)
 | succ u i =>
  rcases h with e | ⟨x,l,y,q,j,w,m,c⟩ | ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Op {u un:ℕ} {d m:ab α} (h:j9 bop uop u un d m) {a z:α} (r:a ∈ m) (p:z ∈ uop a):j9 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bw z h⟩)
 | succ u f =>
  rcases h with e | ⟨x,i,y,q,g,w,j,c⟩ | ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Oe {u un:ℕ} {h s m:ab α} {z:α} {e:aa} (o:j9 bop uop u un h s) (p:m5 bop uop e s z m):j9 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cj;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using En (Oo o l q j i) (bw z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using En (Op o l i) (bw z d)
lemma Of {d c:ℕ} {g:W α} {s:ab α} (h:f9 bop uop goal d g s) (i:d<=c):f9 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩ | ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Ox {k nu:ℕ} {l:ab α} (h:h8 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,f9 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r | ⟨a,ha,b,hb,a0,z,hz,j⟩ | ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BX d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BX d,t,sub,g⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases aN.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (aN.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:=({a,b}:ab α) ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inl ⟨⟨{a,b},c,⟨a,b,a0,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BP f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BX d,t,sub,Of g (by omega)⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases aN.mp (p o) with rfl | y
       . exact False.elim (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=Finset.mem_erase.mp o;exact (aN.mp (p hu'.2)).resolve_left hu'.1
      let s:ab α:={a} ∪ c;have q:s ⊆ l:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inr ⟨v,⟨{a},c,⟨a,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BP f] using g
lemma Nx {nu:ℕ} {j:W α} {s:ab α} (h:f9 bop uop goal nu j s):h8 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cu goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩ | ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,R6 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,R6 m e⟩)
lemma l9 {nu:ℕ} {g:W α} {s:ab α} (h:f9 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a,b}:ab α) c;have o:=cm a {b};simp only[bv] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a}:ab α) c;simp only[bv,aF] at m ⊢;omega
lemma aY (D:α->Prop) (o:D goal) (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) (f:∀ a,∀ z ∈ uop a,D z->D a) {nu:ℕ} {j:W α} {s:ab α} (h:f9 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases aN.mp c with rfl | c
    . rcases g a b w l i with q | p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases aN.mp c with rfl | c
    . exact ⟨a,bo _ (by simp),f a w l i⟩
    . exact ⟨w,bn _ c,i⟩
lemma aZ (D:α->Prop) (o:D goal) (d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {e:W α} {s:ab α} (h:f9 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩ | ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases aN.mp f with rfl | f
    . rcases d a b w m j with q | p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma Er (D:α->Prop) (v:D goal) (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b) {nu:ℕ} {g:W α} {s:ab α} (h:f9 bop uop goal nu g s) (p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=l9 f;rw[bm e] at l;have o:=bx ({a,b}:ab α) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases aN.mp j with rfl | j
    . rcases i a b w t q with ha | y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=l9 f;rw[bm e] at l;have o:=bx ({a}:ab α) c;simp only[bv,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ) (goal:ℕ)
def R9 (isU:aa) (ls:ℕ) (s:ab ℕ) (z:ℕ) (s':ab ℕ):Prop:=∃ A d:ab ℕ,An bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->ℕ->W ℕ->ab ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (R9 bop uop false ls s z s'/\i9 nu z zs s') \/
   (0 < nu/\R9 bop uop true ls s z s'/\i9 (nu - 1) z zs s')
variable {bop uop goal}
lemma j7 {nu p:ℕ} {j:W ℕ} {s:ab ℕ} (h:i9 bop uop goal nu p j s):f9 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩ | ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma bH {nu m:ℕ} {i:W ℕ} {s:ab ℕ} (h:i9 bop uop goal nu m i s) (l:s.card=i.length+1):i9 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩ | ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=l9 (j7 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bx ({a,b}:ab ℕ) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=l9 (j7 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bx ({a}:ab ℕ) c;rw[j] at l;simp only[bv,aF] at t l;omega
lemma cL {o m:aa} {s0 s1 f4:ab ℕ} {c j:ℕ} (h1:m5 bop uop o s0 c s1) (h2:m5 bop uop m s1 j f4) (b2:¬ R9 bop uop m c s1 j f4):(∃ d2 ⊆ s0,m5 bop uop o d2 c f4)\/(j < c/\∃ sm,m5 bop uop m s0 j sm/\m5 bop uop o sm c f4):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bz _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cp (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2 ∪ r2:=s ▸ a1 ▸ bz _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BP z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bn _ t)
 have d:r1=A2 ∪ Q:=by
  ext x
  have c1:x ∈ insert c r1<->x ∈ insert c (A2 ∪ Q):=by
   have:insert c r1=A2 ∪ insert c Q:=by rw[<- a1,s,<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=c
  . subst hx;simp[r,f,a0]
  . simpa[aN,hx] using c1
 by_cases q:j ∈ s0
 . left;have p:j ∉ r1:=fun t=>g (a1 ▸ AM t);have y:j ∈ A1:=(Finset.mem_union.mp (l ▸ q)).resolve_right p;refine ⟨A1 ∪ Q,?_,A1,insert j Q,b0,?_,?_,?_⟩
   . rw[l,d];exact AN cj
   . intro t;exact i (l ▸ (AN (d ▸ cj)) t)
   . ext x;simp only[AX,aN];constructor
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
   . rw[l,d];ext x;simp only[AX];exact or_left_comm
   . intro t;rcases aN.mp t with he | c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ cj)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BU]
def N0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\N0 xs ys)
 | _,_=>False
lemma bG (c:W ℕ) {e d:W ℕ} (h:N0 e d):N0 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma cZ:∀ (t:ℕ) (P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ N0 m h:=by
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
def o4 (bop:ℕ->ℕ->ab ℕ) (uop:ℕ->ab ℕ):ℕ->W ℕ->ab ℕ->ab ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (m5 bop uop false s0 z sm/\o4 bop uop un zs sm s) \/
   (0 < un/\m5 bop uop true s0 z sm/\o4 bop uop (un - 1) zs sm s)
lemma bS {d e:ℕ} {p q:W ℕ} {f l j:ab ℕ} (r:o4 bop uop d p f l) (s:o4 bop uop e q l j):o4 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩ | ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma cM {un:ℕ} {c:aa} {p:W ℕ} {f e d:ab ℕ} {z:ℕ} (h:o4 bop uop un p f e) (g:m5 bop uop c e z d):o4 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply bS h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma aR {d e:ℕ} {p q:W ℕ} {f j:ab ℕ} (o:o4 bop uop d p f j) (r:f9 bop uop goal e q j):f9 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩ | ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma bC {un:ℕ} {p:W ℕ} {f r s:ab ℕ} (m:r ⊆ f) (h:o4 bop uop un p r s):j9 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ) (u d c:ℕ) (o l:ab ℕ),
   j9 bop uop u d f o->o4 bop uop c p o l ->
   j9 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩ | ⟨a0,j,i⟩⟩
   . have hr':=Oe q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Oe q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma aV:∀ (L:W ℕ) (un:ℕ) (o:ℕ) (e s:ab ℕ),o4 bop uop un (L++[o]) e s->∃ (f:aa) (c:ℕ) (d:ab ℕ),c+f.toNat=un/\o4 bop uop c L e d/\m5 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ci] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩ | ⟨r,m,h0,rfl⟩⟩
  . exact ⟨false,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨true,0,e,by simp only[BO];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩ | ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma bQ {o t:ℕ} {d3 s0:ab ℕ} {g:W ℕ} (p0:s0 ⊆ d3) (c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ f9 bop uop goal o zs s) (b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,f9 bop uop goal o ys l3)->¬ N0 ys g):∀ (l:W ℕ) (m:W ℕ) (h f:ℕ) (s:ab ℕ),h+f<=o->m++l=g->g.length=t->o4 bop uop h m s0 s->f9 bop uop goal f l s->i9 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:aa) (i:ℕ) (c:ab ℕ),
    p.toNat+i<=f ->
    m5 bop uop p s z2 c ->
    f9 bop uop goal i l c ->
    R9 bop uop p (m.getLastD 0) s z2 c /\
    i9 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:R9 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,f4,hz,hs,s1⟩;exact ⟨A,m0,f4,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      aV d.reverse h z1 s0 s (hp ▸ b0)
     rcases cL o0 r p2 with ⟨l3,e4,q⟩ | ⟨t2,sm,d1,c3⟩
     . have k0:j9 bop uop d.reverse.length e1 d3 l3 :=
        En (bC p0 a0) e4
       have a2:f9 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BO];omega,q,by simpa using e⟩⟩
       have l1:h8 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Nx a2
       have h0:h8 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        H2 (Pb k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Ox h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:f9 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:f9 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BO];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BO];omega,d1,by simpa using h1⟩⟩
       have e3:f9 bop uop goal o ys s0 :=
        Of (aR a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:N0 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact bG d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':o4 bop uop (h+p.toNat) (m++[z2]) s0 c:=cM b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩ | ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y false f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y true (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma Oy {k nu:ℕ} {g:ab ℕ} (h:h8 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,i9 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Ox h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,f9 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,f9 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ f9 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  cZ t (fun xs=>∃ s ⊆ g,f9 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=bQ y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma g6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma eX {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma Y8 {α:Type} {f:α->ℕ} {goal:ℕ} {c:W α} (g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=br g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma fE {α:Type} {a b:α} {f:W α} (m:a ∈ f) (j:b ∈ f) (l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aw] at m j;rcases m with rfl | i
  . rcases j with rfl | e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BD e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl | e
    . obtain ⟨d,c,rfl⟩:=BD i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h | h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma f7 (a b:ℕ):land a b=a&&&b:=rfl
lemma g2 (a b:ℕ):lor a b=a|||b:=rfl
lemma n6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma k5 {α:Type} (f t:α) (c:aa):(AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma Ab (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma m8 (x:ℕ):c7 x 0=x % 64:=by rw[Ab];simp
lemma m7 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by rw[Ab,Ab,Nat.div_div_eq_div_mul,cf,cg]
lemma v8 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by unfold c7;apply ao;intro r;simp only[al,BE];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma t9 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by unfold c7;apply ao;intro r;simp only[al,an,BE];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ep:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c7 x l+c7 y l < 64)->x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using o);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using j);have h0:x % 64+y % 64 < 64:=by simpa[m8] using c 0 (AH L)
  have d:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l h=>by
   simpa[m7] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cf,cg]
    omega
  . cases l with
    | zero=>rw[m8,m8,m8,f]
    | succ l=>rw[m7,m7,m7,g];exact e l (ct h)
lemma k7:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c7 y l<=c7 x l)->x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using m);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using q);have h0:y % 64<=x % 64:=by simpa[m8] using g 0 (AH L)
  have c:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l e=>by
   simpa[m7] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cd (by simpa[cf,cg] using v);have hb':b/64 < 64^k:=cd (by simpa[cf,cg] using t);have hhd:b % 64<=a % 64:=by simpa[m8] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[m7] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[m8,m8,m8,f]
  | succ l=>rw[m7,m7,m7,j];exact d l (ct e)
def g8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g8 L
lemma y6:∀ (L x:ℕ),x < 64^L->(x&&&g8 L=g8 L<->∀ l < L,32<=c7 x l):=by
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
    | zero=>rw[m8];exact z
    | succ l=>rw[m7];exact m l (ct p)
  . intro h;exact ⟨by simpa[m8] using h 0 (AH L),
     fun l p=>by simpa[m7] using h (l+1) (AY p)⟩
lemma q6 {x y L:ℕ} (c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Gf {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Ad {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma dK {x y:ℕ} (hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma bY {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma cN {f e d c:ℕ} (h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl | rfl<;>rcases (by omega:e=0\/e=1) with rfl | rfl <;>
 rcases (by omega:d=0\/d=1) with rfl | rfl<;>rcases (by omega:c=0\/c=1) with rfl | rfl<;>decide
lemma dL {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma dP {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma p4 {x y L:ℕ} (e:x < 64^L) (d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def n1:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n1 n
lemma Nw (L l:ℕ) (e:l < L):c7 (n1 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold n1;cases l with
  | zero=>rw[m8];omega
  | succ l =>
   rw[m7];have c:(1+64*n1 L)/64=n1 L:=by omega
   rw[c];exact d l (ct e)
lemma aU (L:ℕ):g8 L=32*n1 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g8 n1;rw[c];omega
lemma cE (L:ℕ):shiftRight (g8 L) 5=n1 L:=by
 change (g8 L)>>>5=n1 L;rw[Nat.shiftRight_eq_div_pow,aU];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Py (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by unfold c7;apply ao;intro r;simp only[al,aq,BE];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma bZ:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using e);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using d);have h0:x % 64=y % 64:=by simpa[m8] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[m7] using c (l+1) (AY h))
  omega
lemma dQ {e g c f:ℕ} (o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cs.mp o with rfl | rfl <;>
 rcases cs.mp m with rfl | rfl <;>
 rcases cs.mp l with rfl | rfl <;>
 rcases cs.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma eA {g e f c:ℕ} (o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cs.mp o with rfl | rfl <;>
 rcases cs.mp m with rfl | rfl <;>
 rcases cs.mp l with rfl | rfl <;>
 rcases cs.mp j with rfl | rfl <;>
 first | exact False.elim (i ⟨rfl,rfl⟩) | exact False.elim (h ⟨rfl,rfl⟩) | decide
lemma Z6 (a b:ℕ):a<=a|||b:=by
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
lemma L2 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z6 (a&&&b) a
lemma Es (a b:ℕ):a&&&b<=b:=by rw[bf];exact L2 b a
lemma Fw {a b:ℕ} (h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact Z6 a b
end BitPacked
section MaskOps
def d6 (M a b:ℕ):ab ℕ:=({a&&&b,a|||b}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def e5 (M a:ℕ):ab ℕ:=({M^^^a}:ab ℕ).filter (fun z=>z≠0/\z≠M)
def g7 (M:ℕ) (av:ab ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma eZ (M a b:ℕ):d6 M a b=d6 M b a:=by simp[d6,bf,bd,Finset.pair_comm]
lemma y9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma D7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L8 {M c:ℕ} (d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma S2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Oq {M c:ℕ} (o:ab ℕ) {a b z:ℕ} (r:g7 c o (a&&&c)) (p:g7 c o (b&&&c)) (q:z ∈ d6 M a b):g7 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ d6 c t s):=by
 simp only[d6,ba,aN,bb] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl | rfl
     . rw[y9] at l f ⊢;rcases r with j | i | e
       . simp[j] at l
       . left;rw[i,bf,y9];simpa[ce] using p
       . rcases p with h | g | d
         . simp[h] at l
         . left;rw[g,be,ce];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,ce];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
     . rw[D7] at l f ⊢;rcases r with j | i | e
       . left;rw[j,BY];exact p
       . rw[i,bd,S2 (by rw[be,ce])] at f;exact absurd rfl f
       . rcases p with h | g | d
         . left;rw[h,cl];exact inr (inr e)
         . rw[g,S2 (by rw[be,ce])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
lemma Os {M c:ℕ} (d:c&&&M=c) (h:ab ℕ) {a z:ℕ} (m:g7 c h (a&&&c)) (i:z ∈ e5 M a):g7 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ e5 c o):=by
 simp only[e5,ba,bb] at i;rcases i with ⟨rfl,_⟩;rw[L8 d];rcases m with g | f | e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,ba.mpr ⟨cu _,l,j⟩⟩
def f3 (M' w:ℕ):aa:=decide (w&&&M'=0\/w&&&M'=M')
lemma y8 (c w:ℕ):f3 c w=true<->(w&&&c=0\/w&&&c=c):=by unfold f3;simp
lemma Fm {d x y:ℕ} {c:ab ℕ} (h:g7 d c y):g7 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma Z1 {c a b z:ℕ} {h:ab ℕ} (d:f3 c a=true) (e:g7 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):g7 c h (z&&&c):=by
 rcases (y8 c a).mp d with g | f<;>rcases i with rfl | rfl
 . rw[y9,g];exact inl (by simp)
 . rw[D7,g,BY];exact e
 . rw[y9,f,bf,be,ce];exact e
 . rw[D7,f,bd,S2 (by rw[be,ce])];exact inr (inl rfl)
lemma El {M d f:ℕ} (c3:d&&&M=d) (h3:f&&&d≠0) (e4:f&&&d≠d):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ) (t:ab ℕ),f9 (d6 M) (e5 M) f nu zs s->(∀ w ∈ s,g7 d t (w&&&d))->∃ m,m+(s.filter (fun w=>f3 d w=true)).card<=zs.length/\h8 (d6 d) (e5 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:f3 d f=false:=by cases h:f3 d f;rfl;exact ((y8 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:ab ℕ).filter (fun w=>f3 d w=true)=∅:=by ext x;simp only[ba,bb,BQ,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cu _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:ab ℕ},(∀ w ∈ c,g7 d t (w&&&d))->∀ w ∈ insert z c,g7 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (aN.mp hw).elim (fun he=>he ▸ inr (inr (bz _ _))) (fun k1=>Fm (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩ | ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>f3 d w=true)).card <= (c.filter (fun w=>f3 d w=true)).card+(if f3 d a=true then 1 else 0)+(if f3 d b=true then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bx (({a,b}:ab ℕ).filter (fun w=>f3 d w=true)) (c.filter (fun w=>f3 d w=true))
     have k2:(({a,b}:ab ℕ).filter (fun w=>f3 d w=true)).card <= (if f3 d a=true then 1 else 0)+(if f3 d b=true then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (cm _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>f3 d w=true)).card=(c.filter (fun w=>f3 d w=true)).card+(if f3 d z=true then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[d6] using (ba.mp hz).1
    have v:f3 d a=true->f3 d b=true->f3 d z=true:=fun j l=>by
     rw[y8] at j l ⊢;rcases d3 with rfl | rfl
     . rw[y9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[D7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases y:f3 d a=true\/f3 d b=true\/f3 d z=true
    . have i:g7 d t (z&&&d):=by
       rcases y with j | l | b2
       . exact Z1 j a1 d3
       . exact Z1 l o (d3.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd])))
       . exact ((y8 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:f3 d a<;>cases l:f3 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cw.mpr j,cw.mpr l,cw.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Oq t o a1 hz with i | ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g7 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bb.mp (ba.mp hz).1
    have q:f3 d z=f3 d a:=by
     rw[e3,Bool.eq_iff_iff,y8,y8,L8 c3];constructor
     . rintro (h0 | h1);right;simpa[<- CA] using congrArg (d^^^·) h0;left;simpa[<- CA] using congrArg (d^^^·) h1
     . rintro (h0 | h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>f3 d w=true)).card <= (c.filter (fun w=>f3 d w=true)).card+(if f3 d a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bx (if f3 d a=true then {a} else ∅) (c.filter (fun w=>f3 d w=true));split_ifs at hu ⊢<;>simp only[bv,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>f3 d w=true)).card=(c.filter (fun w=>f3 d w=true)).card+(if f3 d a=true then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    by_cases j:f3 d a=true
    . have i:g7 d t (z&&&d):=((y8 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,H2 r (by omega)⟩
    . rcases Os c3 t o hz with i | ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,H2 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def u9:W aa->ℕ
 | []=>0
 | b::l=>b.toNat+2*u9 l
lemma Fs (l:W aa) (i:ℕ):(u9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[u9]
 | cons b l c =>
  cases i with
  | zero=>simp only[u9,Nat.testBit_zero,BA];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BB,<- c i];congr 1;simp only[u9];cases b
   . simp
   . simp;omega
lemma Bu (w p:ℕ):beq (land w (CG 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def o2 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CE 2 ih)) (CE 2 ih) (beq (land w (CG 2 pq.1)) 0)) d
def n9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CE 2 ih)) (CE 2 ih) (beq (land w (CG 2 pq.2)) 0)) d
lemma oQ (c:W (ℕ×ℕ)) (w:ℕ):o2 c w=u9 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CE 2 (o2 e w))) (CE 2 (o2 e w)) (beq (land w (CG 2 d.1)) 0)=_;rw[Bu,f,bq,u9];cases w.testBit d.1<;>simp
lemma oP (c:W (ℕ×ℕ)) (w:ℕ):n9 c w=u9 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CE 2 (n9 e w))) (CE 2 (n9 e w)) (beq (land w (CG 2 d.2)) 0)=_;rw[Bu,f,bq,u9];cases w.testBit d.2<;>simp
lemma Pl {α:Type} (l:W α) (f:α->aa) (r:ℕ):(l.map f).getD r false=if h:r < l.length then f l[r] else false:=by simp only[cn,BZ];by_cases h:r < l.length<;>simp[h]
lemma p6 (c:W (ℕ×ℕ)) (w r:ℕ):(o2 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else false:=by rw[oQ,Fs,Pl]
lemma p5 (c:W (ℕ×ℕ)) (w r:ℕ):(n9 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else false:=by rw[oP,Fs,Pl]
lemma fN (c:W (ℕ×ℕ)) (a b:ℕ):o2 c (a&&&b)=o2 c a&&&o2 c b:=by apply ao;intro r;rw[al,p6,p6,p6];split_ifs<;>simp
lemma fY (c:W (ℕ×ℕ)) (a b:ℕ):o2 c (a|||b)=o2 c a|||o2 c b:=by apply ao;intro r;rw[an,p6,p6,p6];split_ifs<;>simp
lemma fL (c:W (ℕ×ℕ)) (a b:ℕ):n9 c (a&&&b)=n9 c a&&&n9 c b:=by apply ao;intro r;rw[al,p5,p5,p5];split_ifs<;>simp
lemma fX (c:W (ℕ×ℕ)) (a b:ℕ):n9 c (a|||b)=n9 c a|||n9 c b:=by apply ao;intro r;rw[an,p5,p5,p5];split_ifs<;>simp
lemma fP {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.1=true) (a:ℕ):o2 c (M^^^a)=(2^c.length - 1)^^^o2 c a:=by
 apply ao;intro r;rw[aq,ap,p6,p6];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
lemma fM {M:ℕ} {c:W (ℕ×ℕ)} (f:∀ e ∈ c,M.testBit e.2=true) (a:ℕ):n9 c (M^^^a)=(2^c.length - 1)^^^n9 c a:=by
 apply ao;intro r;rw[aq,ap,p5,p5];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
end Encoding
structure H where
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
structure g1 where
 ls:ℕ
 pz:ℕ
 ws:W H
 deriving DecidableEq
inductive Z where
 | nil:Z
 | cons:H->ℕ->ℕ->ℕ->ℕ->Z->Z
section FastEval
lemma f8 {α}(a b:α):(if True then a else b)=a:=rfl
lemma h6 {α}(a b:α):(if false=true then a else b)=b:=rfl
def Y2 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Gx {α:Type}(n:ℕ)(f:ℕ->α):Y2 n f=f n:=rfl
lemma f2 (x y:aa):AA y true x=(x||y):=by cases x<;>rfl
lemma fW (x y:aa):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma Fi {c t:aa}(h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma dR {c t:aa}(e:c=true)(d:t=true):AA false t c=true:=by rw[e];exact d
def i6 (a b c d:ℕ):aa:=AA (AA (AA (AA true false (ble d a)) true (beq c a)) true (beq b a)) true (beq a 0)
def A5 (a b c:ℕ):aa:=AA (AA (AA true false (ble c a)) true (beq b a)) true (beq a 0)
lemma fQ (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):i6 c a b s=true:=by unfold i6;simp only[k5];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma fD (c a s:ℕ)(h:c=0\/c=a\/c < s):A5 c a s=true:=by unfold A5;simp only[k5];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Af (c a b s:ℕ):i6 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by unfold i6;simp only[k5];by_cases i:beq c 0=true;{simp[beq_eq.mp i]};{simp only[i,h6];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true;{simp[beq_eq.mp h]};{simp only[h,h6];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true;{simp[beq_eq.mp g]};{simp only[g,h6];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def d8 (b:aa)(a:H):ℕ:=AA a.s0 a.s1 b
def a8 (c:aa)(b:W H):ℕ:=AG 0 (fun d _ a=>lor (d8 c d) a) b
lemma z6 (d:aa):a8 d []=0:=rfl
lemma o5 (d:aa)(w:H)(c:W H):a8 d (w::c)=(d8 d w)|||a8 d c:=rfl
lemma v9 (d:aa)(c e:W H):a8 d (c++e)=a8 d c|||a8 d e:=by induction c with | nil=>simp[z6] | cons x xs f=>simp[o5,f,bc]
lemma R7 (d:aa)(l:W H):a8 d l.reverse=a8 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[ay,v9,c,o5,o5,z6,cl,bd]
lemma j3 (d:aa)(c:W H)(r:ℕ):(a8 d c).testBit r=c.any (fun w=>(d8 d w).testBit r):=by induction c with | nil=>simp[z6] | cons w c e=>simp[o5,e]
def a6 (b:W H):ℕ:=AG 0 (fun c _ a=>lor c.s0 a) b
def c6 (b:W H):ℕ:=AG 0 (fun c _ a=>lor c.s1 a) b
lemma i7 (c:W H):a6 c=a8 false c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s0 (a6 c)=lor w.s0 (a8 false c);rw[d]
lemma M6 (c:W H):c6 c=a8 true c:=by induction c with | nil=>rfl | cons w c d=>change lor w.s1 (c6 c)=lor w.s1 (a8 true c);rw[d]
def g4:W H->ℕ | []=>0 | w::tl=>lor w.tt (g4 tl)
lemma Q9 {w:H}{c:W H}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=true):(g4 c).testBit r=true:=by induction c with | nil=>cases e | cons x tl f =>{simp only[g4,g2,an,ad];rcases aw.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Pf {w:H}{e:W H}(d:w ∈ e):w.tt<=g4 e :=
 Fw (fun _ c=>Q9 d c)
lemma cP {x:ℕ}{w:H}{f:W H}(e:w ∈ f):lor x w.tt<=lor x (g4 f) :=
 Fw fun r h=>by
  simp only[g2,an,ad] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (Q9 e d)
lemma cQ {a b:H}{g:W H}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=g4 g :=
 Fw fun r h=>by
  simp only[g2,an,ad] at h
  rcases h with f | e
  . exact Q9 d f
  . exact Q9 c e
def d9:W H->ℕ | []=>0 | w::tl=>w.s1|||d9 tl
def b9:W H->ℕ | []=>0 | w::tl=>(w.s1&&&d9 tl)|||b9 tl
lemma Z9 (c d:W H):d9 (c++d)=d9 c|||d9 d:=by induction c with | nil=>simp[d9] | cons w tl e=>simp[d9,e,bc]
lemma Fr (d c:W H):b9 (d++c)=(d9 d&&&d9 c)|||b9 d|||b9 c:=by induction d with | nil=>simp[d9,b9] | cons w e f=>simp only[cb,b9,d9,Z9,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>cases (b9 e).testBit r<;>cases (b9 c).testBit r<;>rfl
lemma Fl (l:W H):d9 l.reverse=d9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Z9,c];simp[d9,bd]
lemma v6 (c:W H):d9 c=c6 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||d9 d=lor w.s1 (c6 d);rw[e];rfl
lemma Ps (l:W H):b9 l.reverse=b9 l:=by induction l with | nil=>rfl | cons w tl c=>rw[ay,Fr,Fl,c];simp only[d9,b9,cl,BT];rw[bf,bd]
lemma Fp (c:W H)(r:ℕ):(d9 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[d9] | cons w tl d=>simp[d9,d]
lemma L0 (i:W H)(r:ℕ):(b9 i).testBit r=false->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=true->t.s1.testBit r=true->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[b9,an,al,BN,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl | d<;>rcases aw.mp j with rfl | c;{rfl};{exfalso;have m:(d9 q).testBit r=true:=by{rw[Fp,bp];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(d9 q).testBit r=true:=by{rw[Fp,bp];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def r6 (d:W H)(a b:ℕ)(f:ℕ->ℕ->aa):aa:=AG (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma z3 (c:W H):∀ s d k,r6 c s d k=k (s|||d9 c) (d|||(s&&&d9 c)|||b9 c):=by induction c with | nil=>intro s d k;simp[r6,d9,b9] | cons w e f =>{intro s d k;change r6 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[d9,g2,bc]};{simp only[d9,b9,g2,f7];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>rfl}}
def h5 (a:ℕ)(b:H):aa:=beq (land a b.s0) 0||beq (land a b.a0) 0
def w6 (a:ℕ)(b:H):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def j1 (d:ℕ):W H->ℕ | []=>0 | w::tl=>w6 d w|||j1 d tl
lemma Pe (c:ℕ)(d e:W H):j1 c (d++e)=j1 c d|||j1 c e:=by induction d with | nil=>simp[j1] | cons w tl f=>simp[j1,f,bc]
lemma cO (c:ℕ)(l:W H):j1 c l.reverse=j1 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[ay,Pe,d];simp[j1,bd]
lemma cT (c:ℕ)(d:W H)(r:ℕ):(j1 c d).testBit r=d.any (fun w=>(w6 c w).testBit r):=by induction d with | nil=>simp[j1] | cons w tl e=>simp[j1,e]
def i8 (b:ℕ)(e:W H)(a:ℕ)(f:ℕ->aa):aa:=AG f (fun d _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Fq (c:ℕ)(e:W H):∀ d k,i8 c e d k=(e.all (h5 c)&&k (d|||j1 c e)):=by induction e with | nil=>intro d k;simp[i8,j1] | cons w f g =>{intro d k;change AA (motive:=fun _=>aa) (AA false (i8 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (i8 c f (lor d w.a0) k) (i8 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[k5,g,all_cons,h5,w6,j1,g2,bc];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def h7 (a:ℕ)(c:W H):aa:=r6 c 0 0 fun _ e=>let b:=xor a e;i8 b c 0 fun d=>beq d a
lemma M1 (c:ℕ)(d:W H):h7 c d=(d.all (h5 (c^^^b9 d))&&beq (j1 (c^^^b9 d) d) c):=by unfold h7;rw[z3,Fq];simp
def r8 (b a h g d c:ℕ):aa:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) true (beq (lor f d) b)) true (beq (lor e c) b)) true (beq (lor e d) b)
def b5 (c b a:W H):W H:=c.reverse++(b.reverse++a)
def J1 (d:ℕ)(b:W H):aa:=AG false (fun c _ a=>AA a true (beq d c.tt)) b
lemma Ak (z:ℕ)(c:W H):J1 z c=(c.map H.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>aa) (J1 z d) true (beq z x.tt)=_;rw[k5,e,bq,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def q1 (a b:ℕ)(c:W H):aa:=AA (AA (AA true false (J1 b c)) false (beq b a)) false (beq b 0)
def H5 (b:ℕ)(a:W H):aa:=AA (AA true false (J1 b a)) false (beq b 0)
def I0 (a c:ℕ)(b:W H):aa:=AA (AA true false (J1 c b)) false (beq c a)
lemma Pm {c z:ℕ}{d:W H}(g:z≠0)(f:z≠c)(e:z ∉ d.map H.tt):q1 c z d=true:=by unfold q1;simp only[k5,Ak];have l:beq z 0=false:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=false:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map H.tt).contains z=false:=by{cases h:(d.map H.tt).contains z;{rfl};{exact absurd (bl.mp h) e}};simp only[l,j,i,h6]
lemma bE {c z:ℕ}{d:W H}(h:q1 c z d=true):H5 z d=true:=by unfold q1 at h;unfold H5;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J1 z d<;>simp_all
lemma bN {c z:ℕ}{d:W H}(h:q1 c z d=true):I0 c z d=true:=by unfold q1 at h;unfold I0;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J1 z d<;>simp_all
def Jb (c a:W H)(d:W H->aa):aa:=AG (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma fZ (d:W H):∀ c k,Jb d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change Jb d (x::c) k=_;rw[e];simp
def j5 (a:ℕ)(b:W H):aa:=AG false (fun c d _=>AG (beq c.tt a) (fun _ _ _=>false) d) b
lemma H7 (c:ℕ)(d:W H):j5 c d=(d.map H.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[j5];rfl | cons _ _=>simp[j5]}
def u5 (d:aa)(a b:ℕ)(f:W H):aa:=AG false (fun c h _=>AG (AA (AA false (beq c.tt b) d) true (beq c.tt a)) (fun g e _=>AG (AA (beq (lor c.tt g.tt) a) true (beq (land c.tt g.tt) a)) (fun _ _ _=>false) e) h) f
def q3 (k:aa)(g a b:ℕ)(n:W H):aa:=AG false (fun d o _=>AG (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e l _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h m _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _=>false) m) l) o) n
def Bv (b:W H):ℕ:=AG 0 (fun _ _ a=>succ a) b
lemma w8 (c:W H):Bv c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change Bv _+1=_+1;rw[d]
def n5 (a g d c e f b:ℕ)(j k:H)(n:H->aa):aa:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def n7 (a g d c e f b:ℕ)(j k:H)(n:H->aa):aa:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def U:W H->Z | []=>.nil | w::tl=>.cons w (c6 tl) (a6 tl) (b9 tl) (lor w.tt (g4 tl)) (U tl)
def Gc (b:Z):W H:=Z.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Pc (c:W H):Gc (U c)=c:=by induction c with | nil=>rfl | cons w d e=>change w::Gc (U d)=w::d;rw[e]
def Ah (h:W H)(b c a f:ℕ)(d:Z)(i:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AG i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Gq (b:W H)(c:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=Jb b [] fun a=>Ah a 0 0 0 0 .nil c
def z4 (j:ℕ)(h:W H)(b c a f:ℕ)(e:Z)(i:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AG i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) false (beq j d.tt)) h b c a f e
def T7 (a:ℕ)(c:Z):aa:=Z.rec false (fun e _ _ _ d _ b=>AA false (AA b true (beq a e.tt)) (beq (land a d) a)) c
def R3 (k:ℕ)(f e:W H)(c:Z)(m:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=Z.rec (z4 k e 0 0 0 0 .nil fun h g a j b=>z4 k f h g a j b m) (fun l d i a j _ _=>z4 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>z4 k f h g a' j' b m) c
def q7 (b:ℕ)(e f:H)(d c:W H)(a:Z)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (AA (AA (AA (R3 b d c a g) false (T7 b a)) false (beq b f.tt)) false (beq b e.tt)) false (beq b 0)
def q8 (b c:ℕ)(f g:H)(e d:W H)(a:Z)(h:ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (AA (AA (AA (R3 c e d a h) false (T7 c a)) false (beq c g.tt)) false (beq c f.tt)) false (beq c b)
lemma eJ (d:W H):∀ c k,Ah d (c6 c) (a6 c) (b9 c) (g4 c) (U c) k=k (c6 (d.reverse++c)) (a6 (d.reverse++c)) (b9 (d.reverse++c)) (g4 (d.reverse++c)) (U (d.reverse++c)):=by induction d with | nil=>intro _ _;rfl | cons w e f =>{intro c k;have g:lor (b9 c) (land w.s1 (c6 c))=b9 (w::c):=by{rw[<- v6];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _};change Ah e (c6 (w::c)) (a6 (w::c)) (lor (b9 c) (land w.s1 (c6 c))) (g4 (w::c)) (U (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma H8 (c:W H)(k:ℕ->ℕ->ℕ->ℕ->Z->aa):Gq c k=k (c6 c) (a6 c) (b9 c) (g4 c) (U c):=by unfold Gq;rw[fZ];simp only[AE];change Ah c.reverse (c6 []) (a6 []) (b9 []) (g4 []) (U []) k=_;rw[eJ];simp only[List.reverse_reverse,AE]
lemma Ph (z:ℕ)(d:W H):∀ c k,z4 z d (c6 c) (a6 c) (b9 c) (g4 c) (U c) k=(!(d.map H.tt).contains z&&k (c6 (d.reverse++c)) (a6 (d.reverse++c)) (b9 (d.reverse++c)) (g4 (d.reverse++c)) (U (d.reverse++c))):=by induction d with | nil=>intro _ _;simp[z4] | cons w e f =>{intro c k;have g:lor (b9 c) (land w.s1 (c6 c))=b9 (w::c):=by{rw[<- v6];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _};change AA (motive:=fun _=>aa) (z4 z e (c6 (w::c)) (a6 (w::c)) (lor (b9 c) (land w.s1 (c6 c))) (g4 (w::c)) (U (w::c)) k) false (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,bq,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma Fz (z:ℕ)(c:W H):T7 z (U c)=(c.map H.tt).contains z:=by induction c with | nil=>rfl | cons x d j =>{change AA (motive:=fun _=>aa) false (AA (T7 z (U d)) true (beq z x.tt)) (beq (land z (lor x.tt (g4 d))) z)=_;rw[j,bq,AK];cases h:beq (land z (lor x.tt (g4 d))) z;{dsimp only;cases f:(List.map H.tt (x::d)).contains z;{simp only[bq,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bl.mp f);have m:land w.tt (lor x.tt (g4 d))=w.tt:=ao fun r=>by{rw[f7,al];cases e:w.tt.testBit r;{simp};{have i:=Q9 (c:=x::d) l e;simp only[g4,g2] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma Eo (z:ℕ)(e f c:W H)(k:ℕ->ℕ->ℕ->ℕ->Z->aa):R3 z e f (U c) k=(!((e.map H.tt).contains z||(f.map H.tt).contains z)&&k (c6 (b5 e f c)) (a6 (b5 e f c)) (b9 (b5 e f c)) (g4 (b5 e f c)) (U (b5 e f c))):=by have p:∀ m o d q l,m=c6 c->o=a6 c->d=b9 c->q=g4 c->l=U c->(z4 z f m o d q l fun i j t r h=>z4 z e i j t r h k)=(!((e.map H.tt).contains z||(f.map H.tt).contains z)&&k (c6 (b5 e f c)) (a6 (b5 e f c)) (b9 (b5 e f c)) (g4 (b5 e f c)) (U (b5 e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Ph];simp only[Ph,b5];cases (e.map H.tt).contains z<;>cases (f.map H.tt).contains z<;>simp};unfold R3;cases c with | nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl | cons w g =>{dsimp only[U];have s:lor (b9 g) (land w.s1 (c6 g))=b9 (w::g):=by{rw[<- v6];change b9 g|||(w.s1&&&d9 g)=(w.s1&&&d9 g)|||b9 g;exact bd _ _};exact p (lor w.s1 (c6 g)) (lor w.s0 (a6 g)) (lor (b9 g) (land w.s1 (c6 g))) (lor w.tt (g4 g)) (U (w::g)) rfl rfl s rfl rfl}
lemma Oc (z:ℕ){g d e c:W H}{a b:H}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map H.tt).contains z=(beq z a.tt||beq z b.tt||(d.map H.tt).contains z||(e.map H.tt).contains z||(c.map H.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>rfl
lemma R1 (z:ℕ){f d e c:W H}{a b:H}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->Z->aa):q7 z a b d e (U c) k=(H5 z f&&k (c6 (b5 d e c)) (a6 (b5 d e c)) (b9 (b5 d e c)) (g4 (b5 d e c)) (U (b5 d e c))):=by unfold q7 H5;rw[Fz,Eo,Ak,Oc z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>simp
lemma R2 (f z:ℕ){g d e c:W H}{a b:H}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->Z->aa):q8 f z a b d e (U c) k=(I0 f z g&&k (c6 (b5 d e c)) (a6 (b5 d e c)) (b9 (b5 d e c)) (g4 (b5 d e c)) (U (b5 d e c))):=by unfold q8 I0;rw[Fz,Eo,Ak,Oc z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map H.tt).contains z<;>cases (e.map H.tt).contains z<;>cases (c.map H.tt).contains z<;>simp
def n2 (b:ℕ)(e:Z)(a:ℕ)(f:ℕ->aa):aa:=Z.rec f (fun d _ _ _ _ _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Pj (c:ℕ)(e:Z):∀ d k,n2 c e d k=i8 c (Gc e) d k:=by induction e with | nil=>intro _ _;rfl | cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>aa) (AA false (n2 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n2 c f (lor d w.a0) k) (n2 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def S5 (a:ℕ)(c:Z):aa:=Z.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (n2 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Od (c:ℕ)(d:W H)(h:b9 d=c):h7 c d=beq (c6 d) c:=by rw[M1,h,Nat.xor_self];have g:d.all (h5 0)=true:=bk.mpr fun w _=>by{simp[h5]};have f:∀ l:W H,j1 0 l=c6 l:=fun l=>by{induction l with | nil=>rfl | cons w tl e=>simp only[j1,w6,f7,Nat.zero_and,CF,↓reduceIte,e];rfl};rw[g,f d];simp
lemma cY (c:ℕ)(e:W H):S5 c (U e)=h7 c e:=by cases e with | nil=>unfold S5 U;rw[M1];simp[j1] | cons w d =>{unfold S5;dsimp only[U];have h:lor (b9 d) (land w.s1 (c6 d))=b9 (w::d):=by{rw[<- v6];change b9 d|||(w.s1&&&d9 d)=(w.s1&&&d9 d)|||b9 d;exact bd _ _};rw[h];cases g:beq (b9 (w::d)) c;{change n2 (xor c (b9 (w::d))) (U (w::d)) 0 (fun f=>beq f c)=_;rw[Pj,Pc,Fq,M1];simp};{exact (Od c (w::d) (beq_eq.mp g)).symm}}
def R0 (d j e h:ℕ)(g f:W H)(i:Z):aa:=let b (w r:ℕ):aa:=AA (let a:=xor d r;let m (p:ℕ):aa:=i8 a g p fun t=>i8 a f t fun u=>n2 a i u fun v=>beq v d;AA (AA false (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);Z.rec (r6 g e 0 fun n k=>r6 f n k fun o l=>b o l) (fun s c _ q _ _ _=>r6 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>r6 f n k fun o l=>b o l) i
lemma Qf (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,f7];cases d:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp d) c}
lemma r3 (w:H)(c:W H):lor (b9 c) (land w.s1 (c6 c))=b9 (w::c):=by rw[<- v6];change b9 c|||(w.s1&&&d9 c)=(w.s1&&&d9 c)|||b9 c;exact bd _ _
lemma Pr (h f:ℕ)(d e c:W H)(g:ℕ):(i8 h d g fun l=>i8 h e l fun j=>n2 h (U c) j fun i=>beq i f)=((b5 d e c).all (h5 h)&&beq (g|||j1 h (b5 d e c)) f):=by simp only[b5,Pj,Pc,Fq,all_append,all_reverse,Pe,cO,bc,Bool.and_assoc]
lemma Z0 (c f e:ℕ)(d:W H)(g:ℕ->aa)(i:f=c6 d)(m:e=b9 d)(l:∀ h,h=c^^^b9 d->g h=(d.all (h5 h)&&beq (j1 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=h7 c d:=by subst i m;cases j:beq (b9 d) c;{rw[M1,n6,l _ rfl]};{exact (Od c d (beq_eq.mp j)).symm}
lemma Ns (g:ℕ)(f:H)(d e c:W H):R0 g f.s0 f.s1 f.a0 d e (U c)=h7 g (f::b5 d e c):=by
 let i (h:ℕ):aa :=
  let s c0:=i8 h d c0 fun c1=>i8 h e c1 fun z=>n2 h (U c) z fun y=>beq y g
  AA (AA false (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^b9 (f::b5 d e c)->i h=((f::b5 d e c).all (h5 h)&&beq (j1 h (f::b5 d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Pr,Qf,h5,w6,all_cons,j1];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=d9 c->t=b9 c ->
   (((f.s1|||l)|||d9 d)|||d9 e)=c6 (f::b5 d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&d9 d)|||b9 d)|||(((f.s1|||l)|||d9 d)&&&d9 e)|||b9 e)=b9 (f::b5 d e c):=by
  rintro _ _ rfl rfl;rw[<- v6];simp only[b5,b9,d9,Fr,Z9,Ps,Fl];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (d9 d).testBit r<;>cases (d9 e).testBit r<;>cases (d9 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (d9 d).testBit r<;>cases (b9 d).testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>cases (d9 c).testBit r<;>cases (b9 c).testBit r<;>rfl
 unfold R0;cases c with
 | nil=>dsimp only[U];rw[z3,z3];have ⟨a,b⟩:=m 0 0 rfl rfl;exact Z0 g _ _ (f::b5 d e []) i (by simpa[cl] using a) (by simpa[cl,BT,BY] using b) o
 | cons w j=>dsimp only[U];rw[z3,z3];have v:lor w.s1 (c6 j)=d9 (w::j):=(v6 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (r3 w j);exact Z0 g _ _ (f::b5 d e (w::j)) i a b o
def Y6 (c o d n:ℕ)(b:H)(g f:W H)(e:Z):aa:=let h (x v:ℕ):aa:=AA (let a:=xor c v;let r (i:ℕ):aa:=AA (AA false (i8 a g (lor i b.s0) fun k=>i8 a f k fun l=>n2 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (i8 a g (lor i b.a0) fun k=>i8 a f k fun l=>n2 a e l fun m=>beq m c) (i8 a g (lor i b.s1) fun k=>i8 a f k fun l=>n2 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA false (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);Z.rec (r6 g (lor d b.s1) (land d b.s1) fun s p=>r6 f s p fun t q=>h t q) (fun w j _ u _ _ _=>r6 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>r6 f s p fun t q=>h t q) e
lemma Nt (i:ℕ)(f c:H)(e g d:W H):Y6 i f.s0 f.s1 f.a0 c e g (U d)=h7 i (f::c::b5 e g d):=by
 let j (h:ℕ):aa :=
  let z c0:=AA
   (AA false (i8 h e (lor c0 c.s0) fun t=>i8 h g t fun s=>n2 h (U d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (i8 h e (lor c0 c.a0) fun t=>i8 h g t fun s=>n2 h (U d) s fun q=>beq q i)
    (i8 h e (lor c0 c.s1) fun t=>i8 h g t fun s=>n2 h (U d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA false (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^b9 (f::c::b5 e g d)->j h=((f::c::b5 e g d).all (h5 h)&&beq (j1 h (f::c::b5 e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Pr,Qf,h5,w6,all_cons,j1];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bc]
 have o:∀ m pd,m=d9 d->pd=b9 d ->
   ((((f.s1|||c.s1)|||m)|||d9 e)|||d9 g)=c6 (f::c::b5 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&d9 e)|||b9 e)|||((((f.s1|||c.s1)|||m)|||d9 e)&&&d9 g)|||b9 g)=b9 (f::c::b5 e g d):=by
  rintro _ _ rfl rfl;rw[<- v6];simp only[b5,b9,d9,Fr,Z9,Ps,Fl];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d9 e).testBit r<;>cases (d9 g).testBit r<;>cases (d9 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d9 e).testBit r<;>cases (b9 e).testBit r<;>cases (d9 g).testBit r<;>cases (b9 g).testBit r<;>cases (d9 d).testBit r<;>cases (b9 d).testBit r<;>rfl
 unfold Y6;cases d with
 | nil=>dsimp only[U];rw[z3,z3];have ⟨a,b⟩:=o 0 0 rfl rfl;exact Z0 i _ _ (f::c::b5 e g []) j (by simpa[g2,cl] using a) (by simpa[g2,f7,cl,BT,BY] using b) p
 | cons w l=>dsimp only[U];rw[z3,z3];have hp:lor w.s1 (c6 l)=d9 (w::l):=(v6 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (r3 w l);exact Z0 i _ _ (f::c::b5 e g (w::l)) j a b p
def Y4 (a:ℕ)(c:ℕ->ℕ->aa)(d:aa)(f g:ℕ)(e:Z):aa:=Z.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def Y3 (a:ℕ)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(c:ℕ)(h:Z):aa:=Z.rec (e c) (fun d _ _ _ _ i b=>AA (AA (Y4 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def Ei (a:ℕ)(d:aa)(e:ℕ->aa)(f:ℕ->ℕ->aa)(g:aa)(h:Z):aa:=Z.rec d (fun c _ _ _ _ i b=>AA (AA (Y3 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma fS (c:ℕ)(g:ℕ->ℕ->aa)(d:aa)(f e:ℕ)(h:W H):Y4 c g d f e (U h)=match h.filter (fun w=>!h5 c w) with | []=>g f e | _::_=>d:=by induction h with | nil=>rfl | cons w i j=>change AA (motive:=fun _=>aa) (AA d (Y4 c g d f e (U i)) (beq (land c w.a0) 0)) (Y4 c g d f e (U i)) (beq (land c w.s0) 0)=_;have l:(!h5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma fR (c:ℕ)(i:ℕ->aa)(g:ℕ->ℕ->aa)(f:aa)(e:ℕ)(j:W H):Y3 c i g f e (U j)=match j.filter (fun w=>!h5 c w) with | []=>i e | [d]=>g e d.tt | _::_::_=>f:=by induction j with | nil=>rfl | cons w h l =>{change AA (motive:=fun _=>aa) (AA (Y4 c g f e w.tt (U h)) (Y3 c i g f e (U h)) (beq (land c w.a0) 0)) (Y3 c i g f e (U h)) (beq (land c w.s0) 0)=_;have m:(!h5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,fS,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h5 c w)<;>rfl}
lemma Qk (c:ℕ)(i:aa)(g:ℕ->aa)(f:ℕ->ℕ->aa)(e:aa)(l:W H):Ei c i g f e (U l)=match l.filter (fun w=>!h5 c w) with | []=>i | [d]=>g d.tt | [d,j]=>f d.tt j.tt | _::_::_::_=>e:=by induction l with | nil=>rfl | cons w h o =>{change AA (motive:=fun _=>aa) (AA (Y3 c g f e w.tt (U h)) (Ei c i g f e (U h)) (beq (land c w.a0) 0)) (Ei c i g f e (U h)) (beq (land c w.s0) 0)=_;have p:(!h5 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,fR,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h5 c w) with | nil=>rfl | cons a m=>cases m<;>rfl}
def H6 (a:ℕ)(b:Z):aa:=Z.rec false (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma L6 (c:ℕ){d:W H}(h:d.length=1):H6 c (U d)=j5 c d:=by cases d with | nil=>simp at h | cons a e =>{cases e with | nil=>rfl | cons _ _=>simp at h}
def D9 (k:aa)(g a b:ℕ)(l:Z):aa:=Z.rec false (fun d _ _ _ _ o _=>Z.rec (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e _ _ _ _ m _=>Z.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h _ _ _ _ n _=>Z.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _ _ _ _ _=>false) n) m) o) l
lemma S4 (h:aa)(f d e:ℕ)(g:W H):D9 h f d e (U g)=q3 h f d e g:=by cases g with | nil=>rfl | cons a t =>{cases t with | nil=>rfl | cons b j =>{cases j with | nil=>rfl | cons c i=>cases i<;>rfl}}
lemma dX (f d e:ℕ){g:W H}(h:g.length=3):q3 false f d e g=q3 true f d e g:=by cases g with | nil=>simp at h | cons a t =>{cases t with | nil=>simp at h | cons b j =>{cases j with | nil=>simp at h | cons c i =>{cases i with | nil=>rfl | cons _ _=>simp at h}}}
def Aa (m i c x y:ℕ)(f:aa)(g:ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->Z->aa)(b:H)(t:W H)(q r:ℕ)(n:Z):aa:=let a:=xor m b.tt;AA false (let d:=sub y b.c;AA false (AA false (AA false (AA false (AA false (R3 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD false (fun a _=>AD false (fun v _=>AD false (fun u _=>let s:H:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA false (let j:=sub d b.c;AA false (AA false (AD false (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) true (AA false (AD false (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA true false (T7 a n))) (AA true false (beq a b.tt))) (AA true false (beq a m))) (AA true false (beq a 0))) (beq (land d c) c)) (A5 x b.tt a)
def M2 (i h g f n p:ℕ)(b:aa)(c d:ℕ->ℕ->ℕ->Z->aa)(q:Z)(a:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) true (Aa i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def q2 (f g e d h i:ℕ)(a:aa)(b c:ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=M2 f g e d h i a b c j [] 0
abbrev f1:=H->H->ℕ->ℕ->W H->W H->Z->ℕ->aa
abbrev m6:=H->H->ℕ->ℕ->ℕ->ℕ->W H->W H->Z->ℕ->aa
abbrev E4:=H->H->W H->W H->Z->ℕ->aa
def C2 (i:ℕ)(m n:f1)(q:H)(h g f:ℕ)(j:W H)(l:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) true (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) true (AA false (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def O0 (k h:ℕ)(n:f1)(q:H)(d j i:ℕ)(l:W H)(m:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) true (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) false (ble (lor d r) h)) m o p
def Aj (j:ℕ)(m:f1)(p:H)(i h g:ℕ)(k:W H)(l:Z)(n:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) true (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def N9 (i l:ℕ)(p k:f1)(m:H)(f h g:ℕ)(j:W H)(o:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) true (AA (AA (AA false (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) false (ble (land f e.tt) l)) false (ble e.tt l))) (AA (Aj i k m f h g j d (e::c) (lor a e.s1)) (AA (Aj i k m f h g j d (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q26 (i l:ℕ)(o k:f1)(n:H)(e h g:ℕ)(j:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) true (AA (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) false (ble (lor e c.tt) l)) (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) true (AA false (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q25 (i k:ℕ)(l o:f1)(n:H)(e h g:ℕ)(j:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) true (AA false (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) true (AA (AA (AA (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) false (ble (land e c.tt) k)) false (ble c.tt k)) (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Iu (f:ℕ)(g h:f1)(k:Z)(c:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) true (C2 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Iv (e f:ℕ)(g h:f1)(l:Z)(i:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) true (AA (AA (q25 e f g h b b.tt b.lo b.hi d c [] a) (q26 e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (C2 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Iw (f e:ℕ)(i h:f1)(l:Z)(g:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) true (AA (N9 f e i h a a.tt a.lo a.hi d c [] b) (O0 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble m e)) l g k
def Aq (a e:ℕ)(c d:f1)(g:Z):aa:=AA (Z.rec false (fun f _ _ _ _ b _=>AA (Iv a e c d g [] 0) (AA (Iw a e c d b [f] f.s1) true (C2 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Iu a c d g [] 0) (beq e 0)
def j2 (e g:f1)(i:H)(f:W H)(m:Z)(k:W H)(l:ℕ):aa:=Z.rec (fun _ _=>false) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) true (g i h b d f a c (lor i.tt h.tt))) true (e i h b d f a c (land i.tt h.tt))) m k l
def Mx (j:ℕ)(h f:f1)(i:H)(e:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) true (AA (AA (f i g d b e c a (lor i.tt g.tt)) false (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) true (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Mw (i:ℕ)(e j:f1)(h:H)(g:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) true (j h f d b g c a (lor h.tt f.tt))) true (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) false (ble (land h.tt f.tt) i)) false (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def l8 (g:ℕ)(c:f1)(i:H)(h:W H)(m:Z)(k:W H)(l:ℕ):aa:=Z.rec (fun _ _=>false) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) true (AA (c i f b e h a d (lor i.tt f.tt)) false (ble (lor i.tt f.tt) g))) false (ble (lor i.tt n) g)) m k l
def E2 (c:f1)(k:H)(f:W H)(l:Z)(i:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) true (c k g b e f a d (lor k.tt g.tt))) l i j
def k6 (j:ℕ)(h d:f1)(i:H)(f:W H)(n:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) true (AA (AA (h i g c e f b a (land i.tt g.tt)) false (ble (land i.tt g.tt) j)) false (ble g.tt j))) (AA (E2 d i f a (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def A8 (b d:f1)(j:Z)(e:W H)(i:ℕ):aa:=Z.rec (fun _ _=>false) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) true (j2 b d g c f [] a)) j e i
def U0 (f:ℕ)(b c:f1)(k:Z)(h:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) true (AA (AA (Mw f b c g e d [] a) (Mx f b c g e d [] a) (ble g.tt f)) (j2 b c g e d [] a) (beq g.tt f))) k h j
def A9 (f:ℕ)(g e:f1)(k:Z)(h:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) true (AA (k6 f g e c d b [] a) (l8 f e c d b [] a) (ble c.tt f))) false (ble l f)) k h j
def p7 (d:ℕ)(a b:f1)(f:Z):aa:=AA (Z.rec false (fun e _ _ _ _ c _=>AA (U0 d a b f [] 0) (AA (A9 d a b c [e] e.s1) true (j2 a b e [] c [] 0)) (beq e.tt d)) f) (A8 a b f [] 0) (beq d 0)
def y5 (g j:m6)(k:H)(h:W H)(p:Z)(m:W H)(o n:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) true (j k i c f b e h a d (lor k.tt i.tt))) true (g k i c f b e h a d (land k.tt i.tt))) p m o n
def Q1 (l:ℕ)(j i:m6)(k:H)(h:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) true (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) false (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) true (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def Q0 (k:ℕ)(g l:m6)(j:H)(i:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) true (l j h f c e b i d a (lor j.tt h.tt))) true (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) false (ble (land j.tt h.tt) k)) false (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def F2 (i:ℕ)(d:m6)(k:H)(j:W H)(p:Z)(m:W H)(o n:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) true (AA (d k h c g b f j a e (lor k.tt h.tt)) false (ble (lor k.tt h.tt) i))) false (ble (lor k.tt q) i)) p m o n
def E3 (d:m6)(n:H)(i:W H)(o:Z)(k:W H)(m l:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) true (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def F1 (l:ℕ)(j e:m6)(k:H)(i:W H)(q:Z)(n:W H)(p o:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) true (AA (AA (j k h d g c f i b a (land k.tt h.tt)) false (ble (land k.tt h.tt) l)) false (ble h.tt l))) (AA (E3 e k i a (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def F3 (c e:m6)(i:Z)(a:W H)(k j:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) true (y5 c e g d f [] b a)) i a k j
def O1 (g:ℕ)(c d:m6)(j:Z)(a:W H)(l k:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) true (AA (AA (Q0 g c d h f e [] b a) (Q1 g c d h f e [] b a) (ble h.tt g)) (y5 c d h f e [] b a) (beq h.tt g))) j a l k
def F4 (g:ℕ)(h f:m6)(j:Z)(a:W H)(l k:ℕ):aa:=Z.rec (fun _ _ _=>false) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) true (AA (F1 g h f d e c [] b a) (F2 g f d e c [] b a) (ble d.tt g))) false (ble m g)) j a l k
def p9 (d:ℕ)(a b:m6)(e:Z):aa:=AA (Z.rec false (fun f _ _ _ _ c _=>AA (O1 d a b e [] 0 0) (AA (F4 d a b c [f] f.s1 f.s0) true (y5 a b f [] c [] 0 0)) (beq f.tt d)) e) (F3 a b e [] 0 0) (beq d 0)
def r9 (j t:ℕ)(m n p q:f1)(l:H)(f i h:ℕ)(g:W H)(k:Z)(r:W H)(s:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) true (AA (AA (AA false (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA false (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) true (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def I6 (k h r:ℕ)(m o:f1)(s:H)(b j i:ℕ)(g:W H)(l:Z)(p:W H)(q:ℕ):aa:=Z.rec (fun _ _=>false) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) true (AA (AA (AA false (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) false (ble (lor b f.tt) h))) false (ble (lor b t) h)) l p q
def fB (j q:ℕ)(l n:f1)(r:H)(f i h:ℕ)(g:W H)(k:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) true (AA (AA false (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def A4 (j k o:ℕ)(q m s n:f1)(l:H)(d i h:ℕ)(g:W H)(p:Z)(t:W H)(u:ℕ):aa:=Z.rec (fun _ _=>false) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) true (AA (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA (AA (AA false (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) false (ble (land d e.tt) k)) false (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) true (AA (AA (s l e b a g f c (land d e.tt)) false (ble (land d e.tt) k)) false (ble e.tt k))) (beq e.tt o))) (AA (fB j o m n l d i h g c (e::f) (lor b e.s1)) true (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Gv (f e j k:ℕ)(i g m h:f1)(p:Z)(l:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) true (AA (AA (AA (N9 f e i g a a.tt a.lo a.hi d b [] c) (O0 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (A4 f e j i g m h a a.tt a.lo a.hi d b [] c) (I6 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (A4 f e k i g m h a a.tt a.lo a.hi d b [] c) (I6 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) false (ble q e)) p l o
def Gu (e k l:ℕ)(f g i j:f1)(o:Z)(h:W H)(n:ℕ):aa:=Z.rec (fun _ _=>false) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) true (AA (AA (C2 e f g b b.tt b.lo b.hi d c [] a) (r9 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (r9 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Gi (e q m n:ℕ)(k l o p:f1)(r:Z):aa:=AA (Z.rec false (fun d _ _ _ _ j _=>AA (p7 q (fun d h b a g f c i=>AA (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Gv e q m n k l o p j [d] d.s1) true (AA (AA (C2 e k l d d.tt d.lo d.hi [] j [] 0) (r9 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (r9 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Gu e m n k l o p r [] 0) (beq q 0)
def Gt (g e h:ℕ)(l j k f:f1)(o:Z)(i:W H)(n:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) true (AA (AA (A4 g e h l j k f a a.tt a.lo a.hi d b [] c) (I6 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (k6 e k f a d b [] c) (l8 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) false (ble p e)) o i n
def Gs (i h:ℕ)(j k f g:f1)(n:Z)(e:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) true (AA (r9 i h j k f g d d.tt d.lo d.hi b c [] a) (j2 f g d b c [] a) (beq d.tt h))) n e m
def Gh (h p g:ℕ)(n o l m:f1)(q:Z):aa:=AA (Z.rec false (fun d _ _ _ _ j _=>AA (p7 p (fun d k c a f e b i=>AA (AA (AA false (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA false (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Gt h p g n o l m j [d] d.s1) true (AA (r9 h g n o l m d d.tt d.lo d.hi [] j [] 0) (j2 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Gs h g n o l m q [] 0) (beq p 0)
def Br (g:ℕ)(l m:E4)(q:H)(j f i:ℕ)(h:W H)(k:Z)(o:W H)(p:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) true (AA false (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) true (AA false (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Hb (j h:ℕ)(m:E4)(q:H)(e i p:ℕ)(k:W H)(l:Z)(n:W H)(o:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) true (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) false (ble (lor e r) h)) l n o
def Gg (h:ℕ)(k:E4)(p:H)(o g n:ℕ)(i:W H)(j:Z)(l:W H)(m:ℕ):aa:=Z.rec (fun _ _=>false) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) true (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Ha (g l:ℕ)(o k:E4)(n:H)(i e j:ℕ)(h:W H)(m:Z)(q:W H)(r:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) true (AA (AA (AA false (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) false (ble (land i a.tt) l)) false (ble a.tt l))) (AA (Gg g k n i e j h b (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Hd (f e:ℕ)(h g:E4)(j:Z)(b:W H)(k:ℕ):aa:=Z.rec (fun _ _=>false) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) true (AA (Ha f e h g a a.tt a.lo a.hi d c [] b) (Hb f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble l e)) j b k
def Hc (e:ℕ)(f g:E4)(i:Z)(a:W H)(j:ℕ):aa:=Z.rec (fun _ _=>false) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) true (Br e f g d d.tt d.lo d.hi b c [] a)) i a j
def S6 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->Z->aa):E4:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA false (q7 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;n5 b m e g h f (xor f h) k l fun i=>AD false (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def S7 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->Z->aa):E4:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA false (q8 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;n7 b n e g h f (xor f h) l m fun i=>AD false (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Ez (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(p:Z):aa:=let m:=S6 b g c s a;let n:=S7 r b g c s a;AA (Z.rec false (fun d _ _ _ _ k _=>AA (p9 o (fun d l _ _ i f j h e q=>AA false (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA false (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Hd b o m n k [d] d.s0) true (Br b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Hc b m n p [] 0) (beq o 0)
def T0 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA false (q7 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;n5 a p e i j f (xor f j) l m fun d=>AD false (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def T3 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA false (q8 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;n7 a q e i j f (xor f j) m n fun d=>AD false (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Ft (n f b:ℕ)(i:ℕ->ℕ->ℕ->Z->aa)(a0 b0 a:H)(j:ℕ)(p o:W H)(h:Z)(v x q z e:ℕ):aa:=let c:=sub x a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (q7 v a0 b0 p o h fun r u l c0 y=>n5 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (Y6 n d e g a p o h)) (r8 n j d g a.s0 a.a0)) (beq (land c f) f)
def Fx (s n f b:ℕ)(i:ℕ->ℕ->ℕ->Z->aa)(b0 c0 a:H)(j:ℕ)(p o:W H)(h:Z)(w y q a0 e:ℕ):aa:=let c:=sub y a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (q8 s w b0 c0 p o h fun r v l d0 z=>n7 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (Y6 n d e g a p o h)) (r8 n j d g a.s0 a.a0)) (beq (land c f) f)
def Pp (f d c:ℕ)(b:ℕ->ℕ->ℕ->Z->aa)(k l:H)(z y:W H)(u:Z)(x a0 p c0 h:ℕ):aa:=let a:=sub (sub a0 k.c) l.c;AA false (let g:=land p h;AA false (q7 x k l z y u fun r w o d0 b0=>n5 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Pu (u f d c:ℕ)(b:ℕ->ℕ->ℕ->Z->aa)(k l:H)(a0 z:W H)(v:Z)(y b0 p d0 h:ℕ):aa:=let a:=sub (sub b0 k.c) l.c;AA false (let g:=land p h;AA false (q8 u y k l a0 z v fun r x o e0 c0=>n7 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def L5 (f b a b0:ℕ)(o:aa)(l:ℕ->ℕ->ℕ->Z->aa)(k:ℕ->ℕ->ℕ->Z->aa)(t:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA false (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA false (Pp f b a l p q n m h s c g j d) o) true (AA false (Ft f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) true (AA false (Ft f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) true (AA false (q7 s p q n m h fun y x u c0 a0=>let v:=land g d;n5 a s g j v d (xor d v) p q fun r=>AD false (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def L7 (h f b a c0:ℕ)(p:aa)(m:ℕ->ℕ->ℕ->Z->aa)(l:ℕ->ℕ->ℕ->Z->aa)(u:ℕ->ℕ->ℕ->ℕ->Z->aa):f1:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA false (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA false (Pu h f b a m q r o n i t c g k d) p) true (AA false (Fx h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) true (AA false (Fx h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) true (AA false (q8 h t q r o n i fun z y v d0 b0=>let w:=land g d;n7 a t g k w d (xor d w) q r fun s=>AD false (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Gl (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(m:ℕ->ℕ->ℕ->ℕ->Z->aa)(f:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=let n:=T0 c b i d;let o:=T3 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=L5 e c b i false a f d;let q:=L7 h e c b i false a f d;AD false (fun s _=>Ei s (AA (q2 h e c g k i true l a j) true (p7 k p q j)) (fun r=>AA (q2 h e c g k i true l a j) true (Gh e k r n o p q j)) (fun r v=>Gi e k r v n o p q j) (Aq e k n o j) j) (add (xor e t) 1)) (AA (q2 h e c g k i true l a j) true (p7 k (L5 e c b i true a f d) (L7 h e c b i true a f d) j)) (beq g e)
def Gj (g f b x:ℕ)(k:ℕ->ℕ->ℕ->Z->aa):f1:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA false (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA false (AA false (q7 t q r n m j fun y s u z w=>n5 b t i o d e h q r fun l=>AD false (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (R0 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Go (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->Z->aa):f1:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA false (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA false (AA false (q8 p u r s n m j fun z t v a0 x=>n7 b u i o d e h r s fun l=>AD false (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (R0 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Z7 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->Z->aa)(f0:ℕ->ℕ->ℕ->Z->aa)(t0:Z):aa:=let b0 (k0:aa) (m n:H) (x r w q:ℕ) (p o:W H) (e:Z) (v c a0 e0:ℕ):aa:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ) (u0:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=AA (q7 v m n p o e fun g l b g0 f=>n5 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (q8 j0 v m n p o e fun g l b g0 f=>n7 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA false (let z:=sub c n.c;AA false (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD false (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) true (AA false (let y:=sub c m.c;AA false (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD false (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) true (let s:=lor x r;AA false (let u:=xor j i;AA false (AA false (d0 u fun d g l b g0 f=>AD false (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (R0 h i j u p o e)) (AA (beq (lor s u) h) true (beq (lor s i) h))) (beq (lor s j) h));p9 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA false (b0 false m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA false (b0 true m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Gk (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->Z->aa)(j:Z):aa:=AA (q2 g e c f i h false a a j) true (AA (Aq e i (Gj e c b h d) (Go g e c b h d) j) (Z7 g e c b i h a d j) (beq f e))
def Ap (s0 y e m l0:ℕ)(s t0:aa)(k0:ℕ->ℕ->ℕ->Z->aa)(l:ℕ->ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->ℕ->Z->aa)(u0:aa)(t u:H)(x0 v0:ℕ)(q0 p0:W H)(j0:Z)(m0 p a0 f0:ℕ):aa:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=let g0:=land a0 x;let r0:=xor x g0;AA (q7 m0 t u q0 p0 j0 fun c g b c0 d=>n5 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (q8 s0 m0 t u q0 p0 j0 fun c g b c0 d=>n7 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=Z.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD false (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA false (k0 a.tt i (lor a.s0 q) f) (S5 y f)) s) (add i 1)) (beq (land i e) e)) true (AA false (let w:=sub p u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=Z.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD false (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) true (AA false (let v:=sub p t.c;AA false (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=Z.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD false (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) true (AA false (z fun a c g b c0 d=>AD false (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def T1 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->Z->aa)(f:ℕ->ℕ->ℕ->Z->aa)(g:ℕ->ℕ->ℕ->ℕ->Z->aa)(h:ℕ->ℕ->ℕ->ℕ->Z->aa)(o:Z):aa:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (q2 j s a x n i true (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) true (p7 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA false (Ap j s a b p m w f g h false q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA false (Ap j s a b p m w f g h true q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def L4 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->Z->aa)(d:ℕ->ℕ->ℕ->ℕ->Z->aa)(b1:Z):aa:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:aa) (i j:H) (z q:ℕ) (t s:W H) (l:Z) (x e f0 m0:ℕ):aa:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:H->ℕ->ℕ->ℕ->ℕ->Z->aa):aa:=let r0:=xor h0 g0;AA (q7 x i j t s l fun f k c k0 g=>n5 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (q8 u0 x i j t s l fun f k c k0 g=>n7 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA false (let p:=sub (sub e i.c) j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=Z.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD false (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) true (AA false (let b0:=sub e j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=Z.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD false (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) true (AA false (let a0:=sub e i.c;AA false (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=Z.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD false (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) true (AA false (e0 fun b f k c k0 g=>AD false (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));p9 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA false (i0 false i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA false (i0 true i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure oK where
 fTight:ℕ->ℕ->ℕ->Z->aa
 fMono :ℕ->ℕ->ℕ->ℕ->Z->aa
 fD0   :ℕ->ℕ->ℕ->Z->aa
 fD1   :ℕ->ℕ->ℕ->ℕ->Z->aa
 fD2   :ℕ->ℕ->ℕ->ℕ->Z->aa
def e7 (e b g i f:ℕ):ℕ->oK:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>D9 false e b g d,fun _ _ _ _ d=>D9 false e b g d,fun _ _ _ d=>D9 true e b g d,fun _ _ _ _ d=>D9 true e b g d,fun _ _ _ _ d=>D9 true e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA false (Ez e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA false (L4 e i f c j m k l h.fTight h.fMono d) (beq a i)) true (AA false (H6 b d) (beq m 1)),fun k l a d=>Gk e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Gl e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (T1 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) true (AA false (H6 b d) (beq m 1))⟩)
def d4 (m j l o n:ℕ)(k:ℕ)(nb:aa)(ls pz:ℕ)(ws:W H):aa:=AD (j5 j ws) (fun g _=>AD (u5 nb j l ws) (fun h _=>AD (q3 nb m j l ws) (fun i _=>let d:=e7 m j l o n (succ i);let c:=Bv ws;let b:=succ (succ (succ i));AA (AA false (Gq ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) true (j5 j ws)) h) g) k
def w7 (a:ℕ)(e d:aa)(b c:ℕ)(f:W H):W g1:=if e then (if beq (a8 false f) a then [⟨b,c,f⟩] else []) else if d then (if h7 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def m3 (x c b:ℕ)(n:aa)(a d e0 z:ℕ)(a0:W H)(g h:H)(f0 g0 t:ℕ)(d0 y:W H)(e:aa):W g1:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !i6 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then I0 x k a0 else H5 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:H:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (a8 n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then w7 c false (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||r8 c f i o g.s0 g.a0) then w7 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||r8 c f i o h.s0 h.a0) then w7 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then w7 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def D8 (h i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H)(a:H)(sa:ℕ)(j:W H) :
  W H->W H->ℕ->W g1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=d8 d b
  let r:=b5 j k g
  m3 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  m3 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  D8 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def l6 (g i f:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H):W H->W H->ℕ->W g1
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=d8 d a
  D8 g i f d e sz ls pz ws a sa h rest [] preCut ++
  l6 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def I1 (i e a:ℕ)(b m p q:ℕ)(r:W H)(d:H)(f:ℕ)(s k:W H):W g1:=let g:=xor i d.tt;if !A5 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !q1 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:H:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (a8 false k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def n4 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W H):W H->W H->ℕ->W g1
 | [],_,_=>[]
 | a::post,i,e =>
  I1 h j g f sz ls pz ws a e (i.reverse++post) post ++
  n4 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def r7 (d e b g:ℕ)(c:aa×g1):W (aa×g1):=let f:=Bv c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (a8 false c.2.ws) e then (l6 d e b false a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s)) else [] else (l6 d e b true a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(true,s))++(n4 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s))
lemma Px {α:Type}(c:aa)(l:W α)(f:α->aa):(if c=true then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma eC (d:ℕ)(e g:aa)(i h:ℕ)(c:W H)(f:g1->aa):(w7 d e g i h c).any f=if e then (beq (a8 false c) d&&f ⟨i,h,c⟩) else if g then (h7 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold w7;cases e<;>cases g<;>cases beq (a8 false c) d<;>cases h7 d c<;>simp
lemma Eq (f a b:H)(d e c:W H):a8 false (f::a::b::b5 d e c)=lor (a6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[b5,i7,o5,v9,R7,d8,g2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (a8 false d).testBit r<;>cases (a8 false e).testBit r<;>cases (a8 false c).testBit r<;>rfl
lemma Z2 (f a:H)(d e c:W H):a8 false (f::a::b5 d e c)=lor (lor (lor (lor (a6 d) (a6 e)) (a6 c)) f.s0) a.s0:=by
 simp only[b5,i7,o5,v9,R7,d8,g2];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (a8 false d).testBit r<;>cases (a8 false e).testBit r<;>cases (a8 false c).testBit r<;>rfl
lemma D4 {x:H}{c m r:W H}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[cb,ck] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma p3 {c a b z:ℕ}(h:i6 c a b z=true)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (Af ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma M9 {c a b z:ℕ}(h:c < z):i6 c a b z=true:=(Af ..).mpr (inr (inr (inr h)))
lemma Qh {c a b z:ℕ}(h:b=c):i6 c a b z=true:=(Af ..).mpr (inr (inr (inl h)))
lemma aS (q v i:ℕ)(d:aa)(e sz ls pz:ℕ)(ws:W H)(a:H)(l:W H)(P:g1->aa):∀ j g,(D8 q v i d e sz ls pz ws a (d8 d a) l j g (lor (a8 d l) (a8 d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:aa,(m3 q v i d e sz ls pz ws a b (d8 d a) (d8 d b) (lor (a8 d l) (a8 d (o++g))) (b5 l (o++g) c) c t).any P=true:=by have z:∀ (p m:W H) (b:H),lor (lor (a8 d p) (a8 d m)) (d8 d b)=lor (a8 d p) (a8 d (b::m)):=fun p m b=>by{change (a8 d p|||a8 d m)|||d8 d b=a8 d p|||(d8 d b|||a8 d m);rw[bc,bd (a8 d m) (d8 d b)]};intro j;induction j with | nil=>intro _;simp only[D8,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[D8,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,false,by simpa using h1⟩};{exact⟨[],b,c,rfl,true,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases D4 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma C9 (p r j:ℕ)(d:aa)(i sz ls pz:ℕ)(ws:W H)(P:g1->aa):∀ l f,(l6 p r j d i sz ls pz ws l f (a8 d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:aa,(m3 p r j d i sz ls pz ws a b (d8 d a) (d8 d b) (lor (a8 d (m++f)) (a8 d g)) (b5 (m++f) g c) c o).any P=true:=by have q:∀ (x:H) (v:W H),lor (a8 d v) (d8 d x)=a8 d (x::v):=fun x v=>bd _ _;have h0:∀ f:W H,a8 d f=lor (a8 d f) (a8 d []):=fun f=>by{change a8 d f=a8 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[l6,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[l6,any_append,ad,q,ih (a::f)];rw[h0 f,aS];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases D4 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[ck] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma Ay (x:H)(c:W H):lor (c6 c) x.s1=c6 (x::c):=bd _ _
lemma N4 (x:H)(c:W H):lor (a6 c) x.s0=a6 (x::c):=bd _ _
lemma x5 (p m:W H)(x:H):lor (lor (c6 p) (c6 m)) x.s1=lor (c6 p) (c6 (x::m)):=by change (c6 p|||c6 m)|||x.s1=c6 p|||(x.s1|||c6 m);rw[bc,bd (c6 m) x.s1]
lemma w9 (p m:W H)(x:H):lor (lor (a6 p) (a6 m)) x.s0=lor (a6 p) (a6 (x::m)):=by change (a6 p|||a6 m)|||x.s0=a6 p|||(x.s0|||a6 m);rw[bc,bd (a6 m) x.s0]
lemma Ax (p:W H):c6 p=lor (c6 p) (c6 []):=by change c6 p=c6 p|||0;simp
lemma Aw (p:W H):a6 p=lor (a6 p) (a6 []):=by change a6 p=a6 p|||0;simp
lemma iS (a:H):a.s1=c6 [a]:=by change a.s1=a.s1|||0;simp
lemma iR (a:H):a.s0=a6 [a]:=by change a.s0=a.s0|||0;simp
lemma I2 {x y:ℕ}(h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (cp d)] at h;cases h
lemma z9 {x y:ℕ}(h:y < x):ble x y=false:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma j8 {x y:ℕ}(h:x≠y):beq x y=false:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma S9 {x y:ℕ}(h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev d7 (d:ℕ)(a:aa)(b c:H):H:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma D0 (e c d i f m l j:ℕ)(g:W H)(h:g.length=m+3):(e7 e c d i f m).fTight l j (a6 g) (U g)=d4 e c d i f (m+2) false l j g/\(e7 e c d i f m).fTight l j (a6 g) (U g)=d4 e c d i f (m+2) true l j g:=by cases m with | zero =>{change D9 false e c d (U g)=q3 false e c d g/\D9 false e c d (U g)=q3 true e c d g;rw[S4];exact⟨rfl,dX e c d h⟩} | succ m =>{have r:j5 c g=false:=by{rw[H7];cases g with | nil=>simp at h | cons _ q =>{cases q with | nil=>simp at h | cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=true:=beq_eq.mpr (by omega);constructor<;>(unfold d4;dsimp only;rw[H8,w8,r,o,p])}
lemma D3 (g c e i f m r q:ℕ)(d:W H)(h:d.length<=m+2):(e7 g c e i f m).fMono r q d.length (a6 d) (U d)=d4 g c e i f (m+2) false r q d:=by cases m with | zero=>exact S4 false g c e d | succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=j8 (by omega);unfold d4;dsimp only;rw[H8,w8,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=true:=beq_eq.mpr l;change AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))) true (j5 c d);rw[j];dsimp only;rw[L6 c l];cases j5 c d<;>rfl};{have j:beq d.length 1=false:=j8 l;have t:j5 c d=false:=by{rw[H7];cases d with | nil=>rfl | cons _ s =>{cases s with | nil=>exact absurd rfl l | cons _ _=>simp}};rw[t]}}
lemma S3 (f c d i e m q p:ℕ)(g:W H)(h:g.length=m+2):(e7 f c d i e m).fD0 q p (a6 g) (U g)=d4 f c d i e (m+2) true q p g:=by cases m with | zero=>exact S4 true f c d g | succ m =>{have s:j5 c g=false:=by{rw[H7];cases g with | nil=>simp at h | cons _ r=>cases r with | nil=>simp at h | cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=false:=j8 (by omega);have o:beq g.length (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold d4;dsimp only;rw[H8,w8,s,l,j,o]}
lemma Fo (g c d i f m r q:ℕ)(e:W H)(h:e.length=m+1):(e7 g c d i f m).fD1 r q (a6 e) (b9 e) (U e)=d4 g c d i f (m+2) true r q e:=by cases m with | zero=>exact S4 true g c d e | succ m =>{have t:j5 c e=false:=by{rw[H7];cases e with | nil=>simp at h | cons _ s=>cases s with | nil=>simp at h | cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=false:=j8 (by omega);have j:beq e.length (succ (succ (succ m)))=false:=j8 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold d4;dsimp only;rw[H8,w8,t,o,l,j,p]}
lemma Pt (g c e i f m t s:ℕ)(d:W H)(h:d.length<=m):(e7 g c e i f m).fD2 t s d.length (a6 d) (U d)=d4 g c e i f (m+2) true t s d:=by cases m with | zero=>exact S4 true g c e d | succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=j8 (by omega);have l:beq d.length (succ (succ (succ m)))=false:=j8 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=false:=j8 (by omega);unfold d4;dsimp only;rw[H8,w8,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=true:=beq_eq.mpr q;change AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))=AA (motive:=fun _=>aa) (AA (motive:=fun _=>aa) _ true (AA (motive:=fun _=>aa) false (H6 c (U d)) (beq d.length 1))) true (j5 c d);rw[p];dsimp only;rw[L6 c q];cases j5 c d<;>rfl};{have p:beq d.length 1=false:=j8 q;have y:j5 c d=false:=by{rw[H7];cases d with | nil=>rfl | cons _ v =>{cases v with | nil=>exact absurd rfl q | cons _ _=>simp}};rw[y]}}
lemma v5 (o:ℕ)(k2:W H)(y v:m6):let S1 p m:=lor (c6 p) (c6 m);let S0 p m:=lor (a6 p) (a6 m);let Hit a b e c d:=(i6 o a.tt b.tt (land a.tt b.tt)=true/\y a b (S1 e c) (c6 d) (S0 e c) (a6 d) e c (U d) (land a.tt b.tt)=true)\/(i6 o a.tt b.tt (lor a.tt b.tt)=true/\v a b (S1 e c) (c6 d) (S0 e c) (a6 d) e c (U d) (lor a.tt b.tt)=true);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(p9 o y v (U k2)=true->Ex)/\((k2.map H.tt).Nodup->Ex->p9 o y v (U k2)=true):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(y5 y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[y5,U,d2] | cons b d ih =>{intro c o0;unfold y5 at ih ⊢;dsimp only[U];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) o0];have hp:∀ t,i6 o a.tt b.tt t=true:=fun t=>(Af ..).mpr (o0.elim inl (fun h=>inr (inl h)));simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(Q1 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[Q1,U,d2] | cons b d ih =>{intro c g l e1;unfold Q1 at ih ⊢;dsimp only[U];rw[f2,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) g l e1];apply or_congr_left;simp only[k5,fW,Hit,S1,S0];by_cases e4:beq b.tt o=true;{simp only[e4,f8,ad,Qh (beq_eq.mp e4),true_and]};{simp only[e4,h6];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[h6,M9 (I2 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1));exact h2}};{simp only[f8,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1))};{exact absurd (p3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(Q0 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[Q0,U,d2] | cons b d ih =>{intro c g l e3;unfold Q0 at ih ⊢;dsimp only[U];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i6 o a.tt b.tt (lor a.tt b.tt)=true:=M9 (lt_of_lt_of_le e3 (Z6 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[k5];by_cases e4:beq b.tt o=true;{simp only[e4,f8,Qh (beq_eq.mp e4),true_and]};{simp only[e4,h6];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[h6];cases l1:ble (land a.tt b.tt) o;{simp only[h6,M9 (I2 l1),true_and]};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (Es a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(F2 o v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->F2 o v a e (U f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold F2;simp only[U];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (g4 d))) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[k5] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,h6] at h1;exact inr ⟨M9 (I2 q),h1⟩};{simp only[q,f8,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[x5,w9] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (p3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (L2 a.tt c2.tt) e1))};{exact p3 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (g4 d))) o=false:=z9 (lt_of_lt_of_le m0 (cP b2));simp only[c3,f2,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[k5];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (p3 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1))};{simp only[z9 (p3 i g l (b1 b (by simp))),h6];exact h2}};{right;dsimp only[S1,S0];rw[x5,w9];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(E3 v a e (U f) c (S1 e c) (S0 e c)=true<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (c6 d) (S0 e (m1++c)) (a6 d) e (m1++c) (U d) (lor a.tt b.tt)=true):=by{intro a e f;induction f with | nil=>intro c _;simp only[E3,U,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold E3 at ih ⊢;dsimp only[U];rw[f2,ad];dsimp only[S1,S0];rw[x5,w9,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(F1 o y v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->F1 o y v a e (U f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:H,i6 o a.tt x.tt (lor a.tt x.tt)=true:=fun x=>M9 (lt_of_lt_of_le e3 (Z6 a.tt x.tt));unfold F1;simp only[U];constructor;{intro h;cases c3:ble (lor b.tt (g4 d)) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[k5] at h1;cases p2:ble b.tt o;{simp only[p2,h6] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,h6] at h1;exact inl ⟨M9 (I2 l1),h1⟩};{simp only[l1,f8,ac] at h1}};{simp only[p2,f8,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[x5,w9] at h3;exact inr (ih1 h3)}};{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[x5,w9] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (g4 d)) o;{simp only[f2,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[k5];have s1:=p3 i g l (b1 b (by simp));simp only[z9 (lt_of_lt_of_le s1 (Es a.tt b.tt)),z9 s1,h6];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[x5,w9];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Pf b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (c6 j) (S0 e (m1++c)) (a6 j) e (m1++c) (U j) (lor a.tt c2.tt)=true:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (p3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Es a.tt c2.tt) hble_b'))};{exact h2}};simp only[f2,ad];rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[x5,w9];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(F3 y v (U f) r (c6 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[F3,U,d1] | cons a a1 ih=>intro r o0;unfold F3 at ih ⊢;dsimp only[U];rw[f2,ad,b0,Ay,N4,ih (a::r) o0,Ax r,Aw r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(O1 o y v (U f) r (c6 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[O1,U,d1] | cons a a1 ih =>{intro r g;unfold O1 at ih ⊢;dsimp only[U];rw[f2,ad,b0,Ay,N4,ih (a::r) g,Ax r,Aw r,k5];apply or_congr_left;by_cases h4:beq a.tt o=true;{simp only[h4,f8];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,h6];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (I2 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(F4 o y v (U f) r (c6 r) (a6 r)=true->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->F4 o y v (U f) r (c6 r) (a6 r)=true):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold F4;simp only[U];constructor;{intro h;cases c3:ble (lor a2.tt (g4 a0)) o;{simp only[c3,f2,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[Ax r,Aw r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (I2 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[Ay,N4] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (g4 a0)) o=false:=by{apply z9;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (p3 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (L2 r1.tt c2.tt) (Pf k0))};{exact lt_of_lt_of_le (p3 i g (b1 r1 k0) (b1 c2 k3)) (cQ k0 k3)}};simp only[c3,f2,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with f4 | s0;{left;rw[Ax r,Aw r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (I2 q)).2 (fun z hz=>b1 z (by simp[hz])) f4};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) f4}};{right;rw[Ay,N4];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold p9;rw[k5];by_cases h0:beq o 0=true;{simp only[h0,f8];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,h6];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[U];rw[k5];by_cases h4:beq a.tt o=true;{simp only[h4,f8];rw[f2,ad,<- r0,b0,iS,iR];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,h6];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma o3 (j:ℕ)(p o:f1)(z:W H):p7 j p o (U z)=p9 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (U z):=by let v:m6:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:m6:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,j2 p o a c (U d) m e=y5 v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[j2,y5,U] at f ⊢;rw[f]};have hL:∀ a c d m e i,Mx j p o a c (U d) m e=Q1 j v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Mx,Q1,U] at f ⊢;rw[f]};have hG:∀ a c d m e i,Mw j p o a c (U d) m e=Q0 j v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[Mw,Q0,U] at f ⊢;rw[f]};have a3:∀ a c d m e i,l8 j o a c (U d) m e=F2 j r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[l8,F2,U] at f ⊢;rw[f]};have y:∀ a c d m e i,E2 o a c (U d) m e=E3 r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[E2,E3,U] at f ⊢;rw[f]};have a4:∀ a c d m e i,k6 j p o a c (U d) m e=F1 j v r a c (U d) m e i:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g f=>intros;dsimp only[k6,F1,U] at f ⊢;rw[f,y]};have a2:∀ d c e i,A8 p o (U d) c e=F3 v r (U d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[A8,F3,U] at f ⊢;rw[f,hF]};have a1:∀ d c e i,U0 j p o (U d) c e=O1 j v r (U d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[U0,O1,U] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,A9 j p o (U d) c e=F4 j v r (U d) c e i:=fun d=>by{induction d with | nil=>intros;rfl | cons a g f=>intros;dsimp only[A9,F4,U] at f ⊢;rw[f,a4,a3]};unfold p7 p9;cases beq j 0;{cases z with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma D1 (e c d:aa):AA (motive:=fun _=>aa) e (AA e true d) c=AA (motive:=fun _=>aa) e true (AA false d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Ou (d b c:aa):AA (motive:=fun _=>aa) (AA d true c) d b=AA (motive:=fun _=>aa) d true (AA c false b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev g9 (d:ℕ)(c:aa)(e:f1):f1:=fun a b p1 s1 pre mid post tt=>AA false (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev u6 (e d:ℕ)(c:aa)(g f:f1):f1:=fun a b p1 s1 pre mid post tt=>AA (AA (g9 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev q4 (d e f:ℕ)(c:aa)(g h:f1):f1:=fun a b p1 s1 pre mid post tt=>AA (AA (g9 d c g a b p1 s1 pre mid post tt) (AA (g9 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (g9 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma T5 (v:ℕ)(a:H)(r j o i:f1)(f d m:W H)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(j2 r j a f (U d) m h=j2 o i a f (U d) m h)/\(l8 v j a f (U d) m h=l8 v i a f (U d) m h)/\(k6 v r j a f (U d) m h=k6 v o i a f (U d) m h):=by have cF:∀ d m h,j2 r j a f (U d) m h=j2 o i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[j2,U] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,l8 v j a f (U d) m h=l8 v i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[l8,U] at l ⊢;rw[l,z]};have y:∀ d m h,E2 j a f (U d) m h=E2 i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[E2,U] at l ⊢;rw[l,z]};have a1:∀ d m h,k6 v r j a f (U d) m h=k6 v o i a f (U d) m h:=fun d=>by{induction d with | nil=>intros;rfl | cons b g l=>intros;dsimp only[k6,U] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma M0 (c j:ℕ)(l h:f1)(a:H)(e d m:W H)(f:ℕ):(C2 c l h a a.tt a.lo a.hi e (U d) m f=j2 (g9 c false l) (g9 c true h) a e (U d) m f)/\(O0 c j h a a.tt a.lo a.hi e (U d) m f=l8 j (g9 c true h) a e (U d) m f)/\(N9 c j l h a a.tt a.lo a.hi e (U d) m f=k6 j (g9 c false l) (g9 c true h) a e (U d) m f):=by have r:∀ d m f,C2 c l h a a.tt a.lo a.hi e (U d) m f=j2 (g9 c false l) (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[C2,j2,U,g9] at i ⊢;rw[i,D1]};have p:∀ d m f,O0 c j h a a.tt a.lo a.hi e (U d) m f=l8 j (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[O0,l8,U,g9] at i ⊢;rw[i,D1,Ou]};have o:∀ d m f,Aj c h a a.tt a.lo a.hi e (U d) m f=E2 (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[Aj,E2,U,g9] at i ⊢;rw[i,D1]};have q:∀ d m f,N9 c j l h a a.tt a.lo a.hi e (U d) m f=k6 j (g9 c false l) (g9 c true h) a e (U d) m f:=fun d=>by{induction d with | nil=>intros;rfl | cons b g i=>intros;dsimp only[N9,k6,U,g9] at i ⊢;rw[i,o,D1,D1]};exact⟨r d m f,p d m f,q d m f⟩
lemma Ae (c f:ℕ)(i h:f1)(m:W H):Aq c f i h (U m)=p7 f (g9 c false i) (g9 c true h) (U m):=by have r:∀ d e j,Iu c i h (U d) e j=A8 (g9 c false i) (g9 c true h) (U d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Iu,A8,U] at l ⊢;rw[l,(M0 c f i h a _ g [] _).1]};have p:∀ d e j,Iv c f i h (U d) e j=U0 f (g9 c false i) (g9 c true h) (U d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Iv,U0,U] at l ⊢;rw[l,(M0 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Iw c f i h (U d) e j=A9 f (g9 c false i) (g9 c true h) (U d) e j:=fun d=>by{induction d with | nil=>intros;rfl | cons a g l=>intros;dsimp only[Iw,A9,U] at l ⊢;rw[l,(M0 c f i h a _ g [] _).2.1,(M0 c f i h a _ g [] _).2.2]};unfold Aq p7;cases beq f 0;{cases m with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(M0 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Ff (h j v:ℕ)(hA r z p:f1)(a:H)(f d m:W H)(i:ℕ):let o:f1:=fun x b y s e c q t=>AA (g9 h false hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:f1:=fun x b y s e c q t=>AA (g9 h true r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(r9 h v hA r z p a a.tt a.lo a.hi f (U d) m i=j2 o l a f (U d) m i)/\(I6 h j v r p a a.tt a.lo a.hi f (U d) m i=l8 j l a f (U d) m i)/\(A4 h j v hA r z p a a.tt a.lo a.hi f (U d) m i=k6 j o l a f (U d) m i):=by intro o l;have hF:∀ d m i,r9 h v hA r z p a a.tt a.lo a.hi f (U d) m i=j2 o l a f (U d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[r9,j2,U,o,l,g9] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[f2,Bool.or_assoc]};have a0:∀ d m i,A4 h j v hA r z p a a.tt a.lo a.hi f (U d) m i=k6 j o l a f (U d) m i:=fun d=>by{induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[A4,k6,U,o,l,g9] at ih ⊢;rw[ih];cases ble (lor b.tt (g4 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[f2,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Pw (e h j o:ℕ)(r l y t:f1)(ws:W H):Gi e h j o r l y t (U ws)=p7 h (q4 e j o false r y) (q4 e j o true l t) (U ws):=by set s:=q4 e j o false r y;set m:=q4 e j o true l t;have v:∀ a c d f,(beq a.tt j=false->beq a.tt o=false->C2 e r l a a.tt a.lo a.hi c (U d) [] f=j2 s m a c (U d) [] f/\O0 e h l a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\N9 e h r l a a.tt a.lo a.hi c (U d) [] f=k6 h s m a c (U d) [] f)/\(beq a.tt j=false->beq a.tt o=true->r9 e j r l y t a a.tt a.lo a.hi c (U d) [] f=j2 s m a c (U d) [] f/\I6 e h j l t a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\A4 e h j r l y t a a.tt a.lo a.hi c (U d) [] f=k6 h s m a c (U d) [] f)/\(beq a.tt j=true->r9 e o r l y t a a.tt a.lo a.hi c (U d) [] f=j2 s m a c (U d) [] f/\I6 e h o l t a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\A4 e h o r l y t a a.tt a.lo a.hi c (U d) [] f=k6 h s m a c (U d) [] f):=fun a c d f=>⟨fun i p=>let z:=M0 e h r l a c d [] f;let hc:=T5 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q4];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q4];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Ff e h j r l y t a c d [] f;let hc:=T5 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q4];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q4];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Ff e h o r l y t a c d [] f;let hc:=T5 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,q4];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,q4];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Gu e j o r l y t (U d) c f=A8 s m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Gu,A8,U] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Gv e h j o r l y t (U d) c f=A9 h s m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Gv,A9,U] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Gi p7;cases beq h 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Pv (e h i:ℕ)(t r o l:f1)(y:W H):Gh e h i t r o l (U y)=p7 h (u6 e i false t o) (u6 e i true r l) (U y):=by set p:=u6 e i false t o;set m:=u6 e i true r l;have s:∀ a c d f,(beq a.tt i=false->r9 e i t r o l a a.tt a.lo a.hi c (U d) [] f=j2 p m a c (U d) [] f/\I6 e h i r l a a.tt a.lo a.hi c (U d) [] f=l8 h m a c (U d) [] f/\A4 e h i t r o l a a.tt a.lo a.hi c (U d) [] f=k6 h p m a c (U d) [] f)/\(beq a.tt i=true->j2 o l a c (U d) [] f=j2 p m a c (U d) [] f/\l8 h l a c (U d) [] f=l8 h m a c (U d) [] f/\k6 h o l a c (U d) [] f=k6 h p m a c (U d) [] f):=fun a c d f=>⟨fun j=>let z:=Ff e h i t r o l a c d [] f;let hc:=T5 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,u6];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,u6];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>T5 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,u6];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,u6];rw[j])⟩;have a1:∀ d c f,Gs e i t r o l (U d) c f=A8 p m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Gs,A8,U] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Gt e h i t r o l (U d) c f=A9 h p m (U d) c f:=fun d=>by{induction d with | nil=>intros;rfl | cons a g v=>intros;dsimp only[Gt,A9,U] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Gh p7;cases beq h 0;{cases y with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma Ol (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->Z->aa)(ws:W H):Ez v h l f y pz e (U ws)=p9 y (fun a b _ _ r i c s j z=>AA false (S6 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA false (S7 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (U ws):=by let dA:=S6 h l f pz e;let dO:=S7 v h l f pz e;let fA:m6:=fun a b _ _ r i c s j z=>AA false (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:m6:=fun a b _ _ r i c s j z=>AA false (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,Br h dA dO a a.tt a.lo a.hi c (U d) m o=y5 fA fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Br,y5,U] at p ⊢;rw[p]};have a3:∀ a c d m t o,Hb h y dO a a.tt a.lo a.hi c (U d) m o=F2 y fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Hb,F2,U] at p ⊢;rw[p,D1,Ou]};have a0:∀ a c d m t o,Gg h dO a a.tt a.lo a.hi c (U d) m o=E3 fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Gg,E3,U] at p ⊢;rw[p,D1]};have a4:∀ a c d m t o,Ha h y dA dO a a.tt a.lo a.hi c (U d) m o=F1 y fA fO a c (U d) m t o:=fun a c d=>by{induction d with | nil=>intros;rfl | cons b g p=>intros;dsimp only[Ha,F1,U] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Hc h dA dO (U d) c o=F3 fA fO (U d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Hc,F3,U] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Hd h y dA dO (U d) c o=F4 y fA fO (U d) c t o:=fun d=>by{induction d with | nil=>intros;rfl | cons a g p=>intros;dsimp only[Hd,F4,U] at p ⊢;rw[p,a4,a3]};unfold Ez p9;cases beq y 0;{cases ws with | nil=>rfl | cons a q=>dsimp only[U];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Pd (o p m j y v:ℕ)(e:aa)(g f:ℕ->ℕ->ℕ->Z->aa):∀ l i,M2 o p m j y v e g f (U l) i (a6 i)=true<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=true/\Aa o p m y v e g f a (d++i) (a6 (d++i)) (a6 c) (U c)=true:=by intro l;induction l with | nil=>intro i;simp only[M2,U,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a tl z =>{intro i;unfold M2 at z ⊢;dsimp only[U];rw[D1,f2,ad,N4,z (a::i)];constructor;{rintro (h1 | ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Fi h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases D4 s with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (dR r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma Pi (d m f ls t:ℕ)(g:aa)(j i:ℕ->ℕ->ℕ->Z->aa){ws e c:W H}{a:H}(h:ws=e.reverse++a::c):Aa d m f ls t g j i a e (a6 e) (a6 c) (U c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (a6 e) (a6 c)) a.a0;let r:=e.reverse++c;let v:H:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;A5 ls a.tt q&&beq (land p f) f&&q1 d q ws&&((beq o m&&j q p (a6 (v::r)) (U (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (a6 (v::a::r)) (U (v::a::r))))):=by
 have hc:(ws.map H.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map H.tt).contains (xor d a.tt)||(c.map H.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map H.tt).contains (xor d a.tt)<;>cases (c.map H.tt).contains (xor d a.tt)<;>rfl
 unfold Aa q1;dsimp only;rw[Fz,Eo,Ak,hc];simp only[b5,BK,ci,List.map_nil,List.contains_nil,CB];cases A5 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map H.tt).contains (xor d a.tt)<;>cases (c.map H.tt).contains (xor d a.tt)<;>simp only[BF,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (c6 (e.reverse++c))=c6 (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (a6 (e.reverse++c))=a6 (a::(e.reverse++c)):=rfl
   have s:lor (b9 (e.reverse++c)) (land a.s1 (c6 (e.reverse++c)))=b9 (a::(e.reverse++c)):=by
    rw[<- v6];change b9 _|||(a.s1&&&d9 _)=(a.s1&&&d9 _)|||b9 _;exact bd _ _
   have hq:lor a.tt (g4 (e.reverse++c))=g4 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:aa),AA false c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[f2,a3];have a4:∀ (w:H) (l:W H),lor w.s0 (a6 l)=a6 (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (a6 e) (a6 c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (a6 e) (a6 c)) a.a0) a.s0) m<;>simp only[ai,BF,ak,CB,CC,bh,Bool.or_comm]<;>rfl
lemma w3 {d e c:W H}:lor (lor (c6 d) (c6 e)) (c6 c)=c6 (b5 d e c):=by simp only[b5,M6,v9,R7,g2,bc]
lemma t7 {d e c:W H}:lor (lor (a6 d) (a6 e)) (a6 c)=a6 (b5 d e c):=by simp only[b5,i7,v9,R7,g2,bc]
def i3 (b:ℕ)(a:aa)(c d:H):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def i2 (c b:ℕ)(a:aa)(e f:H)(d:W H):aa:=if a then I0 c (d7 b a e f).tt d else H5 (d7 b a e f).tt d
lemma E0 (c t:aa):AA false t c=(c&&t):=by cases c<;>rfl
lemma Td (j i h g f e d c:aa)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma y7 (w:H)(r:W H):Z.cons w (c6 r) (a6 r) (b9 r) (lor w.tt (g4 r)) (U r)=U (w::r):=rfl
lemma Pk (w x:H)(r:W H):lor (lor (b9 r) (land x.s1 (c6 r))) (land w.s1 (lor x.s1 (c6 r)))=b9 (w::x::r):=by change lor (lor (b9 r) (land x.s1 (c6 r))) (land w.s1 (c6 (x::r)))=_;rw[r3,r3]
lemma dM (w a b:H)(r:W H):lor (lor (lor (b9 r) (land b.s1 (c6 r))) (land a.s1 (lor b.s1 (c6 r)))) (land w.s1 (lor a.s1 (lor b.s1 (c6 r))))=b9 (w::a::b::r):=by change lor (lor (lor (b9 r) (land b.s1 (c6 r))) (land a.s1 (c6 (b::r)))) (land w.s1 (c6 (a::b::r)))=_;rw[r3,r3,r3]
lemma I3 {f d e c:W H}{a b:H}(h:f=d.reverse++a::(e.reverse++b::c)):(b5 d e c).length+2=f.length:=by rw[h];unfold b5;simp only[length_append,List.length_reverse,aF];omega
lemma D5 (c x:H)(r:W H):Z.cons c (lor x.s1 (c6 r)) (lor x.s0 (a6 r)) (lor (b9 r) (land x.s1 (c6 r))) (lor c.tt (lor x.tt (g4 r))) (Z.cons x (c6 r) (a6 r) (b9 r) (lor x.tt (g4 r)) (U r))=U (c::x::r):=by simp only[U,r3];rfl
lemma Fd (c a b:H)(r:W H):Z.cons c (lor a.s1 (lor b.s1 (c6 r))) (lor a.s0 (lor b.s0 (a6 r))) (lor (lor (b9 r) (land b.s1 (c6 r))) (land a.s1 (lor b.s1 (c6 r)))) (lor c.tt (lor a.tt (lor b.tt (g4 r)))) (Z.cons a (lor b.s1 (c6 r)) (lor b.s0 (a6 r)) (lor (b9 r) (land b.s1 (c6 r))) (lor a.tt (lor b.tt (g4 r))) (Z.cons b (c6 r) (a6 r) (b9 r) (lor b.tt (g4 r)) (U r)))=U (c::a::b::r):=by have e:lor (b9 r) (land b.s1 (c6 r))=b9 (b::r):=r3 b r;have d:lor (b9 (b::r)) (land a.s1 (lor b.s1 (c6 r)))=b9 (a::b::r):=r3 a (b::r);simp only[e,d];rfl
lemma Og {c:ℕ}{w x:H}{r:W H}(h:beq (lor (lor (a6 r) w.s0) x.s0) c=true):a6 (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||a6 _)=(a6 _|||_)|||x.s0;rw[bd x.s0 (a6 _),<- bc,bd _ (a6 _)]
lemma Oz {f c d g e m l j i:ℕ}{r:W H}(p:r.length=i)(hle:i<=m+3):AA ((e7 f c d g e m).fMono l j i (a6 r) (U r)) ((e7 f c d g e m).fTight l j (a6 r) (U r)) (beq i (succ (succ (succ m))))=d4 f c d g e (m+2) false l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact D3 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (D0 f c d g e m l j r (by omega)).1}
lemma Fv {f c d g e m l j i:ℕ}{r:W H}(p:r.length=i)(hle:i<=m+1):AA ((e7 f c d g e m).fD2 l j i (a6 r) (U r)) ((e7 f c d g e m).fD1 l j (a6 r) (b9 r) (U r)) (beq (succ (succ i)) (succ (succ (succ m))))=d4 f c d g e (m+2) true l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Pt f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Fo f c d g e m l j r (by omega)}
lemma Gw (j e:ℕ)(d:aa){ws f g c:W H}{a b:H}(s:ws=f.reverse++a::(g.reverse++b::c))(k:H->ℕ->ℕ->ℕ->ℕ->Z->aa):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (q7 t a b f g (U c) fun v y p q o=>n5 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (q8 j t a b f g (U c) fun v y p q o=>n7 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(i2 j e d a b ws&&k (d7 e d a b) (c6 (b5 f g c)) (a6 (b5 f g c)) (b9 (b5 f g c)) (g4 (b5 f g c)) (U (b5 f g c))):=by cases d;{simp only[i2,d7,n5,h6];rw[R1 _ s]};{simp only[i2,d7,n7,f8];rw[R2 _ _ s]}
lemma Oj (l:ℕ)(i:W H)(y v:m6)(P:aa->H->H->W H->aa)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (c6 d) (c6 e)) (c6 c) (lor (a6 d) (a6 e)) (a6 c) d e (U c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (b5 d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:aa,i6 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=true/\P f a b (b5 d e c)=true;(p9 l y v (U i)=true->Ex)/\((i.map H.tt).Nodup->Ex->p9 l y v (U i)=true):=by intro Ex;have ⟨h1,h2⟩:=v5 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩ | ⟨j,q⟩;{exact⟨false,j,(h false d a e b c g).symm.trans p⟩};{exact⟨true,j,(h true d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h false d a e b c g).trans m⟩};{exact inr ⟨j,(h true d a e b c g).trans m⟩}}
def S8 (c d e f a n k:ℕ)(b:aa)(i j:H)(l m:W H):aa:=let h:=d7 a b i j;let g:=i3 k b i j;beq (lor (a6 m) h.s0) f&&beq (land g a) a&&i2 c a b i j l&&d4 c d e f a (n+2) false h.tt g (h::m)
def M7 (f b d e a m p o:ℕ)(h:aa)(i j:H)(q n:W H):aa:=let g:=d7 a h i j;let c:=i3 o h i j;let l:=lor (a6 n) g.s0;let k:=i2 f a h i j q;beq (land c a) a&&((beq l e&&k&&d4 f b d e a (m+2) false g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&d4 f b d e a (m+2) false g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&d4 f b d e a (m+2) false g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&d4 f b d e a (m+2) false g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def H4 (e f g b a o m:ℕ)(c:aa)(j k:H)(n l:W H):aa:=let d:=d7 a c j k;let h:=i3 m c j k;let i:=c6 l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&h7 b (d::l)&&i2 e a c j k n&&d4 e f g b a (o+2) true d.tt h (d::l)
def w5 (f d g b a o p:ℕ)(h:aa)(i j:H)(q m:W H):aa:=let c:=d7 a h i j;let e:=i3 p h i j;let l:=c6 m;let n:=lor (a6 m) c.s0;let k:=i2 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&h7 b (c::m)&&k&&d4 f d g b a (o+2) true c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&d4 f d g b a (o+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&d4 f d g b a (o+2) true c.tt (sub e j.c) (c::j::m)))
def m9 (c d e f a n k:ℕ)(b:aa)(i j:H)(l m:W H):aa:=let h:=d7 a b i j;let g:=i3 k b i j;beq (lor (c6 m) h.s1) f&&beq (land g a) a&&i2 c a b i j l&&d4 c d e f a (n+2) true h.tt g (h::m)
def l5 (g d f b a p q:ℕ)(k h:aa)(i j:H)(r m:W H):aa:=let c:=d7 a h i j;let e:=i3 q h i j;let o:=c6 m;let n:=lor o c.s1;let l:=i2 g a h i j r;beq (land e a) a&&((beq n b&&l&&d4 g d f b a (p+2) true c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&r8 b o c.s0 c.a0 i.s0 i.a0&&h7 b (c::i::m)&&l&&d4 g d f b a (p+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&r8 b o c.s0 c.a0 j.s0 j.a0&&h7 b (c::j::m)&&l&&d4 g d f b a (p+2) true c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&d4 g d f b a (p+2) true c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def Am (f b e c a n p o:ℕ)(h:aa)(i j:H)(q l:W H):aa:=let g:=d7 a h i j;let d:=i3 o h i j;let m:=lor (c6 l) g.s1;let k:=i2 f a h i j q;beq (land d a) a&&((beq m c&&k&&d4 f b e c a (n+2) true g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&d4 f b e c a (n+2) true g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&d4 f b e c a (n+2) true g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then h7 c (g::i::j::l)&&d4 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l) else d4 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Fg {l f i g c m r:ℕ}(d:aa){s h j e:W H}{a b:H}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA false ((if d then S7 l g c (shiftRight c 5) r (e7 l f i g c m).fTight else S6 g c (shiftRight c 5) r (e7 l f i g c m).fTight) a b h j (U e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (a6 h) (a6 j)) (a6 e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=S8 l f i g c m r d a b s (b5 h j e):=by have hr:=I3 o;have p:=(D0 l f i g c m (d7 c d a b).tt (i3 r d a b) (d7 c d a b::b5 h j e) (by simp;omega)).1;cases d;{simp only[S8,i2,i3,d7,S6,h6] at p ⊢;rw[t7];cases t:beq (lor (a6 (b5 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[R1 _ o];dsimp only[n5,Nat.add];have q:a6 (d7 c false a b::b5 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d7,h6] at q;rw[q] at p;rw[y7,p];simp};{simp only[S8,i2,i3,d7,S7,f8] at p ⊢;rw[t7];cases t:beq (lor (a6 (b5 h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[R2 _ _ o];dsimp only[n7,Nat.add];have q:a6 (d7 c true a b::b5 h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d7,f8] at q;rw[q] at p;rw[y7,p];simp}
lemma R5 {j f i l c m p:ℕ}(d:aa){t g h e:W H}{a b:H}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA false ((if d then T3 j c (shiftRight c 5) p (e7 j f i l c m).fD1 else T0 c (shiftRight c 5) p (e7 j f i l c m).fD1) a b (lor (c6 g) (c6 h)) (c6 e) g h (U e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c6 g) (c6 h)) (c6 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=m9 j f i l c m p d a b t (b5 g h e):=by have hr:=I3 o;have r:=r3 (d7 c d a b) (b5 g h e);have s:lor (d7 c d a b).s0 (a6 (b5 g h e))=a6 (d7 c d a b::b5 g h e):=rfl;have q:=Fo j f i l c m (d7 c d a b).tt (i3 p d a b) (d7 c d a b::b5 g h e) (by simp;omega);cases d;{simp only[m9,i2,i3,d7,T0,h6] at r s q ⊢;rw[w3];cases beq (lor (c6 (b5 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[R1 _ o];dsimp only[n5,Nat.add];rw[r,s,y7,q];simp};{simp only[m9,i2,i3,d7,T3,f8] at r s q ⊢;rw[w3];cases beq (lor (c6 (b5 g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[R2 _ _ o];dsimp only[n7,Nat.add];rw[r,s,y7,q];simp}
lemma D2 {g d e f c m pz:ℕ}(h i:aa){ws o p j:W H}{a b:H}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=true->a6 ws=f):(if i then L7 g f c (shiftRight c 5) pz h (e7 g d e f c m).fTight (e7 g d e f c m).fD0 (e7 g d e f c m).fD1 else L5 f c (shiftRight c 5) pz h (e7 g d e f c m).fTight (e7 g d e f c m).fD0 (e7 g d e f c m).fD1) a b (lor (c6 o) (c6 p)) (c6 j) o p (U j) (if i then lor a.tt b.tt else land a.tt b.tt)=l5 g d e f c m pz h i a b ws (b5 o p j):=by have hrl:=I3 a3;set w:=d7 c i a b;set r:=b5 o p j;set l:=i3 pz i a b;have a1:=Nt f w a o p j;have a0:=Nt f w b o p j;have a4:=r3 w r;have b1:lor w.s0 (a6 r)=a6 (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (a6 r))=a6 (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (a6 r))=a6 (w::b::r):=rfl;have z:=Fo g d e f c m w.tt l (w::r) (by simp;omega);have y:=S3 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=S3 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=y7 w r;have s:=D5 w a r;have q:=D5 w b r;have t:=Fd w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(i2 g c i a b ws&&(e7 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (U (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&i2 g c i a b ws&&d4 g d e f c (m+2) true w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:a6 (w::a::b::r)=f:=by{rw[i7,Eq,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(D0 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,l5,i2,i3,d7,L5,Ft,Pp,h6] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[w3];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,E0,R1 _ a3,n5,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Td _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,l5,i2,i3,d7,L7,Fx,Pu,f8] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[w3];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,E0,R2 _ _ a3,n7,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Td _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma Fa {l f i j c m s:ℕ}(d:aa){v g h e:W H}{a b:H}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA false ((if d then Go l j c (shiftRight c 5) s (e7 l f i j c m).fD0 else Gj j c (shiftRight c 5) s (e7 l f i j c m).fD0) a b (lor (c6 g) (c6 h)) (c6 e) g h (U e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (c6 g) (c6 h)) (c6 e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=H4 l f i j c m s d a b v (b5 g h e):=by have hr:=I3 r;have q:=Ns j (d7 c d a b) g h e;have t:lor (d7 c d a b).s0 (a6 (b5 g h e))=a6 (d7 c d a b::b5 g h e):=rfl;have p:=y7 (d7 c d a b) (b5 g h e);have o:=S3 l f i j c m (d7 c d a b).tt (i3 s d a b) (d7 c d a b::b5 g h e) (by simp;omega);cases d;{simp only[H4,i2,i3,d7,Gj,h6] at q t p o ⊢;rw[w3,q,R1 _ r];simp only[n5,t,p,o,f2,E0];ac_rfl};{simp only[H4,i2,i3,d7,Go,f8] at q t p o ⊢;rw[w3,q,R2 _ _ r];simp only[n7,t,p,o,f2,E0];ac_rfl}
lemma Ot {e d f g c m ls pz:ℕ}{t:W H}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:aa,i6 ls a.tt b.tt (d7 c h a b).tt=true/\w5 e d f g c m pz h a b t (b5 q s i)=true;(Z7 e g c (shiftRight c 5) ls pz (e7 e d f g c m).fTight (e7 e d f g c m).fD0 (U t)=true->Ex)/\((t.map H.tt).Nodup->Ex->Z7 e g c (shiftRight c 5) ls pz (e7 e d f g c m).fTight (e7 e d f g c m).fD0 (U t)=true):=by unfold Z7;apply Oj ls t _ _ (fun h a b r=>w5 e d f g c m pz h a b t r);intro h q a s b i a2;have:=I3 a2;set w:=d7 c h a b;set r:=b5 q s i;set p:=i3 pz h a b;set fr:=i2 e c h a b t;have a3:∀ (x:H) (px:ℕ),AA false (AA false (fr&&(e7 e d f g c m).fTight w.tt px g (U (w::x::r))) (beq (land px c) c)) (beq (lor (lor (a6 r) w.s0) x.s0) g)=(beq (lor (lor (a6 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&d4 e d f g c (m+2) true w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (a6 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(D0 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Og hb] at hf;rw[hf];simp};have a1:=Ns g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=S3 e d f g c m w.tt p (w::r) (by simp;omega);have v:=y7 w r;have l:=D5 w a r;have j:=D5 w b r;have h0:lor w.s0 (a6 r)=a6 (w::r):=rfl;have y:=Gw e c h a2;cases h;{simp only[w5,w,r,p,fr,i2,i3,d7,h6] at a1 a0 z o v l j h0 y ⊢;rw[w3,t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,y,v,l,j];rw[h0,a0,z,a1,o];simp only[E0];ac_rfl};{simp only[w5,w,r,p,fr,i2,i3,d7,f8] at a1 a0 z o v l j h0 y ⊢;rw[w3,t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,y,v,l,j];rw[h0,a0,z,a1,o];simp only[E0];ac_rfl}
lemma Ob {f d e g c m ls pz:ℕ}{j:W H}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:aa,i6 ls a.tt b.tt (d7 c h a b).tt=true/\M7 f d e g c m j.length pz h a b j (b5 v y l)=true;(L4 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e7 f d e g c m).fTight (e7 f d e g c m).fMono (U j)=true->Ex)/\((j.map H.tt).Nodup->Ex->L4 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e7 f d e g c m).fTight (e7 f d e g c m).fMono (U j)=true):=by unfold L4;apply Oj ls j _ _ (fun h a b r=>M7 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=I3 a3;set w:=d7 c h a b;set r:=b5 v y l;set i:=i3 pz h a b;set fr:=i2 f c h a b j;have hD:AA false (fr&&(e7 f d e g c m).fMono w.tt i (sub j.length 1) g (U (w::r))) (beq (lor (a6 r) w.s0) g)=(beq (lor (a6 r) w.s0) g&&fr&&d4 f d e g c (m+2) false w.tt i (w::r)):=by{cases hb:beq (lor (a6 r) w.s0) g;simp;have hm:a6 (w::r)=g:=(bd _ _).trans (beq_eq.mp hb);have hf:=D3 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:H) (px:ℕ),AA false (AA false (fr&&AA ((e7 f d e g c m).fMono w.tt px j.length g (U (w::x::r))) ((e7 f d e g c m).fTight w.tt px g (U (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (a6 r) w.s0) x.s0) g)=(beq (lor (lor (a6 r) w.s0) x.s0) g&&beq (land px c) c&&fr&&d4 f d e g c (m+2) false w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (a6 r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Og hb,Oz (by simp;omega) b0];simp};have s:AA false (AA false (fr&&AA ((e7 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (a6 (w::a::b::r)) (U (w::a::b::r))) ((e7 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (a6 (w::a::b::r)) (U (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&d4 f d e g c (m+2) false w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Oz (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=y7 w r;have p:=D5 w a r;have o:=D5 w b r;have q:=Fd w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (a6 r)))=a6 (w::a::b::r):=rfl;have a0:=Gw f c h a3;cases h;{simp only[M7,w,r,i,fr,i2,i3,d7,h6] at hD a2 a1 s z p o q t a0 ⊢;rw[t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[M7,w,r,i,fr,i2,i3,d7,f8] at hD a2 a1 s z p o q t a0 ⊢;rw[t7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Fu {f d e i c m o pz:ℕ}(g:aa){ws p q l:W H}{a b:H}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=i3 pz g a b;let r5:=e7 f d e i c m;AA false (Ap f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (c6 p) (c6 q)) (c6 l) p q (U l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=Am f d e i c m o pz g a b ws (b5 p q l):=by have hrl:=I3 a2;set w:=d7 c g a b;set r:=b5 p q l;set j:=i3 pz g a b;set fr:=i2 f c g a b ws;have hD:=Pt f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Fv f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Fv f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((e7 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (a6 (w::a::b::r)) (U (w::a::b::r))) ((e7 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (a6 (w::a::b::r)) (b9 (w::a::b::r)) (U (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA false ((e7 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (a6 (w::a::b::r)) (U (w::a::b::r))) (S5 i (U (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then h7 i (w::a::b::r)&&d4 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r) else d4 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[h6];exact Fv (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[cY,E0,S3 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[Am,Ap];rw[w3];cases beq (land j c) c;simp;simp only[ai,f2,Gw f c g a2];have a1:=y7 w r;have t:=D5 w a r;have s:=D5 w b r;have v:=Fd w a b r;have b2:lor w.s0 (a6 r)=a6 (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (a6 r))=a6 (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (a6 r))=a6 (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (a6 r)))=a6 (w::a::b::r):=rfl;have a4:=Pk w a r;have a3:=Pk w b r;have y:=dM w a b r;dsimp only[w,r,j,fr,d7] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[E0];ac_rfl
lemma eG (d:aa){e f c:W H}:lor (lor (a8 d e) (a8 d f)) (a8 d c)=a8 d (b5 e f c):=by cases d;rw[<- i7,<- i7,<- i7,<- i7];exact t7;rw[<- M6,<- M6,<- M6,<- M6];exact w3
lemma G8 (t m j:ℕ)(d:aa)(f p ls pz:ℕ)(ws v y s:W H)(a b:H)(q:aa)(P:g1->aa):(m3 t m j d f p ls pz ws a b (d8 d a) (d8 d b) (lor (a8 d v) (a8 d y)) (b5 v y s) s q).any P=true<->let w:=d7 j q a b;let o:=i3 pz q a b;let r:=b5 v y s;let z:=a8 d r;let bD:=lor z (d8 d w);i6 ls a.tt b.tt w.tt=true/\beq (land o j) j=true/\i2 t j q a b ws=true/\((ble (sub p 1) f=true/\beq bD m=true/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=true/\(if d&&beq p f then h7 m (w::r)=true/\P ⟨w.tt,o,w::r⟩=true else P ⟨w.tt,o,w::r⟩=true))\/(ble p f=true/\beq (land (sub o a.c) j) j=true/\((d&&beq p f)||beq (lor bD (d8 d a)) m)=true/\(!(d&&beq (succ p) f)||r8 m z w.s0 w.a0 a.s0 a.a0)=true/\(if d&&beq p f then beq (a8 false (w::a::r)) m=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else if d&&beq (succ p) f then h7 m (w::a::r)=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else P ⟨w.tt,sub o a.c,w::a::r⟩=true))\/(ble p f=true/\beq (land (sub o b.c) j) j=true/\((d&&beq p f)||beq (lor bD (d8 d b)) m)=true/\(!(d&&beq (succ p) f)||r8 m z w.s0 w.a0 b.s0 b.a0)=true/\(if d&&beq p f then beq (a8 false (w::b::r)) m=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else if d&&beq (succ p) f then h7 m (w::b::r)=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else P ⟨w.tt,sub o b.c,w::b::r⟩=true))\/(ble (succ p) f=true/\beq (land (sub (sub o a.c) b.c) j) j=true/\(if d&&beq (succ p) f then beq (a8 false (w::a::b::r)) m=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else if d&&beq (succ (succ p)) f then h7 m (w::a::b::r)=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true))):=by dsimp only;unfold m3;have h1:∀ (c:aa) (l:W g1),(if !c then [] else l).any P=true<->c=true/\l.any P=true:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:aa) (i h:ℕ) (l:W H),(if c then w7 m e g i h l else []).any P=true<->c=true/\(if e then beq (a8 false l) m=true/\P ⟨i,h,l⟩=true else if g then h7 m l=true/\P ⟨i,h,l⟩=true else P ⟨i,h,l⟩=true):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[eC]};cases q<;>(simp only[d7,i3,i2,ac,↓reduceIte,h1,any_append,ad,h2,eG];cases d<;>simp only[d8,ac,↓reduceIte,BF,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
private theorem stockLogic0 {A B C D E:Prop} : (A∧(((B∧C)∧D)∧E)) ↔ (A∧(C∧(D∧(B∧E)))) := ⟨fun v=>⟨v.1,⟨v.2.1.1.2,⟨v.2.1.2,⟨v.2.1.1.1,v.2.2⟩⟩⟩⟩,fun v=>⟨v.1,⟨⟨⟨v.2.2.2.1,v.2.1⟩,v.2.2.1⟩,v.2.2.2.2⟩⟩⟩
private theorem stockLogic1 {A B C D E F G H I J K L M N:Prop} : (A∧(B∧(((((C∧D)∧E)∨(((F∧G)∧D)∧H))∨(((I∧J)∧D)∧K))∨(((L∧M)∧D)∧N)))) ↔ (A∧(B∧(D∧((C∧E)∨((G∧(F∧H))∨((J∧(I∧K))∨(L∧(M∧N)))))))) := ⟨fun v=>(Or.elim v.2.2 (fun s0=>(Or.elim s0 (fun s1=>(Or.elim s1 (fun s2=>⟨v.1,⟨v.2.1,⟨s2.1.2,(Or.inl ⟨s2.1.1,s2.2⟩)⟩⟩⟩) (fun s2=>⟨v.1,⟨v.2.1,⟨s2.1.2,(Or.inr (Or.inl ⟨s2.1.1.2,⟨s2.1.1.1,s2.2⟩⟩))⟩⟩⟩))) (fun s1=>⟨v.1,⟨v.2.1,⟨s1.1.2,(Or.inr (Or.inr (Or.inl ⟨s1.1.1.2,⟨s1.1.1.1,s1.2⟩⟩)))⟩⟩⟩))) (fun s0=>⟨v.1,⟨v.2.1,⟨s0.1.2,(Or.inr (Or.inr (Or.inr ⟨s0.1.1.1,⟨s0.1.1.2,s0.2⟩⟩)))⟩⟩⟩)),fun v=>(Or.elim v.2.2.2 (fun s0=>⟨v.1,⟨v.2.1,(Or.inl (Or.inl (Or.inl ⟨⟨s0.1,v.2.2.1⟩,s0.2⟩)))⟩⟩) (fun s0=>(Or.elim s0 (fun s1=>⟨v.1,⟨v.2.1,(Or.inl (Or.inl (Or.inr ⟨⟨⟨s1.2.1,s1.1⟩,v.2.2.1⟩,s1.2.2⟩)))⟩⟩) (fun s1=>(Or.elim s1 (fun s2=>⟨v.1,⟨v.2.1,(Or.inl (Or.inr ⟨⟨⟨s2.2.1,s2.1⟩,v.2.2.1⟩,s2.2.2⟩))⟩⟩) (fun s2=>⟨v.1,⟨v.2.1,(Or.inr ⟨⟨⟨s2.1,s2.2.1⟩,v.2.2.1⟩,s2.2.2⟩)⟩⟩))))))⟩
private theorem stockLogic2 {A B C D E F G H I J K L M:Prop} : (A∧(B∧(((((C∧D)∧E)∨(((F∧G)∧D)∧H))∨(((I∧J)∧D)∧K))∨((L∧D)∧M)))) ↔ (A∧(B∧(D∧((C∧E)∨((G∧(F∧H))∨((J∧(I∧K))∨(L∧M))))))) := ⟨fun v=>(Or.elim v.2.2 (fun s0=>(Or.elim s0 (fun s1=>(Or.elim s1 (fun s2=>⟨v.1,⟨v.2.1,⟨s2.1.2,(Or.inl ⟨s2.1.1,s2.2⟩)⟩⟩⟩) (fun s2=>⟨v.1,⟨v.2.1,⟨s2.1.2,(Or.inr (Or.inl ⟨s2.1.1.2,⟨s2.1.1.1,s2.2⟩⟩))⟩⟩⟩))) (fun s1=>⟨v.1,⟨v.2.1,⟨s1.1.2,(Or.inr (Or.inr (Or.inl ⟨s1.1.1.2,⟨s1.1.1.1,s1.2⟩⟩)))⟩⟩⟩))) (fun s0=>⟨v.1,⟨v.2.1,⟨s0.1.2,(Or.inr (Or.inr (Or.inr ⟨s0.1.1,s0.2⟩)))⟩⟩⟩)),fun v=>(Or.elim v.2.2.2 (fun s0=>⟨v.1,⟨v.2.1,(Or.inl (Or.inl (Or.inl ⟨⟨s0.1,v.2.2.1⟩,s0.2⟩)))⟩⟩) (fun s0=>(Or.elim s0 (fun s1=>⟨v.1,⟨v.2.1,(Or.inl (Or.inl (Or.inr ⟨⟨⟨s1.2.1,s1.1⟩,v.2.2.1⟩,s1.2.2⟩)))⟩⟩) (fun s1=>(Or.elim s1 (fun s2=>⟨v.1,⟨v.2.1,(Or.inl (Or.inr ⟨⟨⟨s2.2.1,s2.1⟩,v.2.2.1⟩,s2.2.2⟩))⟩⟩) (fun s2=>⟨v.1,⟨v.2.1,(Or.inr ⟨⟨s2.1,v.2.2.1⟩,s2.2⟩)⟩⟩))))))⟩
private theorem stockKeep {α:Type}{x a b c w:α}{r:List α} (e:x=a∨x=b) (h:w∈c::x::r) : w∈c::a::b::r := by
 simp only [List.mem_cons] at h ⊢
 rcases h with t|t|t
 · exact Or.inl t
 · exact e.elim (fun p=>Or.inr (Or.inl (t.trans p))) (fun p=>Or.inr (Or.inr (Or.inl (t.trans p))))
 · exact Or.inr (Or.inr (Or.inr t))
private theorem stockKeepRest {α:Type}{a c w:α}{r:List α} (h:w∈c::r) : w∈c::a::r := by
 rcases List.mem_cons.mp h with e|t
 · exact List.mem_cons.mpr (Or.inl e)
 · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)
lemma Nz {h d f o c m q p:ℕ}{i j l e:W H}{a b:H}(g:aa)(r:i.length=m+4):(i6 q a.tt b.tt (d7 c g a b).tt=true/\S8 h d f o c m p g a b i (b5 j l e)=true)<->(m3 h o c false (succ (succ (succ m))) i.length q p i a b (d8 false a) (d8 false b) (lor (a8 false j) (a8 false l)) (b5 j l e) e g).any (fun s=>d4 h d f o c (m+2) false s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[S8,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),z9 (by omega:succ (succ (succ m)) < i.length),z9 (by omega:succ (succ (succ m)) < succ i.length),d8,i7,ac,↓reduceIte,BF,ah,aj,true_and,false_and,or_false,af];exact stockLogic0
lemma Oi {h d f l c m r q:ℕ}{o i j e:W H}{a b:H}(g:aa)(p:o.length<=m+3):(i6 r a.tt b.tt (d7 c g a b).tt=true/\M7 h d f l c m o.length q g a b o (b5 i j e)=true)<->(m3 h l c false (succ (succ (succ m))) o.length r q o a b (d8 false a) (d8 false b) (lor (a8 false i) (a8 false j)) (b5 i j e) e g).any (fun s=>d4 h d f l c (m+2) false s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[M7,S9 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,d8,i7,ac,↓reduceIte,BF,ah,aj,ak,true_and,af,ad];exact stockLogic1
lemma Ov {i d g o c m q p:ℕ}{e j l f:W H}{a b:H}(h:aa)(r:succ e.length < m+3):(i6 q a.tt b.tt (d7 c h a b).tt=true/\Am i d g o c m e.length p h a b e (b5 j l f)=true)<->(m3 i o c true (succ (succ (succ m))) e.length q p e a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true l)) (b5 j l f) f h).any (fun s=>d4 i d g o c (m+2) true s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[Am,S9 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),j8 (by omega:e.length≠succ (succ (succ m))),j8 (by omega:succ e.length≠succ (succ (succ m))),d8,M6,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];exact stockLogic2)
lemma G9 {g c d j e m p:ℕ}{i f:aa}{a b:H}{o r:W H}(h:m9 g c d j e m p f a b o r=true):l5 g c d j e m p i f a b o r=true:=by unfold m9 at h;unfold l5;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma Fj {h d f i c m o z:ℕ}(e:aa){q j l g:W H}{a b:H}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=e7 h d f i c m;let t:=shiftRight c 5;u6 i z e (if e then T3 h c t o p.fD1 else T0 c t o p.fD1) (if e then L7 h i c t o false p.fTight p.fD0 p.fD1 else L5 i c t o false p.fTight p.fD0 p.fD1) a b (lor (c6 j) (c6 l)) (c6 g) j l (U g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (m9 h d f i c m o e a b q (b5 j l g)) (l5 h d f i c m o false e a b q (b5 j l g)) (beq b.tt z)) (l5 h d f i c m o false e a b q (b5 j l g)) (beq a.tt z):=by have y:=@R5 h d f i c m o e q j l g a b r s;have v:=@D2 h d f i c m o false e q j l g a b r s (by simp);cases e;{simp only[h6] at y v ⊢;dsimp only[u6,g9];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[u6,g9];rw[y,v]}
lemma Fk {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W H}{a b:H}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=e7 h d f i c m;let t:=shiftRight c 5;q4 i v1 z e (if e then T3 h c t o q.fD1 else T0 c t o q.fD1) (if e then L7 h i c t o false q.fTight q.fD0 q.fD1 else L5 i c t o false q.fTight q.fD0 q.fD1) a b (lor (c6 j) (c6 l)) (c6 g) j l (U g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (m9 h d f i c m o e a b p (b5 j l g)) (AA (m9 h d f i c m o e a b p (b5 j l g)) (l5 h d f i c m o false e a b p (b5 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (m9 h d f i c m o e a b p (b5 j l g)) (l5 h d f i c m o false e a b p (b5 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@R5 h d f i c m o e p j l g a b r s;have v:=@D2 h d f i c m o false e p j l g a b r s (by simp);cases e;{simp only[h6] at y v ⊢;dsimp only[q4,g9];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[q4,g9];rw[y,v]}
lemma Nv (j l i e r t s:ℕ)(q:W H)(P:g1->aa):∀ g f,(n4 j l i e r t s q g f (a6 f)).any P=true<->∃ d a c,g=d.reverse++a::c/\(I1 j l i e r t s q a (a6 (d++f)) ((d++f).reverse++c) c).any P=true:=by intro g;induction g with | nil=>intro f;simp only[n4,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[n4,any_append,ad,N4,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases D4 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[ck] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
def e8 (a:W H):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
end FastEval
section Soundness
def T2 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure c9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:H):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=o2 pairs w.tt
 hhi:w.hi=n9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:T2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:T2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n1 lanes.length^^^w.c
lemma q9 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:H}(e:c9 M d c w):T2 w.c c.length (fun l=>f3 (c.getD l (0,0)).1 w.tt=true):=by refine⟨e.hc ▸ p4 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,t9];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Gf p n;refine⟨m,fun g=>(y8 _ _).mpr ?_⟩;rcases j g with i | h;{exact inl (o i)};{exact inr (k h)}
lemma k9 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else false:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,p6,p5];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma l4 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else false:=by rw[e.hs1,e.hlo,e.hhi,aq,p6,p5];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma t6 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else false:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,p6,p5];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma dN {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma fU {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(e:c9 M d c a)(f:c9 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;c9 M d c ⟨y,o,v,t,m,z,s,r,q,n1 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[y9,e.sub,f.sub]};{rw[e.hlo,f.hlo,fN]};{rw[e.hhi,f.hhi,fL]};{refine⟨p4 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[t9];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Gf u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y9];rcases j i with h | h;{rw[uP h,Nat.zero_and]};{rw[vP h,BT]}};{refine⟨q6 e.hb.1,fun l g=>?_⟩;rw[v8];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Ad u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y9,uP (j i).1,vP (j i).2,ce]}
lemma gV {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(e:c9 M d c a)(f:c9 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;c9 M d c ⟨y,o,v,t,m,z,s,r,q,n1 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[D7,e.sub,f.sub]};{rw[e.hlo,f.hlo,fY]};{rw[e.hhi,f.hhi,fX]};{refine⟨q6 e.ha.1,fun l g=>?_⟩;rw[v8];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Ad u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D7,uP (j i).1,vP (j i).2];rfl};{refine⟨p4 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[t9];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Gf u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[D7];rcases j i with h | h;{rw[uP h,bd,S2 (by rw[be,ce])]};{rw[vP h,S2 (by rw[be,ce])]}}
lemma fV {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:H}(j:∀ o ∈ c,M.testBit o.1=true/\M.testBit o.2=true)(f:∀ p ∈ d,p.1&&&M=p.1)(e:c9 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;c9 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,fP (fun o h=>(j o h).1)]};{rw[e.hhi,fM (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,p6,p5];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[L8 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[L8 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,bd]};{exact e.hnc}
lemma eD {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:c9 M j c a)(q:c9 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=c7 r l)(a0:∀ l < c.length,c7 r l<=62)(m:aa):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:H),c9 M j c w->∀ l < c.length,¬(c7 w.a l=1/\c7 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cn,co e];exact bu e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=Ep c.length r (a.c&&&b.c) o (q6 (q9 i).1) (fun l e=>by
  rw[v8];have h0:=a0 l e;have h1:=((q9 i).2 l e).1;have h2:=((q9 q).2 l e).1;have h3:=(Ad h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=k7 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=k7 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact bZ c.length _ _ t.1 s.1 (fun l e=>by
   change c7 (r - d) l=c7 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l)/\c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l) /\
   c7 a.c l=c7 a.a l|||c7 a.b l/\c7 b.c l=c7 b.a l|||c7 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Py,Nw _ _ e,t9],
   by rw[q.hnc,q.hc,Py,Nw _ _ e,t9],
   by rw[i.hc,t9],by rw[q.hc,t9]⟩
 cases m<;>simp only[↓reduceIte,ac,f7,g2]
 . exact b0 _ _ (p4 (q6 i.ha.1) (q6 q.ha.1))
    (p4 (p4 i.ha.1 q.ha.1) (q6 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[t9,v8,e1,e2,e3,e4] using dQ (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (p4 (q6 i.hb.1) (q6 q.hb.1))
    (p4 (q6 i.ha.1) (p4 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[t9,v8,e1,e2,e3,e4] using eA (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma bL {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:H}(h:c9 M d c a)(g:c9 M d c b)(e:aa):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;c7 (a.c&&&b.c) l<=c7 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,v8,t9];{exact bY o m j i};{exact cN o m j i}
lemma fI (M p q a b z:ℕ)(c:z ∈ d6 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[d6,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma fT (M p q:ℕ)(e:M.testBit p=true)(d:M.testBit q=true)(a z:ℕ)(c:z ∈ e5 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[e5,ba,bb] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma M8 (M p q a b z:ℕ)(c:z ∈ d6 M a b)(d:z.testBit p=true/\z.testBit q=false):(a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by simp only[d6,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma eY (M p q a b z:ℕ)(c:z ∈ d6 M a b)(d:z.testBit p=false/\z.testBit q=true):(a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by simp only[d6,ba,aN,bb] at c;rcases c.1 with rfl | rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma H1 {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){nu:ℕ}{s:W ℕ}{m:W H}(j:∀ w ∈ m,c9 M c g w)(h:f9 (d6 M) (e5 M) e nu s (m.map H.tt).toFinset):a8 true m=2^c.length - 1:=by apply ao;intro r;rw[j3,ap];by_cases l:r < c.length;{simp only[l,decide_true,bp];have f:=y _ (bu l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=aY (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (fI M c[r].1 c[r].2) (fT M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=true;rw[l4 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(d8 true w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=true at i;rw[l4 (j w p)] at i;simp[l] at i}}
lemma Et {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){v:W ℕ}{m:W H}(i:∀ w ∈ m,c9 M c f w)(h:f9 (d6 M) (e5 M) e 0 v (m.map H.tt).toFinset):a8 false m=2^c.length - 1:=by apply ao;intro r;rw[j3,ap];by_cases j:r < c.length;{simp only[j,decide_true,bp];have l:=z _ (bu j);have q:e.testBit c[r].1=true/\e.testBit c[r].2=false:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=aZ (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) q (M8 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=true;rw[k9 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(d8 false w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[k9 (i w p)] at g;simp[j] at g}}
lemma H0 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=true/\d.testBit q.1=true/\M.testBit q.2=true/\d.testBit q.2=false){k nu:ℕ}{v:W ℕ}{i:W H}(p:(i.map H.tt).Nodup)(l:∀ w ∈ i,c9 M c f w)(h:f9 (d6 M) (e5 M) d nu v (i.map H.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):a8 false i=2^c.length - 1:=by have e:=l9 h;rw[br p,bt,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[j3,ap];by_cases m:r < c.length;{simp only[m,decide_true,bp];have o:=hp _ (bu m);have y:d.testBit c[r].1=true/\d.testBit c[r].2=false:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=Er (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) y (M8 M c[r].1 c[r].2) h (by rw[br p,bt,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=true;rw[k9 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(d8 false w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[k9 (l w s)] at g;simp[m] at g}}
lemma Np {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\f.testBit pq.1=true/\M.testBit pq.2=true/\f.testBit pq.2=false):∀ (zs:W ℕ) (nu:ℕ) (s:ab ℕ),f9 (d6 M) (e5 M) f nu zs s->s.card=zs.length->∃ R S:ab ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=true/\w.testBit c[r].2=false)\/(∃ w ∈ S,w.testBit c[r].1=false/\w.testBit c[r].2=true):=by intro zs;induction zs with | nil=>intro nu s h hc;change s={f} at h;simp[h] at hc | cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩ | ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=l9 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1 | k3;{rw[BU,AJ l1] at hc;have:=cm b d;omega};{rw[AJ k3] at hc;have:=cm a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bm y];omega};refine⟨s,∅,cv _,BR _,AU _,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Er (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (M8 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{exact (M8 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bm (by simp[l0,j]),bm b1]};have g:(insert z d).card=zs.length:=by{rw[bm y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:ab ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(aN.mp (hX (Finset.mem_erase.mp p).2)).resolve_left (Finset.mem_erase.mp p).1;have e:∀ {X:ab ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(aN.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:ab ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>cq.mpr (by intro u p d2;rcases aN.mp p with rfl | h4;exact j (hY d2);rcases aN.mp h4 with rfl | h3;exact b1 (hY d2);exact cq.mp hd (Finset.mem_erase.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (cq.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bw a (bw b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (M8 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bw a (bw b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩ | ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (eY M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=l9 a0;rw[bm y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bm j]};have g:(insert z d).card=zs.length+1:=by{rw[bm y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bb.mp (ba.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=Er (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (M8 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl | d1;{right;refine⟨a,cu _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Om {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W H)(f:∀ w ∈ ws,c9 M c b2 w)(R S:ab ℕ)(hR:R ⊆ (ws.map H.tt).toFinset)(hS:S ⊆ (ws.map H.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=true/\u.testBit c[r].2=false)\/(∃ u ∈ S,u.testBit c[r].1=false/\u.testBit c[r].2=true)):h7 (2^c.length - 1) ws=true:=by rw[M1,af];set c2:=2^c.length - 1;set d:=c2^^^b9 ws;have l:∀ (v:aa),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=true:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=false:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with | false=>rfl | true=>exact absurd hb (k r)};rw[f7,ch,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(b9 ws).testBit r=false:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(b9 ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[k9 (f w j)] at p;split_ifs at p with h;rw[af,cc] at p;have m:w.s1.testBit r=true:=by{rw[l4 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[t6 (f w j)] at q;split_ifs at q with h;rw[af,cc] at q;have m:w.s1.testBit r=true:=by{rw[l4 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (L0 ws r (s h) w j a2 o m (by rw[l4 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bk];intro w j;unfold h5;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cq.mp z (l false w j h1) (l true w j h2))};{rw[beq_eq];apply ao;intro r;rw[cT,ap];by_cases h:r < c.length;{simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩ | ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=true:=beq_eq.mpr (by by_contra b0;exact cq.mp z y (l true w j b0));unfold w6;simp only[a0,f8];by_cases a1:beq (land d w.s0) 0=true;{simp only[a1,f8];rw[l4 (f w j)];simp[h,e,i]};{simp only[a1,h6];rw[k9 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=true:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l false w j b0));unfold w6;simp only[a1,f8];by_cases a0:beq (land d w.a0) 0=true;{simp only[a0,f8];rw[l4 (f w j)];simp[h,e,i]};{simp only[a0,h6];rw[t6 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(w6 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bp.mp ha;unfold w6 at t;split_ifs at t;{rw[l4 (f w j)] at t;simp[h] at t};{rw[t6 (f w j)] at t;simp[h] at t};{rw[k9 (f w j)] at t;simp[h] at t}}}}
lemma Y9 {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=true/\c.testBit v.1=true/\M.testBit v.2=true/\c.testBit v.2=false){k nu:ℕ}{q:W ℕ}{i:W H}(m:(i.map H.tt).Nodup)(j:∀ w ∈ i,c9 M e l w)(h:f9 (d6 M) (e5 M) c nu q (i.map H.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):h7 (2^e.length - 1) i=true:=by have f:=l9 h;rw[br m,bt,hc] at f;by_cases y:q.length+1=k;{have p:=H0 hp m j h (Nat.le_refl _) (by omega);refine Om i j (i.map H.tt).toFinset ∅ (cv _) (BR _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[j3,ap] at g;simp only[hr,decide_true,bp] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=true at d;rw[k9 (j w z)] at d;simp only[hr,↓reduceDIte,af,cc] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Np hp q nu (i.map H.tt).toFinset h (by rw[br m,bt,hc,s]);exact Om i j R S hR hS o t}
lemma Nr {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=true/\d.testBit r.1=true/\M.testBit r.2=true/\d.testBit r.2=false){k nu:ℕ}{q:W ℕ}{j:W H}(m:(j.map H.tt).Nodup)(p:∀ w ∈ j,c9 M c l w)(h:f9 (d6 M) (e5 M) d nu q (j.map H.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:ab ℕ,R ⊆ (j.map H.tt).toFinset/\S ⊆ (j.map H.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=true/\u.testBit c[i].2=false)\/(∃ u ∈ S,u.testBit c[i].1=false/\u.testBit c[i].2=true):=by have f:=l9 h;rw[br m,bt,z] at f;by_cases s:q.length+1=k;{have o:=H0 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map H.tt).toFinset,∅,cv _,BR _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[j3,ap] at g;simp only[t,decide_true,bp] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=true at e;rw[k9 (p w v)] at e;simp only[t,↓reduceDIte,af,cc] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Np y q nu _ h (by rw[br m,bt,z];omega)}
lemma cU {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\e.testBit pq.1=true/\M.testBit pq.2=true/\e.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{j:H}{r:W H}(b0:((j::r).map H.tt).Nodup)(s:∀ w ∈ j::r,c9 M c l w)(h:f9 (d6 M) (e5 M) e nu zs ((j::r).map H.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (a8 true r) j.s0) (2^c.length - 1)||beq (lor (a8 true r) j.a0) (2^c.length - 1))=true:=by obtain⟨R,S,hR,hS,v,a1⟩:=Nr hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,c9 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:aa,(y=true->j.tt ∉ S)->(y=false->j.tt ∉ R)->lor (a8 true r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[g2,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩ | ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl | m;{cases y;exact absurd z (c1 rfl);right;simp only[f8];rw[k9 d];simp[q,p,o]};{left;rw[j3,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l4 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl | m;{cases y;right;simp only[↓reduceIte,ac];rw[t6 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[j3,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l4 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(a8 true r).testBit i=false:=by{rw[j3,BG];intro w t;change ¬ w.s1.testBit i=true;rw[l4 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[t6 d];simp[q]};{rw[k9 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g true (fun _=>cq.mp v a0) (by simp))};{exact inr (g false (by simp) (fun _=>a0))}
lemma cV {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=true/\g.testBit pq.1=true/\M.testBit pq.2=true/\g.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{q s:H}{r:W H}(c1:((q::s::r).map H.tt).Nodup)(y:∀ w ∈ q::s::r,c9 M e t w)(h:f9 (d6 M) (e5 M) g nu zs ((q::s::r).map H.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):r8 (2^e.length - 1) (a8 true r) q.s0 q.a0 s.s0 s.a0=true:=by obtain⟨R,S,hR,hS,j,a2⟩:=Nr hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,c9 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:aa),(b1=true->q.tt ∉ S)->(b1=false->q.tt ∉ R)->(b2=true->s.tt ∉ S)->(b2=false->s.tt ∉ R)->lor (lor (a8 true r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[g2,g2,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩ | ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl | a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[f8];rw[k9 c];simp[p,o,m]};{rcases aw.mp a1 with rfl | v;{cases b2;exact absurd hu (d3 rfl);right;simp only[f8];rw[k9 d];simp[p,o,m]};{left;left;rw[j3,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l4 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl | a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[t6 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl | v;{cases b2;right;simp only[↓reduceIte,ac];rw[t6 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[j3,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l4 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(a8 true r).testBit i=false:=by{rw[j3,BG];intro w hw;change ¬ w.s1.testBit i=true;rw[l4 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[t6 c,t6 d];simp[p]};{rw[t6 c,k9 d];simp[p]};{rw[k9 c,t6 d];simp[p]};{rw[k9 c,k9 d];simp[p]}}};unfold r8;simp only[f2,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f true true (fun _=>cq.mp j z) (by simp) (fun _=>cq.mp j a0) (by simp)};{right;left;exact f true false (fun _=>cq.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f false true (by simp) (fun _=>z) (fun _=>cq.mp j a0) (by simp)};{right;right;right;exact f false false (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma Eu {M c:ℕ}{nb:aa}{t:W ℕ}{m:W H}(i:(m.map H.tt).Nodup)(h:f9 (d6 M) (e5 M) c nb.toNat t (m.map H.tt).toFinset)(b1:t.length<=1):u5 nb c (M^^^c) m=true:=by cases t with | nil=>obtain⟨a,rfl,ha⟩:=Y8 i h;simp[u5,ha] | cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩ | ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map H.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bt H.tt,<- br i,hs',Finset.card_pair c1]};match m,a0,hs' with | [x,y],_,hs' =>{have f:({x.tt,y.tt}:ab ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:ab ℕ):=f ▸ by{simp};simp only[aN,bb] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l | l<;>rcases hy with j | j<;>first | exact absurd (l.trans j.symm) b0 | exact inl ⟨l,j⟩ | exact inr ⟨l,j⟩};simp only[d6,ba,aN,bb] at r;rcases a2 with ⟨l,j⟩ | ⟨l,j⟩;{rcases r.1 with s | s<;>simp[u5,f2,l,j,<- s]};{rcases r.1 with s | s;{simp only[u5,f2,ad,beq_eq,f7];left;rw[l,j,bf,<- s]};{simp only[u5,f2,ad,beq_eq,g2];right;rw[l,j,bd,<- s]}}}};{cases nb with | false=>simp at k | true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact Finset.card_eq_zero.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map H.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=Y8 i hs';simp only[e5,ba,bb] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- CA] using this.symm};simp[u5,f2,hx,b2]}}}
lemma Ow {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W H}(u3:(ws.map H.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:f9 (d6 M) (e5 M) e nb.toNat zs (ws.map H.tt).toFinset)(hle:zs.length<=2):q3 nb M e (M^^^e) ws=true:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,ch] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ d6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[d6] using (ba.mp hz).1};by_cases h1:zs.length<=1;{have l1:=Eu u3 h h1;cases ws with | nil=>simp[u5] at l1 | cons a t =>{cases t with | nil=>simpa[q3,u5] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[u5,q3,f2,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[u5] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=l9 h;rw[br u3,bt,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 f4,a1.toNat+o.toNat<=nb.toNat/\m5 (d6 M) (e5 M) a1 (ws.map H.tt).toFinset z1 s1/\m5 (d6 M) (e5 M) o s1 z2 f4/\f4={e}:=by{rcases h with ⟨s1,⟨d1,⟨f4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨f4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨false,false,s1,f4,by simp,d1,d2,b1⟩};{exact⟨false,true,s1,f4,by simp;omega,d1,d2,b1⟩};{exact⟨true,false,s1,f4,by simp;omega,d1,d2,b1⟩};{exact⟨true,true,s1,f4,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,f4,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bv] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BQ a (d3 ▸ bo _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BQ a (d3 ▸ bo _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bb.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bb.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bb.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bb.mp (ba.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bw z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bf _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bd _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ d6 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bz _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(aN.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bn _ hv),m l⟩};{have hu:u ∈ d:=(aN.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[q3,f2,ad,beq_eq,f7,g2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bb.mp (hs1' ▸ bz z1 d);have m1:z1=M^^^e:=by{have h1:=bb.mp (ba.mp l).1;rw[<- r2] at h1;simpa[<- CA] using (congrArg (M^^^·) h1).symm};simp only[q3,f2,ad,beq_eq,f7,g2,n6];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bb.mp (ba.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[q3,f2,ad,beq_eq,f7,g2,n6];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bf] at h;simp[(f ▸ h).symm]};{rw[bd] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bv]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bv]);rw[bm e2] at v2;omega}};have hu:=bx ({a}:ab ℕ) d;rw[bv] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bv]};rw[bm e2] at v2;have hu:=bx ({a,b}:ab ℕ) d;have h2:=cm a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bm e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,aN,bb];exact or_assoc.symm};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[q3,f2,ad,beq_eq,f7,g2];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bf y.tt x.tt] at h);(try rw[bd y.tt x.tt] at h);(try rw[bf w.tt x.tt] at h);(try rw[bd w.tt x.tt] at h);(try rw[bf w.tt y.tt] at h);(try rw[bd w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def g5 (ws:W H)(l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma bR {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W H}(o:(h.map H.tt).Nodup)(j:∀ w ∈ h,c9 M d c w){l:ℕ}(y:l < c.length):g5 h l<=((h.map H.tt).toFinset.filter (fun t=>f3 (c.getD l (0,0)).1 t=true)).card:=by induction h with | nil=>simp[g5] | cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,c9 M d c x:=fun x s=>j x (ca _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(q9 f).2 l y;simp only[g5,bq,cr,BV,AV];have m:w.tt ∉ (e.map H.tt).toFinset.filter (fun t=>f3 (c.getD l (0,0)).1 t=true):=fun v=>hnd'.1 (au.mp (ba.mp v).1);by_cases p:f3 (c.getD l (0,0)).1 w.tt=true;{simp only[p,f8,bm m];unfold g5 at i;omega};{have q:c7 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def l7 (g:ℕ->ab ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W H):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ab ℕ,
   un+nu<=1 /\
   j9 (d6 f) (e5 f) u un (g f) av /\
   (∀ w ∈ ws,g7 f av (w.tt&&&f)) /\
   c7 pz l+lb_l+g5 ws l=32+u+k
lemma cC {c:ℕ->ab ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W H}(h:l7 c d k e o m)(hle:f<=e):l7 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma H3 {M d:ℕ}{avM_fn:ℕ->ab ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W H}(b2:(v.map H.tt).Nodup)(a1:∀ w ∈ v,c9 M j c w)(i:l7 avM_fn c k nu pz v)(b0:f9 (d6 M) (e5 M) d nu zs (v.map H.tt).toFinset)(hle:zs.length<=k):pz&&&g8 c.length=g8 c.length:=by rw[y6 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cn,co hl];exact bu hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map H.tt).toFinset,g7 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=El e q o zs nu (v.map H.tt).toFinset av b0 h;have f:=Pb r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (L9 f (by omega) a2)};have hfc:=bR b2 a1 hl;omega
lemma bO {l o i:ℕ}{d:aa}{g s v t:ℕ}{r m:W H}{a b:H}:∀ (p j:W H) (e:ℕ) (f:W H) (c:g1),(c ∈ m3 l o i d g s v t r a b (d8 d a) (d8 d b) (lor e (a8 d p)) (b5 m (p.reverse++j) f) f false\/c ∈ m3 l o i d g s v t r a b (d8 d a) (d8 d b) (lor e (a8 d p)) (b5 m (p.reverse++j) f) f true)->c ∈ D8 l o i d g s v t r a (d8 d a) m (p++(b::f)) j e:=by intro p;induction p with | nil =>{intro j e f c q;simp only[ci,D8,bg,BK,z6,g2,cl] at q ⊢;rcases q with h | h;{exact inl (inl h)};{exact inl (inr h)}} | cons y ys z=>intro j e f c q;simp only[cb,D8,bg];right;apply z (y::j) (lor e (d8 d y)) f c;simpa[ay,ax,o5,g2,bc] using q
lemma bP {j m h:ℕ}{d:aa}{g r t s:ℕ}{q:W H}{a b:H}:∀ (o i:W H) (e:ℕ) (l f:W H) (c:g1),(c ∈ m3 j m h d g r t s q a b (d8 d a) (d8 d b) (lor (lor e (a8 d o)) (a8 d l)) (b5 (o.reverse++i) l.reverse f) f false\/c ∈ m3 j m h d g r t s q a b (d8 d a) (d8 d b) (lor (lor e (a8 d o)) (a8 d l)) (b5 (o.reverse++i) l.reverse f) f true)->c ∈ l6 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with | nil=>intro i e l f c p;simp only[ci,l6,bg,BK,z6,g2,cl] at p ⊢;left;exact bO l [] e f c (by simpa using p) | cons y ys v=>intro i e l f c p;simp only[cb,l6,bg];right;apply v (y::i) (lor e (d8 d y)) l f c;simpa[ay,ax,o5,g2,bc] using p
lemma dC {i j g:ℕ}{f p r q:ℕ}{o:W H}{a:H}:∀ (l h:W H) (d:ℕ) (e:W H) (c:g1),c ∈ I1 i j g f p r q o a (lor d (a8 false l)) ((l.reverse++h).reverse++e) e->c ∈ n4 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with | nil=>intro h d e c m;simp only[ci,n4,bg,BK,z6,g2,cl] at m ⊢;left;exact m | cons y ys s=>intro h d e c m;simp only[cb,n4,bg];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,o5,d8,g2,bc] using m
lemma Pn {d c:W H}(e:d.Perm c)(l:ℕ):g5 d l=g5 c l :=
 (e.map _).sum_eq
lemma aX {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W H}{a b nw:H}(t:aa)(i:c9 M k1 c a)(m:c9 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ d6 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:l7 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=c7 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,false=>b1 | true,false=>b1 - a.c | false,true=>b1 - b.c | true,true=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;l7 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,c7 b1 l<=62/\c7 b1 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by have f:=q9 i;have g:=q9 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact p4 (p4 i.ha.1 m.ha.1) (q6 i.hb.1)};{exact p4 (q6 i.ha.1) (p4 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,c7 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,v8,t9];{exact dL (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact dP (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,c7 (a.c&&&b.c) l<=1:=fun l e=>by{rw[v8];exact (Ad (f.2 l e).1 (g.2 l e).1).1};have l2:=Ep c.length pz (a.c&&&b.c) e2.1 (q6 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=k7 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=bL i m t;have d:∀ l < c.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l/\c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:c7 (a.c&&&b.c) l<=c7 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\j9 (d6 za) (e5 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),g7 za q (w.tt&&&za))/\c7 ((pz+(a.c&&&b.c)) - nw.c) l+s1+g5 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:g5 ws l=c7 a.c l+c7 b.c l+g5 r l:=by{rw[Pn y l];simp only[g5,bq,cr];omega};have s0:g5 (nw::r) l=c7 nw.c l+g5 r l:=by{simp only[g5,bq,cr]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},g7 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),g7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:c7 a.c l=0/\c7 b.c l=0;{have z1:c7 (a.c&&&b.c) l=0:=by{rw[v8,h0.1,h0.2];rfl};rcases Oq av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Ok c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Oo c3 x3 x2 v1 v2,p (inr (inr (bz _ _))) (fun w hw=>Fm (j w hw)),by omega⟩}};{have o1:c7 a.c l=1\/c7 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:g7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>Z1 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>Z1 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))));have z0:=(dK u2 t3).2 o1;rw[v8] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:H),x.c < 64^c.length->(∀ l < c.length,c7 x.c l<=1)->(x=a\/x=b)->l7 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have f4:=k7 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨f4.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[f4.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (stockKeep p1 hw),?_⟩;have r0:g5 (nw::x::r) l=c7 x.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (stockKeepRest (stockKeepRest hw)),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=k7 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=k7 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:g5 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma bF {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W H}{a nw:H}(d3:c9 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ e5 M a.tt)(y:ws.Perm (a::r))(q:l7 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=c7 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;l7 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,c7 a1 l<=62/\c7 a1 l=c7 pz l - c7 a.c l):=by have e:=q9 d3;have d:=k7 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\j9 (d6 n) (e5 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),g7 n j (w.tt&&&n))/\c7 (pz - a.c) l+h4+g5 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cn,co g];exact bu g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:g5 ws l=c7 a.c l+g5 r l:=by{rw[Pn y l];simp only[g5,bq,cr]};have h3:g5 (nw::r) l=c7 a.c l+g5 r l:=by{simp only[g5,bq,cr,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},g7 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),g7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:c7 a.c l=0;{rcases Os (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Ok v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Op v l1 k2,f (inr (inr (bz _ _))) (fun w hw=>Fm (i w hw)),by omega⟩}};{have t:g7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,L8 (z _ c3)];rcases (y8 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (stockKeepRest hw),b0⟩⟩};{have k1:=k7 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:g5 (nw::a::r) l=c7 a.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[d.2 l g] at b0;omega}
lemma bK {M:ℕ}{d j:W (ℕ×ℕ)}{i:W H}{a b:H}(e:aa)(l:∀ w ∈ i,c9 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (a6 i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):a6 i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[g2,f7,n6,an,al,aq] at f;rw[<- f];cases c:(a6 i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=false:=by
    by_contra h1;have m:a.s0.testBit r=true:=by cases t:a.s0.testBit r<;>simp_all
    have g:(a6 i).testBit r=true:=by
     rw[i7,j3,bp];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=false:=by
    by_contra h1;have m:b.s0.testBit r=true:=by cases t:b.s0.testBit r<;>simp_all
    have g:(a6 i).testBit r=true:=by
     rw[i7,j3,bp];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,f7,g2,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma dG {M:ℕ}{c d:W (ℕ×ℕ)}{a b:H}(i:c9 M c d a)(h:c9 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,f7,g2,n6,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma dH {M:ℕ}{c d:W (ℕ×ℕ)}{a b:H}(i:c9 M c d a)(h:c9 M c d b)(e:aa)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,f7,g2,n6,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Z5 {g d e c:W H}{a b w:H}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ b5 d e c):w ∈ g:=by rw[f];unfold b5 at h;simp only[bg,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Oh {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W H}{a b k:H}{a0:aa}(j:∀ w ∈ q,c9 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:a8 false (d7 a1 a0 a b::k::b5 h i g)=2^c.length - 1):a6 q=2^c.length - 1:=by rw[i7];have ha:c9 M c e a:=j a (f ▸ by simp);have hb:c9 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,j3];by_cases p:r < c.length;{simp only[p,decide_true,bp];have m:(a8 false (d7 a1 a0 a b::k::b5 h i g)).testBit r=true:=by{rw[o,ap];simp[p]};rw[j3,bp] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl | rfl | s;{rcases dG ha hb a0 r d with v | t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl | rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,Z5 f s,d⟩}};{simp only[p,decide_false,BG];intro w y;change ¬ w.s0.testBit r=true;rw[k9 (j w y)];simp[p]}
lemma aT (m:W H)(r:ℕ):(b9 m).testBit r=true<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=true/\t.s1.testBit r=true:=by induction m with | nil=>simp only[b9,ch,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h | cons w tl q =>{simp only[b9,an,al,ad,af,Fp,bp,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩ | ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BD o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with | nil=>simp only[ci] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩ | cons x l1'=>simp only[cb,ck] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma Nm {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W H}{a b g w:H}{q:aa}(o0:(ws.map H.tt).Nodup)(e2:∀ u ∈ ws,c9 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ b5 j l c)(y:h5 ((2^d.length - 1)^^^b9 ws) w=false):h7 (2^d.length - 1) (d7 o q a b::g::b5 j l c)=false:=by set p:=2^d.length - 1;have ha:c9 M d s a:=e2 a (a1 ▸ by simp);have hb:c9 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=Z5 a1 v;have t:c9 M d s w:=e2 w c3;have i:(a::b::b5 j l c).map H.tt |>.Nodup:=by{have hp:List.Perm (a::b::b5 j l c) ws:=by{rw[a1];unfold b5;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BL;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map H.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,ca _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(b5 j l c).map H.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=d7 o q a b::g::b5 j l c;have b2:∀ r,w.s1.testBit r=true->(b9 ws).testBit r=false->(b9 f).testBit r=false:=by{intro r b1 e3;by_contra htrue;have ht:(b9 f).testBit r=true:=by{cases h:(b9 f).testBit r<;>simp_all};rw[aT] at ht;have z:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu l0=>L0 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=false:=by{cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=false:=by{cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg H.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(d7 o q a b).s1.testBit r=false:=by{cases h:(d7 o q a b).s1.testBit r with | false=>rfl | true =>{rcases dH ha hb q r h with r2 | r1<;>simp_all}};have p1:g.s1.testBit r=false:=by{rcases e4 with rfl | rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=d7 o q a b::g::c2:=by{cases l1 with | nil=>simp only[f,ci] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1 | cons x1 k0 =>{cases k0 with | nil=>simp only[f,cb,ci] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1 | cons x2 c2=>simp only[f,cb] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,cb,ck] at a0;have a2:b5 j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (Z5 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (Z5 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,bq,List.nodup_append,az,bg,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:h5 (p^^^b9 f) w=false:=by{unfold h5 at y ⊢;simp only[BN] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=true->w.s1.testBit r=true)->beq (land (p^^^b9 ws) e) 0=false->beq (land (p^^^b9 f) e) 0=false:=by{intro e o1 h4;have m1:land (p^^^b9 ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^b9 f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^b9 f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[ch,f7,al];cases hm:e.testBit r;{simp};{simp only[CC];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=l4 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=true:=by{simp[p,p0]};have h0':((p^^^b9 f)&&&e).testBit r=false:=by{rw[<- f7,hz',ch]};rw[al,hm,CC,aq,e1] at h0';cases hd:(b9 ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[M1];have d3:f.all (h5 (p^^^b9 f))=false:=by{rw[List.all_eq_false];exact⟨w,ca _ (ca _ v),by simp[c1]⟩};simp[d3]
lemma L3 {l d e c:W H}{a b w:H}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ b5 d e c:=by rw[f] at j;unfold b5;simp only[bg,aw] at j ⊢;rcases j with h | rfl | h | rfl | h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma Nu {g:W H}(c:(g.map H.tt).Nodup){x y:H}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with | nil=>cases h | cons z zs i =>{simp only[bq,az,ar] at c;rcases aw.mp h with rfl | f<;>rcases aw.mp j with rfl | d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma cB {r p s m:W H}{a b i h:H}(f:(r.map H.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:H->aa)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ b5 p s m,P w=true:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,L3 g (bs.mp d).1 h1.1 h1.2,(bs.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,L3 g (bs.mp c).1 h2.1 h2.2,(bs.mp c).2⟩};exfalso;have e:((r.filter P).map H.tt).Nodup:=f.sublist (List.filter_sublist.map H.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[bq,List.map_nil,az,BW] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1 | q<;>rcases b1 with a0 | z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,bq,AL,bq] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=true:=by{rw[<- Nu f (g ▸ (bs.mp c).1) (by simp) a0];exact (bs.mp c).2};have a2:P b=true:=by{rw[<- Nu f (g ▸ (bs.mp d).1) (by simp) q];exact (bs.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with | nil=>rw[hp,ci] at l;exact j ((List.cons.inj l).1 ▸ q) | cons x xs=>rw[hp,cb] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma cA {m p q l:W H}{a b j i g:H}{us:W H}(s:(m.map H.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:H->aa)(r:m.filter P=j::i::g::us):∃ w ∈ b5 p q l,P w=true:=by have c:((m.filter P).map H.tt).Nodup:=s.sublist (List.filter_sublist.map H.tt);rw[r] at c;simp only[bq,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,L3 o (bs.mp f).1 c1.1 c1.2,(bs.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,L3 o (bs.mp e).1 c2.1 c2.2,(bs.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,L3 o (bs.mp d).1 z.1 z.2,(bs.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y | y<;>rcases e2 with v | v<;>rcases e3 with t | t<;>first | exact c.1.1 (y.trans v.symm) | exact c.1.2.1 (y.trans t.symm) | exact c.2.1.1 (v.trans t.symm)
lemma Qe {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:H}(e:c9 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=false:=by rw[e.hs1,e.hlo,e.hhi,aq,p6,p5];have f:¬ r < c.length:=by{omega};simp[f]
lemma Ev {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:aa)(nD nK:ℕ->ℕ->ℕ->Z->aa)(i:W H)(a4:∀ w ∈ i,c9 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (a6 r) (U r)=d4 M g l (2^d.length - 1) e (m+2) false v q r)(b3:c=true->∀ v q r,r.length=succ i.length->nK v q (a6 r) (U r)=d4 M g l (2^d.length - 1) e (m+2) false v q r)(h:(n4 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>d4 M g l (2^d.length - 1) e (m+2) false s.ls s.pz s.ws)=true):q2 M (2^d.length - 1) e (a6 i) ls pz c nD nK (U i)=true:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Nv _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold I1 at p;dsimp only at p;cases y:A5 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:q1 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Px,List.any_cons,any_nil,CB,ble_eq.mpr c0,ai,<- c2,i7,ad] at p;have b1:beq (lor (a6 i) a.s1) t=true:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (a8 false z) (a8 false o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (a6 i) a.s1=t:=by{intro x hx d1;rw[i7];apply ao;intro r;rw[g2,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=true:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- g2,h,ap];simp[hr]);rw[<- hx] at b2;have c3:a8 false i|||a.s1=((a8 false z|||a8 false o)|||a.a0)|||a.s0:=by{rw[hs,v9,R7,o5,<- dN qa];apply ao;intro j;simp only[an,d8];cases (a8 false z).testBit j<;>cases (a8 false o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,j3,l4 qa];have h0:i.any (fun w=>(d8 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=true;rw[k9 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold q2;apply (Pd _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Pi M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd | hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[i7] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[i7] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma aO {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:aa}{nD nK:ℕ->ℕ->ℕ->Z->aa}{d:W H}{u1 u2:H}(a2:∀ w ∈ d,c9 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:h5 ((2^c.length - 1)^^^b9 d) u1=false)(a3:h5 ((2^c.length - 1)^^^b9 d) u2=false):q2 q (2^c.length - 1) m (a6 d) ls pz f nD nK (U d)=false:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,h5 (e^^^b9 d) u=false->∃ r,e.testBit r=true/\(a6 d).testBit r=false/\∀ a ∈ d,a≠u->a.s1.testBit r=false:=by{intro u hu hv;unfold h5 at hv;simp only[BN] at hv;have h4:∃ r,(land (e^^^b9 d) u.a0).testBit r=true:=by{by_contra k;push Not at k;have hz:land (e^^^b9 d) u.a0=0:=ao fun r=>by{rw[ch];cases h:(land (e^^^b9 d) u.a0).testBit r with | false=>rfl | true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact BM hv.2};rcases h4 with ⟨r,hr⟩;rw[f7,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=true/\u.s0.testBit r=false:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=true->u.s1.testBit r=true:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=true:=by{have h3:r < c.length:=by{by_contra n;rw[Qe j r (cp n)] at g;cases g.1};change (2^c.length - 1).testBit r=true;rw[ap];exact decide_eq_true h3};have z:(b9 d).testBit r=false:=by{have h1':=hr.1;rw[s] at h1';cases hd:(b9 d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=false:=fun a ha c3=>by{cases c2:a.s1.testBit r with | false=>rfl | true=>exact absurd (L0 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[i7,j3];cases h:d.any (fun w=>(d8 false w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[d8,g.2])};{have b1:=a2 a ha;rw[d8,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,f4,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (a6 d) a.s1) e=false:=fun a ha=>j8 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[g2,an,k2,e1 u1 h1 b0,f4] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[g2,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->M2 q e m (a6 d) ls pz f nD nK (U p) v p0=false:=fun p=>by{induction p with | nil=>intros;rfl | cons a tl ih=>intro v p0 o;dsimp only[M2,U];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma dF {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:aa)(c:g1)(f:(c.ws.map H.tt).Nodup)(i:∀ w ∈ c.ws,c9 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=c7 c.pz l)(a1:c.ws.length<=k+4):(j5 d c.ws||(r7 M (2^b2.length - 1) (g8 a4.length) (k+2) (nb,c)).any (fun q=>d4 M d g (2^b2.length - 1) (g8 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true->d4 M d g (2^b2.length - 1) (g8 a4.length) (k+3) nb c.ls c.pz c.ws=true:=by intro h;set m:=2^b2.length - 1;set gd:=g8 a4.length;set r5:=e7 M d g m gd k;unfold d4;dsimp only;rw[H8,w8];rw[ad] at h;cases d2:j5 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0 | t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold r7 at t;rw[w8] at t;have e0:c.ws.length=k+4->(if beq (a8 false c.ws) m then (l6 M m gd false (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(false,s)) else []).any (fun q=>d4 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=true->(e7 M d g m gd (succ k)).fTight c.ls c.pz (a6 c.ws) (U c.ws)=true:=fun i0 hk=>by{dsimp only[e7];cases a3:beq (a6 c.ws) m;rw[<- i7,a3] at hk;simp at hk;dsimp only;rw[<- i7,a3] at hk;simp only[f8,AT,bj] at hk;rw[Ol];obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Nz e i0).mpr v;apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Fg false i0 z).trans hP⟩;exact inr ⟨y,(Fg true i0 z).trans hP⟩};cases nb;{simp only[ah,aj,f8] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[e7];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (a6 c.ws) m=true/\L4 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (U c.ws)=true:=by{cases a3:beq (a6 c.ws) m;rw[<- i7,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- i7,a3] at t;simp only[f8,AT,bj] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Oi e c0).mpr v;exact (Ob c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L6 d h1,d2,l0.1];exact l0.2;simp only[j8 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bj,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[e7];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:T1 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (a6 c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (U c.ws)=true:=by{unfold T1;rw[f2,ad];rcases t with hB | hU;{left;rw[o3];obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Ov e g0).mpr v;apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Fu false rfl g0 z).trans hP⟩;exact inr ⟨y,(Fu true rfl g0 z).trans hP⟩};{right;exact Ev g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact D3 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact D3 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,L6 d h1,d2];exact k0;simp only[j8 h1];exact k0};{dsimp only[e7];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(n4 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>d4 M d g m gd (k+2) false s.ls s.pz s.ws)=true->q2 M m gd (a6 c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (U c.ws)=true:=fun hU=>Ev g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=D3 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(D0 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:aa),d0=beq (a6 c.ws) m->(l6 M m gd true (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>d4 M d g m gd (k+2) true s.ls s.pz s.ws)=true->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:aa,i6 c.ls a.tt b.tt (d7 gd e a b).tt=true/\(m9 M d g m gd k c.pz e a b c.ws (b5 o p j)=true\/(l5 M d g m gd k c.pz d0 e a b c.ws (b5 o p j)=true/\(d0=true\/h7 m (d7 gd e a b::a::b5 o p j)=true\/h7 m (d7 gd e a b::b::b5 o p j)=true))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hB;simp only[AE] at v;rw[G8] at v;dsimp only at v;simp only[j8 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩ | ⟨_,f0,f4,m1,c1,hn⟩ | ⟨_,e4,s1,m1,c1,hn⟩ | ⟨_,n0,b0,hn⟩;{left;unfold m9;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold l5;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨f4,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold l5;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:a8 false (d7 gd e a b::a::b::b5 o p j)=lor (a6 c.ws) (d7 gd e a b).s0:=by{rw[Eq,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have m4:b ∈ c.ws:=by{rw[z];simp};have k1:a6 c.ws=m:=bK e i t0 m4 (beq_eq.mp (by rwa [<- l2]));have p0:d0=true:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (d7 gd e a b).s0=a8 false (d7 gd e a b::a::b::b5 o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold l5;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ b5 o p j->h5 (m^^^b9 c.ws) w=false->¬ (h7 m (d7 gd e a b::a::b5 o p j)=true\/h7 m (d7 gd e a b::b::b5 o p j)=true):=fun z hw hv hd=>by{rcases hd with r0 | k0;{rw[Nm f i z (inl rfl) hw hv] at r0;cases r0};{rw[Nm f i z (inr rfl) hw hv] at k0;cases k0}};unfold Gl;cases a3:beq (a6 c.ws) m;{dsimp only[Nat.add];rw[Qk];cases hf:c.ws.filter (fun w=>!h5 (xor m (b9 c.ws)) w) with | nil =>{rw[f2,ad];rcases t with hB | hU;{left;rw[o3];apply (v5 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;have hK:=a0.elim G9 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(D2 false false a2 z (by simp)).trans hK⟩;exact inr ⟨y,(D2 false true a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}} | cons u1 r2 =>{cases r2 with | nil =>{dsimp only;rw[f2,ad];rcases t with hB | hU;{left;rw[Pv,o3];apply (v5 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq b.tt u1.tt)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact G9 hd};{cases h0};{have s0:beq a.tt u1.tt=true\/beq b.tt u1.tt=true:=by{by_contra hnot;push Not at hnot;have e3:=bs.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (L3 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2 | d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Fj false a2 z).trans b4⟩;exact inr ⟨y,(Fj true a2 z).trans b4⟩};{exact inr (c2 hU)}} | cons u2 k3 =>{have k2:q2 M m gd (a6 c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (U c.ws)=false:=by{have q0:((u1::u2::k3).map H.tt).Nodup:=hf ▸ f.sublist (List.filter_sublist.map H.tt);have e3:=bs.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bs.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact aO i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;cases k3 with | nil =>{dsimp only;rw[Pw,o3];apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (m9 M d g m gd k c.pz e a b c.ws (b5 o p j)) (l5 M d g m gd k c.pz false e a b c.ws (b5 o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd | ⟨hk,h0 | b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact G9 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=cB f z (fun w=>!h5 (m^^^b9 c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Fk false a2 z).trans b4⟩;exact inr ⟨y,(Fk true a2 z).trans b4⟩} | cons u3 tl3 =>{dsimp only;rw[Ae,o3];apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:m9 M d g m gd k c.pz e a b c.ws (b5 o p j)=true:=by{rcases a0 with hd | ⟨_,h0 | b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=cA f z (fun w=>!h5 (m^^^b9 c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(R5 false a2 z).trans hd⟩;exact inr ⟨y,(R5 true a2 z).trans hd⟩}}}};{rw[f2,ad];rcases t with hB | hU;{left;rw[o3];apply (v5 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 true a3.symm hB;have hK:=a0.elim G9 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(D2 true false a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(D2 true true a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[e7];have j0:=beq_eq.mp h3;unfold Gk;rw[f2,ad];rcases t with hB | hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(C9 ..).mp hB;simp only[AE] at v;rw[G8] at v;dsimp only at v;simp only[S9 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),z9 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,j8 (by omega:succ c.ws.length≠succ (succ (succ k))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (a6 c.ws) m;{rw[Ae,o3];apply (v5 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:H4 M d g m gd k c.pz e a b c.ws (b5 o p j)=true:=by{rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨_,b0,_⟩ | ⟨_,b0,_⟩;{unfold H4;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Oh _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Oh _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(Fa false j0 z).trans hD⟩;exact inr ⟨y,(Fa true j0 z).trans hD⟩};{have hF:w5 M d g m gd k c.pz e a b c.ws (b5 o p j)=true:=by{unfold w5;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩ | ⟨f0,b0,hn⟩ | ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [Z2,t7] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [Z2,t7] at b0,e4⟩,hf⟩,hn⟩}};exact (Ot j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact Ev g gd (succ (succ (succ k))) c.ls c.pz k false _ _ c.ws i c0 (z9 (by omega)).symm (fun _ _ r hr=>(D0 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[f8] at t;exact e0 (beq_eq.mp h4) t}}
lemma eH {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=true/\o.testBit pq.1=true/\M.testBit pq.2=true/\o.testBit pq.2=false)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W H}(j0:(t.map H.tt).Nodup)(f0:∀ w ∈ t,c9 M q f w)(z2:l7 m0 f (k+3) nb.toNat pz t)(zi:i9 (d6 M) (e5 M) o nb.toNat ls zs (t.map H.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map H.tt≠[o]):∃ (c:g1) (nb':aa),(if !nb||beq t.length (k+4) then a8 false t=2^q.length - 1/\nb'=false/\c ∈ l6 M (2^q.length - 1) (g8 f.length) false (k+3) t.length ls pz t t [] 0 else (nb'=true/\c ∈ l6 M (2^q.length - 1) (g8 f.length) true (k+3) t.length ls pz t t [] 0)\/(nb'=false/\c ∈ n4 M (2^q.length - 1) (g8 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nb'.toNat c.pz c.ws/\i9 (d6 M) (e5 M) o nb'.toNat c.ls k3 (c.ws.map H.tt).toFinset:=by have xg:=j7 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=Y8 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=g8 f.length;have x4:∀ l < f.length,32<=c7 pz l:=(y6 f.length pz z2.1).mp (H3 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:f9 (d6 M) (e5 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W H),(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->(chkT=true->g.length=k+3)->(chkS=true->g.length=k+2)->⟨cls,b0,g⟩ ∈ w7 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold w7;cases chkT;{simp only[h6];cases chkS;{simp};{simp[Y9 hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[H0 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:H) (r:W H),a8 d (nw::x::r)=y->beq (lor (d8 d nw|||a8 d r) (d8 d x)) y=true:=by{intro d nw x r hc;rw[beq_eq,g2,<- hc,o5,o5];apply ao;intro i;simp only[an];cases (d8 d nw).testBit i<;>cases (a8 d r).testBit i<;>cases (d8 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=j7 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=l9 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));have xa:b_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg H.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:H} {l0 l1 a1:W H},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map H.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ d6 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->i9 (d6 M) (e5 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->a8 d g=y)->∃ c ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nu_out c.pz c.ws/\i9 (d6 M) (e5 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=j7 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BL;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BL (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=fun hm=>(az.mp s1).1 (ca _ hm);have t0:b.tt ∉ r.map H.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map H.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,c9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=ba.mp hz';have qa:q1 M z t=true:=Pm b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:i6 ls a.tt b.tt z=true:=fQ ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[aN,bb] at b1;exact b1.1.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)};let nw:H:=d7 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:c9 M q f nw:=by{have xn:shiftRight gd 5=n1 f.length:=cE f.length;cases e<;>(simp only[nw,d7,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact fU d2 p0 | exact gV d2 p0)});have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have m4:(t.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- m4,<- ze]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W H:=match s,k1 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,false=>d1 | true,false=>d1 - a.c | false,true=>d1 - b.c | true,true=>(d1 - a.c) - b.c;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map H.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bq,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,c9 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,bq,BV,aN,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=aX (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (cC z2 zy) x4 s k1;have a2:l7 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br r1,e1,bm e0];omega};have c1:b0&&&gd=gd:=H3 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[y6 f.length d1 e2];intro l hl;have y0:=(y6 f.length b0 a2.1).mp c1 l hl;have e4:=q9 d2;have w0:=q9 p0;have xc:∀ j < f.length,31<=c7 d1 j:=fun j hj=>by{have hq:c7 d1 j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((q9 e3).2 j hj).1;omega};have hsub_le:c7 b0 l<=c7 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(k7 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(k7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=k7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=k7 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:a8 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d a1)=a8 d r:=by{simp[r,v9,bc]};have xf:⟨z,b0,g⟩ ∈ m3 M y gd d (k+3) t.length ls pz t a b (d8 d a) (d8 d b) (lor (lor 0 (a8 d l0)) (a8 d l1)) r a1 e:=by{unfold m3;have hpor':i6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[f7,g2,<- o0] using zw};have hfr':(if e then I0 M z t else H5 z t)=true:=by{cases e<;>simp only[↓reduceIte,ac];exact bE qa;exact bN qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=eD (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BT])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,d7] using h1};have r5:beq (land d1 gd) gd=true:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=d8 d nw|||a8 d r:=by{rw[k2,g2,bd];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,h6,bg];have w2:∀ (x:H),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (d8 d nw|||a8 d r) (d8 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||r8 y (a8 d r) nw.s0 nw.a0 x.s0 x.a0) then w7 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=true:=beq_eq.mpr c1;have f4:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||r8 y (a8 d r) nw.s0 nw.a0 x.s0 x.a0)=true:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact cV hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,f4,xl,Bool.or_true,CD,f8];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=true:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have f4:beq (d8 d nw|||a8 d r) y=true:=by{simpa[beq_eq,o5] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (a8 d r) nw.s0) y||beq (lor (a8 d r) nw.a0) y))=true:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact cU hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,f4,xm,CD,f8];exact t3 nu_out m b2 false (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=true:=beq_eq.mpr c1;simp only[r2,y1,CD,f8];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ l6 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply bP l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show b5 (l0.reverse++[]) l1.reverse a1=r from by simp[b5,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[aN,bb] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->i9 (d6 M) (e5 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->a8 d g=y)->∃ c ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nu_out c.pz c.ws/\i9 (d6 M) (e5 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=fE zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (eZ M wa.tt wb.tt ▸ hz) (g0.imp_right (fun h=>h.elim (fun z=>inr (inl z)) (fun w=>w.elim inl (fun b=>inr (inr b))))) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=true;{have zo:a8 false t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Et hp f0 xg;simp at zl};{exact H0 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:i9 (d6 M) (e5 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({wa.tt,wb.tt}:ab ℕ) m;have:=cm wa.tt {wb.tt};simp at this;omega};exact bH k0 (by rw[bm e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=false) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Et hp a0 (e1 ▸ j7 h4));exact⟨c,false,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=false:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=true) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>H1 hp a0 (e1 ▸ l3));exact⟨c,true,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:i9 (d6 M) (e5 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=j7 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=l9 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=ba.mp hz;have z1:z=M^^^a.tt:=bb.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({a.tt}:ab ℕ) m;rw[bv] at this;omega};have qa:q1 M z t=true:=Pm b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:A5 ls a.tt z=true:=fD ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bb.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BD zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BL};have v0:((a::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=(az.mp v0).1;have r0:(r.map H.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,c9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:c9 M q f nw:=by{subst z1;exact fV (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have m4:(t.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- m4,<- hs]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=bF (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map H.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,c9 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,bq,BV,aN,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br i0,e1,bm e0];omega};have c1:b0&&&gd=gd:=H3 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[y6 f.length (pz - a.c) e2];intro l hl;have y0:=(y6 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=q9 d2;have zf:=k7 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:a8 false g=y:=Et hp a0 (e1 ▸ x1);have k2:lor (lor 0 (a8 false l0)) (a8 false a1)=a8 false r:=by{simp[r,v9]};have xq:⟨z,b0,g⟩ ∈ I1 M y gd (k+3) t.length ls pz t a (lor 0 (a8 false l0)) r a1:=by{unfold I1;simp only[show A5 ls a.tt (xor M a.tt)=true from by simpa[n6,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=true from beq_eq.mpr x2,show q1 M (xor M a.tt) t=true from by simpa[n6,<- z1] using qa,ag,h6,bg];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw from by simp[nw,z1],show lor (lor (lor 0 (a8 false l0)) (a8 false a1)) a.a0=d8 false nw|||a8 false r from by rw[k2,g2,bd];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (d8 false nw|||a8 false r) y=true from by simpa[beq_eq,o5] using q0]};{right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr c1;have f4:beq (lor (d8 false nw|||a8 false r) a.s0) y=true:=a3 false nw a r q0;simp only[r2,y1,f4,CD,f8,BW];rfl}};have zm:⟨z,b0,g⟩ ∈ n4 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ n4 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=dC l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=false:=j8 (by omega);exact⟨⟨z,b0,g⟩,false,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma Ey {M a3:ℕ}{avM_fn:ℕ->ab ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=true/\a3.testBit pq.1=true/\M.testBit pq.2=true/\a3.testBit pq.2=false)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ) (r:aa) (ls pz:ℕ) (zs:W ℕ) (i:W H),(i.map H.tt).Nodup->(∀ w ∈ i,c9 M b3 a4 w)->l7 avM_fn a4 k r.toNat pz i->i9 (d6 M) (e5 M) a3 r.toNat ls zs (i.map H.tt).toFinset->zs.length<=k->d4 M a3 (M^^^a3) (2^b3.length - 1) (g8 a4.length) k r ls pz i=true:=by intro k;induction k with | zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=Y8 e d;cases r<;>simp[d4,H7,hx]} | succ k ih =>{cases k with | zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact Eu e (j7 d) f};{exact Eu e (j7 d) f}} | succ k =>{cases k with | zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Ow e (fun w hw=>(o w hw).sub) c1 b2 (j7 d) f};{exact Ow e (fun w hw=>(o w hw).sub) c1 b2 (j7 d) f}} | succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=l9 (j7 d);rw[br e,bt] at hc;omega};have q:∀ l < a4.length,32<=c7 pz l:=(y6 a4.length pz m.1).mp (H3 a0 e o m (j7 d) f);apply @dF M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map H.tt=[a3];{left;simp[H7,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=eH hp a0 e o m d f hg;unfold r7;simp only[w8];by_cases v:(!r||beq i.length (k+4))=true;{simp only[v,f8] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (a8 false i) (2^b3.length - 1)=true:=beq_eq.mpr z;simp only[a1,f8,AT,bj,bp];exact⟨c,b1,ih false c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩ | ⟨rfl,c3⟩;{left;exact⟨c,b1,ih true c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih false c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def z7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*z7 tt rest
def z8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*z8 tt rest
lemma bU (e:ℕ)(c:W (ℕ×ℕ)):T2 (z7 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with | nil=>exact⟨by simp[z7],fun l g=>by simp at g⟩ | cons p d h =>{unfold z7;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with | zero =>{rw[m8];simp only[BA];have i:((if beq (land e p.1) 0 then 1 else 0)+64*z7 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,f7] using j} | succ l =>{rw[m7];have m:((if beq (land e p.1) 0 then 1 else 0)+64*z7 e d)/64=z7 e d:=by{omega};rw[m];simpa[BB] using h.2 l (ct g)}}}
lemma bV (e:ℕ)(c:W (ℕ×ℕ)):T2 (z8 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with | nil=>exact⟨by simp[z8],fun l g=>by simp at g⟩ | cons p d h =>{unfold z8;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with | zero =>{rw[m8];simp only[BA];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*z8 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,f7] using j} | succ l =>{rw[m7];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*z8 e d)/64=z8 e d:=by{omega};rw[m];simpa[BB] using h.2 l (ct g)}}}
lemma H9 {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W H}(p:∀ w ∈ g,c9 M f c w)(h:g.length<=63):e8 g < 64^c.length/\∀ l < c.length,c7 (e8 g) l=g5 g l/\g5 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pow_pos (by decide : 0<64),fun l _=>⟨by simp[e8,g5,Ab],by simp[g5]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,c9 M f c x:=fun x r=>p x (ca _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=q9 m
  have j:=Ep c.length w.c (e8 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change c7 (w.c+e8 d) l=c7 w.c l+g5 d l /\
   c7 w.c l+g5 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
section CircP
def f6:ℕ:=36
def b6:ℕ:=68719476735
def e9:ℕ:=13192798837
lemma fC:b6=2^f6 - 1:=by decide +kernel
lemma w4 (r:ℕ):b6.testBit r=decide (r < f6):=by rw[fC,ap]
def Qi:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def iG (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def A3:W (W aa):=Qi.map iG
def d5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def P8 (M:ℕ):ab ℕ:=(d5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Ac (M k:ℕ):Prop:=¬ h8 (d6 M) (e5 M) (e9&&&M) k 1 (P8 M)
def I5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (o2 e w.tt)&&beq w.hi (n9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (z7 w.tt d)&&beq w.b (z8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n1 d.length) w.c)
lemma M3 {M:ℕ} {d:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} {w:H} (h:I5 M d c w=true):c9 M d c w:=by
 unfold I5 at h;simp only[af,cc,beq_eq,f7,g2,n6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact bU w.tt c
 . rw[p];exact bV w.tt c
def step (w:W aa) (g:Gate):W aa:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f5 (H:W (W aa)) (i:ℕ):ℕ:=u9 (H.map fun w=>w.getD i false)
lemma dS (H:W (W aa)) (i r:ℕ):(H.map fun w=>w.getD i false).getD r false=(H.getD r []).getD i false:=by simp only[cn,BZ];cases H[r]?<;>simp
lemma t8 (H:W (W aa)) (i r:ℕ):(f5 H i).testBit r=(H.getD r []).getD i false:=by rw[f5,Fs,dS]
lemma Gb {H:W (W aa)} {r:ℕ} (h:r < H.length):H.getD r [] ∈ H:=by simp only[cn,co h,Option.getD_some];exact bu h
lemma Ga {H:W (W aa)} {r:ℕ} (h:H.length<=r):H.getD r []=[]:=by simp[BI h]
lemma dU {w:W aa} {g:Gate} {i:ℕ} (c:i≠w.length):(step w g).getD i false=w.getD i false:=by
 simp only[step,cn];rcases Nat.lt_or_gt_of_ne c with h | h
 . rw[List.getElem?_append_left h]
 . rw[BI (by simp;omega),BI (by omega)]
lemma dT {w:W aa} {g:Gate}:(step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by simp[step]
lemma Pz (H:W (W aa)) (g:Gate) (r:ℕ):(H.map (fun w=>step w g)).getD r []=if r < H.length then step (H.getD r []) g else []:=by
 simp only[cn,BZ];by_cases h:r < H.length
 . simp[h]
 . simp[h]
lemma Gn {H:W (W aa)} {L:ℕ} (c:∀ w ∈ H,w.length=L) (g:Gate) {i:ℕ} (d:i≠L):f5 (H.map (fun w=>step w g)) i=f5 H i:=by
 apply ao;intro r;rw[t8,t8,Pz];by_cases h:r < H.length
 . simp only[h,↓reduceIte];rw[dU (by rw[c _ (Gb h)];exact d)]
 . simp only[h,↓reduceIte];rw[Ga (cp h)]
lemma eM {H:W (W aa)} {L:ℕ} (c:∀ w ∈ H,w.length=L) {i:ℕ} (d:L<=i):f5 H i=0:=by
 apply ao;intro r;rw[t8,ch];by_cases h:r < H.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Gb h)];exact d)
 . rw[Ga (cp h)];rfl
lemma fH {H:W (W aa)} (hN:H.length=f6) (i r:ℕ) (hr:f6<=r):(f5 H i).testBit r=false:=by rw[t8,Ga (by omega)];rfl
lemma Qg {x:ℕ} (c:∀ r,f6<=r->x.testBit r=false):x&&&b6=x:=by apply ao;intro r;rw[al,w4];by_cases h:r < f6<;>simp[h];exact c r (cp h)
lemma Qj {x:ℕ} (c:∀ r,f6<=r->x.testBit r=false):x|||b6=b6:=by apply ao;intro r;rw[an,w4];by_cases h:r < f6<;>simp[h];exact c r (cp h)
def Gp (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma A0 {H:W (W aa)} {L:ℕ} (d:∀ w ∈ H,w.length=L) (e:H.length=f6) (g:Gate) (z:ℕ) (c:∀ r,(r < f6->z.testBit r=g.op.eval (g.inputs.map fun i=>(H.getD r []).getD i false))/\(f6<=r->z.testBit r=false)):f5 (H.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[t8,Pz];by_cases h:r < H.length
 . simp only[h,↓reduceIte];have:=dT (w:=H.getD r []) (g:=g);rw[d _ (Gb h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Qm:GateOp->aa
 | GateOp.not=>true
 | _=>false
def u4 (gs:W Gate):ℕ:=(gs.filter fun g=>Qm g.op).length
lemma aW (C:Circuit):u4 C.gates=PEqualNP.NotBracket.notCount C:=by unfold u4 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma eO {H:W (W aa)} {L:ℕ} (t:∀ w ∈ H,w.length=L) (o:H.length=f6) (av:ab ℕ) (c:∀ i,g7 b6 av (f5 H i)) (g:Gate) (hg:Gp g):∃ z,(g7 b6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d6 b6 a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ e5 b6 a))/\f5 (H.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=fH o;have s:∀ r,f6<=r->b6.testBit r=false:=fun r f=>by rw[w4];simp;omega
 have hmk':∀ r,r < f6->b6.testBit r=true:=fun r f=>by rw[w4];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨b6,inl (inr (inl rfl)),A0 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),A0 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨b6,inl (inr (inl rfl)),A0 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨f5 H i,inl (c i),A0 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],m i r⟩
  . refine ⟨f5 H i,inl (c i),A0 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],m i r⟩
  . refine ⟨b6^^^f5 H i,?_,A0 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b6^^^f5 H i=0
        . exact inl (inl e)
        . by_cases d:b6^^^f5 H i=b6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f5 H i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,t8,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl | rfl | rfl
  . refine ⟨f5 H i&&&f5 H j,?_,A0 t o _ _ ?_⟩
    . by_cases e:f5 H i&&&f5 H j=0
      . exact inl (inl e)
      . by_cases d:f5 H i&&&f5 H j=b6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . simp[b1] at e
          . left;rw[b0,bf,Qg (m j)];exact c j
          . rcases c j with a1 | a0 | y
            . simp[a1] at e
            . left;rw[a0,Qg (m i)];exact c i
            . by_cases he:f5 H i=f5 H j
              . left;rw[he,ce];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨f5 H i|||f5 H j,?_,A0 t o _ _ ?_⟩
    . by_cases e:f5 H i|||f5 H j=0
      . exact inl (inl e)
      . by_cases d:f5 H i|||f5 H j=b6
        . exact inl (inr (inl d))
        . rcases c i with b1 | b0 | a2
          . left;rw[b1,BY];exact c j
          . rw[b0,bd,Qj (m j)] at d;exact absurd rfl d
          . rcases c j with a1 | a0 | y
            . left;rw[a1,cl];exact c i
            . rw[a0,Qj (m i)] at d;exact absurd rfl d
            . by_cases he:f5 H i=f5 H j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[t8,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨b6^^^f5 H i,?_,A0 t o _ _ ?_⟩
    . rcases c i with h0 | h1 | l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:b6^^^f5 H i=0
        . exact inl (inl e)
        . by_cases d:b6^^^f5 H i=b6
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f5 H i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,t8,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def T6 (gs:W Gate) (H:W (W aa)):W (W aa):=gs.foldl (fun H g=>H.map (fun w=>step w g)) H
lemma eS (c:W Gate):∀ H,T6 c H=H.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro H;simp[T6]
 | cons g c d=>intro H;show T6 c (H.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma eT (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Gp g)
  (m:tgt≠0) (l:tgt≠b6) :
  ∀ (L:ℕ) (H:W (W aa)) (av:ab ℕ),(∀ w ∈ H,w.length=L)->H.length=f6 ->
   (∀ i,g7 b6 av (f5 H i))->∀ o,f5 (T6 gs H) o=tgt ->
   h8 (d6 b6) (e5 b6) tgt gs.length (u4 gs) av:=by
 induction gs with
 | nil =>
  intro L H av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L H av hl hN d o ho;obtain ⟨z,hz,f⟩:=eO hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ H.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ar.mp hw;simp[step,hl w0 k]
  have hN':(H.map (fun w=>step w g)).length=f6:=by simp[hN]
  have e:u4 gs<=u4 (g::gs):=by
   unfold u4;rw[AR];split_ifs<;>simp
  rw[aF];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,g7 b6 av (f5 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Gn hl g hi];exact d i
    exact inl (H2 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,g7 b6 (insert z av) (f5 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Gn hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     H2 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,g7 b6 (insert z av) (f5 (H.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Gn hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:u4 (g::gs)=u4 gs+1:=by
     unfold u4;rw[AR,ite_eq_left (by simp[Qm,j])];simp
    have h:u4 (g::gs) - 1=u4 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma gW:A3.length=f6:=by decide +kernel
lemma Ql:∀ w ∈ A3,w.length=12:=by decide +kernel
lemma Fb:e9≠0/\e9≠b6/\e9&&&b6=e9:=by decide +kernel
lemma fK:(AF 12).all (fun i=>let x:=f5 A3 i
 beq x 0||beq x b6||(d5.map (fun u=>land u b6)).contains x)=true:=by decide +kernel
def Z8 (i j w:Nat):Nat:=Y2 (CG 2 i) fun pi=>Y2 (CG 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q21 (i j w:Nat):Z8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold Z8;rw[Gx,Gx,Bu,Bu];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma cK (i j w k:Nat):(Z8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q21];by_cases e:i=j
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
def j4:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Z8 i j (j4 xs w)
def Fh:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Fh xs)
lemma R4 (c:W (Nat×Nat)) (w k:Nat):(j4 c w).testBit k=w.testBit (Fh c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (cK i j _ k).trans (e _)
lemma cH (c:W (Nat×Nat)):Function.Injective (j4 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Fh c).surjective k;simpa only[R4] using congrArg (fun z:Nat=>z.testBit j) d
lemma cG (c:W (Nat×Nat)) (a b:Nat):j4 c (a&&&b)=j4 c a&&&j4 c b:=by apply ao;intro j;simp only[R4,al]
lemma cR (c:W (Nat×Nat)) (a b:Nat):j4 c (a|||b)=j4 c a|||j4 c b:=by apply ao;intro j;simp only[R4,an]
lemma cI (c:W (Nat×Nat)) (a b:Nat):j4 c (a^^^b)=j4 c a^^^j4 c b:=by apply ao;intro j;simp only[R4,aq]
lemma bW (c:W (Nat×Nat)):j4 c 0=0:=by apply ao;intro j;simp[R4]
lemma Oa (i:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ab Nat):h8 (d6 m) (e5 m) g k nu s->h8 (d6 (j4 i m)) (e5 (j4 i m)) (j4 i g) k nu (s.image (j4 i)):=by
 let f:=j4 i;have t:Function.Injective f:=cH i;have z0:f 0=0:=bW i
 have d {x:Nat} (y:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun v=>y.1 (t (v.trans z0.symm)),fun v=>y.2 (t v)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact AS f h
 | succ k p =>
  rintro (j | ⟨a,r,b,hb,ne,z,q,n⟩ | ⟨l,a,r,z,q,n⟩)
  . exact inl (p nu s j)
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inl ⟨f a,AS f r,f b,AS f hb,
     fun e=>ne (t e),f z,ba.mpr ⟨?_,d o⟩,?_⟩)
    . rcases aN.mp c with rfl | h
      . exact aN.mpr (inl (cG i a b))
      . rcases bb.mp h with rfl;exact aN.mpr (inr (bb.mpr (cR i a b)))
    . simpa only[BS] using p nu _ n
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inr ⟨l,f a,AS f r,f z,ba.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bb.mp c with rfl;exact bb.mpr (cI i m a)
    . simpa only[BS] using p (nu - 1) _ n
def g3 (M:ℕ) (A:W ℕ):ab ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def m2 (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ h8 (d6 M) (e5 M) (e9&&&M) k 1 (g3 M A)
def E1:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::E1 xs (am/2) else E1 xs (am/2)
def N (am:ℕ):W ℕ:=E1 d5 am
lemma Fn (L:W ℕ):∀ (d a:ℕ),a ∈ E1 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[E1] at c
 | cons x xs e =>
  intro d a c;simp only[E1] at c;split_ifs at c
  . rcases aw.mp c with rfl | f
    . exact aw.mpr (inl rfl)
    . exact aw.mpr (inr (e _ _ f))
  . exact aw.mpr (inr (e _ _ c))
def O (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ g3 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ i9 (d6 M) (e5 M) (e9&&&M) 1 0 zs S
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=eX d c
lemma bM {K m:ℕ} (d:d5.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (h:O b6 (N m) K (N m)) (g:W ℕ) (l:g.length<=K):¬ i9 (d6 b6) (e5 b6) e9 1 0 g (N m).toFinset:=by
 have c {x:ℕ} (e:x ∈ N m):x&&&b6=x/\x≠0/\x≠b6:=by
  have f:=bk.mp d x (Fn d5 m x e);simpa[af,f7,and_assoc] using f
 have j:e9&&&b6=e9:=Fb.2.2;rw[<- j];apply h g (N m).toFinset l
 . intro x e;have i:=au.mp e;have f:=c i;exact ba.mpr ⟨au.mpr (ar.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact au.mpr e
def Ao (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Nq {M:ℕ} {A:W ℕ} {x:ℕ}:x ∈ Ao M A<->x ∈ g3 M A:=by
 simp only[Ao,g3,bs,ar,ba,au,
  af,cc,f7]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cw.mpr (fun h=>e (beq_eq.mp h)),cw.mpr (fun h=>d (beq_eq.mp h))⟩
lemma Fc:∀ (c:W ℕ) (m:ℕ),c.Nodup->(E1 c m).Nodup
 | [],_,_=>List.nodup_nil
 | x::c,m,e=>by
  rw[az] at e
  unfold E1
  split_ifs
  . rw[az]
    exact ⟨fun d=>e.1 (Fn c (m/2) x d),Fc c (m/2) e.2⟩
  . exact Fc c (m/2) e.2
def Ew (M_sub K_sub K:ℕ) (A:W ℕ):aa:=beq (land M_sub b6) M_sub&&!beq (land e9 M_sub) 0&&!beq (land e9 M_sub) M_sub&&ble K ((A.filter (fun u=>f3 M_sub u)).length+K_sub)
lemma aP {M_sub K_sub K m:ℕ} (s:d5.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (c3:d5.Nodup) (c:Ew M_sub K_sub K (N m)=true) (hL:m2 M_sub (N m) K_sub):O b6 (N m) K (N m):=by
 unfold Ew at c;simp only[af,cc,beq_eq,ble_eq,f7] at c;obtain ⟨⟨⟨j,r⟩,q⟩,a1⟩:=c;have c2:e9&&&M_sub≠0:=fun h=>by simp[h] at r
 have c1:e9&&&M_sub≠M_sub:=fun h=>by simp[h] at q
 have ht:e9&&&b6=e9:=Fb.2.2
 have e {x:ℕ} (hx:x ∈ N m):x&&&b6=x/\x≠0/\x≠b6:=by
  have hp:=bk.mp s x (Fn d5 m x hx);simpa[af,f7,and_assoc] using hp
 intro zs S b0 i a0 l;rw[ht] at l
 have z:S=(N m).toFinset:=by
  ext x;constructor
  . intro hx;have a2:=i hx;simp only[g3,ba,au,ar] at a2;rcases a2 with ⟨⟨u,o,rfl⟩,_,_⟩;rw[(e o).1];exact au.mpr o
  . intro hx;have o:=au.mp hx;have hr:=a0 x o
    rwa [(e o).1] at hr
 subst z;have b2:=j7 l
 have g:∀ t ∈ (N m).toFinset,g7 M_sub (g3 M_sub (N m)) (t&&&M_sub):=by
  intro t p;have o:=au.mp p;by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨t,o,rfl⟩),h0,h1⟩))
 obtain ⟨mc,b1,d1⟩:=El j c2 c1 zs 1 (N m).toFinset (g3 M_sub (N m)) b2 g;have v:(N m).Nodup:=Fc d5 m c3
 have f:((N m).toFinset.filter (fun w=>f3 M_sub w=true)) =
   ((N m).filter (fun w=>f3 M_sub w)).toFinset:=by
  ext x;simp
 have y:((N m).toFinset.filter (fun w=>f3 M_sub w=true)).card =
   ((N m).filter (fun w=>f3 M_sub w)).length:=by
  rw[f,br (v.filter _)]
 have d:mc<=K_sub:=by omega
 exact hL (L9 d1 d (le_refl 1))
lemma Pa:d5.all (fun x=>(Nat.land x b6==x)&&(x != 0)&&(x != b6))=true:=by decide +kernel
lemma dB:d5.Nodup:=by decide +kernel
def c5 (Q M:Nat) (A:W Nat) (k:Nat):=¬ h8 (d6 M) (e5 M) (Q&&&M) k 1 (g3 M A)
lemma eV {M E z:Nat} {A:ab Nat}
  (sub:M&&&E=M) (b:aa)
  (h:An (d6 M) (e5 M) b A z) (f:Nat->Nat)
  (agree:∀ x ∈ A,f x&&&M=x) :
  ∃ w,w&&&M=z/\An (d6 E) (e5 E) b (A.image f) w:=by
 have nonflat (w:Nat) (hw:w&&&M=z) (hz:z≠0/\z≠M):w≠0/\w≠E:=by
  constructor
  . rintro rfl;simp at hw;exact hz.1 hw.symm
  . rintro rfl;rw[bf,sub] at hw;exact hz.2 hw.symm
 cases b with
 | false =>
  obtain ⟨x,y,i,rfl,g⟩:=h;have d:=agree x (by simp);have e:=agree y (by simp);have ne:f x≠f y:=by intro eq;rw[eq,e] at d;exact i d.symm
  have hp:=ba.mp g;rcases aN.mp hp.1 with h0 | h1
  . have eq:(f x&&&f y)&&&M=z:=by rw[y9,d,e,h0]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  . have eq:(f x|||f y)&&&M=z:=by rw[D7,d,e,bb.mp h1]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
 | true =>
  obtain ⟨x,rfl,hx⟩:=h;have hz:=ba.mp hx;have eq:(E^^^f x)&&&M=z:=by rw[L8 sub,agree x (by simp),bb.mp hz.1]
  exact ⟨_,eq,f x,by simp,ba.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma Qd {M E z:Nat} {S S':ab Nat} {b:aa}
  (sub:M&&&E=M) (h:m5 (d6 M) (e5 M) b S z S')
  (f:Nat->Nat) (agree:∀ x ∈ S,f x&&&M=x) :
  ∃ (w:Nat) (g:Nat->Nat),(∀ x ∈ S',g x&&&M=x) /\
   m5 (d6 E) (e5 E) b (S.image f) w (S'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h;have ra:r ⊆ S:=by rw[eq];exact cj
 obtain ⟨w,split,hw⟩:=eV sub b hg f (fun x hx=>agree x (eq ▸ bo _ hx))
 have hn:w ∉ S.image f:=by
  intro h;obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h;have old:=agree x hx;rw[he,split] at old;exact fresh (old.symm ▸ hx)
 let g:=fun x=>if x=z then w else f x;have gz:g z=w:=by simp[g]
 have gr:∀ x ∈ r,g x=f x:=by
  intro x hx;have ne:x≠z:=fun h=>fresh (h ▸ ra hx);simp[g,ne]
 refine ⟨w,g,?_,a.image f,r.image f,hw,hn,?_,?_⟩
 . intro x hx;rcases aN.mp hx with rfl | old
   . rw[gz,split]
   . rw[gr _ old,agree _ (ra old)]
 . rw[eq,Finset.image_union]
 . rw[BS,gz,Finset.image_congr gr]
lemma eK {M E d:Nat} (sub:M&&&E=M) (zs:W Nat) :
  ∀ nu (S:ab Nat) (f:Nat->Nat),
   f9 (d6 M) (e5 M) d nu zs S ->
   (∀ x ∈ S,f x&&&M=x) ->
   ∃ y vs,y&&&M=d/\vs.length=zs.length/\f9 (d6 E) (e5 E) y nu vs (S.image f):=by
 induction zs with
 | nil =>
  intro nu S f tr ok;change S={d} at tr;subst S;exact ⟨f d,[],ok d (by simp),rfl,by simp[f9]⟩
 | cons z zs ih =>
  intro nu S f tr ok;obtain ⟨S',hb | ⟨hn,hu,h⟩⟩:=tr
  . obtain ⟨w,g,agree,step⟩:=Qd sub hb.1 f ok;obtain ⟨y,vs,hy,e,out⟩:=ih nu S' g hb.2 agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inl ⟨step,out⟩⟩
  . obtain ⟨w,g,agree,step⟩:=Qd sub hu f ok;obtain ⟨y,vs,hy,e,out⟩:=ih (nu-1) S' g h agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inr ⟨hn,step,out⟩⟩
def x7 (d:Nat):Nat:=2^(36+d)-1
def C8 (j:Nat):Nat:=e9+68719476736*j
lemma eU (d y:Nat) (hy:y&&&b6=e9) :
  ∃ j<2^d,y&&&x7 d=C8 j:=by
 change y&&&(2^36-1)=e9 at hy;rw[AO] at hy;change y % 68719476736=e9 at hy;unfold x7 C8;rw[AO,Nat.pow_add];change ∃ j<2^d,y%(68719476736*2^d)=e9+68719476736*j;have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:y%(68719476736*2^d)<68719476736*2^d :=
  Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
 let z:=y % (68719476736*2^d);refine ⟨z/68719476736,?_,?_⟩
 . exact (Nat.div_lt_iff_lt_mul (by decide:0<68719476736)).2 (cg 68719476736 (2^d) ▸ hb)
 . have h:z%68719476736=e9:=hm.trans hy;rw[<- h];exact (Nat.mod_add_div z 68719476736).symm
def Ai (d j K:Nat) (U':W Nat):Prop :=
 ∀ y zs,y&&&x7 d=C8 j->zs.length<=K ->
  ¬f9 (d6 (x7 d)) (e5 (x7 d)) y 1 zs U'.toFinset
def Gd (d j K m k:Nat) (U':W Nat):aa :=
 (m&&&x7 d==m)&&(C8 j&&&m != 0)&&(C8 j&&&m != m) &&
 decide (K<=k+(U'.toFinset.filter (fun w=>f3 m w=true)).card)
lemma dJ {d j K m k:Nat} {U':W Nat}
  (ok:Gd d j K m k U'=true) (h:c5 (C8 j) m U' k) :
  Ai d j K U':=by
 simp only[Gd,af,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok;obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok;intro y zs hy hl tr;have hp:y&&&m=C8 j&&&m:=by rw[<-hy,be,bf (x7 d),sub]
 have inv:∀ x ∈ U'.toFinset,g7 m (g3 m U') (x&&&m):=by
  intro x hx
  by_cases h0:x&&&m=0
  . exact inl h0
  by_cases h1:x&&&m=m
  . exact inr (inl h1)
  exact inr (inr (ba.mpr
   ⟨au.mpr (ar.mpr ⟨x,au.mp hx,rfl⟩),h0,h1⟩))
 obtain ⟨n,len,proof⟩:=El sub (by rw[hp];exact hn) (by rw[hp];exact hf) zs 1 _ _ tr inv;rw[hp] at proof;exact h (L9 proof (by omega) (le_refl 1))
abbrev Ge:=Nat×Nat×Nat
def eL (d K:Nat) (U':W Nat) (b:Ge):aa :=
 (b.1&&&x7 d==b.1)&&(b.2.1 != 0)&&(b.2.1 != b.1) &&
 decide (K <= b.2.2+(U'.toFinset.filter (fun w=>f3 b.1 w=true)).card)
def Qc (d K:Nat) (U':W Nat) (L:W Ge):aa :=
 L.all (eL d K U') &&
  (AF (2^d)).all (fun j=>L.any (fun b=>C8 j&&&b.1==b.2.1))
lemma v7 {d K:Nat} {U':W Nat} {L:W Ge}
  (ok:Qc d K U' L=true)
  (proofs:∀ b ∈ L,c5 b.2.1 b.1 U' b.2.2) :
  ∀ j ∈ AF (2^d),Ai d j K U':=by
 simp only[Qc,af,bk,bp,beq_iff_eq] at ok;intro j hj;obtain ⟨b,hb,eq⟩:=ok.2 j hj;apply dJ (m:=b.1) (k:=b.2.2)
 . unfold Gd;rw[eq];exact ok.1 b hb
 . have masked:b.2.1&&&b.1=C8 j&&&b.1:=by rw[<- eq,be,ce]
   simpa only[c5,masked] using proofs b hb
lemma dZ (a d K:Nat) (U':W Nat) (f:Nat->Nat)
  (sub:b6&&&x7 d=b6)
  (ok:(N a).all (fun w=>f (w&&&b6)&&&b6==w&&&b6)=true)
  (eq:(g3 b6 (N a)).image f=U'.toFinset)
  (all:∀ j ∈ AF (2^d),Ai d j K U'):O b6 (N a) K (N a):=by
 intro zs S hl hs e tr
 have es:S=g3 b6 (N a):=by
  apply Finset.Subset.antisymm hs;intro x hx;simp only[g3,ba,au,ar] at hx;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx;exact e w hw
 have agree:∀ x ∈ S,f x&&&b6=x:=by
  intro x hx;have vv:=hs hx;simp only[g3,ba,au,ar] at vv;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv;exact beq_iff_eq.mp (bk.mp ok w hw)
 have h:=j7 tr;rw[Fb.2.2] at h;obtain ⟨y,vs,hy,hv,tr'⟩:=eK sub zs 1 S f h agree;obtain ⟨j,hj,out⟩:=eU d y hy;rw[es,eq] at tr';exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'
def Gm:Nat->Nat->W (Nat×Nat)
| 0,_=>[]
| n+1,p =>
 let d:=p % 4096
 if d==0 then [] else ((d-1)/64,(d-1)%64)::Gm n (p/4096)
def At (code M M' T T':Nat) (A A':W Nat):aa :=
 let f:=j4 (Gm 64 code)
 f M==M'&&f (T&&&M)==(T'&&&M') &&
  (Ao M A).all (fun w=>(Ao M' A').contains (f w))
lemma q24 (code:Nat) {M M' T T' k:Nat} {A A':W Nat}
  (ok:At code M M' T T' A A'=true)
  (h:c5 T' M' A' k):c5 T M A k:=by
 unfold At at ok;dsimp only at ok;simp only[af,beq_iff_eq,bk,bl] at ok;obtain ⟨⟨hm,ht⟩,coverage⟩:=ok;intro b;have on:=Oa (Gm 64 code) M (T&&&M) k 1 (g3 M A) b;rw[hm,ht] at on;apply h;apply R6 on;intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Nq.mp (coverage x (Nq.mpr hx))
lemma F (code:Nat) {M M' T T' k:Nat} {A A':W Nat}
 (p:c5 T' M' A' k) (ok:At code M M' T T' A A'=true:=by decide +kernel):c5 T M A k:=q24 code ok p
lemma x6 (a d K:Nat) (U':W Nat) (f:Nat->Nat)
 (all:∀ j ∈ AF (2^d),Ai d j K U')
 (sub:b6&&&x7 d=b6:=by decide +kernel)
 (ok:(N a).all (fun w=>f (w&&&b6)&&&b6==w&&&b6)=true:=by decide +kernel)
 (eq:(g3 b6 (N a)).image f=U'.toFinset:=by decide +kernel):O b6 (N a) K (N a) :=
 dZ a d K U' f sub ok eq all
abbrev I (M a k:Nat):=c5 e9 M (N a) k
lemma N1 {M_sub K_sub K m:ℕ} (p:m2 M_sub (N m) K_sub)
 (h:Ew M_sub K_sub K (N m)=true:=by decide +kernel):O b6 (N m) K (N m) :=
 aP Pa dB h p
private def planeWire (w lo hi : Nat) : H :=
 let sep := lo ^^^ hi
 let pos := lo &&& sep
 ⟨w,lo,hi,pos,sep,sep ^^^ pos,0,0,0,0⟩
private def pairAudit (M T : Nat) (P : List (Nat × Nat)) : Bool :=
 P.all (fun q=>M.testBit q.1 && T.testBit q.1 && M.testBit q.2 && !T.testBit q.2)
private theorem checkedPairs {M T : Nat} {P : List (Nat × Nat)} (v : pairAudit M T P=true) :
 ∀ q ∈ P,M.testBit q.1=true ∧ T.testBit q.1=true ∧ M.testBit q.2=true ∧ T.testBit q.2=false := by
 intro q h
 have p := List.all_eq_true.mp v q h
 simp only [Bool.and_eq_true,Bool.not_eq_true'] at p
 exact ⟨p.1.1.1,p.1.1.2,p.1.2,p.2⟩
private abbrev FrameOK (P : List (Nat × Nat)) (M T d : Nat) (A : List Nat) (ds : List (Nat × Nat)) (D : List H) :=
 T&&&M=T ∧ T≠0 ∧ T≠M ∧ d=2^P.length-1 ∧
 (D.map H.tt).toFinset=g3 M A ∧ (D.map H.tt).Nodup ∧ pairAudit M T P=true ∧ D.all (I5 M P ds)=true
private def fitsStock (d K : Nat) (ws : List H) : Bool :=
 (a8 true ws == d) && decide (ws.length ≤ K+1) &&
 (if ws.length=K+1 then a8 false ws == d else true) &&
 (if ws.length=K then h7 d ws else true)
private def stockWalk {α : Type} (cut fit visit : List α → Bool) : List α → List α → Bool
 | [],p => if fit p then visit p else true
 | x::xs,p => if cut (p++x::xs) then stockWalk cut fit visit xs p && stockWalk cut fit visit xs (p++[x]) else true
private theorem stockWalkMem {α : Type} {cut fit visit : List α → Bool}
 (upper : ∀ {l r}, l.Sublist r → fit l=true → cut r=true) {xs ys : List α} (s : xs.Sublist ys) :
 ∀ p, fit (p++xs)=true → stockWalk cut fit visit ys p=true → visit (p++xs)=true := by
 induction s with
 | slnil =>
   intro p h v
   simp only [List.append_nil] at h ⊢
   simpa only [stockWalk,h,ite_true] using v
 | @cons xs ys x s ih =>
   intro p h v
   have c := upper ((s.cons x).append_left p) h
   rw [stockWalk,ite_eq_left c] at v
   exact ih p h (Bool.and_eq_true_iff.mp v).1
 | @cons_cons xs ys x s ih =>
   intro p h v
   have c := upper ((s.cons_cons x).append_left p) h
   rw [stockWalk,ite_eq_left c] at v
   simpa only [List.append_assoc,List.singleton_append] using
     ih (p++[x]) (by simpa only [List.append_assoc,List.singleton_append] using h)
       (Bool.and_eq_true_iff.mp v).2
private def upperBits (d : Nat) (ws : List H) := (d &&& a8 true ws) == d
private theorem stockBound {d K : Nat} {l r : List H} (s : l.Sublist r) (h : fitsStock d K l=true) :
 upperBits d r=true := by
 have sep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
 apply beq_iff_eq.mpr
 rw [←sep]
 apply Nat.eq_of_testBit_eq
 intro b
 simp only [Nat.testBit_and,j3]
 cases c : l.any (fun w => (d8 true w).testBit b) with
 | false => rfl
 | true =>
   obtain ⟨w,hw,e⟩ := List.any_eq_true.mp c
   rw [List.any_eq_true.mpr ⟨w,s.subset hw,e⟩]
   rfl
private def allStocks (d K : Nat) (D : List H) (accept : List H → Bool) :=
 stockWalk (upperBits d) (fitsStock d K) accept D []
private theorem stockPass {d K : Nat} {D ws : List H} {accept : List H → Bool}
 (a : allStocks d K D accept = true) (s : ws.Sublist D) (e : fitsStock d K ws = true) :
 accept ws = true := by
 exact stockWalkMem stockBound s [] e a
private theorem traceStock {M T d K : Nat} {A : List Nat} {ds : List (Nat × Nat)} {D : List H}
 {P : List (Nat × Nat)} (f : FrameOK P M T d A ds D) {S : Finset Nat} (sub : S ⊆ g3 M A) {zs : List Nat}
 (tr : i9 (d6 M) (e5 M) T 1 0 zs S) (len : zs.length ≤ K) :
 ∃ ws : List H, ws.Sublist D ∧ (ws.map H.tt).toFinset=S ∧ (ws.map H.tt).Nodup ∧
 (∀ w ∈ ws,c9 M P ds w) ∧ fitsStock d K ws = true := by
 obtain ⟨_,_,_,rfl,pins,nd,apairs,wf⟩ := f
 let ws := D.filter (fun w => decide (w.tt ∈ S))
 have sl : ws.Sublist D := List.filter_sublist
 have eqS : (ws.map H.tt).toFinset = S := by
   ext x
   simp only [ws,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hw⟩,rfl⟩; exact hw
   · intro hx
     have mem : x ∈ (D.map H.tt).toFinset := pins.symm ▸ sub hx
     obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
     exact ⟨w,⟨hw,hx⟩,rfl⟩
 rw [←eqS] at tr
 have nd' := nd.sublist (sl.map H.tt)
 have wf' : ∀ w ∈ ws,c9 M P ds w :=
   fun w hw => M3 (List.all_eq_true.mp wf w (sl.subset hw))
 have ftrace := j7 tr
 have hp := checkedPairs apairs
 have cnt := l9 ftrace
 rw [List.toFinset_card_of_nodup nd',List.length_map] at cnt
 refine ⟨ws,sl,eqS,nd',wf',?_⟩
 simp only [fitsStock,Bool.and_eq_true_iff]
 refine ⟨⟨⟨beq_iff_eq.mpr (H1 hp wf' ftrace),decide_eq_true (by omega)⟩,?_⟩,?_⟩
 · split
   next h => exact beq_iff_eq.mpr (H0 hp nd' wf' ftrace len h)
   next => rfl
 · split
   next h => exact Y9 hp nd' wf' ftrace len h
   next => rfl
private theorem bareMinor {M T k : Nat} {A : List Nat} (P : List (Nat × Nat)) (D : List H) (d : Nat)
 (frame : FrameOK P M T d A [] D := by decide +kernel)
 (audit : allStocks d k D (fun ws => !d4 M T (M^^^T) d 0 k true 0 0 ws) = true := by decide +kernel) :
 c5 T M A k := by
 intro bad
 obtain ⟨zs,len,S,sub,tr⟩ := Oy bad
 rw [frame.1] at tr
 obtain ⟨ws,sl,eqS,nd,wf,fit⟩ := traceStock frame sub tr len
 rw [←eqS] at tr
 have inv : l7 (fun _ => ∅) [] k 1 0 ws := ⟨by decide,by simp⟩
 have found := Ey frame.2.1 frame.2.2.1 (checkedPairs frame.2.2.2.2.2.2.1)
   (a4:=[]) (fun _ h => nomatch h) k true 0 0 zs ws nd wf inv tr len
 have rejected := stockPass audit sl fit
 rw [frame.2.2.2.1] at rejected
 change d4 M T (M^^^T) (2^P.length-1) 0 k true 0 0 ws = true at found
 simp only [found,Bool.not_true,Bool.false_eq_true] at rejected
private abbrev SeedLayout (A : List Nat) (ds : List (Nat × Nat))
 (K bi : Nat) (D : List H) :=
 K ≤ 30 ∧ bi < 64^ds.length ∧ ∀ i : Fin ds.length,
 let lane := ds.getD i.val (0,0)
 K+1 ≤ c7 bi i.val ∧ c7 bi i.val ≤ 62 ∧ c7 bi i.val + lane.2 = 32+K ∧
 ∀ w ∈ D, w.tt&&&lane.1=0 ∨ w.tt&&&lane.1=lane.1 ∨ w.tt&&&lane.1 ∈ g3 lane.1 A
private theorem seedInvariant {M A ds K bi D P ws} (h : SeedLayout A ds K bi D)
 (sl : ws.Sublist D) (wf : ∀ w ∈ ws,c9 M P ds w) (n : ws.length ≤ K+1) :
 l7 (fun f => g3 f A) ds K 1 (bi-e8 ws) ws := by
 obtain ⟨limit,width,each⟩ := h
 have pack := H9 wf (by omega)
 have le : ∀ i < ds.length,c7 (e8 ws) i ≤ c7 bi i := by
   intro i hi
   have col := pack.2 i hi
   rw [col.1]
   exact col.2.trans (n.trans (each ⟨i,hi⟩).1)
 have diff := k7 ds.length bi (e8 ws) width pack.1 le
 refine ⟨diff.1,?_⟩
 intro i hi
 obtain ⟨low,high,total,pins⟩ := each ⟨i,hi⟩
 have col := pack.2 i hi
 dsimp only at low high total pins ⊢
 rw [diff.2 i hi,col.1]
 refine ⟨by omega,0,0,_,by decide,Finset.Subset.refl _,fun w hw => pins w (sl.subset hw),?_⟩
 omega
private def liveSeed (M T d K bi : Nat) (ds : List (Nat × Nat)) (ws : List H) :=
 let pz := bi - e8 ws
 let guardBits := g8 ds.length
 (pz &&& guardBits != guardBits) || !d4 M T (M^^^T) d guardBits K true 0 pz ws
private theorem seededMinor {M T K : Nat} {A : List Nat} (P ds : List (Nat × Nat))
 (D : List H) (d bi : Nat) (facts : ∀ p ∈ ds,c5 T p.1 A (p.2-1))
 (frame : FrameOK P M T d A ds D := by decide +kernel)
 (bounds : ∀ p ∈ ds,p.1&&&M=p.1 ∧ T&&&p.1≠0 ∧ T&&&p.1≠p.1 ∧ 1≤p.2 := by decide +kernel)
 (layout : SeedLayout A ds K bi D := by decide +kernel)
 (audit : allStocks d K D (liveSeed M T d K bi ds) = true := by decide +kernel) :
 c5 T M A K := by
 intro bad
 obtain ⟨zs,len,S,sub,tr⟩ := Oy bad
 rw [frame.1] at tr
 obtain ⟨ws,sl,eqS,nd,wf,fit⟩ := traceStock frame sub tr len
 rw [←eqS] at tr
 have laws : ∀ p ∈ ds,p.1&&&M=p.1 ∧ T&&&p.1≠0 ∧ T&&&p.1≠p.1 ∧ 1≤p.2 ∧
   ¬ h8 (d6 p.1) (e5 p.1) (T&&&p.1) (p.2-1) 1 (g3 p.1 A) := by
   intro p hp
   obtain ⟨x,y,z,v⟩ := bounds p hp
   exact ⟨x,y,z,v,facts p hp⟩
 have dead := stockPass audit sl fit
 unfold liveSeed at dead
 have n := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fit).1).1).2
 have inv := seedInvariant layout sl wf n
 have keep := H3 laws nd wf inv (j7 tr) len
 have hit := Ey frame.2.1 frame.2.2.1 (checkedPairs frame.2.2.2.2.2.2.1) laws K true 0 (bi-e8 ws) zs ws nd wf inv tr len
 rw [frame.2.2.2.1] at dead
 simp [keep,hit] at dead
def rootBits (xs : List Nat) := xs.foldl (fun a x =>
  Nat.lor a (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight 0x4000600037a2000195080b0 (Nat.mul 4 (Nat.mod x 23))) 15))) 0
def rootHit (g xs : List Nat) :=
  let m := rootBits xs
  g.contains m && (xs == N m)
private theorem bareCover {K d : Nat} (P : List (Nat × Nat)) (D : List H) (ms : List Nat)
 (frame : FrameOK P b6 e9 d d5 [] D)
 (hits : allStocks d K D (fun ws => rootHit ms (ws.map H.tt)) = true)
 (roster : ∀ m ∈ ms,O b6 (N m) K (N m)) : Ac b6 K := by
 intro bad
 obtain ⟨zs,len,S,sub,tr⟩ := Oy bad
 rw [frame.1] at tr
 obtain ⟨ws,sl,eqS,_,_,fit⟩ := traceStock frame sub tr len
 have ok := Bool.and_eq_true_iff.mp (stockPass hits sl fit)
 have key := List.contains_iff_mem.mp ok.1
 have eq := beq_iff_eq.mp ok.2
 rw [←eqS,eq] at tr
 exact bM Pa (roster _ key) zs len tr

abbrev gz:=1048575
abbrev gA:=65535
abbrev gB:=17476
abbrev gE:=135300
abbrev gF:=270600
abbrev gI:=0x820c32042852c63073883c9
abbrev gJ:=1712164
abbrev gL:=12884902469
abbrev gM:=0x1411821c32442852c63473883c9
abbrev gN:=0x821031441c52463c74484c9
abbrev gR:=77309411904
abbrev gS:=146028896256
abbrev gT:=2542630756390
abbrev gU:=0x66130c000000
abbrev gX:=0xc31041451c63073483c9
abbrev gY:=0x410821032c43053864074484c9
abbrev gZ:=0xc21031442052463c74884c9
abbrev g0:=0x850c90821861ca0c32872cb3043883cc
abbrev ha:=0x481582604705909a03a46ac7bc8
abbrev hb:=0x1c12c43424459099879c8b03c06
abbrev hc:=0x6816c4802845909a47a88b43b86
abbrev hd:=0x21851c4909943986ac8b07
private def unitsam:List H:=[planeWire 7 63 12483,planeWire 56 4032 49932,planeWire 73 258048 20805,planeWire 146 4032 74898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma am:c5 84 511 [7,56,73,146] 7:=bareMinor (Gm 64 0x189188186184182181109108106104102101089088086084082081) unitsam 262143
private def unitsav:List H:=[planeWire 3 3 5,planeWire 5 12 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av:c5 6 15 [3,5] 3:=bareMinor (Gm 64 0x84081044041) unitsav 15
private def unitsaA:List H:=[⟨7,255,69905,238,70126,69888,1,0,1,64⟩,⟨56,3840,419430,2304,420198,417894,64,0,64,1⟩,⟨73,61455,139810,53261,184877,131616,64,0,64,1⟩,⟨146,983040,349525,655360,677205,21845,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:c5 229 511 [7,56,73,146] 7:=seededMinor (Gm 64 0x1c91c51c41c2189185184182149145144142089085084082009005004002) [(360,4),(390,4)] unitsaA 1048575 2275 (J (F 0xc1142183204 av) (J (F 4468948873732 av) g6))
private def unitsaB:List H:=[⟨15,67108863,9024825867895297,66846206,9024825934478846,9024825867632640,65,0,65,4096⟩,⟨240,34292629504,0x1c0e07038381c0e,33353105408,0x1c0e077c4381c0e,0x1c0e07000381c0e,0,0,0,4161⟩,⟨3840,0xff800000000,0xe070381c0c0e070,0xc7800000000,0xe070c79c0c0e070,0xe070001c0c0e070,4096,0,4096,65⟩,⟨4369,8989607068697087,0x241209048082412,8672947719897581,0x25ed090480825ed,0x240009048082400,64,0,64,4097⟩,⟨8738,0x3fe0000000000000,0x4a2512894544a25,0x3b40000000000000,0x3b42512894544a25,652184682514981,1,0,1,4160⟩,⟨17476,0xff80003fe00,0x1108844221211088,0xbb80002ee00,0x11088bba2122ee88,0x1108800221200088,4096,0,4096,65⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:c5 13453 gA [15,240,3840,4369,8738,gB] 10:=seededMinor (Gm 64 0x35034f34c34a34934734634534231030f30c30a30930730630530229028f28c28a2892872862852821d01cf1cc1ca1c91c71c61c51c20d00cf0cc0ca0c70c60c50c209008f08c08a08908708608508201000f00c00a009007006005002) [(56784,8),(61152,8),(45243,8)] unitsaB 0x3fffffffffffffff 141474 (J (F 0x1011821c32042852c63073883c9 am) (J (F gM am) (J (F gX aA) g6)))
lemma aC:I 65431388220 2015 10:=F 0x810c21031443853c64074486896ca70b74c80d84e88f8d0 aB
lemma aD:O b6 (N 2015) 14 (N 2015):=N1 aC
private def unitsaE:List H:=[planeWire 15 65535 50529027,planeWire 240 16711680 471604252,planeWire 273 4278190080 84215045,planeWire 546 16711935 538976288,planeWire 1092 65280 1212696648]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:c5 294 4095 [15,240,273,546,1092] 6:=bareMinor (Gm 64 0x20c20b20a20820720520420114c14b14a14814714514414108c08b08a08808708508408104c04b04a048047045044041) unitsaE 4294967295
private def unitsaG:List H:=[⟨53504,0xffe00000000,0x640c8190320640,3839700762624,0x64037f90320640,0x64000190320640,64,0,64,17043457⟩,⟨645,8589932544,88003900876805,8568950784,88012448845829,88003879895045,262144,0,262144,16781377⟩,⟨3112,2047,6899505828741512,1655,6899505828742775,6899505828741120,16781312,0,16781312,262209⟩,⟨40972,0x7ff00000000000,0x40c8190320640c,0x3f300000000000,0x3f38190320640c,8903519659020,1,0,1,17043520⟩,⟨16930,8585742335,9046801010135554,6429869565,9046805284132349,9046798854262784,16777216,0,16777216,266305⟩,⟨2448,4192256,5913862138921296,3504128,5913862141737296,5913862138233168,266240,0,266240,16777281⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:c5 12960 gA [53504,645,3112,40972,16930,2448] 10:=seededMinor (Gm 64 0x35034f34c34b34934734534434334234131030f30c30b30930730530430330230125024f24c24b2492472452442432422411d01cf1cc1cb1c91c71c51c41c31c21c115014f14c14b149147145144143142141) [(24563,7),(12031,7),(62023,8),(62570,8),(45525,8)] unitsaG 0x7fffffffffffff 579479779 (J (F 0xa04410814318c106205002309381 aE) (J (F 0x404a08108508b18c1c3349 aE) (J (F 0x60480841892453033473823c1 am) (J (F 0x481451892863033473823c1 am) (J (F 0x60841081891823033473c1 am) g6)))))
lemma aH:I 62159822400 2031 10:=F 0x1882832c13093cf41044d6056c270e74778c8468848cb aG
lemma aI:O b6 (N 2031) 14 (N 2031):=N1 aH
private def unitsaJ:List H:=[⟨31,1023,0x38180c08203c0f,1008,0x38180c08203ff0,0x38180c08203c00,0,0,0,4161⟩,⟨992,134216704,0x1c0603010404030,130006016,0x1c0603017bfbc30,0x1c0603010000030,64,0,64,4097⟩,⟨31744,8795958804480,0xe0180c0e18380c0,7967566987264,0xe01873f198380c0,0xe018000018380c0,4097,0,4097,64⟩,⟨33825,0x7f803f8000000,0x48280400000411,0x7d003f8000000,0x4fd007f8000411,0x48000400000411,64,0,64,4097⟩,⟨67650,0x3ff8000000000000,0x290805030808802,0x3d68000000000000,0x3d68805030808802,0x805030808802,4097,0,4097,64⟩,⟨135300,8778915249152,0x1022010008041104,7679403355136,0x102206fc081bed04,0x1022000008000104,4096,0,4096,65⟩,⟨270600,132120576,0x2401128943292048,79691776,0x2401128944c92048,0x2401128940092048,65,0,65,4096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aJ:c5 103824 gz [31,992,31744,33825,67650,gE,gF] 11:=seededMinor (Gm 64 0x41341240f40e40c40a4074064034024013d43d23ce3cc3ca3c63c43c131431331230e30c30a30730430129429328f28e28c28728321421320e20c20a2041d41d31d21cf1ce1cc1ca1c41c31c21c111411210f10e10a106104103102101) [(688821,8),(743446,8),(820025,8)] unitsaJ 0x3fffffffffffffff 145635 (J (F gN am) (J (F gY am) (J (F gZ am) g6)))
lemma aK:I 65514495808 2039 11:=F 0x1891862482872ca3043813c34024455105525915d478e80b84d88c8cf aJ
lemma aL:O b6 (N 2039) 14 (N 2039):=N1 aK
private def unitsaM:List H:=[planeWire 3 3 5,planeWire 5 3 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aM:c5 9 15 [3,5] 3:=bareMinor (Gm 64 0xc30c2003002) unitsaM 15
private def unitsa0:List H:=[⟨7,1023,33825,990,34782,33792,64,0,64,1⟩,⟨56,31744,202950,25600,222406,196806,1,0,1,64⟩,⟨73,31775,270600,23575,285975,262400,0,0,0,65⟩,⟨146,992,608850,416,608690,608274,65,0,65,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a0:c5 267 511 [7,56,73,146] 7:=seededMinor (Gm 64 0x2082072062052030c80c70c60c50c3048047046045043008007006005003) [(325,4),(360,4)] unitsa0 1048575 2275 (J (F 2182623748 aM) (J (F 0xc1142183204 aM) g6))
private def unitsa1:List H:=[⟨15,4095,3272356035,3900,3272359740,3272355840,1,0,1,0⟩,⟨240,16773120,13089424140,13578240,13099807500,13086229260,0,0,0,1⟩,⟨273,1057222656,1090785345,1040441344,2114445377,1074004033,1,0,1,0⟩,⟨546,16515072,19634136210,11796480,19641214098,19629417618,0,0,0,1⟩,⟨1092,63,39268272420,27,39268272411,39268272384,1,0,1,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a1:c5 2364 4095 [15,240,273,546,1092] 8:=seededMinor (Gm 64 0x2cb2ca2c82c72c22c120b20a20820720220114b14a14814714214110b10a1081071021010cb0ca0c80c70c20c108b08a088087082081) [(2720,4)] unitsa1 68719476735 36 (J (F 22066504151748 aM) g6)
private def unitsa2:List H:=[planeWire 7 255 69905,planeWire 56 3840 419430,planeWire 73 65280 69905,planeWire 146 15 699050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a2:c5 334 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082062052011881861851810c80c60c50c1088086085081048046045041) unitsa2 1048575
private def unitsa3:List H:=[⟨15,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,0xc0300c0300000,1,0,1,64⟩,⟨240,1072693248,0x701c0701c0701c,1043333120,0x701c073e30701c,0x701c070000701c,64,0,64,1⟩,⟨3840,0xffc0000000,0x380e0380e0380e0,857919717376,0x380e0c7ce0380e0,0x380e0000e0380e0,1,0,1,64⟩,⟨4369,0x3ffffc0000000,5635002466309125,0x3fafe80000000,6749895445713925,5629499539461125,1,0,1,64⟩,⟨8738,1072693248,0x489224892248922,768606208,0x4892248add48922,0x489224880048922,64,0,64,1⟩,⟨17476,1023,0x922489224892248,439,0x9224892248921b7,0x922489224892000,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a3:c5 37164 gA [15,240,3840,4369,8738,gB] 9:=seededMinor (Gm 64 0x3cf3ce3cc3cb3ca3c83c73c53c23c130f30e30c30b30a30830730530230120f20e20c20b20a20820720520220114f14e14c14b14a1481471451421410cf0ce0cc0cb0ca0c80c70c50c20c108f08e08c08b08a088087085082081) [(41120,4),(56589,7)] unitsa3 0xfffffffffffffff 2213 (J (F 22066505200580 aM) (J (F gI a2) g6))
private def unitsa4:List H:=[⟨5266,2147450880,0x20844a28a428a41,1975320576,0x20844a2f5bd0a41,0x20844a280000a41,266305,0,266305,1090519040⟩,⟨18501,547608330303,0x91880410910086,530428461113,0x91887b909100b9,0x91880010910080,16777280,0,16777280,1074008065⟩,⟨688168,0x3f80000000007fc0,0x1920114121203118,0x2680000000004ec0,0x26a0114121204ed8,9026170681032728,4097,0,4097,1090781248⟩,⟨548866,0x3f803f8000000000,4583316641579073,0x3f80370000000000,0x3f90770090508041,4573970792742977,266305,0,266305,1090519040⟩,⟨6688,547608362944,0x40c06300c080c00,341449929664,0x40c064f8c0873c0,0x40c06000c080000,1073745920,0,1073745920,17039425⟩,⟨393233,63,0x3260304242026230,15,0x326030424202620f,0x3260304242026200,16777281,0,16777281,1074008064⟩,⟨33156,4161536,0x882800820a5108a,1736704,0x8828008209a908a,0x88280082080108a,266305,0,266305,1090519040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma a4:c5 601249 gz [5266,18501,688168,548866,6688,393233,33156] 11:=seededMinor (Gm 64 0x4d34d24d04ca4c54c44c341341240f40d40a40940740340235335234f34d34a3443422d22cd2ca2c92c72c52c42c229329028f28d28a2852842832821d01cf1ca1c91c51c31c215315215014d14a145144143142013012010007003002) [(68160,4),(66088,4),(327745,4),(461417,8),(636842,9),(1041887,10)] unitsa4 0x3fffffffffffffff 36013242855 (J (F 26535434916868 aM) (J (F 0xc2141243404 aM) (J (F 6480217219 aM) (J (F 0x20c61832472c1409445488 a0) (J (F 0x410c80c320b2043023493c740c4c5 a1) (J (F 0x60410870cc10208820f28434d2053cb41044a48e4c9 a3) g6))))))
lemma bi:I 46182349547 2043 11:=F 0x140cf14e1861cd24c1c418b3c74514900085435c97927c58418d3 a4
lemma bD:O b6 (N 2043) 14 (N 2043):=N1 bi
lemma b0:I 903306560 2045 10:=F 0x18e2052822c731038940f44d48350858a5c160468c70674b aG
lemma b1:O b6 (N 2045) 14 (N 2045):=N1 b0
private def unitsb2:List H:=[planeWire 7 15 85,planeWire 9 48 85,planeWire 18 3 170]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b2:c5 46 63 [7,9,18] 4:=bareMinor (Gm 64 0x1451410c50c1085081045041) unitsb2 255
private def unitsb3:List H:=[planeWire 7 255 69905,planeWire 56 65280 139810,planeWire 73 3855 279620,planeWire 146 61440 629145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b3:c5 285 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082072062021081071061020c80c70c60c2088087086082008007006002) unitsb3 1048575
private def unitsb4:List H:=[⟨404,32537600,9975407913,23091200,9989052713,9965961513,0,0,0,65⟩,⟨1128,1041203200,6650271942,839680000,7288428742,6448748742,0,0,0,65⟩,⟨37,1015839,1108378657,983070,1109328958,1108345888,64,0,64,1⟩,⟨26,32736,2216757314,30624,2216785826,2216755202,1,0,1,64⟩,⟨1792,1072693248,17734058512,519045120,17699455504,17180410384,0,0,0,65⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b4:c5 3379 4095 [404,1128,37,26,1792] 8:=seededMinor (Gm 64 0x2ca2c82c72c42c328a28828728428320a20820720420314a14814714414310a10810710410304a04804704404300a008007004003) [(4069,7),(4058,7)] unitsb4 34359738367 2145 (J (F 0x30021412052462842c9 b3) (J (F 0x430c21011882042462852c9 b3) g6))
private def unitscx:List H:=[⟨31,65535,0x60430c01830307,64760,0x60430c0183fcf8,0x60430c01830000,16777216,0,16777216,69793484865⟩,⟨992,1073676288,0x3818c10420c1c08,1039335424,0x3818c107df31c08,0x3818c1040001c08,1073745921,0,1073745921,68736516160⟩,⟨31744,0xffc0000000,0xc0610608c302070,683973541888,0xc06109f4c302070,0xc0610000c302070,68719738944,0,68719738944,1090523137⟩,⟨33825,69285338677248,0xa0050442850501,63786706796544,0xa03a0782850501,0xa0000402850501,68719738944,0,68719738944,1090523137⟩,⟨67650,8936830518886400,0x402522801122212,8303511820107776,0x41d9228016d2212,0x400122801002212,1073745921,0,1073745921,68736516160⟩,⟨135300,0xfc3f800000,0x1048208110004004,533372862464,0x1048207d2f804004,0x1048200100004004,266305,0,266305,69809995776⟩,⟨270600,255,0x21148852244088a8,87,0x2114885224408857,0x2114885224408800,16777281,0,16777281,69793484800⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cx:c5 627928 gz [31,992,31744,33825,67650,gE,gF] 11:=seededMinor (Gm 64 0x4d34d24cf4cc4ca4c94c64c34c141341240e40c40a4094023d23cc3c93c63c23c131230e30c30930230129329228f2861d31d21cf1ce1c61c21c119318f18c18a18618218111311210c10a1091061021010d30cf0ce0cc0c90c30c20c1) [(574481,5),(590418,5),(844825,7),(852826,7),(777952,9),(979997,9),(984030,9)] unitscx 0x3fffffffffffffff 2373549443494 (J (F 73227626969052358 b2) (J (F 0x411041822454034c6 b2) (J (F 0xc21032843453863c74884c9 a2) (J (F 0x410c21031842052464074884c9 a2) (J (F 0x1431851c92482862c430b3873c140244a4cc b4) (J (F 0x820c31042853063473883c944a48b4cc a1) (J (F 0x410820c31041851c620724840944a48b4cc a1) g6)))))))
lemma cy:I 50466061295 2046 11:=F 0x110530900d21541c91c62482ca30234438134578c7ce80b84d8cf cx
lemma cz:O b6 (N 2046) 14 (N 2046):=N1 cy
private def unitscF:List H:=[planeWire 1068 67645738944 13089424140,planeWire 323 1057222656 3272356035,planeWire 196 16773120 4363141380,planeWire 49 4095 1090785345,planeWire 1792 68702699520 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:c5 1520 4095 [1068,323,196,49,1792] 8:=bareMinor (Gm 64 0x28c28a28428328228120c20a2042032022011cc1ca1c41c31c21c118c18a18418318218114c14a14414314214110c10a104103102101) unitscF 68719476735
private def unitsc0:List H:=[⟨15,4095,3272356035,3900,3272359740,3272355840,1,0,1,64⟩,⟨240,16773120,13089424140,13578240,13099807500,13086229260,64,0,64,1⟩,⟨273,1056964608,5453926725,973078528,6343119173,5370040645,0,0,0,65⟩,⟨546,258048,19634136210,184320,19634246802,19634062482,64,0,64,1⟩,⟨1092,63,43631413800,23,43631413783,43631413760,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0:c5 2476 4095 [15,240,273,546,1092] 8:=seededMinor (Gm 64 0x2cb2ca2c72c52c22c120b20a2072052022011cb1ca1c71c51c21c114b14a1471451421410cb0ca0c70c50c20c108b08a087085082081) [(2992,5),(3341,5)] unitsc0 68719476735 2275 (J (F 0x1011421c32042452c6 b2) (J (F 0x820c32042852c6 b2) g6))
private def unitsc1:List H:=[planeWire 7 63 37449,planeWire 56 4032 74898,planeWire 73 29120 37449,planeWire 146 3591 149796]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1:c5 350 511 [7,56,73,146] 7:=bareMinor (Gm 64 0x2082062011881861811081061010c80c60c1088086081048046041) unitsc1 262143
abbrev c3:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1108237910536,2216475821072]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2:O b6 (N 2047) 14 (N 2047):=x6 2047 6 14 c3 (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=8726282760 then 1108237910536 else if w=17452565520 then 2216475821072 else w) (v7 (L:=[(893363314726,gJ,8),(755924097344,755915423808,8),(481045514467,343597908065,8),(1717998455596,1168232153636,8),(1765231561472,81604379136,7),(1443109183530,1374389674016,7),(1305670225961,1236950712353,7),(1443109014186,274877907488,7),(755914398016,549755945024,7),(893363314688,618477002752,7),(1717987101440,549755945472,7)]) (by decide +kernel) (J (F 0x430471483463814454cb5095ca90c9849c2 cF) (J (F 0x1832072cb3013854494825065ca90c9449c8 c0) (J (F 0x50411491861c22ca4874c35cb90c948984 a1) (J (F 0x850c11491472432cb5065425ca90c9c8a04 a1) (J (F 0x2052442c68028418c39099c8a07 a0) (J (F 0x440453413c2443909987a08 aA) (J (F 0xc21433043c5446909947a08 aA) (J (F 0x410c21431c42452c6909987a08 am) (J (F 0x1852042c63023814439099489c7 am) (J (F 0x3423814434c55045c69099889c7 c1) (J (F 0x2042452c63813c24439099c7a08 am) g6))))))))))))
lemma da:I 65431388220 3039 10:=F 0x810c21041433893ca40c44b6856c670874780d84e8908cf aB
lemma db:O b6 (N 3039) 14 (N 3039):=N1 da
lemma dc:I 29444126427 3055 11:=F 0x140cf10e1861cd24c28a1d010810340960464b6c77117927c5841893 a4
lemma dd:O b6 (N 3055) 14 (N 3055):=N1 dc
lemma de:I 28998219483 3063 11:=F 0x140cf10e1861cd24c28a1d010810340948400b5475917927c5841893 a4
lemma df:O b6 (N 3063) 14 (N 3063):=N1 de
lemma dg:I 65447120640 3067 11:=F 0x20e2492932c43ca41444550b5465905c168c6c771174280d8488928c3 aJ
lemma dh:O b6 (N 3067) 14 (N 3067):=N1 dg
lemma di:I 15179385 3069 10:=F 0xc210414318d24e2902cf18928a40c44b4855465885c7 aB
lemma dj:O b6 (N 3069) 14 (N 3069):=N1 di
lemma dk:I 33806092255 3070 11:=F 0x110530900d21141c91c624828a6026446816c370578c7ce80b84d88f cx
lemma dl:O b6 (N 3070) 14 (N 3070):=N1 dk
abbrev dn:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1108237910536,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dm:O b6 (N 3071) 14 (N 3071):=x6 3071 6 14 dn (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=8726282760 then 1108237910536 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(2542633951282,4857904,8),(2405194734656,2405186011200,8),(2542633951282,68724334640,8),(1332513605184,gR,7),(1443115827226,1374394253328,7),(2542620844082,343597522992,7),(1443109013146,274877907472,7),(1305670059609,1168231105105,7),(3367269043712,2199027450368,7),(1443109117978,1099511635984,7)]) (by decide +kernel) (J (F 0x4310814734b40a4494c65855c190c984a42 cF) (J (F 0x1832c730240a4464815895c590c944a48 c0) (J (F 0x4310134940a44b4c55825c490c988a47 b4) (J (F 0x182241283785844886909948a07 a0) (J (F 0x440450464c1542583909987a08 aA) (J (F 0x41103142344406445909987a48 c1) (J (F 0x410c21031c4245286909987a08 am) (J (F 0x20c1103185244286909948a07 c1) (J (F 0x2452862c45425835c1909a08a47 am) (J (F 0xc11033453c4406909988a07 am) g6)))))))))))
lemma dp:I 50478382016 3551 11:=F 0x18818d20224b2c518334c3c74414904c65145445d27897ca80e8518d3 a4
lemma dq:O b6 (N 3551) 14 (N 3551):=N1 dp
private def unitsdr:List H:=[⟨31,255,0xf010e1e063070f,240,0xf010e1e06307f0,0xf010e1e0630700,0,0,0,4161⟩,⟨992,536870656,72093903716882448,511436544,72093904202884880,72093903691448336,64,0,64,4097⟩,⟨31744,0xfffe0000000,0xe01ce0806082060,2164126646272,0xe01c1f7e6082060,0xe01c00006082060,4097,0,4097,64⟩,⟨33825,0xff01fe0000000,4504845715573009,0xff01dc0000000,8990971805370641,4504836588767505,64,0,64,4097⟩,⟨67650,0x3ff000000000ff00,0x220424842002022,0x3dd000000000df00,0x3dd042484200df22,72878112374818,4097,0,4097,64⟩,⟨135300,0xfe0001f0000,0x42008088524284,0xf60000d0000,0x420f60884d4284,0x42000088404284,4096,0,4096,65⟩,⟨270600,534773760,0x1484940100000448,534773760,0x148494011fe00448,0x1484940100000448,65,0,65,4096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dr:c5 103888 gz [31,992,31744,33825,67650,gE,gF] 11:=seededMinor (Gm 64 0x41441340f40e40c40a4044034024013d43d33d23cf3ce3cc3ca3c430f30e30c30630330230129428c28a28628428328228121421220f20c20a2062032011d21cf1c61c31c119419218c18a18618418318111210e10c106104103102101) [(688821,8),(743446,8),(820025,8)] unitsdr 0x3fffffffffffffff 145635 (J (F gN am) (J (F gY am) (J (F gZ am) g6)))
lemma ds:I 1040445374 3567 11:=F 0x460890ca1070480410840852822c334b38e3cf40c44d6506936d4711752 dr
lemma dt:O b6 (N 3567) 14 (N 3567):=N1 ds
lemma du:I 49404185518 3575 10:=F 0x470cf14b1c620224e2ca4c85045505cc7c580184d8c9 aB
lemma dv:O b6 (N 3575) 14 (N 3575):=N1 du
lemma dw:I 1040445374 3579 11:=F 0x460890ca1080471010840852832c235039335441264b68e6cf70d74c dr
lemma dx:O b6 (N 3579) 14 (N 3579):=N1 dw
private def unitsdy:List H:=[⟨31,65535,0x30e020863070703,63740,0x30e02086307f8fc,0x30e020863070000,262209,0,262209,4096⟩,⟨992,2199023190016,0x400041084080800,2128088596480,0x40005ef7bf70800,0x400040000000800,64,0,64,266241⟩,⟨31744,560750930165760,0x81038610870303c,499178279010304,0x811c6610870303c,0x81000610870303c,4097,0,4097,262208⟩,⟨33825,0xfe000000ff0000,77124144173482245,0xec000000ee0000,0x1ec000021ee0105,72057594591576325,262209,0,262209,4096⟩,⟨67650,560751450259456,0x1224428210820240,488183414390784,0x1225bc820f820240,0x1224008200820240,4096,0,4096,262209⟩,⟨135300,33822867711,0x840880408005088,16642998391,0x8408803e8005077,0x840880008005000,262209,0,262209,4096⟩,⟨270600,2164663517184,0x208911294224a412,893353197568,0x208910d14224a412,0x208910014224a412,4161,0,4161,262144⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dy:c5 559604 gz [31,992,31744,33825,67650,gE,gF] 11:=seededMinor (Gm 64 0x4d34d14cd4ca4c24c13d33d23d13cb3c43c23c12d32d22d12cf2ce2cd2ca2c221321120f20e20a2041d21d11ce1ca1c41c119118d18a18418115114f14e14b14a14414214111311210e10d10a10410210109209108f08e08d08b084081) [(590400,4),(608256,4),(688821,8),(879424,8)] unitsdy 0x3fffffffffffffff 9320935 (J (F 26466699982020 aM) (J (F 48462301246660 aM) (J (F gN c1) (J (F 0x1812022432c43453864074884c9 a0) g6))))
lemma dz:I 65498505085 3581 11:=F 0x60880ca1090070101120d42932d130b38d00f2ce10c7818038458848c2 dy
lemma dA:O b6 (N 3581) 14 (N 3581):=N1 dz
lemma dO:I 49404185518 3582 10:=F 0x4c08409014814a20214e2064cb50354f5c77c980184d8c5 aB
lemma d0:O b6 (N 3582) 14 (N 3582):=N1 dO
abbrev d2:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d1:O b6 (N 3583) 14 (N 3583):=x6 3583 6 14 d2 (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(769872888653,gL,8),(0xf0003c000f,412318433285,8),(2817510263552,2817499726336,8),(492847542283,489626279937,8),(481036382923,343597392449,8),(2864754900992,2280628813824,8),(2542620811306,68719616032,7),(1748051691264,1662152344064,7),(1718456682240,550024249856,7),(492847542272,gS,7)]) (by decide +kernel) (J (F 0xb0890ca1860810c578380784890c9449c2 cF) (J (F 0x604304b4814c750954290c9459889ca cF) (J (F 0x2012492c53823ca44650354b5c790c9c4a48 c0) (J (F 0x30470cb3023463ca7817c584990c944988 c0) (J (F 0x60ca1851c10c93073433cb90c948984 a1) (J (F 0x3873cb44350654a5c28058498c190c9c8a44 a1) (J (F 0x450c63423c3441909988a47 a0) (J (F 0x2042462858018438829099c7a08 aA) (J (F 0x2012432826846c67059099c7a08 am) (J (F 0x3043453c67817c2843909947988 am) g6)))))))))))
lemma d3:I 32715696030 3807 11:=F 0x4f08e0c21141c32482902410d328541264c68a6cd7067c781184b884 a4
lemma ea:O b6 (N 3807) 14 (N 3807):=N1 d3
lemma eb:I 25081939415 3823 10:=F 0x300410118b1ca20c18960f64e69070d7877c6808885 aB
lemma ec:O b6 (N 3823) 14 (N 3823):=N1 eb
lemma ed:I 16110121935 3831 11:=F 0x70910cc00800321224d2493443933ce38a4c551454f7867c181084b cx
lemma ee:O b6 (N 3831) 14 (N 3831):=N1 ed
lemma ef:I 41876093415 3835 10:=F 0x300414118b1ca20c30f31044d7877c68088c5 aB
lemma eg:O b6 (N 3835) 14 (N 3835):=N1 ef
lemma eh:I 11983725 3837 10:=F 0x8408214318d21024e2cf18918a44b4855085465c7 aB
lemma ei:O b6 (N 3837) 14 (N 3837):=N1 eh
lemma ej:I 67612434494 3838 11:=F 0x520940d311015134838a10904764d68f6ce70b74c7c38058448818c2 cx
lemma ek:O b6 (N 3838) 14 (N 3838):=N1 ej
abbrev em:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma el:O b6 (N 3839) 14 (N 3839):=x6 3839 6 14 em (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(gT,gJ,8),(893353255822,893353206276,8),(908385641344,356482294272,8),(gT,68721188900,8),(893356867598,824635293700,7),(893353198478,274877907460,7),(2542630756352,2267744444416,7),(2584060362752,2203351777280,7)]) (by decide +kernel) (J (F 0x4304814734b38a4494c65055c190c984a42 cF) (J (F 0x410890c51c208a08634338b3c790c9849c8 c0) (J (F 0x1c220a20634338b3c77c180984590c9849c8 a1) (J (F 0x4304134938a44b4c55025c490c988a47 b4) (J (F 0x440860454c15035429099879c8 aA) (J (F 0x410c21c42062459099879c8 am) (J (F 0x3453864444c25035c1909988a47 c1) (J (F 0x6456867447c28038c1909988a47 am) g6)))))))))
lemma en:I 16110120975 3935 10:=F 0xb04f0c730a3c64894cd50154578c7d0804848 aB
lemma eo:O b6 (N 3935) 14 (N 3935):=N1 en
lemma ep:I 922975735 3951 11:=F 0x704a08910610800c10f08e00d002085084401443611654693710752 dy
lemma eq:O b6 (N 3951) 14 (N 3951):=N1 ep
lemma er:I 50478382016 3959 11:=F 0x1811c720f24c24330534b2023cd4484d150e54a5c97927c48148468d0 a4
lemma es:O b6 (N 3959) 14 (N 3959):=N1 er
lemma et:I 922975735 3963 11:=F 0x704a08910800c10f08e28d00b011094113012010602645684703741 dy
lemma eu:O b6 (N 3963) 14 (N 3963):=N1 et
lemma ev:I 33286125535 3965 11:=F 0x704a0880c610901109411205029330234538330130478c7cf80d84b88e dr
lemma ew:O b6 (N 3965) 14 (N 3965):=N1 ev
lemma ex:I 16110120975 3966 10:=F 0x805008408c30638238a4854cd5015497877cf80384b aB
lemma ey:O b6 (N 3966) 14 (N 3966):=N1 ex
abbrev e0:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,279241048324,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ez:O b6 (N 3967) 14 (N 3967):=x6 3967 6 14 e0 (fun w:Nat=>if w=1090785345 then 138529738817 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(gT,gJ,8),(488552559040,485331312704,8),(0xf0000003cf,893353198149,8),(481036337607,68719476805,7),(755914244811,68719477313,7),(481038200832,412318441472,7),(481036366272,274877915200,7),(2584060362752,2203351777280,7),(481038172167,206160003077,7)]) (by decide +kernel) (J (F 0x4a08b1493483834474c55065c190c984a42 cF) (J (F 0x1831cb2073013493857827ca80690c944988 c0) (J (F 0x90480850c318b04700424690c94a9829c1 b4) (J (F 0x431841c6205909947988 a0) (J (F 0x40460051811c32429099479c8 a0) (J (F 0x3053463844824c3501909948987 aA) (J (F 0x1851c6204302343381909948987 am) (J (F 0x6436827417c68058c4909988a47 am) (J (F 0x40460854814c3502909947988 c1) g6))))))))))
lemma e1:I 25082033600 3999 10:=F 0x18d1cf21028918b3461c440c60164a6837087877c280e885 aG
lemma e2:O b6 (N 3999) 14 (N 3999):=N1 e1
lemma e3:I 25081939415 4015 10:=F 0x410118818620728561064e68f70d78c7ca80b889 aB
lemma e4:O b6 (N 4015) 14 (N 4015):=N1 e3
private def unitsfa:List H:=[planeWire 7 1023 33825,planeWire 56 31744 202950,planeWire 73 1015808 101475,planeWire 146 31775 270600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa:c5 86 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x189188186184181109108106104101089088086084081049048046044041) unitsfa 1048575
private def unitsfb:List H:=[⟨15,262143,0x603030180c0603,260604,0x603030180ff9fc,0x603030180c0000,64,0,64,4097⟩,⟨240,68719214592,0x180c0c06030180c,67105456128,0x180c0cf9fcc180c,0x180c0c00000180c,1,0,1,4160⟩,⟨3840,0xff000000000,0xe07070381c0e070,9826885173248,0xe0708f381c0e070,0xe07000381c0e070,4096,0,4096,65⟩,⟨4369,8989607202652160,0x221111088442211,8690540035440640,0x23ee1108fb82211,0x220011088002211,64,0,64,4097⟩,⟨8738,0x3fe0000000000000,0x4c2626130984c26,0x3b20000000000000,0x3b22626130984c26,671119520058406,1,0,1,4160⟩,⟨17476,0xff0000001ff,0x1108808442211088,0xf7000000177,0x11088f7442211177,0x1108800442211000,4096,0,4096,65⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fb:c5 13468 gA [15,240,3840,4369,8738,gB] 10:=seededMinor (Gm 64 0x35034f34c34a34934734634234131030f30c30a30930730630230129028c28a2892872862822811d01cf1cc1ca1c91c71c61c21c111010f10c10a1091071061021010d00cf0cc0ca0c90c70c60c20c109008f08c08a089087086082081) [(56589,7),(61152,8),(45243,8)] unitsfb 0x3fffffffffffffff 141475 (J (F gI fa) (J (F gM am) (J (F 0x40450060411c33073483c9 aA) g6)))
lemma fc:I 28998108891 4023 10:=F 0x80460c70022432814904ce54f58d78c7ca84b889 fb
lemma fd:O b6 (N 4023) 14 (N 4023):=N1 fc
lemma fe:I 41876093415 4027 10:=F 0x41411881862072c531044d78c7ca80b8c9 aB
lemma ff:O b6 (N 4027) 14 (N 4027):=N1 fe
lemma fg:I 28998219483 4029 11:=F 0xe04f0c21141911c724b2443133c51d230a3cc54d5867897c3848890 a4
lemma fh:O b6 (N 4029) 14 (N 4029):=N1 fg
lemma fi:I 12516335 4030 11:=F 0x140520900d31511851c32012442c230a3483863492c730f34d50b54e5cc cx
lemma fj:O b6 (N 4030) 14 (N 4030):=N1 fi
abbrev fl:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,139620524162,279241048324,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fk:O b6 (N 4031) 14 (N 4031):=x6 4031 6 14 fl (fun w:Nat=>if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(907311842125,gL,8),(3092388436800,2267743912512,9),(2542630492480,2542621818944,8),(2405191004160,68720140288,7),(481036337607,412316860485,7),(755914244811,687194767937,7),(481036366272,274877915200,7),(755914289163,549755822081,7),(907311841293,631360192517,7),(2405181829155,206158569505,7)]) (by decide +kernel) (J (F 0x50860c118820324778a80b84990c9849c2 cF) (J (F 0x1842022432c130c38a3cb4494885065475c591098e9cfa4d a3) (J (F 0x1891812c530a38244648b5035c790c984a48 c0) (J (F 0x3033414424864c45c5909947a48 a0) (J (F 0x31861c5204909948987 aA) (J (F 0x60451831c22419099489c7 aA) (J (F 0x1831c2201306345384909948987 am) (J (F 0x30c13063453c49099489c7 am) (J (F 0x30020c17868058449099889c7 c1) (J (F 0x3041142306344445909947a48 c1) g6)))))))))))
abbrev fn:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fm:O b6 (N 4063) 14 (N 4063):=x6 4063 6 14 fn (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else w) (v7 (L:=[(494994981709,gL,8),(1317484101643,1314260516865,8),(1737319063552,68724203520,7),(2423720509457,68987912209,7),(768799195148,700079669252,7),(766651703306,gS,7),(2549163753856,279206428672,7),(1724430966784,622771838976,7),(2426992066580,2272306135060,7),(2414996357129,2207613190145,7)]) (by decide +kernel) (J (F 0xb0860c318918124778a80584890c944982 cF) (J (F 0x30c14874c654578b7ca84990c944a08 c0) (J (F 0x3444054c15827c78889099c6a03 a0) (J (F 0x2101605704788887909943a46 a0) (J (F 0x810c23843c58078489099439c6 aA) (J (F 0xc13453c47c88479099439c6 am) (J (F 0x1c22016456847c8807909983a46 am) (J (F 0x3423814c55047c88079099c3a06 c1) (J (F 0x84681702807888909946a43 c1) (J (F 0x56026c1788847909946a43 am) g6)))))))))))
abbrev fp:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fo:O b6 (N 4079) 14 (N 4079):=x6 4079 6 14 fp (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(756753309746,302129200,8),(2417177395211,2413805174785,8),(894175484992,893621764160,8),(893940545728,343631077440,8),(2552435311168,gR,7),(481120223557,68719476805,7),(481338328210,412618850320,7),(481204109962,137472508416,7),(893638480960,550024249408,7),(481137000838,274911461380,7)]) (by decide +kernel) (J (F 0x4310610b34740144964870574a90c9449c2 cF) (J (F 0x30410c260b6496ca7877c584690c944a48 c0) (J (F 0x1832812c230740544660b70974a90c9849c8 c0) (J (F 0x1831c12c230734544660b64974a90c9849c8 a1) (J (F 0x1822416086c7785844909983a46 a0) (J (F 0x82184205607688909943986 a0) (J (F 0x1011c5284648707909943986 aA) (J (F 0x410c21c42456476c8909943986 am) (J (F 0x1852843024016087079099869c3 am) (J (F 0x440851c1202647688909946983 am) g6)))))))))))
abbrev fr:W Nat:=[137438953535,274877910976,549756071936,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fq:O b6 (N 4087) 14 (N 4087):=x6 4087 6 14 fr (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(755924361254,gJ,8),(0xf000861861,824633852001,8),(2877642997760,2826092806144,8),(2864754900992,631361372160,8),(755923030049,68719607841,7),(2424513757202,2336466927632,7),(2415921725450,146029412352,7),(755923296290,206159093792,7),(893354529088,549756862528,7)]) (by decide +kernel) (J (F 0x4304604b3473814494c85055ca90c9449c2 cF) (J (F 0xb1491862c13034474845c290c94a9859c8 cF) (J (F 0x3c240144354a5895cb8468858c790c9c4a48 c0) (J (F 0x3813c244350954a5cb8058468c790c9c4a48 a1) (J (F 0x21413054444885c79099439c6 a0) (J (F 0x1014c85877c5884909943a46 aA) (J (F 0x410c24c75487c4845909943a46 am) (J (F 0x411423444454c75c89099439c6 c1) (J (F 0x1852043023814885079099869c3 am) g6))))))))))
abbrev ft:W Nat:=[137438953535,274877910976,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fs:O b6 (N 4091) 14 (N 4091):=x6 4091 6 14 ft (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(1306509123634,302129200,8),(3423961563136,3371817893888,8),(893363050816,893354377280,8),(3391245869056,2272339697664,8),(3103116534400,352187851264,8),(2552284353088,gR,7),(2441689047074,2336462348320,7),(2415919144970,gS,7),(1443662796864,1099511758912,7),(481036362118,274877915140,7)]) (by decide +kernel) (J (F 0x4310b34840a44564770974190c944a02 cF) (J (F 0x38a40b4496827037418068878c590ca04a48 c0) (J (F 0x1832022c130b38a4494875065c590c9849c8 c0) (J (F 0x34938b40a6456877067c180388290ca08a44 a1) (J (F 0x1c12453443c84c35477c284690c9899cba4a a1) (J (F 0x1822413083c7785844909983a46 a0) (J (F 0x1413484477c58c4909943a46 aA) (J (F 0x410c23473c87c4845909943a46 am) (J (F 0x1852c4308447602741909986a03 am) (J (F 0x440851c1202347388909946983 am) g6)))))))))))
abbrev fv:W Nat:=[137438953535,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fu:O b6 (N 4093) 14 (N 4093):=x6 4093 6 14 fv (fun w:Nat=>if w=63 then 137438953535 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(2419140330317,gL,8),(755925256874,755914768928,8),(2550136861120,2546915614784,8),(2557653083008,356482294272,8),(893354795392,68721057792,7),(481036374601,412316860993,7),(481036378762,137438962176,7),(2545841877184,2199023263808,7),(755915555141,618476339269,7),(481036387084,274877907460,7)]) (by decide +kernel) (J (F 0x608b0c318520a20878180984790c944a42 cF) (J (F 0xc11431ca1c92cb4c65455c790c9449c8 c0) (J (F 0x1891cb18a3013433827857c780690c984a48 c0) (J (F 0x1cb20a3433823c17c780684590c984a48 a1) (J (F 0x1c72083443854c15029099869c3 a0) (J (F 0xc22483043c5909943986 aA) (J (F 0xc12473453c4909943986 am) (J (F 0x3043457817c2909986a43 am) (J (F 0x40852084815029099469c3 c1) (J (F 0x852082473823c1909946983 am) g6)))))))))))
abbrev fx:W Nat:=[137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fw:O b6 (N 4094) 14 (N 4094):=x6 4094 6 14 fx (fun w:Nat=>if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(1443948077106,302129200,8),(2554431844363,2551210582017,8),(2587717967914,2276332806176,8),(2419140330317,81604379205,8),(2547989368837,2478196129797,7),(2418066588428,219043332612,7),(2552284352521,283467841537,7),(1305871385356,1099511628292,7),(481036362118,137438961668,7)]) (by decide +kernel) (J (F 0x4a10814534b40344664970774190c984a02 cF) (J (F 0x904b0ca3013433c27857c784690c984a48 c0) (J (F 0x4a0cb1493463c74457c28438c190c988a44 a1) (J (F 0x20810ca1852030c978480684b90c948a47 b4) (J (F 0x8087305384782801909986a43 aA) (J (F 0x870c8201242804845909943a46 c1) (J (F 0x70c83013c2784845909983a46 am) (J (F 0x870c82042456816c2909946a03 am) (J (F 0x48087201345384909943986 am) g6))))))))))
private def unitsfy:List H:=[planeWire 15 1048575 0xc0300c0300c03,planeWire 240 0xfffff00000 0x300c0300c0300c,planeWire 3840 0xfffff0000000000 0xc0300c0300c030,planeWire 4369 0x3ff003ff00000 73255032062018625,planeWire 8738 0xffc0000000003ff 0x210842108421084,planeWire 17476 0xffc00ffc00 0x441104411044110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fy:c5 854 gA [15,240,3840,4369,8738,gB] 6:=bareMinor (Gm 64 0x25024f24e24d24c24b24824624424121020f20e20d20c20b20820620420119018f18e18d18c18b18818618418111010f10e10d10c10b10810610410109008f08e08d08c08b08808608408105004f04e04d04c04b048046044041) unitsfy 0xfffffffffffffff
private def unitsfz:List H:=[planeWire 7 4095 4161,planeWire 56 258048 24966,planeWire 73 258111 33288,planeWire 146 4032 74898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fz:c5 11 511 [7,56,73,146] 3:=bareMinor (Gm 64 0xc90c80c70c60c50c3049048047046045043009008007006005003) unitsfz 262143
private def unitsfA:List H:=[⟨15,4194303,52802340526083,4188156,52802344708092,52802340519936,0,0,0,1⟩,⟨240,0xfffffc00000,0xc0180300600c,0xfe7fcc00000,0xcfe7fcc0600c,0xc0000000600c,0,0,0,1⟩,⟨3840,0x7ff00000000000,0x700e01c038070,0x78f00000000000,0x78f0e01c038070,962542665840,1,0,1,0⟩,⟨4369,0x7ff001ffc00000,0x8110220440881,0x77e001df800000,0x77e103df840881,1108101826689,0,0,0,1⟩,⟨8738,0xffe000007ff,4787412207698192,0xdde000006ef,4800322879391471,4785075745488896,0,0,0,1⟩,⟨17476,4192256,9645227536097828,3069952,9645227538045476,9645227534975524,1,0,1,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:c5 310 gA [15,240,3840,4369,8738,gB] 6:=seededMinor (Gm 64 0x21020f20e20d20c20b20a20820720420115014f14e14d14c14b14a14814714414111010f10e10d10c10b10a10810710410109008f08e08d08c08b08a08808708408105004f04e04d04c04b04a048047044041) [(45243,4)] unitsfA 0x7fffffffffffff 34 (J (F 0x50440460021c33083473c9 fz) g6)
private def unitsfO:List H:=[⟨15,8589934591,17600780175361,8585738238,17609361717246,17600775979008,0,0,0,65⟩,⟨240,0xffe00000000,0xe01c0380700e,0xfe200000000,0xefe20380700e,0xe0000380700e,64,0,64,1⟩,⟨3840,0x7ff00000000000,0x700e01c038070,0x78f00000000000,0x78f0e01c038070,962542665840,1,0,1,64⟩,⟨4369,0x7ff000000007ff,0x8210420841082,0x77d0000000077d,0x77d1042084177d,1117237022720,0,0,0,65⟩,⟨8738,0xffe003ff800,4787412207698192,0xdde00377800,4800322882468112,4785075744932112,0,0,0,65⟩,⟨17476,8585740288,9645227536097828,6287261696,9645231524880932,9645225237619236,65,0,65,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:c5 295 gA [15,240,3840,4369,8738,gB] 6:=seededMinor (Gm 64 0x21020f20e20d20c20b20a20820720520415014f14e14d14c14b14a14814714514409008f08e08d08c08b08a08808708508405004f04e04d04c04b04a04804704504401000f00e00d00c00b00a008007005004) [(45243,4),(47883,4)] unitsfO 0x7fffffffffffff 2210 (J (F 0x20c31441c63083473c9 fz) (J (F 0xc32042452c63073483c9 fz) g6))
private def unitsf0:List H:=[planeWire 7 1023 33825,planeWire 56 1047552 67650,planeWire 73 31775 135300,planeWire 146 1015808 304425,planeWire 292 992 608850]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0:c5 29 511 [7,56,73,146,292] 4:=bareMinor (Gm 64 0x1091081071061020c90c80c70c60c2089088087086082009008007006002) unitsf0 1048575
private def unitsf4:List H:=[planeWire 15 65535 50529027,planeWire 240 16711680 471604252,planeWire 3840 4278190080 3772834016,planeWire 273 4278190335 67372036,planeWire 546 16711680 555819297,planeWire 1092 65280 1212696648]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4:c5 293 4095 [15,240,3840,273,546,1092] 5:=bareMinor (Gm 64 0x20c20b20a20820720520420214c14b14a14814714514414208c08b08a08808708508408200c00b00a008007005004002) unitsf4 4294967295
private def unitsga:List H:=[planeWire 15 4095 3272356035,planeWire 240 16773120 13089424140,planeWire 3840 68702699520 52357696560,planeWire 273 1057222656 1090785345,planeWire 546 67645734975 4363141380,planeWire 1092 16519104 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ga:c5 854 4095 [15,240,3840,273,546,1092] 6:=bareMinor (Gm 64 0x24c24b24824624424120c20b20820620420118c18b18818618418110c10b10810610410108c08b08808608408104c04b048046044041) unitsga 68719476735
private def unitsgb:List H:=[planeWire 2352 34091319168 19479536712,planeWire 1158 266338431 9198670114,planeWire 585 2080768 5681531541,planeWire 548 2080895 2164392968,planeWire 1041 266354560 270549121,planeWire 2184 34091302912 9739768356]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gb:c5 3604 4095 [2352,1158,585,548,1041,2184] 6:=bareMinor (Gm 64 0x2c92c82c72c62c42c22c1289288287286284282281249248247246244242241109108107106104102101089088087086084082081) unitsgb 34359738367
private def unitsgc:List H:=[⟨66849,8388480,0x2082108010cb2091,3464960,0x2082108010b4df11,0x2082108010800011,1073745985,0,1073745985,0x41041001040000⟩,⟨541194,0x3f0000000000007f,0x960a128a0304142,0x360000000000003d,0x3660a128a030413d,0x60a128a0304100,0,0,0,0x41041041041041⟩,⟨266448,0xfc00007f800000,0x6180c060e041c08,0xe4000071800000,0x6e40c0671841c08,0x6000c0600041c08,0x41000001000000,0,0x41000001000000,4467839995969⟩,⟨174084,0x3ffff80000000,0x1005425141008224,771507122864128,0x1006bdaec1008224,0x1004000041008224,4466766249984,0,4466766249984,0x41000041001041⟩,⟨287744,0xfc007f807e0000,0x840802000200040,0xbc005f805e0000,0x8bc805f805e0040,0x800800000000040,4096,0,4096,0x41041041040041⟩,⟨655489,0x3f03ff8000000000,0x400088408861089,0x3b03f70000000000,0x3b03f70408861089,17322872969,4398063288384,0,4398063288384,0x41001040041001⟩,⟨4364,2139095167,0x4120111082214,1853882475,0x412016e88226b,0x4120100082200,0x40000000040001,0,0x40000000040001,285942833221696⟩,⟨2608,130944,0x22864186210c420,80768,0x228641862113ba0,0x228641862100020,281544769933377,0,281544769933377,0x40040001040000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc:c5 930856 gz [66849,541194,266448,174084,287744,655489,4364,2608] 9:=seededMinor (Gm 64 0x4d14d04cf4c84c54c249148f48a48748548345145044f44c44a44944844544344244135034f34c34a34834734334230c30a30930830730530330129128f28a28928828115114c14a1491481471451431421410cf0cc0c90c80c30c20c1) [(975042,5),(323662,5),(692430,5),(870131,6),(126766,6),(979150,7),(873931,7),(350074,7),(779535,7),(781859,7)] unitsgc 0x3fffffffffffffff 0x8a28a28a38e4924 (J (F 0x481890463413823c74444834c5 f0) (J (F 0x480860c53043433823c9481 f0) (J (F 0x470860483053c94434c1 f0) (J (F 0x200810b14318c00a0071013854044894c6 f4) (J (F 0x4808a0c60c32020c72812cb3493853cc404 f4) (J (F 0x4408b0431881863073493813cc44a4854c2 ga) (J (F 0x404900518218128a30b3864074834cc gb) (J (F 0x470ca10814c20628530338140948b gb) (J (F 0x490880cc04428a3433863c240744b4c5 gb) (J (F 0x604700c24428500834b3813c24094434ca gb) g6))))))))))
private def unitsgd:List H:=[⟨37648203840,0x7fffffc00000000000000000000000000000000000000000000000003fffffe000000,0x45020022810011408008a040045020022810011408008a04004502002281001140800,0x3afdffc00000000000000000000000000000000000000000000000001d7effe000000,0x3afdffe2810011408008a040045020022810011408008a04004502001d7efff140800,0x22810011408008a040045020022810011408008a04004502000000001140800,0x40040041001040040000040001,0,0x40040041001040040000040001,0x41001001000040001001041001040⟩,⟨349200,0x1ffffffffffff8000000000000000000,0x5220002910001488000a440005220002910001488000a440005220002910001488,0x1ffeb77fff5bb8000000000000000000,0x5220002910001488000a440005220002911ffeb77fff5bb8005220002910001488,0x5220002910001488000a4400052200029100000000000000005220002910001488,0x1000000000000001001040041001,0,0x1000000000000001001040041001,0x40041041041041040040001000040⟩,⟨2130467,0x3fffffe0000000000000000000000001ffffff,0x201440100a200805100402880201440100a200805100402880201440100a2008051,0x3feff5c0000000000000000000000001ff7fae,0x201440100a20080510040288020147feff5c00805100402880201440100a3ff7fae,0x201440100a2008051004028802014400000000805100402880201440100a2000000,0x40000000040000000040041001040,0,0x40000000040000000040041001040,0x1041041001041041001000040001⟩,⟨8892449028,0x1ffffff00000000000000000000000000000007fffffc000000000000,0x108800884400442200221100110880088440044220022110011088008844004422002,0x1bddffd00000000000000000000000000000006f77ff4000000000000,0x1088008844005bddffd21100110880088440044220022110016f77ff4844004422002,0x108800884400400000021100110880088440044220022110010000000844004422002,0x1001001040041001001000040,0,0x1001001040041001001000040,0x41040040040001000040040041001⟩,⟨4988076032,0x3fffffe000000ffffffffffffc0000000000000000000000000000000000000,0xa100005080002840001420000a100005080002840001420000a10000508000284000,0x3af7ffe000000ebdffff5efffc0000000000000000000000000000000000000,0xa10003af7ffe284000ebdffff5efffc5080002840001420000a10000508000284000,0xa1000000000028400000000000000005080002840001420000a10000508000284000,0x41000041000000000000000,0,0x41000041000000000000000,0x41041000041000041041041041041⟩,⟨50333778,0xffffff80000000000000000000000000000003fffffe000000,0x8042404021202010901008480804240402120201090100848080424040212020109,0xfeff7b00000000000000000000000000000003fbfdec000000,0x80424040212020109feff7b00804240402120201090100848080427fbfdec020109,0x8042404021202010900000000804240402120201090100848080424000000020109,0x40041041001000000000000001,0,0x40041041001000000000000001,0x41001000000040041041041041040⟩,⟨14876928,0x7fffffc0000000000000000007fffffc000000000000,0x63000031800018c0000c6000063000031800018c0000c6000063000031800018c00,0x7f9cffc0000000000000000007f9cffc000000000000,0x63000031800018c0000c6007f9cffc031800018c0000c6007f9cffc031800018c00,0x63000031800018c0000c6000000000031800018c0000c6000000000031800018c00,0x1041000040041000000000040,0,0x1041000040041000000000040,0x41040000041001000041041041001⟩,⟨2417262600,0x1ffffff0000000000003fffffe0000000000000000000000000000000,0x41401020a008105004082802041401020a008105004082802041401020a008105004,0x1efaffb0000000000003df5ff60000000000000000000000000000000,0x41401020a009efaffb0828020414013df5ff6105004082802041401020a008105004,0x41401020a0080000000828020414010000000105004082802041401020a008105004,0x40000000041040000041041000040,0,0x40000000041040000041041000040,0x1041041000001041000000041001⟩,⟨1208508448,0x7fffffc0000000000000000000000000000001ffffff0000000000000000000000000,0x20884010442008221004110802088401044200822100411080208840104420082210,0x7df77bc0000000000000000000000000000001f7ddef0000000000000000000000000,0x7df77bc1044200822100411080208840104421f7ddef0411080208840104420082210,0x10442008221004110802088401044200000000411080208840104420082210,0x1000000000001041041000041001,0,0x1000000000001041041000041001,0x40041041041040000000041000040⟩,⟨603984005,0x3fffffe0000000000000000000000000000000ffffff8000000000001ffffff,0x10008808004404002202001101000880800440400220200110100088080044040022,0x3f7ffba0000000000000000000000000000000fdffee8000000000001fbffdd,0x10008bf7ffba0400220200110100088080044040022fdffee8100088080045fbffdd,0x10008800000004002202001101000880800440400220000000100088080044000000,1090785280,0,1090785280,0x41041041041041041041000000041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gd:c5 1900073281 b6 [37648203840,349200,2130467,8892449028,4988076032,50333778,14876928,2417262600,1208508448,603984005] 12:=seededMinor (Gm 275 0x7a47a37a27a17a079c79b79a79879679579479379279178e78c78b78a78878678578478378276476376276176075c75b75a75875675575475375275174e74c74b74a74874674574474374272472372272172071c71b71a71871671571471371271170e70c70b70a70870670570470370262462362262162061c61b61a61861661561461361261160e60c60b60a6086066056046036025a45a35a25a15a059c59b59a59859659559459359259158e58c58b58a5885865855845835823e43e33e23e13e03dc3db3da3d83d63d53d43d33d23d13ce3cc3cb3ca3c83c63c53c43c33c23a43a33a23a13a039c39b39a39839639539439339239138e38c38b38a38838638538438338232432332232132031c31b31a31831631531431331231130e30c30b30a30830630530430330222422322222122021c21b21a21821621521421321221120e20c20b20a2082062052042032021a41a31a21a11a019c19b19a19819619519419319219118e18c18b18a18818618518418318202402302202102001c01b01a01801601501401301201100e00c00b00a008006005004003002) [(30885839757,7),(57663323344,7),(66904525128,7),(30399302410,7),(57072118864,7),(65696049472,7),(56470145731,7),(30664629652,7),(58603899595,7),(22029835931,7),(26049091469,7),(52680490739,7),(22160701089,7),(30749062532,7),(54828267177,7),(26039088813,7),(42632271475,10),(13832673061,10),(3086125519,10),(1875605972,10)] unitsgd 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x8a28a2965965965965965965965965 (J (F 0x20860cf1ce2052443c350b5415895cd70774a80c848890 fy) (J (F 0x1061821cd2882ce2852cf2c760a6816cb74978380c8908c4 fy) (J (F 0xcf1891822cd44a5075865ce6056417037cb8088448908cc fA) (J (F 0x4b0cd20624c24f3c950154a5825ce603647705804848890 fA) (J (F 0x10a18628c28e28d38940b4475835cf6026c17858048908c8 fA) (J (F 0x1822ce2cf4414cb5855cd60664a6c778380884c8908c4 fA) (J (F 0x904a1861cd04c04e44754b5835cf6026857418048908c8 fO) (J (F 0x8a1071ce2882cf3064055815cd60364b74280484c890 fO) (J (F 0x20cf1891ce2442cd3c350760568a7467cb8088908cc fA) (J (F 0x450cc0471c424d28f2433c948b50a60674280e890 fO) (J (F 0x50810ce1cd20324828c2493c640b48a5475cf702844890 fA) (J (F 0x904b10714a1031cd14c04814f0456817828908c4 fA) (J (F 0x314b1c424f14d14134c2494055475865c86ca74280e890 fO) (J (F 0x8a1ce2843021cf1c34014cb5855cd6c774680884c890 fA) (J (F 0x20cf1411ce24428830628d2453c348768a7897cb8908cc fA) (J (F 0x608a0cd0071ce08828428208f3c54814cb70984c890 fA) (J (F 0xb04110814919425104731338d3c638550c61268f6c374e7847ca8108c2 gc) (J (F 0x1308f14521424729130b0863cd3c13c93ca5035485926cc70474e810842 gc) (J (F 0x120410c21861d020d2d11d40c550f5485935c760b64968c70474e7ca gc) (J (F 0x8c10818d11020608709234239440108938a58b5d16136456836cf74e784 gc) g6))))))))))))))))))))
private def unitsge:List H:=[planeWire 7 63 37449,planeWire 56 448 224694,planeWire 73 3591 74898,planeWire 146 28672 187245]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ge:c5 485 511 [7,56,73,146] 4:=bareMinor (Gm 64 0x2052042021c51c41c2185184182145144142085084082005004002) unitsge 262143
private def unitsgf:List H:=[planeWire 15 16383 0x183060c1060c183,planeWire 240 268419072 0x60c18306183060c,planeWire 3840 16911433728 0x3870e1c38e1c3870,planeWire 4369 2181845467136 0x891224492244891,planeWire 8738 0xfe000000007f 0x1224489124891224,planeWire 17476 0x7f000000000000 0x254a952a4952a54a]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gf:c5 63642 gA [15,240,3840,4369,8738,gB] 7:=bareMinor (Gm 64 0x3cb3ca3c93c73c63c33c138b38a38938738638338134b34a34934734634334130b30a3093073063033012cb2ca2c92c72c62c11cb1ca1c91c71c61c31c110b10a1091071061031010cb0ca0c90c70c60c30c104b04a049047046043041) unitsgf 0x3fffffffffffffff
private def unitsgg:List H:=[⟨31,511,0xc118e3020e183c7,56,0xc118e3020e18238,0xc118e3020e18200,16781312,0,16781312,4467839991873⟩,⟨992,2096640,0x30e23041c30e0c18,1176064,0x30e23041c311f218,0x30e23041c3000018,262208,0,262208,4467856510977⟩,⟨31744,68717379584,0x30c418e1c107020,8118075392,0x30c4181e3f07020,0x30c418000107020,1,0,1,4467856773184⟩,⟨33825,2130838552576,0x422825041220441,1787222294528,0x42283a05ec20441,0x422820040020441,4398046511104,0,4398046511104,69810262081⟩,⟨67650,0x7e0000007e00,0x801048224409282,0x7a0000006c00,0x8017a822440ec82,0x801008224408082,68736520192,0,68736520192,4399120252993⟩,⟨135300,0xf80000000003f,0x1144500488042028,0xb800000000017,0x114bd00488042017,0x1140500488042000,1090781249,0,1090781249,4466765991936⟩,⟨270600,0x3f0000000000000,0x2298292912994914,99079191802150912,0x2168292912994914,0x2008292912994914,4161,0,4161,4467856769024⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gg:c5 1033812 gz [31,992,31744,33825,67650,gE,gF] 9:=seededMinor (Gm 64 0x4c94c84c24c148e48d48948848648444e44d44644244140d4094084044024013ce3cc3c63c43c138e38d38c38938838638228e28d28c28928628428228124e24924824624424218e18d18c18918618210410210108d089088084082081) [(623219,5),(642067,5),(710304,5),(844825,5),(845600,5),(913275,8),(980925,8),(1014750,8)] unitsgg 0x3fffffffffffffff 0x861864924924 (J (F 0x50440060021812433c84074c9 ge) (J (F 0x40450462812c23833c74084c9 ge) (J (F 0x1441c52462813023833c74484c9 ge) (J (F 0x40050062813423833c74884c9 ge) (J (F 0x1442052462813423833c74884c9 ge) (J (F 0x904a0cb10c1411821431841851863473883cd40e48f4d0 gf) (J (F 0x820c31041491ca14b1cc1453063473883cd44e48f4d0 gf) (J (F 0x410820c31041851c62072482c930a34b38c40d44e48f4d0 gf) g6))))))))
private def unitsgh:List H:=[planeWire 15 2097151 270549121,planeWire 240 266338304 3787687694,planeWire 273 34091303039 541098242,planeWire 546 266354560 4328785936,planeWire 1092 2080768 9739768356]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gh:c5 295 4095 [15,240,273,546,1092] 6:=bareMinor (Gm 64 0x20c20b20a20820720520414c14b14a14814714514408c08b08a08808708508404c04b04a04804704504400c00b00a008007005004) unitsgh 34359738367
private def unitsgi:List H:=[⟨15,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,0xc0300c0300000,0,0,0,65⟩,⟨240,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x300c000000300c,0,0,0,65⟩,⟨3840,0xfffff0000000000,0xc0300c0300c030,0xf3fcf0000000000,0xf3fcf0c0300c030,51589988400,0,0,0,65⟩,⟨4369,0x3ff003ff003ff,72128031568756800,0x3bf003bf003bf,73112095414092735,72057662757470208,0,0,0,65⟩,⟨8738,0xffc000000000000,0x214852148521485,0xde8000000000000,0xde8852148521485,0x852148521485,64,0,64,1⟩,⟨17476,0xffc0000000,0x449124491244912,804232626176,0x44912bb51244912,0x449120011244912,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gi:c5 857 gA [15,240,3840,4369,8738,gB] 8:=seededMinor (Gm 64 0x25024f24e24d24c24b24824624324221020f20e20d20c20b20820620320219018f18e18d18c18b18818618318211010f10e10d10c10b1081061031020d00cf0ce0cd0cc0cb0c80c60c30c201000f00e00d00c00b008006003002) [(48059,7),(56797,7)] unitsgi 0xfffffffffffffff 2145 (J (F 0x450c90431471cb0c22462ca3043483cc gh) (J (F g0 gh) g6))
private def unitsgj:List H:=[⟨15,262143,0x603030180c0603,260604,0x603030180ff9fc,0x603030180c0000,0,0,0,1⟩,⟨240,0xffffffc0000,0x80404020100804,0xfbfdfec0000,0x804fbfdfec0804,0x80400000000804,0,0,0,1⟩,⟨3840,0x3ffff00000000000,0x3018080c0603018,0x3cfe700000000000,0x3cfe7080c0603018,552983343128,0,0,0,1⟩,⟨4369,8989607202652671,0x402010100804020,8426657240842719,0x41df101077c41df,0x400010100004000,0,0,0,1⟩,⟨8738,0x3fe0000ff8000000,0x824121209048241,0x37c0000df0000000,0x37c4121df1048241,0x4121001048241,1,0,1,0⟩,⟨17476,0xff000000000,0x1148a4a45229148a,0xb5000000000,0x1148ab545229148a,0x1148a0045229148a,0,0,0,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gj:c5 889 gA [15,240,3840,4369,8738,gB] 8:=seededMinor (Gm 64 0x25024f24e24d24c24b24824324221020f20e20d20c20b20820320219018f18e18d18b18818318215014f14e14d14c14b14814314211010f10e10d10c10b1081031020d00cf0ce0cd0cc0cb0c80c30c201000f00e00d00c00b008003002) [(56797,7)] unitsgj 0x3fffffffffffffff 33 (J (F g0 gh) g6)
private def unitsgk:List H:=[planeWire 7 1023 33825,planeWire 56 1047552 67650,planeWire 73 31744 169125,planeWire 146 31 338250]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gk:c5 46 511 [7,56,73,146] 5:=bareMinor (Gm 64 0x1491481471451410c90c80c70c50c1089088087085081049048047045041) unitsgk 1048575
private def unitsgl:List H:=[⟨15,2097151,0x81040810204081,2080638,0x810408103fbf7e,0x81040810200000,4096,0,4096,65⟩,⟨240,4398044413952,72620613251924226,4328783872000,72624872775254274,72620543991382274,64,0,64,4097⟩,⟨3840,0x3ffffc0000000000,0x204082040810204,0x3dfbf40000000000,0x3dfbf42040810204,138521149956,1,0,1,4160⟩,⟨4369,0xfc000fe00000,0x489144891224489,0xe8000ec00000,0x489e8489ec24489,0x489004890024489,4096,0,4096,65⟩,⟨8738,0x7f00000000007f,0x912209122448912,0x6d00000000006d,0x96d20912244896d,0x900209122448900,64,0,64,4097⟩,⟨17476,34091319168,0x1224492244891224,24427638144,0x12244925b4892da4,0x1224492004890024,1,0,1,4160⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gl:c5 3038 gA [15,240,3840,4369,8738,gB] 8:=seededMinor (Gm 64 0x2d02cf2ce2cd2cb2c62c125024f24e24d24b24624121020f20e20d20b2011d01cf1ce1cd1cb1c61c119018f18e18d18b18618111010f10e10d10b1061010d00cf0ce0cd0cb0c60c109008f08e08d08b08608105004f04e04d04b046041) [(45243,6),(56589,6),(61152,6)] unitsgl 0x3fffffffffffffff 141474 (J (F gX gk) (J (F gI gk) (J (F gM gk) g6)))
private def unitsgm:List H:=[planeWire 7 255 69905,planeWire 56 65280 139810,planeWire 73 3840 349525,planeWire 146 15 699050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm:c5 302 511 [7,56,73,146] 5:=bareMinor (Gm 64 0x2082072052011481471451410c80c70c50c1088087085081048047045041) unitsgm 1048575
private def unitsgn:List H:=[⟨15,262143,0x6030180c040603,260604,0x6030180c07f9fc,0x6030180c040000,1,0,1,4160⟩,⟨240,34359476224,0x180c0603018180c,33552596992,0x180c067cfe4180c,0x180c0600000180c,64,0,64,4097⟩,⟨3840,9007164895002624,0x6030180c0606030,8161090697428992,0x61cfe78c0606030,0x6000000c0606030,4096,0,4096,65⟩,⟨4369,0xff800000000,0x8a4522914888a45,0xdd000000000,0x8a45dd114888a45,0x8a4500114888a45,4096,0,4096,65⟩,⟨8738,66846720,0x1249249249252492,47710208,0x124924924ad92492,0x1249249248012492,64,0,64,4097⟩,⟨17476,511,0x25128944a2525128,215,0x25128944a25250d7,0x25128944a2525000,1,0,1,4160⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gn:c5 35244 gA [15,240,3840,4369,8738,gB] 8:=seededMinor (Gm 64 0x3cf3ce3cd3cb3ca3c73c53c23c12cf2ce2cd2cb2ca2c72c52c22c120f20e20d20b20a2072052022011cf1ce1cd1cb1ca1c71c51c21c114f14e14d14b14a1471451420cf0ce0cd0cb0ca0c70c50c20c108f08e08d08b08a087085082081) [(48048,6),(56589,6),(57582,6)] unitsgn 0x3fffffffffffffff 141474 (J (F 0x1011421c32042452c63073483c9 gm) (J (F gI gm) (J (F 0x410820c31441851c63473883c9 gm) g6)))
private def unitsgo:List H:=[⟨15,1023,3325135971,924,3325136796,3325135872,0,0,0,1⟩,⟨240,1047552,13300543884,642048,13300780428,13300138380,1,0,1,0⟩,⟨273,32537600,1108378657,31488000,1138817057,1107329057,1,0,1,0⟩,⟨546,1040187392,6650271942,838860800,7287806150,6448945350,0,0,0,1⟩,⟨1092,31,26601087768,7,26601087751,26601087744,0,0,0,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma go:c5 2972 4095 [15,240,273,546,1092] 7:=seededMinor (Gm 64 0x2cb2c72c62c22c124b24724624224120b2072062022011cb1c71c61c21c110b1071061021010cb0c70c60c20c108b087086082081) [(3598,5)] unitsgo 34359738367 34 (J (F 0x410820c32442852c6 b2) g6)
private def unitsgp:List H:=[planeWire 15 2047 0x700e01c03807,planeWire 240 8589932544 422418724208664,planeWire 3840 0x7ffffe00000000 0x600c018030060,planeWire 4369 0xffe003ff800 0x8110220440881,planeWire 8738 0x7ff00000000000 4681807526646026,planeWire 17476 8585740288 9645227536097828]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gp:c5 856 gA [15,240,3840,4369,8738,gB] 8:=bareMinor (Gm 64 0x25024f24e24d24c24b24824624324224121020f20e20d20c20b20820620320220119018f18e18d18c18b18818618318218111010f10e10d10c10b1081061031021010d00cf0ce0cd0cc0cb0c80c60c30c20c1) unitsgp 0x7fffffffffffff
private def unitsgq:List H:=[planeWire 15 16383 811647363,planeWire 240 2080768 7575375388,planeWire 273 266338431 1082196484,planeWire 546 34091302912 2434942089,planeWire 1092 2097024 8657571872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gq:c5 837 4095 [15,240,273,546,1092] 7:=bareMinor (Gm 64 0x24c24b24824624524424220c20b20820620520420218c18b18818618518418208c08b08808608508408200c00b008006005004002) unitsgq 34359738367
private def unitsgr:List H:=[planeWire 15 4095 3272356035,planeWire 240 16773120 13089424140,planeWire 273 1057222656 1090785345,planeWire 546 67645734975 4363141380,planeWire 1092 16519104 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gr:c5 854 4095 [15,240,273,546,1092] 7:=bareMinor (Gm 64 0x24c24b24824624424120c20b20820620420118c18b18818618418110c10b10810610410108c08b08808608408104c04b048046044041) unitsgr 68719476735
private def unitsgs:List H:=[planeWire 15 4095 3272356035,planeWire 240 16773120 13089424140,planeWire 273 1056964608 5453926725,planeWire 546 258048 19634136210,planeWire 1092 63 43631413800]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gs:c5 2476 4095 [15,240,273,546,1092] 7:=bareMinor (Gm 64 0x2cb2ca2c72c52c22c120b20a2072052022011cb1ca1c71c51c21c114b14a1471451421410cb0ca0c70c50c20c108b08a087085082081) unitsgs 68719476735
private def unitsgt:List H:=[planeWire 7 1023 33825,planeWire 56 31744 202950,planeWire 73 1015808 101475,planeWire 146 31 405900]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gt:c5 102 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x189188185184181149148145144141089088085084081049048045044041) unitsgt 1048575
private def unitsgu:List H:=[planeWire 7 255 69905,planeWire 56 3840 419430,planeWire 73 61440 209715,planeWire 146 3855 559240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gu:c5 342 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x208206204201188186184181108106104101088086084081048046044041) unitsgu 1048575
private def unitsgv:List H:=[planeWire 7 1023 33825,planeWire 56 31744 202950,planeWire 73 31775 270600,planeWire 146 992 608850]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gv:c5 267 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082072062052030c80c70c60c50c3048047046045043008007006005003) unitsgv 1048575
private def unitsgw:List H:=[planeWire 7 255 69905,planeWire 56 3840 419430,planeWire 73 61455 139810,planeWire 146 983040 349525]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gw:c5 229 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x1c91c51c41c2189185184182149145144142089085084082009005004002) unitsgw 1048575
abbrev gy:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,0x800410410410,281509881841696]
inductive CoverRoute where
 | leaf (i : Nat)
 | fork (k : Nat) (left right : CoverRoute)
def cubeOk (L : W Ge) : CoverRoute → Nat → Nat → Bool
 | .leaf i,m,v =>
   let b := L.getD i (0,0,0)
   decide (i < L.length) && (m &&& b.1 == b.1) && (v &&& b.1 == b.2.1)
 | .fork k l r,m,v =>
   cubeOk L l (m ||| 2^k) v && cubeOk L r (m ||| 2^k) (v ||| 2^k)
theorem cubeBit (y k : Nat) : y &&& 2^k = if y.testBit k then 2^k else 0 := by
 apply Nat.eq_of_testBit_eq
 intro j
 by_cases hj : k=j
 · subst j; cases h : y.testBit k <;> simp [Nat.testBit_and,h]
 · have hz : (2^k).testBit j=false := Nat.testBit_two_pow_of_ne hj
   rw [Nat.testBit_and,hz]
   cases y.testBit k <;> simp [hz]
theorem cubeSound (L : W Ge) (c : CoverRoute) (m v : Nat) (ok : cubeOk L c m v=true) :
    ∀ y : Nat, y &&& m=v → L.any (fun b=>y &&& b.1 == b.2.1)=true := by
 induction c generalizing m v with
 | leaf i =>
   simp only [cubeOk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
   intro y hy
   have hm : L.getD i (0,0,0) ∈ L := by
     rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok.1.1]
     exact List.getElem_mem _
   refine List.any_eq_true.mpr ⟨_,hm,beq_iff_eq.mpr ?_⟩
   calc y &&& (L.getD i (0,0,0)).1 = (y &&& m) &&& (L.getD i (0,0,0)).1 := by rw [Nat.and_assoc,ok.1.2]
        _ = _ := by rw [hy,ok.2]
 | fork k l r il ir =>
   rw [cubeOk,Bool.and_eq_true] at ok
   intro y hy
   cases h : y.testBit k with
   | false => apply il _ _ ok.1 y; simp [Nat.and_or_distrib_left,hy,cubeBit,h]
   | true => apply ir _ _ ok.2 y; simp [Nat.and_or_distrib_left,hy,cubeBit,h]
theorem cubeBase (j : Nat) : C8 j &&& b6 = e9 := by
 change (e9+2^36*j) &&& (2^36-1)=e9
 rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left]
 exact Nat.mod_eq_of_lt (by decide)
theorem cubeQc {d K : Nat} {U' : W Nat} {L : W Ge} (c : CoverRoute)
  (atoms : L.all (eL d K U')=true) (cover : cubeOk L c b6 e9=true) : Qc d K U' L=true := by
 unfold Qc
 rw [Bool.and_eq_true]
 exact ⟨atoms,List.all_eq_true.mpr (fun j _=>cubeSound L c _ _ cover _ (cubeBase j))⟩
def route4095t0:CoverRoute:=.fork 41 (.leaf 8) (.leaf 108)
def route4095t1:CoverRoute:=.fork 43 (.leaf 0) route4095t0
def route4095t2:CoverRoute:=.fork 38 route4095t1 (.leaf 26)
def route4095t3:CoverRoute:=.fork 46 route4095t2 (.leaf 25)
def route4095t4:CoverRoute:=.fork 41 (.leaf 7) (.leaf 109)
def route4095t5:CoverRoute:=.fork 43 route4095t4 (.leaf 35)
def route4095t6:CoverRoute:=.fork 46 route4095t5 (.leaf 25)
def route4095t7:CoverRoute:=.fork 38 route4095t6 (.leaf 94)
def route4095t8:CoverRoute:=.fork 48 route4095t3 route4095t7
def route4095t9:CoverRoute:=.fork 48 (.leaf 39) (.leaf 109)
def route4095t10:CoverRoute:=.fork 41 (.leaf 11) route4095t9
def route4095t11:CoverRoute:=.fork 39 route4095t8 route4095t10
def route4095t12:CoverRoute:=.fork 44 route4095t11 (.leaf 12)
def route4095t13:CoverRoute:=.fork 38 (.leaf 108) (.leaf 26)
def route4095t14:CoverRoute:=.fork 41 (.leaf 8) route4095t13
def route4095t15:CoverRoute:=.fork 46 route4095t14 (.leaf 25)
def route4095t16:CoverRoute:=.fork 38 (.leaf 86) (.leaf 110)
def route4095t17:CoverRoute:=.fork 44 route4095t15 route4095t16
def route4095t18:CoverRoute:=.fork 43 (.leaf 10) route4095t17
def route4095t19:CoverRoute:=.fork 39 route4095t18 (.leaf 29)
def route4095t20:CoverRoute:=.fork 48 route4095t19 (.leaf 107)
def route4095t21:CoverRoute:=.fork 42 route4095t12 route4095t20
def route4095t22:CoverRoute:=.fork 43 (.leaf 0) (.leaf 36)
def route4095t23:CoverRoute:=.fork 38 route4095t22 (.leaf 26)
def route4095t24:CoverRoute:=.fork 46 route4095t23 (.leaf 25)
def route4095t25:CoverRoute:=.fork 48 route4095t24 (.leaf 40)
def route4095t26:CoverRoute:=.fork 38 (.leaf 36) (.leaf 72)
def route4095t27:CoverRoute:=.fork 43 (.leaf 87) route4095t26
def route4095t28:CoverRoute:=.fork 46 route4095t27 (.leaf 102)
def route4095t29:CoverRoute:=.fork 39 route4095t25 route4095t28
def route4095t30:CoverRoute:=.fork 44 route4095t29 (.leaf 33)
def route4095t31:CoverRoute:=.fork 48 (.leaf 83) (.leaf 107)
def route4095t32:CoverRoute:=.fork 42 route4095t30 route4095t31
def route4095t33:CoverRoute:=.fork 47 route4095t21 route4095t32
def route4095t34:CoverRoute:=.fork 41 (.leaf 84) (.leaf 108)
def route4095t35:CoverRoute:=.fork 47 route4095t34 (.leaf 36)
def route4095t36:CoverRoute:=.fork 38 route4095t35 (.leaf 38)
def route4095t37:CoverRoute:=.fork 43 (.leaf 9) route4095t36
def route4095t38:CoverRoute:=.fork 44 (.leaf 26) (.leaf 110)
def route4095t39:CoverRoute:=.fork 39 route4095t38 (.leaf 39)
def route4095t40:CoverRoute:=.fork 38 (.leaf 108) route4095t39
def route4095t41:CoverRoute:=.fork 41 (.leaf 84) route4095t40
def route4095t42:CoverRoute:=.fork 43 (.leaf 31) route4095t41
def route4095t43:CoverRoute:=.fork 47 route4095t42 (.leaf 83)
def route4095t44:CoverRoute:=.fork 48 route4095t43 (.leaf 66)
def route4095t45:CoverRoute:=.fork 42 route4095t37 route4095t44
def route4095t46:CoverRoute:=.fork 46 route4095t45 (.leaf 103)
def route4095t47:CoverRoute:=.fork 40 route4095t33 route4095t46
def route4095t48:CoverRoute:=.fork 47 (.leaf 29) (.leaf 61)
def route4095t49:CoverRoute:=.fork 39 (.leaf 34) route4095t48
def route4095t50:CoverRoute:=.fork 48 route4095t49 (.leaf 107)
def route4095t51:CoverRoute:=.fork 42 (.leaf 5) route4095t50
def route4095t52:CoverRoute:=.fork 47 (.leaf 14) (.leaf 61)
def route4095t53:CoverRoute:=.fork 39 (.leaf 34) route4095t52
def route4095t54:CoverRoute:=.fork 48 route4095t53 (.leaf 66)
def route4095t55:CoverRoute:=.fork 42 route4095t35 route4095t54
def route4095t56:CoverRoute:=.fork 43 (.leaf 37) route4095t55
def route4095t57:CoverRoute:=.fork 42 (.leaf 38) route4095t54
def route4095t58:CoverRoute:=.fork 38 route4095t56 route4095t57
def route4095t59:CoverRoute:=.fork 40 route4095t51 route4095t58
def route4095t60:CoverRoute:=.fork 40 (.leaf 81) (.leaf 77)
def route4095t61:CoverRoute:=.fork 39 route4095t60 (.leaf 59)
def route4095t62:CoverRoute:=.fork 46 route4095t59 route4095t61
def route4095t63:CoverRoute:=.fork 43 (.leaf 92) (.leaf 86)
def route4095t64:CoverRoute:=.fork 38 route4095t63 (.leaf 75)
def route4095t65:CoverRoute:=.fork 42 (.leaf 93) route4095t64
def route4095t66:CoverRoute:=.fork 44 route4095t62 route4095t65
def route4095t67:CoverRoute:=.fork 37 route4095t47 route4095t66
def route4095t68:CoverRoute:=.fork 38 (.leaf 6) (.leaf 65)
def route4095t69:CoverRoute:=.fork 38 (.leaf 7) (.leaf 94)
def route4095t70:CoverRoute:=.fork 48 route4095t68 route4095t69
def route4095t71:CoverRoute:=.fork 43 route4095t70 (.leaf 84)
def route4095t72:CoverRoute:=.fork 43 (.leaf 37) (.leaf 84)
def route4095t73:CoverRoute:=.fork 38 route4095t72 (.leaf 30)
def route4095t74:CoverRoute:=.fork 46 route4095t73 (.leaf 77)
def route4095t75:CoverRoute:=.fork 37 route4095t71 route4095t74
def route4095t76:CoverRoute:=.fork 40 (.leaf 13) route4095t75
def route4095t77:CoverRoute:=.fork 47 route4095t76 (.leaf 32)
def route4095t78:CoverRoute:=.fork 43 (.leaf 6) (.leaf 108)
def route4095t79:CoverRoute:=.fork 38 route4095t78 (.leaf 65)
def route4095t80:CoverRoute:=.fork 37 route4095t79 (.leaf 34)
def route4095t81:CoverRoute:=.fork 40 (.leaf 109) (.leaf 66)
def route4095t82:CoverRoute:=.fork 48 route4095t80 route4095t81
def route4095t83:CoverRoute:=.fork 42 (.leaf 80) route4095t82
def route4095t84:CoverRoute:=.fork 40 (.leaf 68) (.leaf 77)
def route4095t85:CoverRoute:=.fork 46 route4095t83 route4095t84
def route4095t86:CoverRoute:=.fork 41 route4095t77 route4095t85
def route4095t87:CoverRoute:=.fork 42 (.leaf 80) (.leaf 66)
def route4095t88:CoverRoute:=.fork 48 (.leaf 14) route4095t87
def route4095t89:CoverRoute:=.fork 41 (.leaf 88) route4095t88
def route4095t90:CoverRoute:=.fork 46 route4095t89 (.leaf 59)
def route4095t91:CoverRoute:=.fork 40 (.leaf 106) route4095t90
def route4095t92:CoverRoute:=.fork 37 (.leaf 60) route4095t91
def route4095t93:CoverRoute:=.fork 42 (.leaf 80) (.leaf 61)
def route4095t94:CoverRoute:=.fork 42 (.leaf 15) (.leaf 83)
def route4095t95:CoverRoute:=.fork 43 (.leaf 87) route4095t94
def route4095t96:CoverRoute:=.fork 38 route4095t95 (.leaf 65)
def route4095t97:CoverRoute:=.fork 40 (.leaf 68) (.leaf 76)
def route4095t98:CoverRoute:=.fork 48 route4095t96 route4095t97
def route4095t99:CoverRoute:=.fork 37 route4095t98 (.leaf 59)
def route4095t100:CoverRoute:=.fork 46 route4095t93 route4095t99
def route4095t101:CoverRoute:=.fork 41 (.leaf 88) route4095t100
def route4095t102:CoverRoute:=.fork 47 route4095t92 route4095t101
def route4095t103:CoverRoute:=.fork 39 route4095t86 route4095t102
def route4095t104:CoverRoute:=.fork 47 (.leaf 60) (.leaf 87)
def route4095t105:CoverRoute:=.fork 39 (.leaf 6) route4095t104
def route4095t106:CoverRoute:=.fork 48 route4095t105 (.leaf 28)
def route4095t107:CoverRoute:=.fork 37 route4095t106 (.leaf 92)
def route4095t108:CoverRoute:=.fork 40 (.leaf 27) (.leaf 84)
def route4095t109:CoverRoute:=.fork 47 route4095t108 (.leaf 36)
def route4095t110:CoverRoute:=.fork 41 route4095t109 (.leaf 80)
def route4095t111:CoverRoute:=.fork 37 (.leaf 15) (.leaf 64)
def route4095t112:CoverRoute:=.fork 46 route4095t110 route4095t111
def route4095t113:CoverRoute:=.fork 42 route4095t112 (.leaf 86)
def route4095t114:CoverRoute:=.fork 43 route4095t107 route4095t113
def route4095t115:CoverRoute:=.fork 39 (.leaf 74) (.leaf 61)
def route4095t116:CoverRoute:=.fork 43 (.leaf 70) route4095t115
def route4095t117:CoverRoute:=.fork 47 (.leaf 94) route4095t116
def route4095t118:CoverRoute:=.fork 42 (.leaf 80) route4095t117
def route4095t119:CoverRoute:=.fork 46 route4095t118 route4095t97
def route4095t120:CoverRoute:=.fork 41 (.leaf 99) route4095t119
def route4095t121:CoverRoute:=.fork 48 (.leaf 65) route4095t120
def route4095t122:CoverRoute:=.fork 37 route4095t121 (.leaf 113)
def route4095t123:CoverRoute:=.fork 38 route4095t114 route4095t122
def route4095t124:CoverRoute:=.fork 44 route4095t103 route4095t123
def route4095t125:CoverRoute:=.fork 45 route4095t67 route4095t124
def route4095t126:CoverRoute:=.fork 48 (.leaf 112) (.leaf 73)
def route4095t127:CoverRoute:=.fork 43 route4095t126 (.leaf 71)
def route4095t128:CoverRoute:=.fork 37 route4095t127 (.leaf 78)
def route4095t129:CoverRoute:=.fork 39 (.leaf 85) (.leaf 63)
def route4095t130:CoverRoute:=.fork 47 route4095t128 route4095t129
def route4095t131:CoverRoute:=.fork 44 route4095t130 (.leaf 96)
def route4095t132:CoverRoute:=.fork 40 route4095t131 (.leaf 105)
def route4095t133:CoverRoute:=.fork 45 route4095t132 (.leaf 111)
def route4095t134:CoverRoute:=.fork 37 (.leaf 71) (.leaf 78)
def route4095t135:CoverRoute:=.fork 47 route4095t134 (.leaf 85)
def route4095t136:CoverRoute:=.fork 40 route4095t135 (.leaf 82)
def route4095t137:CoverRoute:=.fork 48 route4095t136 (.leaf 98)
def route4095t138:CoverRoute:=.fork 44 route4095t137 (.leaf 41)
def route4095t139:CoverRoute:=.fork 39 route4095t138 (.leaf 90)
def route4095t140:CoverRoute:=.fork 43 (.leaf 104) route4095t139
def route4095t141:CoverRoute:=.fork 42 route4095t133 route4095t140
def route4095t142:CoverRoute:=.fork 44 (.leaf 85) (.leaf 96)
def route4095t143:CoverRoute:=.fork 39 route4095t142 (.leaf 50)
def route4095t144:CoverRoute:=.fork 47 (.leaf 71) route4095t143
def route4095t145:CoverRoute:=.fork 39 (.leaf 52) (.leaf 50)
def route4095t146:CoverRoute:=.fork 47 (.leaf 62) route4095t145
def route4095t147:CoverRoute:=.fork 48 (.leaf 112) route4095t146
def route4095t148:CoverRoute:=.fork 40 route4095t144 route4095t147
def route4095t149:CoverRoute:=.fork 41 route4095t148 (.leaf 97)
def route4095t150:CoverRoute:=.fork 44 (.leaf 85) (.leaf 18)
def route4095t151:CoverRoute:=.fork 47 (.leaf 71) route4095t150
def route4095t152:CoverRoute:=.fork 44 (.leaf 82) (.leaf 18)
def route4095t153:CoverRoute:=.fork 48 route4095t152 (.leaf 52)
def route4095t154:CoverRoute:=.fork 40 route4095t151 route4095t153
def route4095t155:CoverRoute:=.fork 39 route4095t154 (.leaf 47)
def route4095t156:CoverRoute:=.fork 45 route4095t149 route4095t155
def route4095t157:CoverRoute:=.fork 40 (.leaf 85) (.leaf 82)
def route4095t158:CoverRoute:=.fork 48 route4095t157 (.leaf 98)
def route4095t159:CoverRoute:=.fork 47 (.leaf 95) route4095t158
def route4095t160:CoverRoute:=.fork 44 route4095t159 (.leaf 41)
def route4095t161:CoverRoute:=.fork 45 (.leaf 63) (.leaf 45)
def route4095t162:CoverRoute:=.fork 40 route4095t161 (.leaf 4)
def route4095t163:CoverRoute:=.fork 48 (.leaf 22) route4095t162
def route4095t164:CoverRoute:=.fork 47 (.leaf 95) route4095t163
def route4095t165:CoverRoute:=.fork 39 route4095t160 route4095t164
def route4095t166:CoverRoute:=.fork 42 route4095t156 route4095t165
def route4095t167:CoverRoute:=.fork 43 (.leaf 69) route4095t166
def route4095t168:CoverRoute:=.fork 39 (.leaf 85) route4095t161
def route4095t169:CoverRoute:=.fork 47 (.leaf 78) route4095t168
def route4095t170:CoverRoute:=.fork 42 (.leaf 52) (.leaf 98)
def route4095t171:CoverRoute:=.fork 48 (.leaf 54) route4095t170
def route4095t172:CoverRoute:=.fork 41 (.leaf 50) (.leaf 97)
def route4095t173:CoverRoute:=.fork 45 route4095t172 (.leaf 47)
def route4095t174:CoverRoute:=.fork 48 (.leaf 54) route4095t173
def route4095t175:CoverRoute:=.fork 47 (.leaf 42) route4095t174
def route4095t176:CoverRoute:=.fork 47 (.leaf 42) (.leaf 4)
def route4095t177:CoverRoute:=.fork 48 (.leaf 22) route4095t176
def route4095t178:CoverRoute:=.fork 42 route4095t175 route4095t177
def route4095t179:CoverRoute:=.fork 43 (.leaf 100) route4095t178
def route4095t180:CoverRoute:=.fork 39 route4095t171 route4095t179
def route4095t181:CoverRoute:=.fork 40 route4095t169 route4095t180
def route4095t182:CoverRoute:=.fork 47 (.leaf 62) (.leaf 50)
def route4095t183:CoverRoute:=.fork 41 route4095t182 (.leaf 97)
def route4095t184:CoverRoute:=.fork 45 route4095t183 (.leaf 47)
def route4095t185:CoverRoute:=.fork 39 (.leaf 52) route4095t184
def route4095t186:CoverRoute:=.fork 48 (.leaf 54) route4095t185
def route4095t187:CoverRoute:=.fork 43 (.leaf 91) route4095t186
def route4095t188:CoverRoute:=.fork 40 (.leaf 51) route4095t187
def route4095t189:CoverRoute:=.fork 47 (.leaf 20) route4095t162
def route4095t190:CoverRoute:=.fork 48 (.leaf 22) route4095t189
def route4095t191:CoverRoute:=.fork 39 (.leaf 41) route4095t190
def route4095t192:CoverRoute:=.fork 43 (.leaf 91) route4095t191
def route4095t193:CoverRoute:=.fork 42 route4095t188 route4095t192
def route4095t194:CoverRoute:=.fork 44 route4095t181 route4095t193
def route4095t195:CoverRoute:=.fork 37 route4095t167 route4095t194
def route4095t196:CoverRoute:=.fork 46 route4095t141 route4095t195
def route4095t197:CoverRoute:=.fork 43 (.leaf 67) (.leaf 71)
def route4095t198:CoverRoute:=.fork 37 route4095t197 (.leaf 78)
def route4095t199:CoverRoute:=.fork 47 route4095t198 (.leaf 85)
def route4095t200:CoverRoute:=.fork 40 route4095t199 (.leaf 82)
def route4095t201:CoverRoute:=.fork 44 route4095t200 (.leaf 79)
def route4095t202:CoverRoute:=.fork 43 (.leaf 55) (.leaf 71)
def route4095t203:CoverRoute:=.fork 37 route4095t202 (.leaf 78)
def route4095t204:CoverRoute:=.fork 47 route4095t203 (.leaf 85)
def route4095t205:CoverRoute:=.fork 37 (.leaf 71) (.leaf 51)
def route4095t206:CoverRoute:=.fork 47 route4095t205 (.leaf 43)
def route4095t207:CoverRoute:=.fork 43 (.leaf 55) route4095t206
def route4095t208:CoverRoute:=.fork 45 (.leaf 96) (.leaf 23)
def route4095t209:CoverRoute:=.fork 41 route4095t207 route4095t208
def route4095t210:CoverRoute:=.fork 44 route4095t204 route4095t209
def route4095t211:CoverRoute:=.fork 40 route4095t210 (.leaf 52)
def route4095t212:CoverRoute:=.fork 46 (.leaf 101) route4095t211
def route4095t213:CoverRoute:=.fork 46 (.leaf 44) (.leaf 20)
def route4095t214:CoverRoute:=.fork 37 (.leaf 95) route4095t213
def route4095t215:CoverRoute:=.fork 47 route4095t214 (.leaf 43)
def route4095t216:CoverRoute:=.fork 45 (.leaf 24) (.leaf 3)
def route4095t217:CoverRoute:=.fork 41 route4095t215 route4095t216
def route4095t218:CoverRoute:=.fork 43 (.leaf 55) route4095t217
def route4095t219:CoverRoute:=.fork 44 (.leaf 98) route4095t218
def route4095t220:CoverRoute:=.fork 42 route4095t212 route4095t219
def route4095t221:CoverRoute:=.fork 48 route4095t201 route4095t220
def route4095t222:CoverRoute:=.fork 37 (.leaf 67) (.leaf 16)
def route4095t223:CoverRoute:=.fork 47 route4095t222 (.leaf 46)
def route4095t224:CoverRoute:=.fork 48 route4095t223 (.leaf 101)
def route4095t225:CoverRoute:=.fork 42 route4095t224 (.leaf 17)
def route4095t226:CoverRoute:=.fork 45 route4095t225 (.leaf 48)
def route4095t227:CoverRoute:=.fork 41 (.leaf 56) (.leaf 24)
def route4095t228:CoverRoute:=.fork 42 (.leaf 101) route4095t227
def route4095t229:CoverRoute:=.fork 48 (.leaf 46) route4095t228
def route4095t230:CoverRoute:=.fork 47 (.leaf 67) route4095t229
def route4095t231:CoverRoute:=.fork 45 route4095t230 (.leaf 53)
def route4095t232:CoverRoute:=.fork 47 (.leaf 44) (.leaf 46)
def route4095t233:CoverRoute:=.fork 48 route4095t232 (.leaf 101)
def route4095t234:CoverRoute:=.fork 42 route4095t233 (.leaf 49)
def route4095t235:CoverRoute:=.fork 37 route4095t231 route4095t234
def route4095t236:CoverRoute:=.fork 44 route4095t226 route4095t235
def route4095t237:CoverRoute:=.fork 44 (.leaf 16) (.leaf 44)
def route4095t238:CoverRoute:=.fork 37 (.leaf 71) route4095t237
def route4095t239:CoverRoute:=.fork 47 route4095t238 (.leaf 63)
def route4095t240:CoverRoute:=.fork 40 route4095t239 (.leaf 105)
def route4095t241:CoverRoute:=.fork 47 (.leaf 16) (.leaf 19)
def route4095t242:CoverRoute:=.fork 48 (.leaf 57) (.leaf 101)
def route4095t243:CoverRoute:=.fork 41 route4095t242 (.leaf 89)
def route4095t244:CoverRoute:=.fork 44 route4095t241 route4095t243
def route4095t245:CoverRoute:=.fork 37 (.leaf 53) route4095t244
def route4095t246:CoverRoute:=.fork 45 route4095t240 route4095t245
def route4095t247:CoverRoute:=.fork 37 (.leaf 95) (.leaf 16)
def route4095t248:CoverRoute:=.fork 47 route4095t247 (.leaf 19)
def route4095t249:CoverRoute:=.fork 44 route4095t248 (.leaf 21)
def route4095t250:CoverRoute:=.fork 42 route4095t246 route4095t249
def route4095t251:CoverRoute:=.fork 43 route4095t236 route4095t250
def route4095t252:CoverRoute:=.fork 45 (.leaf 97) (.leaf 1)
def route4095t253:CoverRoute:=.fork 48 (.leaf 58) route4095t252
def route4095t254:CoverRoute:=.fork 41 (.leaf 62) route4095t253
def route4095t255:CoverRoute:=.fork 40 (.leaf 71) route4095t254
def route4095t256:CoverRoute:=.fork 42 route4095t255 (.leaf 95)
def route4095t257:CoverRoute:=.fork 43 (.leaf 67) route4095t256
def route4095t258:CoverRoute:=.fork 43 (.leaf 56) (.leaf 62)
def route4095t259:CoverRoute:=.fork 40 (.leaf 51) route4095t258
def route4095t260:CoverRoute:=.fork 48 (.leaf 58) (.leaf 1)
def route4095t261:CoverRoute:=.fork 40 (.leaf 23) route4095t260
def route4095t262:CoverRoute:=.fork 45 (.leaf 97) route4095t261
def route4095t263:CoverRoute:=.fork 41 route4095t259 route4095t262
def route4095t264:CoverRoute:=.fork 42 route4095t263 (.leaf 20)
def route4095t265:CoverRoute:=.fork 44 (.leaf 42) route4095t264
def route4095t266:CoverRoute:=.fork 37 route4095t257 route4095t265
def route4095t267:CoverRoute:=.fork 48 (.leaf 46) route4095t227
def route4095t268:CoverRoute:=.fork 44 (.leaf 17) route4095t267
def route4095t269:CoverRoute:=.fork 42 route4095t172 route4095t268
def route4095t270:CoverRoute:=.fork 40 (.leaf 23) (.leaf 1)
def route4095t271:CoverRoute:=.fork 48 (.leaf 46) route4095t270
def route4095t272:CoverRoute:=.fork 41 (.leaf 56) route4095t271
def route4095t273:CoverRoute:=.fork 44 (.leaf 48) route4095t272
def route4095t274:CoverRoute:=.fork 45 route4095t269 route4095t273
def route4095t275:CoverRoute:=.fork 41 (.leaf 50) route4095t262
def route4095t276:CoverRoute:=.fork 40 (.leaf 63) (.leaf 4)
def route4095t277:CoverRoute:=.fork 45 route4095t276 (.leaf 2)
def route4095t278:CoverRoute:=.fork 44 (.leaf 19) route4095t277
def route4095t279:CoverRoute:=.fork 48 (.leaf 22) route4095t278
def route4095t280:CoverRoute:=.fork 42 route4095t275 route4095t279
def route4095t281:CoverRoute:=.fork 43 route4095t274 route4095t280
def route4095t282:CoverRoute:=.fork 47 route4095t266 route4095t281
def route4095t283:CoverRoute:=.fork 46 route4095t251 route4095t282
def route4095t284:CoverRoute:=.fork 39 route4095t221 route4095t283
def route4095t285:CoverRoute:=.fork 38 route4095t196 route4095t284
def route4095t286:CoverRoute:=.fork 36 route4095t125 route4095t285
def route4095List:W Ge:=[(419995200715759,12886614629,12),(391220730972928,391219982238208,9),(0xbcd5c00175c0,0xbcd100002040,9),(350030825261504,349992623538240,9),(507554554155008,507501929955328,9),(0x75338038000e,150325428228,8),(326486234126693,35184372220005,8),(433689439767665,281475245146225,8),(433964317872177,8796361588785,8),(0x6d334034000d,1112397578245,8),(0xad3540540015,4402346721301,8),(0xb39016596000,550063579136,8),(0xb53580580016,17596486778900,8),(0xb39016596000,35184679854080,8),(441660090294322,1786711253040,8),(0x6c734000034d,0x680300000245,8),(0xd0f00001a69a,0xf000002210,8),(66871567086016,5295694684224,8),(0x70f00000e38e,0x701000002204,8),(0x98d0000134c0,0x88d000002040,7),(0xd4368000001a,92573725098000,7),(0x5c92c000b000,31413390811136,7),(365700359294976,84189949067264,7),(0x63500c300300,0x625000100200,7),(340958763810816,305737280520192,7),(0x71b00038e00e,70368745758724,8),(335282327153062,274878046244,8),(0xab1015540000,43980738789376,7),(308344292116707,299067162755169,7),(0xa59500514000,4952102535168,7),(0x927012000492,412618850320,7),(0x8d3440440011,5497562333201,7),(0xb29016016000,0xa00012002000,7),(0xb43580000016,0x900100000014,7),(304257630871586,4535485603872,7),(365425481222720,290279659668032,7),(0xcc5640000640,0x880200000240,7),(80745387524681,1236950581825,7),(0x655300300300,1387275485696,7),(425168208068656,2749047636016,7),(441522651340800,422212469923840,7),(31682900013248,30855045062720,7),(0xd0b00001a01a,71124658429968,7),(425305647025152,422556331016192,7),(0xd0700000069a,18073222382096,7),(0x61d00030c300,0x609000100200,7),(431901911489600,0x80d000020040,7),(49277233549632,44603235369024,7),(62466004382144,36077725294656,7),(0x5c32c000000b,22204980920321,7),(0xc69618018000,0xc09210000000,7),(93675386830858,88175679111168,7),(358002714640384,353020542058496,7),(0x60700000030c,35527969473028,6),(352324757228072,70574902608416,6),(291164423067712,281818574225472,6),(28930950037696,17935816982592,6),(301472914866210,17798378029088,6),(356903192526848,70995809533952,6),(88716844507146,71055938953216,6),(0xa0b000014014,35734127902740,6),(0xc49600018000,0x848200000000,6),(0x8b1011440000,9964596756480,6),(0xa19000514000,0x809000500000,6),(92575872581642,88106959110144,6),(317140385138980,35459249995812,6),(357452958662656,286981124784128,6),(0x887000000451,343597383761,6),(0x63100c300000,0x620000100000,6),(79645873537609,70437463654977,6),(31133144187072,22265110462528,6),(0x893000440011,8864816693265,6),(0x90d000012480,0x80c000002000,6),(290752106072161,281543696187489,6),(293089122062336,292470093119488,6),(53257594470790,18004502904836,6),(353149401432104,352943232516128,6),(89678919802880,71468256337920,6),(0x913000480012,206163148816,6),(299960516094080,17935783567360,6),(gU,37396280246272,6),(0x61300030000c,70506184179716,6),(300785158725632,1168231768064,6),(426868209614896,0x840000000030,6),(0x8b1011440000,9895877279744,6),(0x919000492000,0x801000482000,6),(31133144187072,30786325577792,6),(0x88b000011011,0x808000000011,6),(55594157367296,35734161465344,6),(gU,37464999723008,6),(80058190434880,9414568313408,6),(26869315403971,17798344474689,6),(26869315403971,17729624997953,6),(57387205525510,17733919965188,6),(422693501406256,281749854617648,6),(0x8c3440000011,0xc1000000011,6),(58349279772672,17665202061312,6),(gU,72649371811840,6),(304120191918080,285941742837760,6),(55319279436160,53051469594624,6),(80607948571200,71536975282752,6),(356628314458624,281827164029440,6),(0x64930000c000,70931384893440,6),(0x61300030000c,71468256854020,6),(83916144771648,4475355923008,6),(0x651300300000,1181117054976,6),(0xa19000514000,35734133145600,6),(322264290557952,285877319237632,6),(81707608834624,0xa0000000240,6),(302434996453376,283674034044928,6),(299960516094080,17867064090624,6),(0x645300000300,35265976467968,6),(321302208446500,73014444068,6),(53257594470790,53188874993668,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem route4095OK:cubeOk route4095List route4095t286 b6 e9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem route4095Fit:route4095List.all (eL 13 14 gy)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx:O b6 (N 4095) 14 (N 4095):=x6 4095 13 14 gy (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else if w=67645734912 then 4465692246016 else if w=1090785345 then 8797183807553 else if w=2181570690 then 17594367615106 else if w=4363141380 then 35188735230212 else if w=8726282760 then 70377470460424 else if w=17452565520 then 140754940920848 else if w=34905131040 then 281509881841696 else w) (v7 (L:=route4095List) (cubeQc route4095t286 route4095Fit route4095OK) (J (F 0x1905509e0dc1571e021b25f2d231a35d3833d42c94824815465d62451d380d84f8d19239619a49e2a0aa8baccb04b48b8ec18 gd) (J (F 0x2022473813c644b5035485cd6846c974e9149919d0a12a53b45b8ac0f gg) (J (F 0x1831c220128430834738640978d7cc80b88e9149859caa8fad2b11b50bd3 gg) (J (F 0x1831c22012c460864768674978d7cc80b8ce914985a4aa8fad2b11b50c13 gg) (J (F 0x3043c14024434895465875c878e84b88c8cd9149c5a0aa8fad3b90bd1c12 gg) (J (F 0x430410c24c75055467cb80984a910944a08a8cb0fb4db8e gi) (J (F 0x50811491432cb30638244a91094d98f9ceac8b44c0c gi) (J (F 0x50091412c360670a74291094d98fa4eac8bccc04 gi) (J (F 0x14930240644a60370774b91094d9cea4fac4bc8c0c gi) (J (F 0x70850c648350154278b80984a910948a04a8cacfb4db8e gi) (J (F 0x708508648b50958a783801882910948a0ca84acfb4dbce gj) (J (F 0x3413834024c550758664968b70a9109c4a08a4cb0db4fbce gj) (J (F 0x8610a4c15055897c380788b91094ea0da8fb04b48bcc gj) (J (F 0x34738340b4c550158964668270a9109cfa0da4eb08b44bcc gj) (J (F 0x411021433454064474c958a5cb9109449c8a0cb0dbcec0f gl) (J (F 0x30070cb00220678180584991094f98ea8dac4b48b8c gl) (J (F 0x410c21031c52462873493ca40b9109449889ccb0db8ebcf gn) (J (F 0x1831c220130734638578b7ca8099109849c8a8cacfb0eb4d gn) (J (F 0x860ca1c12050c93433873cb91094e98d9cfb04b48b8c gn) (J (F 0x1851c728630134340290c9889c4ac9b0bbca go) (J (F 0xc11037c684588790c944a88b0ab89bcb go) (J (F 0x3063453c77827c184390c9c8a84acab09b8b go) (J (F 0x3023c14437868458c790c9c4a88acab89c0b go) (J (F 0x2012455035476826c690c989a0ba4ab44b88 go) (J (F 0x6456877467c18038c290ca48a84b09b4bc0a go) (J (F 0x4608a0c234738b3c34c550954191094e9cfa0db08b4cb84 gp) (J (F 0x460870451c22032c134a38b4499109489849ccb0eb4fc0d gp) (J (F 0x48250158360668570790ca04a48acab49bcb gq) (J (F 0x31411c62c590c944988acbb0ac09 gq) (J (F 0x38240650358780188590c9caa0ba89b44bc8 gq) (J (F 0x450411c628264770390c94998aa4bb08bc4 gq) (J (F 0x710348558178688290c94ba09a8aac8bc4 gq) (J (F 0x34738640564368270190c9c8a44b0bb4abc9 gq) (J (F 0x1017c680788590c944a88b0ab4bbc9 gq) (J (F 0x451413474437c68c290c9499cba8ab08c04 gq) (J (F 0x1812432c27858478c690c984a88ac9b8bc0a gq) (J (F 0x18124328278584788690c984a88ac9b8bbca gq) (J (F 0xc518324748254690c94998ba0aac4b88 gq) (J (F 0x20124550254680384790c989a0aa8bb44b88 gr) (J (F 0x10314740144570274690c94b9c9a4abc4c08 gr) (J (F 0x3434014424c75855c690c9c4a08b0bbc9c0a gr) (J (F 0x1831c73023467817c590c98b9caa89ac4b08 gs) (J (F 0xc11033463c540790c9449c8b0ab89bcb gs) (J (F 0x2812c540244670374790c9899caa4bbc4c08 gs) (J (F 0x410c21031c524628790c944988b09b8abcb gs) (J (F 0x2022463813c550354790c98a9c9a0bb44b88 gs) (J (F 0x1832812c230740544690c9849c8acbbc9c0a gs) (J (F 0x18320730138578280690c98b9c9a8aac4b48 gs) (J (F 0x1831c220130734638590c9849c8acbb0ab49 gs) (J (F 0x30410c27877c584690c944a88acbb09b8a gs) (J (F 0x3c14056c270684388790c9c9a4aa8bb84bc8 gs) (J (F 0x410c54c35477c284690c949a0ba8ab04b88 gs) (J (F 0x3c24465415c58438c790c9caa09a8bb84c08 gs) (J (F 0x84085201242909946983b47b88 a2) (J (F 0xc11422442c5909943986b87c08 a2) (J (F 0x1822c13054449099839c6ac8c07 a2) (J (F 0x1821c1605644909983a46ac8b07 a2) (J (F 0x41142644745909943a46b07c08 a2) (J (F 0x3c14428448c59099c3a86b87c08 a2) (J (F 0x453423c19099469c3b08b87 gt) (J (F 0x823814049099489c7b43bc6 fa) (J (F 0x3c54048428819099c6a83b88bc7 gt) (J (F ha gu) (J (F 0x3844015055829099c7a08b46bc3 gu) (J (F 0x440417c5842909947a88b06b83 gt) (J (F 0x821452012c4909948987b43c06 fa) (J (F 0x5455c48428c1909a06a83b88c07 gt) (J (F 0x4181282909946983ac7bc8 b3) (J (F 0x5025456816c4909a08a47b43b86 gt) (J (F 0x50c2184241909948987ac6b83 b3) (J (F 0x1821c17857c4909983a86ac8b07 gt) (J (F 0x104482585909947a08ac3bc6 b3) (J (F 0x1c52843424019099869c3b08bc7 gt) (J (F 0x41411852c2909947988ac6c03 b3) (J (F 0x3054426047419099c8a47ac6c03 gt) (J (F 0x410821c4205909943986b07b48 gt) (J (F 0xc51425445c1909948a07b86c03 gt) (J (F 0x3453c44c25419099c6a03b08b87 fa) (J (F 0x1014c5584909943a06b08bc7 b3) (J (F hb gu) (J (F hc fa) (J (F 0x820c1505544909943a06b48b87 fa) (J (F 0x3444454c15c29099c6a03b07c08 b3) (J (F 0x1021458818c4909948a87bc3c06 fa) (J (F ha fa) (J (F 0x3454024c45819099c8a07b06bc3 b3) (J (F 0x1821c57817c4909988a87ac3b06 gt) (J (F 0x50023044019099489c7ac6bc3 fa) (J (F 0x3423816456849099c3a46b08b47 fa) (J (F hc gu) (J (F 0x1822453013c49099889c7ac3b86 gu) (J (F hd gu) (J (F hd fa) (J (F 0x410827c4805909943a86b07b48 fa) (J (F 0x1422842c1909948987bc6c03 fa) (J (F 0x2781884909948a87ac3bc6 gu) (J (F 0x4c15047c2805909a07a88b03b46 b3) (J (F 0x6846c1805842909a47a88b46b83 gu) (J (F 0x3454427c48c19099c8a87b06c03 gu) (J (F 0x1c1204642685909987a48b03b46 gt) (J (F 0x185242484541909988a07ac6b83 gu) (J (F 0x2422c18458c4909983a86b88c07 gu) (J (F 0x3843c18058429099c7a88b46b83 fa) (J (F 0x85502541909946a03b48b87 fa) (J (F 0x185244782841909986a83ac8b87 b3) (J (F 0x501542804845909a03a86b47b88 b3) (J (F 0x3814045025859099c7a08b43bc6 fa) (J (F 0x5055c48028c1909a06a83b48c07 fa) (J (F 0x1822456016c4909988a47ac3b86 fa) (J (F 0x4c55c4642741909a06a43b08c07 fa) (J (F hb fa) (J (F 0x202245801844909988a87b43b86 b3) (J (F 0x811428048c5909943a86b47c08 gv) (J (F 0x811c5204909943986b08b47 gw) g6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev fF:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
private def rootFrame : List H := [planeWire 63 357991499 357990400,planeWire 4032 36243604 36241409,planeWire 258048 671092736 671088934,planeWire 16515072 8736 24,planeWire 1056964608 8405248 8389312,planeWire 67645734912 0 31744,planeWire 1090785345 36015326 3294,planeWire 2181570690 28672 72019968,planeWire 4363141380 1180193 142672417,planeWire 8726282760 524288 286523392,planeWire 17452565520 29360384 538968320,planeWire 34905131040 1006632960 33554432]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:Ac b6 14:=bareCover (d:=1073741823) (Gm 64 0x45114444f14218c10471b10218b0842480040821890026604e036019f01f51b71119901950f19301318d00d089) rootFrame fF (by decide +kernel) (by decide +kernel) (J aD (J aI (J aL (J bD (J b1 (J cz (J c2 (J db (J dd (J df (J dh (J dj (J dl (J dm (J dq (J dt (J dv (J dx (J dA (J d0 (J d1 (J ea (J ec (J ee (J eg (J ei (J ek (J el (J eo (J eq (J es (J eu (J ew (J ey (J ez (J e2 (J e4 (J fd (J ff (J fh (J fj (J fk (J fm (J fo (J fq (J fs (J fu (J fw (J gx g6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev D6:Nat:=13192798837
lemma Pg:D6≠0/\D6≠b6:=by decide +kernel
lemma dD:u9 (Qi.map (fun p=>(D6:ℕ).testBit (6*p.1.val+p.2.val)))=D6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Gp g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(13192798837:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g7 b6 (P8 b6) (f5 A3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp fK i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f5 A3 i=0
      . exact Or.inl hx0
      . by_cases hx1:f5 A3 i=b6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (eM Ql (Nat.le_of_not_lt h))
 have hfin:f5 (T6 C.gates A3) C.output=D6:=by
  rw [← dD,f5,eS,List.map_map]
  congr 1;unfold A3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=L9 (nu2:=1) (eT D6 C.gates hF Pg.1 Pg.2 12 A3 (P8 b6) Ql gW hinv C.output hfin) hs (by rw [aW];exact hN)
 exact eE hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem iQ (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (13192798837:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.L_meta_133967_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
end
end PEqualNP.Outside.L_meta_133967_aux
open PEqualNP.Outside.L_meta_133967_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133967 : ¬ ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13192798837 (6 * i.val + j.val)) C)) := by
  rintro ⟨C, hb, hrb, hn, hs, hr⟩
  have hlb := iQ C hb hrb hn hr
  omega
