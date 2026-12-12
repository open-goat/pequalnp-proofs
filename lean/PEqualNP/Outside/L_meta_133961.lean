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
namespace PEqualNP.Outside.L_meta_133961_aux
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
def e9:ℕ:=6982329420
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

abbrev gM:=1048575
abbrev gN:=65535
abbrev gO:=17476
abbrev gQ:=31744
abbrev gR:=33825
abbrev gS:=67650
abbrev gT:=135300
abbrev gU:=270600
abbrev gZ:=869219520
abbrev ha:=861248
abbrev hb:=45243
abbrev he:=141474
abbrev hf:=0x820c32042852c63073883c9
abbrev hg:=0xfffffffffffffffffffffffff
abbrev hj:=1014750
abbrev hk:=0x89d000451440
abbrev hl:=0x410820c31441851c63473883c9
abbrev hm:=0xc32042452c63073483c9
abbrev hn:=50175934510
abbrev hp:=32220120990
abbrev hq:=16110060495
abbrev hr:=0xc31041451c63073483c9
abbrev hs:=6445072396
abbrev ht:=893358257344
abbrev hu:=0x410820c31041851c62072482c930a34b38c40d44e48f4d0
abbrev hv:=57387205525510
abbrev hw:=0x1011821c32042852c63073883c9
abbrev hy:=0x1811c22032442c530634738840944a48b4cc
abbrev hz:=0x7ffffffffffffffffffffffff
abbrev hA:=0x104145186201242283307348389
abbrev hB:=0x1011421c32042452c63073483c9
abbrev hC:=0xc21041861c53073893c8
abbrev hE:=0x821032843053863c74484c9
abbrev hF:=0x40450462812c23833c74084c9
abbrev hG:=0x1411821c32442852c63473883c9
abbrev hH:=0x1821c628a3013454094834c758b91098e9cda0fac4b08bcc
abbrev hI:=0x18324128248754558690c984a08acbb89bca
abbrev hJ:=0x18328730140548258690c98b9c9a0aac4bc8
private def unitsam:List H:=[planeWire 3 3 5,planeWire 5 12 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma am:c5 6 15 [3,5] 3:=bareMinor (Gm 64 0x84081044041) unitsam 15
private def unitsav:List H:=[planeWire 7 1023 33825,planeWire 56 1047552 67650,planeWire 73 31744 169125,planeWire 146 31 338250]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av:c5 46 511 [7,56,73,146] 5:=bareMinor (Gm 64 0x1491481471451410c90c80c70c50c1089088087085081049048047045041) unitsav 1048575
private def unitsaA:List H:=[planeWire 7 63 12483,planeWire 56 4032 49932,planeWire 73 258048 20805,planeWire 146 4032 74898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:c5 84 511 [7,56,73,146] 7:=bareMinor (Gm 64 0x189188186184182181109108106104102101089088086084082081) unitsaA 262143
private def unitsaB:List H:=[⟨15,262143,0x606030180c0603,260604,0x606030180ff9fc,0x606030180c0000,16777280,0,16777280,266241⟩,⟨240,68719214592,0x18080c06030180c,67105456128,0x18080cf9fcc180c,0x18080c00000180c,262145,0,262145,16781376⟩,⟨3840,9007130535264256,0x603030180c06030,8159407070248960,0x61cfcf180c06030,0x600000180c06030,4161,0,4161,17039360⟩,⟨4369,0x3fe0000000000000,0x2a12150a8542a15,0x3d40000000000000,0x3d412150a8542a15,318105281899029,4096,0,4096,17039425⟩,⟨8738,35115786567680,0x844442211088442,30580283801600,0x8445bd216f48442,0x844400210008442,16777281,0,16777281,266240⟩,⟨17476,8972014882652671,0x1108888442211088,6579477580611959,0x1117688442211177,0x1100088442211000,262209,0,262209,16781312⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:c5 5804 gN [15,240,3840,4369,8738,gO] 10:=seededMinor (Gm 64 0x31030f30e30c30930730530230129028f28e28c28928728228125024f24e24c2492472452422411d01cf1ce1cc1c91c71c51c21c115014f14e14c1491471451421410d00cf0ce0cc0c90c70c50c20c109008f08e08c089087085082081) [(36873,4),(37008,4),(57582,6),(47883,8),(56784,8)] unitsaB 0x3fffffffffffffff 579488166 (J (F 3257938884 am) (J (F 17668458427332 am) (J (F hl av) (J (F hm aA) (J (F hw aA) g6)))))
lemma aC:I hn 2015 10:=F 0x860ca08e4c350754b5cf6416856c974d7c480884c8d0 aB
lemma aD:O b6 (N 2015) 14 (N 2015):=N1 aC
private def unitsaE:List H:=[planeWire 3 3 5,planeWire 5 3 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aE:c5 9 15 [3,5] 3:=bareMinor (Gm 64 0xc30c2003002) unitsaE 15
private def unitsaG:List H:=[⟨7,1023,33825,990,34782,33792,64,0,64,1⟩,⟨56,31744,202950,25600,222406,196806,1,0,1,64⟩,⟨73,31775,270600,23575,285975,262400,0,0,0,65⟩,⟨146,992,608850,416,608690,608274,65,0,65,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aG:c5 267 511 [7,56,73,146] 7:=seededMinor (Gm 64 0x2082072062052030c80c70c60c50c3048047046045043008007006005003) [(325,4),(360,4)] unitsaG 1048575 2275 (J (F 2182623748 aE) (J (F 0xc1142183204 aE) g6))
private def unitsaH:List H:=[⟨15,4095,481153806343,4088,481153810424,481153806336,65,0,65,4096⟩,⟨240,16773120,3849230450744,16543744,3849246765112,3849230221368,4097,0,4097,64⟩,⟨3840,68702699520,30793843605952,61186506752,30847513919936,30786327413184,4160,0,4160,1⟩,⟨4369,68702699520,35811590443529,59961769984,35862811283977,35802849513993,4160,0,4160,1⟩,⟨8738,16773120,74922521273410,12308480,74922529117250,74922516808770,4097,0,4097,64⟩,⟨17476,4095,0x890890890890,1903,0x89089089076f,0x890890890000,65,0,65,4096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aH:c5 33060 gN [15,240,3840,4369,8738,gO] 9:=seededMinor (Gm 64 0x3cf3ce3cd3cc3cb3ca3c83c73c53c43c23c120f20e20d20c20b20a20820720520420220114f14e14d14c14b14a14814714514414214108f08e08d08c08b08a088087085084082081) [(39168,4),(41120,4),(49164,4)] unitsaH 0xffffffffffff 153957 (J (F 35264939439044 aE) (J (F 22066505200580 aE) (J (F 8868070962116 aE) g6)))
private def unitsaI:List H:=[⟨204820,0x3ffc0000000fe000,0xa080940500a2202,0x35f400000005c000,0x35f409405005c202,0x94050000202,266241,0,266241,4467856506944⟩,⟨311680,0x3fc01fff00000,0x14034280a1044c20,0xbc015ef00000,0x1400be815ef44c20,0x1400028000044c20,16777281,0,16777281,4467839995904⟩,⟨6242,4389456576512,86874801860313369,4200478015488,86878813359767833,86874612881752345,69810262080,0,69810262080,4398046511105⟩,⟨397320,4389456576512,0x18021302c0280804,0xfc00000000,0x180210fcc0280804,0x18021000c0280804,69810262080,0,69810262080,4398046511105⟩,⟨16914,0x3fc00000fe000,0x44040002108041,0x3f800000f6000,0x47f800021f6041,0x44000002100041,4398063550465,0,4398063550465,69793222720⟩,⟨534656,8588886016,0x2300806118031300,3891265536,0x23008060e7f31300,0x2300806000031300,68736258113,0,68736258113,4399120515072⟩,⟨99360,0x3ffc000000000000,0x491209424440488,0x3b6c000000000000,0x3b6d209424440488,317295612396680,1074008129,0,1074008129,4466782765056⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aI:c5 86161 gM [204820,311680,6242,397320,16914,534656,99360] 11:=seededMinor (Gm 64 0x41441341241040e40c40b40a40740640340239339038c38938638438338231331231030e30c30b3073063041d41d31d21d01ce1cc1cb1ca1c91c71c61c41c211211010e10c10a10910301401301000e00c00b00a009007006004003002) [(4169,4),(533,4),(17153,4),(524673,4),(66565,4),(549781,8),(116501,8),(1031661,10)] unitsaI 0x3fffffffffffffff 0x8638e79e79e7 (J (F 274929820417 aE) (J (F 277059998275 aE) (J (F 283503768449 aE) (J (F 282412983491 aE) (J (F 277061579777 aE) (J (F 0x90861041c20032473453814c8 aG) (J (F 0x91011062472883843c5402 aG) (J (F 0x1008408d14b18c1c620820f18a0893420074034414854ce aH) g6))))))))
lemma aJ:I 937168375 2031 11:=F 0x200c08d1061071ce21229100348f4c85135905c960a65468470b741 aI
lemma aK:O b6 (N 2031) 14 (N 2031):=N1 aJ
lemma aL:I gZ 2039 10:=F 0x1831c72cf30234640a44e4844c858c5d060164570974d aB
lemma aM:O b6 (N 2039) 14 (N 2039):=N1 aL
lemma a0:I gZ 2043 10:=F 0x18a1c22862ce30c30440845048b4c35875cf60964170574d aB
lemma a1:O b6 (N 2043) 14 (N 2043):=N1 a0
lemma a2:I gZ 2045 10:=F 0x1841cc28829030234a40644e4834cb5875cf60164970574d aB
lemma a3:O b6 (N 2045) 14 (N 2045):=N1 a2
lemma a4:I hn 2046 10:=F 0x4c0840881504ca5025465ce6496816c574d7cb8038478cf aB
lemma bi:O b6 (N 2046) 14 (N 2046):=N1 a4
private def unitsbD:List H:=[planeWire 15 4095 3272356035,planeWire 240 16773120 13089424140,planeWire 3840 68702699520 52357696560,planeWire 273 1057222656 1090785345,planeWire 546 67645734975 4363141380,planeWire 1092 16519104 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bD:c5 854 4095 [15,240,3840,273,546,1092] 6:=bareMinor (Gm 64 0x24c24b24824624424120c20b20820620420118c18b18818618418110c10b10810610410108c08b08808608408104c04b048046044041) unitsbD 68719476735
private def unitsb0:List H:=[planeWire 3 3 5,planeWire 5 12 5,planeWire 10 3 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b0:c5 6 15 [3,5,10] 3:=bareMinor (Gm 64 0x84081044041) unitsb0 15
private def unitsb1:List H:=[planeWire 7 1023 33825,planeWire 56 31744 202950,planeWire 73 1015808 101475,planeWire 146 31775 270600,planeWire 292 992 676500]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b1:c5 86 511 [7,56,73,146,292] 6:=bareMinor (Gm 64 0x189188186184181109108106104101089088086084081049048046044041) unitsb1 1048575
private def unitsb2:List H:=[⟨305,2080895,3246589452,1884275,3248277107,3246392832,4160,0,4160,1090781185⟩,⟨1666,266354560,25972715616,65015680,25836392416,25771376736,262145,0,262145,1090523200⟩,⟨2208,34091302912,10821964840,23353884672,23438431272,84546600,0,0,0,1090785345⟩,⟨67,16383,4328785936,14319,4328798191,4328783872,266240,0,266240,1090519105⟩,⟨1044,266338304,1352745605,255852544,1598112389,1342259845,1074004033,0,1074004033,16781312⟩,⟨776,2080768,17856241986,999424,17856160066,17855160642,16781377,0,16781377,1074003968⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b2:c5 3331 4095 [305,1666,2208,67,1044,776] 8:=seededMinor (Gm 64 0x2ca2c82c72c62c52c42c328a28828728628528428320a20820720620520420304a04804704604504404300a008007006005004003) [(2145,4),(2242,4),(3204,4),(2344,4),(3319,7),(3051,7)] unitsb2 34359738367 35996715300 (J (F 142826029763 b0) (J (F 6511399619 b0) (J (F 9078506529475 b0) (J (F 5387592387 b0) (J (F 0x50890060041881812832c7 b1) (J (F 0x20050c91411881841832462c7 b1) g6))))))
private def unitsb3:List H:=[⟨31,524287,0x8030c00c18c0c3,474940,0x8030c00c1f3f3c,0x8030c00c180000,68719738880,0,68719738880,1090523201⟩,⟨992,274877382656,0x300030c10210100,223067242496,0x3000333efd90100,0x300030000010100,1073745920,0,1073745920,68736516161⟩,⟨31744,0x7fffc000000000,0x410c40060c00204,0x6f3bc000000000,0x46f3bc060c00204,0x400000060c00204,16777280,0,16777280,69793484801⟩,⟨33825,0x3f80000000000000,0x580514424494245,0x3a00000000000000,0x3a00514424494245,89353108406853,1,0,1,69810262080⟩,⟨67650,0xfc003f80000,0x80128908912848a,7971508060160,0x80127508aea848a,0x80120108802848a,68719476736,0,68719476736,1090785345⟩,⟨135300,0xff0000000003f,0x1222020910200910,0xdf0000000002f,0x122df2091020092f,0x1220020910200900,1073741824,0,1073741824,68736520257⟩,⟨270600,17112776640,0x2014840240801000,7449096128,0x20148401bc802fc0,0x2014840000800000,16777216,0,16777216,69793484865⟩,⟨541200,0x70003c0007c000,0x48002002042020,0x30001c0003c000,0x38001c0203e020,0x8000002002020,266305,0,266305,69809995776⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma b3:c5 56156 gM [31,992,gQ,gR,gS,gT,gU,541200] 11:=seededMinor (Gm 64 0x3d33d23d13cb3c83c63c139439238e31431331231130e30b3023012d12ce2c82c62c22c125425124824621321221120e20b20820220119419118e18b1881821811141111061021010d40d30d20d10cb0c80c20c109409209108b082081) [(473550,7),(492015,9),(506895,9),(507360,9),(754423,9),(912411,9),(980896,9)] unitsb3 0x3fffffffffffffff 2373548910756 (J (F 0x410850c91821c60ca2c330734b40444848c bD) (J (F 0x60450890c10c818b0ca0823cc403444487 b2) (J (F 0x60450810c92882cb30234a3cc403447484 b2) (J (F 0x1811c52882c230b34a3cc407443484 b2) (J (F 0x604508904104818b04a3cc4034444c7 b2) (J (F 0x60450c90412882cb34a3823cc4034844c7 b2) (J (F 0x1c524128830b34a3823cc4434844c7 b2) g6)))))))
lemma b4:I 50176122926 2047 11:=F 0x870cc15134538a3cf45444350854d5d26416866cb7507c480984e8d3 b3
lemma cx:O b6 (N 2047) 14 (N 2047):=N1 b4
lemma cy:I hp 3039 10:=F 0x860ca10e1c12050c928d4c350754b58f7c480884c890 aB
lemma cz:O b6 (N 3039) 14 (N 3039):=N1 cy
lemma cF:I gZ 3055 10:=F 0x1831c22842c130734640844548b4ca58c5c960f64e71074d aB
lemma c0:O b6 (N 3055) 14 (N 3055):=N1 cF
lemma c1:I hp 3063 10:=F 0x8a0c610e1c108528d4c450c5485907c380b84788f aB
lemma c2:O b6 (N 3063) 14 (N 3063):=N1 c1
private def unitsc3:List H:=[planeWire 7 15 85,planeWire 9 48 85,planeWire 18 3 170]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3:c5 46 63 [7,9,18] 4:=bareMinor (Gm 64 0x1451410c50c1085081045041) unitsc3 255
private def unitsda:List H:=[planeWire 7 255 69905,planeWire 56 3840 419430,planeWire 73 65280 69905,planeWire 146 15 699050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma da:c5 334 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082062052011881861851810c80c60c50c1088086085081048046045041) unitsda 1048575
private def unitsdb:List H:=[planeWire 7 63 37449,planeWire 56 4032 74898,planeWire 73 29120 37449,planeWire 146 3591 149796]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma db:c5 350 511 [7,56,73,146] 7:=bareMinor (Gm 64 0x2082062011881861811081061010c80c60c1088086081048046041) unitsdb 262143
private def unitsdc:List H:=[⟨15,4095,3272356035,3900,3272359740,3272355840,1,0,1,64⟩,⟨240,16773120,13089424140,13578240,13099807500,13086229260,0,0,0,65⟩,⟨273,1057222656,1090785345,1040441344,2114445377,1074004033,1,0,1,64⟩,⟨546,16515072,19634136210,11796480,19641214098,19629417618,64,0,64,1⟩,⟨1092,63,39268272420,27,39268272411,39268272384,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dc:c5 2364 4095 [15,240,273,546,1092] 8:=seededMinor (Gm 64 0x2cb2ca2c82c72c22c120b20a20820720220114b14a14814714214110b10a1081071021010cb0ca0c80c70c20c108b08a088087082081) [(2720,4),(3549,7)] unitsdc 68719476735 2148 (J (F 22066504151748 aE) (J (F 0x820c31041851c62072882c9 da) g6))
private def unitsdd:List H:=[⟨15,4095,3272356035,3900,3272359740,3272355840,1,0,1,64⟩,⟨240,16773120,13089424140,13578240,13099807500,13086229260,64,0,64,1⟩,⟨273,1056964608,5453926725,973078528,6343119173,5370040645,0,0,0,65⟩,⟨546,258048,19634136210,184320,19634246802,19634062482,64,0,64,1⟩,⟨1092,63,43631413800,23,43631413783,43631413760,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dd:c5 2476 4095 [15,240,273,546,1092] 8:=seededMinor (Gm 64 0x2cb2ca2c72c52c22c120b20a2072052022011cb1ca1c71c51c21c114b14a1471451421410cb0ca0c70c50c20c108b08a087085082081) [(2992,5),(3341,5)] unitsdd 68719476735 2275 (J (F 0x1011421c32042452c6 c3) (J (F 0x820c32042852c6 c3) g6))
private def unitsde:List H:=[⟨2400,70366596694016,0x505050a0a0c1414,64826088882176,0x5053af58a0c1414,0x50500000a0c1414,262209,0,262209,1090523136⟩,⟨17420,2147418112,0x2222224444408888,1002373120,0x222222443bbf8888,0x2222224400008888,16781313,0,16781313,1074004032⟩,⟨40977,0x3fc00000000000ff,0x10505020a0a14141,0x2f800000000000be,0x2f905020a0a141be,4591700691468544,1073741824,0,1073741824,17043521⟩,⟨51202,0x3fc000000000ff00,0x2424244848489090,0x1bc0000000006f00,0x1be4244848486f90,0x24244848480090,1,0,1,1090785344⟩,⟨4361,2139095295,0x909091212142424,1837105371,0x90909126d9424db,0x909091200142400,4160,0,4160,1090781185⟩,⟨1200,547608330240,0x2c2c28585830b0b,523986010112,0x2c2c2fa05830b0b,0x2c2c28005830b0b,262209,0,262209,1090523136⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma de:c5 33391 gN [2400,17420,40977,51202,4361,1200] 10:=seededMinor (Gm 64 0x3cf3ce3cd3cc3cb3c93c83c524f24e24d24c24b24924824518f18e18d18c18b18918814f14e14d14c14b1491481450cf0ce0cd0cc0cb0c90c80c508f08e08d08c08908808504f04e04d04c04b04904804500f00e00d00c00b009008005) [(12801,4),(57862,5),(43762,7),(61967,8),(48115,9),(24558,9)] unitsde 0x3fffffffffffffff 35996186982 (J (F 9733944130 aE) (J (F 0x430442463453813c2 c3) (J (F 0x471421432492c13463c4 da) (J (F 0x50470c22493083463813c4 db) (J (F 0x60491070031041cb24c24130a3483c5 dc) (J (F 0x490880c60c318418b24c24130a385 dd) g6))))))
lemma df:I 6125015 3067 10:=F 0x504b08600819000f20c30e30300740a4814c450958d de
lemma dg:O b6 (N 3067) 14 (N 3067):=N1 df
lemma dh:I 1056444350 3069 11:=F 0x4e0910c50c31521d420b2012c451054f5895d364c6866c270774d aI
lemma di:O b6 (N 3069) 14 (N 3069):=N1 dh
lemma dj:I hp 3070 10:=F 0x4c08408811008908124528d4ca50254658e7cb80384788f aB
lemma dk:O b6 (N 3070) 14 (N 3070):=N1 dj
private def unitsdl:List H:=[⟨1666,67645734975,26178848280,41875931175,42284975655,409044480,0,0,0,1⟩,⟨29,262080,3272356035,249600,3272593155,3272343555,0,0,0,1⟩,⟨552,16773120,17452565520,12513280,17460818960,17448305680,0,0,0,1⟩,⟨259,1056964671,1090785345,1040187454,2114195582,1074008128,0,0,0,1⟩,⟨1092,67645738944,4363141380,63350771392,63418945220,68173828,1,0,1,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dl:c5 1326 4095 [1666,29,552,259,1092] 8:=seededMinor (Gm 64 0x28c28a28828728528120c20a20820720520114c14a1481471451410cc0ca0c80c70c50c108c08a08808708508104c04a048047045041) [(3003,6)] unitsdl 68719476735 34 (J (F 0x50440081430072062412c9 av) g6)
private def unitsdm:List H:=[planeWire 7 63 73,planeWire 9 7 146,planeWire 18 0 365]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dm:c5 37 63 [7,9,18] 3:=bareMinor (Gm 64 0x145144142085084082005004002) unitsdm 511
private def unitsdn:List H:=[⟨432,1057226688,8726282760,922975680,9515007432,8592031752,65,0,65,4096⟩,⟨2122,16515135,39268272420,7077915,39265913115,39258835200,4096,0,4096,65⟩,⟨1154,1056964671,17452565520,788529199,17972659247,17184130048,4160,0,4160,1⟩,⟨321,16515072,9817068105,14155776,9828864585,9814708809,1,0,1,4160⟩,⟨2068,4032,37086701730,1856,37086701410,37086699554,65,0,65,4096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dn:c5 754 4095 [432,2122,1154,321,2068] 8:=seededMinor (Gm 64 0x24c24b2492442432411cc1cb1c91c41c31c118c18b18918418318114c14b14914414314110c10b10910410310104c04b049044043041) [(1546,4),(585,4),(821,4)] unitsdn 68719476735 149796 (J (F 4470023144067 aE) (J (F 209414787652 aE) (J (F 0x5084143202246 dm) g6)))
private def unitsdp:List H:=[⟨7,255,69905,238,70126,69888,1,0,1,64⟩,⟨56,3840,419430,2304,420198,417894,64,0,64,1⟩,⟨73,61455,139810,53261,184877,131616,64,0,64,1⟩,⟨146,983040,349525,655360,677205,21845,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dp:c5 229 511 [7,56,73,146] 7:=seededMinor (Gm 64 0x1c91c51c41c2189185184182149145144142089085084082009005004002) [(360,4),(390,4)] unitsdp 1048575 2275 (J (F 0xc1142183204 am) (J (F 4468948873732 am) g6))
abbrev dr:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1108237910536,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dq:O b6 (N 3071) 14 (N 3071):=x6 3071 6 14 dr (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=8726282760 then 1108237910536 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(481041396928,ha,8),(916981284886,624918265860,8),(893358966166,893353722884,8),(755919835157,206158774276,8),(1855425873757,1168231105612,8),(1305676611609,68721836040,7),(2817498762496,2748779152384,7),(2406003970048,137975889920,7),(2543459503232,275414778880,7),(2817498549556,2199023256580,7)]) (by decide +kernel) (J (F 0x1821c128930a34440648b4c358790c948985 dl) (J (F 0x4c0854c75095817c280888b90a9849c6 dn) (J (F 0x8610a1c12052894c350758b90c9849c8 dd) (J (F 0x208610a30138540948350758b90c9449c8 dc) (J (F 0x70860c50c800320224128490c94b9caa09 dc) (J (F 0x5006482541583909948a07 aG) (J (F 0x2042862c53814034429099c7a48 dp) (J (F 0x301403442604706745909947a48 aA) (J (F 0x1c12832c2644706745909987a48 aA) (J (F 0x850860842022832c19099c8a47 aA) g6)))))))))))
private def unitsds:List H:=[planeWire 15 16383 811647363,planeWire 240 2080768 7575375388,planeWire 273 266338431 1082196484,planeWire 546 34091302912 2434942089,planeWire 1092 2097024 8657571872]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ds:c5 837 4095 [15,240,273,546,1092] 7:=bareMinor (Gm 64 0x24c24b24824624524424220c20b20820620520420218c18b18818618518418208c08b08808608508408200c00b008006005004002) unitsds 34359738367
private def unitsdt:List H:=[⟨15,8388607,0x80808080808101,8355582,0x80808080ff7efe,0x80808080800000,1,0,1,64⟩,⟨240,0x7fffff800000,72340172838076930,0x7efefe800000,72478702671299074,72339069014704642,1,0,1,64⟩,⟨3840,0x7f800000000000,0x60e0e0e0e0e0c1c,0x71800000000000,0x6718e0e0e0e0c1c,0x6000e0e0e0e0c1c,64,0,64,1⟩,⟨4369,0x3f8000007f8000ff,0x202020202020404,0x3d8000007d8000fb,0x3d8202027d8204fb,565157566743552,64,0,64,1⟩,⟨8738,547608330240,0x894949494949929,459561500672,0x89494eb14949929,0x894948014949929,1,0,1,64⟩,⟨17476,32512,0x1529292929292252,23808,0x1529292929295d52,0x1529292929290052,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dt:c5 6333 gN [15,240,3840,4369,8738,gO] 8:=seededMinor (Gm 64 0x31030f30e30b3093073022d02cf2ce2cb2ca2c92c72c21d01cf1ce1cb1ca1c91c71c215014f14e14b14a14914714211010f10e10b10a1091071020d00cf0ce0cb0ca0c90c70c209008f08e08a08908708201000f00e00b00a009007002) [(39168,4),(57582,6)] unitsdt 0x3fffffffffffffff 2212 (J (F 35264939439044 am) (J (F hl av) g6))
private def unitsdu:List H:=[⟨31,4194303,0x20803186040c063,4145052,0x2080318607f3f9c,0x208031860400000,4398046777408,0,4398046777408,69809995777⟩,⟨992,34355544064,0xc3084218383038c,27854372864,0xc3084267c43038c,0xc3084200003038c,1073741825,0,1073741825,4466783031360⟩,⟨31744,0x7ff800000000,0x10c338420c1c0c10,78855599554560,0x10c347ba0c1c0c10,0x10c300020c1c0c10,16777217,0,16777217,4467839995968⟩,⟨33825,0x780f80000001f,0x400802000810084,0x700d80000001b,0x40700d80081009b,0x400000000810080,1090781185,0,1090781185,4466765992000⟩,⟨67650,0x1f800001fc03fe0,0x41080000040000,0x1b800001fc03fe0,0x1b908001fc43fe0,290271069995008,1090523137,0,1090523137,4466766250048⟩,⟨135300,0x3e00000000000000,0x2981548a5484539,0x3c00000000000000,0x3c981548a5484539,0x981548a5484539,4398046511168,0,4398046511168,69810262017⟩,⟨270600,0x7f07e0000000,72130798802735170,67085778550784,72125298560241730,72058212781690946,68719476801,0,68719476801,4399137296384⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma du:c5 238931 gM [31,992,gQ,gR,gS,gT,gU] 11:=seededMinor (Gm 64 0x45444f44a44644341340d40c40a4084033d43cf3cc3c635334f34d34c34834434329328d28628428321320f20a20820420319318f18d18a18818618311410f10d10c10a10610410305405304f04d04a04804604404300d008006004003) [(655380,4),(642656,6),(980896,8),(1014720,8),(918428,8),(946204,8),(777975,9),(913248,9)] unitsdu 0x3fffffffffffffff 0x8a28e38e3967 (J (F 8869145490628 am) (J (F 0x1411842472822c53883c34064c9 av) (J (F 0x1451c62072482813023433843c944a48b4cc ds) (J (F hy ds) (J (F 0x810c21031c42052464474884c9 aA) (J (F 0x810c21033043453864474884c9 aA) (J (F 0x4508904d1421861ca1ce2832c72cb3c440844c4d0 dt) (J (F 0x14a18220b1482042c13433853c64094874cc dl) g6))))))))
lemma dv:I 28998219483 3551 11:=F 0x80430d210d18900425328e10628140b2474c255158c78a7c585488f du
lemma dw:O b6 (N 3551) 14 (N 3551):=N1 dv
lemma dx:I 971480640 3567 10:=F 0x18a18c1893023c44034414865485875c560e6d070f74d aB
lemma dy:O b6 (N 3567) 14 (N 3567):=N1 dx
lemma dz:I hq 3575 10:=F 0xc04f0900c21861cb2052484874c350e54a7897c480184d de
lemma dA:O b6 (N 3575) 14 (N 3575):=N1 dz
lemma dO:I 31146235712 3579 10:=F 0x18124d28424e3873ca40349050c54258f78580684888b de
lemma d0:O b6 (N 3579) 14 (N 3579):=N1 dO
private def unitsd1:List H:=[⟨15,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,0xc0300c0300000,1,0,1,4160⟩,⟨240,1072693248,0x701c0701c0701c,1043333120,0x701c073e30701c,0x701c070000701c,64,0,64,4097⟩,⟨3840,0xffc0000000,0x380e0380e0380e0,857919717376,0x380e0c7ce0380e0,0x380e0000e0380e0,4096,0,4096,65⟩,⟨4369,0x3ff00000003ff,0x90240902409024,0x3db00000003db,0x93db09024093db,0x90000902409000,64,0,64,4097⟩,⟨8738,0xffc000000000000,82271036008113225,0xed8000000000000,0xed8491244912449,80342808601673,1,0,1,4160⟩,⟨17476,0xffc0000000,0x449124491244912,804232626176,0x44912bb51244912,0x449120011244912,4096,0,4096,65⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma d1:c5 13449 gN [15,240,3840,4369,8738,gO] 10:=seededMinor (Gm 64 0x35034f34c34a34934734634534334231030f30c30a30930730630530330229028f28c28a2892872862852832821d01cf1cc1ca1c91c71c61c51c31c20d00cf0cc0ca0c90c70c60c50c30c201000f00c00a009007006005003002) [(56784,8),(60942,8),(hb,8)] unitsd1 0xfffffffffffffff he (J (F hw aA) (J (F 0x410820c32442852c63473883c9 aA) (J (F hr dp) g6)))
lemma d2:I 956538489 3581 10:=F 0x60c800700e25028d2cf28224440144360a6cc70974b d1
lemma d3:O b6 (N 3581) 14 (N 3581):=N1 d2
private def unitsea:List H:=[planeWire 15 16383 811647363,planeWire 240 2080768 7575375388,planeWire 273 266338304 1352745605,planeWire 546 2080768 9198670114,planeWire 1092 127 19479536712]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ea:c5 2348 4095 [15,240,273,546,1092] 7:=bareMinor (Gm 64 0x2cb2ca2c82c72c52c22c120b20a20820720520220114b14a1481471451421410cb0ca0c80c70c50c20c108b08a088087085082081) unitsea 34359738367
private def unitseb:List H:=[⟨856128,0x3fff000003e00000,0x3088810022522848,0xf77000001a00000,0xf77810021b22848,0x810020122848,4161,0,4161,4467856769024⟩,⟨35458,0xfe00fc000000,0xa050c0a14200502,0xf200e8000000,0xa05f20ae8200502,0xa05000a00200502,1074003969,0,1074003969,4466782769216⟩,⟨132152,2097024,0x4424094090982a4,1473792,0x442409409167d24,0x442409409000024,4398063292480,0,4398063292480,69793480705⟩,⟨4118,2080895,0x120900022442080a,1949813,0x12090002245dc875,0x1209000224400800,4398046515265,0,4398046515265,69810257920⟩,⟨533000,0x3f00000000003f80,0x810142840801110,0x3700000000002e80,0x3710142840802e90,4525762740748304,68719743040,0,68719743040,4399137030145⟩,⟨82080,0xff0000fc000000,0x422204488048080,0xdd000074000000,0x4dd204474048080,0x400204400048080,1090523137,0,1090523137,4466766250048⟩,⟨425985,0xfe0000000000,0x21c0c38103186061,65970697666560,0x21c03d8103186061,0x21c0018103186061,69793480769,0,69793480769,4398063292416⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eb:c5 623068 gM [856128,35458,132152,4118,533000,82080,425985] 11:=seededMinor (Gm 64 0x4d34cd4ca4c64c24c141341240f40e40d40c4064023d33d23cf3ce3cc3ca3c121321220f20e20b20a2062022011cf1ce1cd1cc1c61c219319218e18d18c11311210f10d10b1061010d30ce0cd0cc0cb0ca0c609309208e08d08b082081) [(9480,4),(18816,4),(35073,4),(87412,7),(834375,8),(537948,8),(89590,9),(912321,9)] unitseb 0x3fffffffffffffff 0x8a28e39279e7 (J (F 0xc1204282343 aE) (J (F 30863704990595 aE) (J (F 214818366401 aE) (J (F 0x87104145286301388402 da) (J (F 0xa04508918408c00708830134b3c64824c3 ea) (J (F 0x870c52863013484c2 db) (J (F 0x841031471491c61cc1ca301388405 dc) (J (F 0x1861c220a20c20434338b3c74084894c5 dn) g6))))))))
lemma ec:I 33294125023 3582 11:=F 0xf04e0c910118818a0c218c29049150d5475937867c480584b892 eb
lemma ed:O b6 (N 3582) 14 (N 3582):=N1 ec
abbrev ef:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,554118955268,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ee:O b6 (N 3583) 14 (N 3583):=x6 3583 6 14 ef (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=4363141380 then 554118955268 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(1305676715584,2458688,8),(1855425992512,68719592512,8),(492847497931,483183820872,8),(769876296512,622772617280,8),(492847542976,208305954880,8),(1855425873757,1168231105612,8),(1443115827226,1374392156168,7),(2405869551657,137975824392,7),(1471026298906,1101659111432,7),(3367254363704,2199023256584,7)]) (by decide +kernel) (J (F 0x18b24724330a3c640448254958190c948a05 dl) (J (F 0x20c2442823093853c640890a9419c3a0b dn) (J (F 0x450c91831c724b7827c684a90c944988 dd) (J (F 0x18620248550154978780384b90c9489c4 dc) (J (F 0x1831c724b3013453c97827c684a90c944988 dc) (J (F 0x210118620724828590c94a9cba09 dc) (J (F 0x440464c1543582909987a08 dp) (J (F 0xc31426046c6745909947a48 aA) (J (F 0xc31017c5846884909988a07 aA) (J (F 0xc31021412462852c4909a08a47 aA) g6)))))))))))
lemma eg:I 66537656128 3807 11:=F 0x18520324e2912d248f5095485905d36026876cc70674d78a80185488b8c4 aI
lemma eh:O b6 (N 3807) 14 (N 3807):=N1 eg
lemma ei:I hn 3823 10:=F 0x841414ca50c54b5c964e6906cf74d7c68088478c5 aB
lemma ej:O b6 (N 3823) 14 (N 3823):=N1 ei
lemma ek:I 664694823 3831 10:=F 0x604508800730234138444348e4cd5105cf60a64968c74b d1
lemma el:O b6 (N 3831) 14 (N 3831):=N1 ek
private def unitsem:List H:=[planeWire 7 255 69905,planeWire 56 3840 419430,planeWire 73 61440 209715,planeWire 146 3855 559240]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma em:c5 342 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x208206204201188186184181108106104101088086084081048046044041) unitsem 1048575
private def unitsen:List H:=[planeWire 7 255 69905,planeWire 56 65280 139810,planeWire 73 3855 279620,planeWire 146 61440 629145]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma en:c5 285 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082072062021081071061020c80c70c60c2088087086082008007006002) unitsen 1048575
private def unitseo:List H:=[⟨40965,0x3fc000000000ff,0x20606040c0c18181,8866461766385790,0x205fa040c0c1817e,0x20402040c0c18100,1073745985,0,1073745985,68736516096⟩,⟨18498,0x3fc000007f800000,0x888889111122222,0x374000006e800000,0x374888916e922222,0x8889100122222,17039425,0,17039425,69793222656⟩,⟨5648,70366596694016,0x1111112222204444,51528870133760,0x11112edda2204444,0x1111000022204444,68719476736,0,68719476736,1090785345⟩,⟨34840,65280,0x292929125250a4a4,23296,0x2929291252505ba4,0x29292912525000a4,1090519105,0,1090519105,68719742976⟩,⟨17025,0x3fc0003f80000000,0x242424484850909,0x3d80003b00000000,0x3d82427b04850909,635792674588937,262208,0,262208,69809999873⟩,⟨1286,70093866270975,0x4848489090a1212,65146063945965,0x484bb49090a12ed,0x4848009090a1200,4097,0,4097,69810257984⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eo:c5 26220 gN [40965,18498,5648,34840,17025,1286] 10:=seededMinor (Gm 64 0x39038d38c38938838538238135034d34c34934834534234129028d28c28928828528228124d24c24924824524224119018d18c18918818518218115014d14c1491481421410d00cd0cc0c90c80c50c20c109008d08c089088085082081) [(4768,4),(5408,4),(23288,7),(46396,7),(14245,7),(22498,7),(59887,9)] unitseo 0x3fffffffffffffff 2305920219558 (J (F 22272679351042 aE) (J (F 22273753355010 aE) (J (F 0xc71041491032452c1306382 em) (J (F 0x820c71041491482853063433c1 em) (J (F 0x2081149147245284306343 en) (J (F 0x1491831c7148244285306381 en) (J (F 0x20070c914c00800a0cb1453443863c1 dd) g6)))))))
lemma ep:I 6125015 3835 10:=F 0x505008400c18a1c120828f28640748b4c3509582 eo
lemma eq:O b6 (N 3835) 14 (N 3835):=N1 ep
lemma er:I 889412981 3837 10:=F 0x608800700e21028d2cf2822c440144360a68c70974b d1
lemma es:O b6 (N 3837) 14 (N 3837):=N1 er
lemma et:I 937168375 3838 11:=F 0xa05408110b1441851ce2031912d248f0485095905d360264c68770674d aI
lemma eu:O b6 (N 3838) 14 (N 3838):=N1 et
abbrev ew:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,277059477634,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ev:O b6 (N 3839) 14 (N 3839):=x6 3839 6 14 ew (fun w:Nat=>if w=1090785345 then 138529738817 else if w=2181570690 then 277059477634 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(908389253134,hs,8),(1443114780054,1443109536772,8),(1466737100160,1174674080768,8),(1305675564352,68719739968,7),(481036365831,412316884996,7),(481036337607,274877907012,7),(1748051691264,554050782208,7),(1305670145344,206158513216,7),(1443114778646,1099512152068,7)]) (by decide +kernel) (J (F 0x4a0864cb5075437c280984190c9889c5 dl) (J (F 0x410891c208a2864c350b58790c984a08 dd) (J (F 0x1c720b2034c650a5827c580988190c988a04 dc) (J (F 0x181203282484506585909947a08 aG) (J (F 0x5044086302341383909948987 dp) (J (F 0x21851c4206909948987 aA) (J (F 0x2062442858038418829099c7a08 aA) (J (F 0x184206285301383402909947a08 db) (J (F 0x1014c5506584909988a07 aA) g6))))))))))
lemma ex:I 33294125023 3935 11:=F 0x604b08509218818c2022104914c750d55459378f7c980384e881 eb
lemma ey:O b6 (N 3935) 14 (N 3935):=N1 ex
lemma ez:I gZ 3951 10:=F 0x18a1cc1c93023444034414864c85875c560e65070f74d aB
lemma e0:O b6 (N 3951) 14 (N 3951):=N1 ez
lemma e1:I hq 3959 10:=F 0x904d08118608524b4874ca50e54378c7c281084f de
lemma e2:O b6 (N 3959) 14 (N 3959):=N1 e1
lemma e3:I 6125015 3963 10:=F 0x504808600b18104d18404e04a3874034904c250c58f de
lemma e4:O b6 (N 3963) 14 (N 3963):=N1 e3
lemma fa:I 55616683200 3965 10:=F 0x18e1d028d2cf28218440144360a64c70974b7867c88858c7 d1
lemma fb:O b6 (N 3965) 14 (N 3965):=N1 fa
lemma fc:I 28998219483 3966 11:=F 0xa0540c50cf1891d300428e30629028140b1c705154258c7887d284388d du
lemma fd:O b6 (N 3966) 14 (N 3966):=N1 fc
abbrev ff:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,138529738817,279241048324,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fe:O b6 (N 3967) 14 (N 3967):=x6 3967 6 14 ff (fun w:Nat=>if w=1090785345 then 138529738817 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(1305675117760,ha,8),(1580548060608,68719567936,8),(767725404875,758061727816,8),(481038172615,343598170180,8),(755914289867,206158471240,8),(1466737098752,1380832509952,7),(2405769031680,137975832576,7),(1305675039936,1168231892032,7),(1443114778646,1099512152068,7),(3367267470464,2199023780864,7)]) (by decide +kernel) (J (F 0x18b1c71c330a3464044824c958190c948a05 dl) (J (F 0x1c420c28230934638540890a941983a0b dn) (J (F 0x200a0c61831cb0077817c984590c9449c8 dd) (J (F 0x704b0061ca2024854c950190c948984 dc) (J (F 0x200a0c61831cb0073013493c590c9449c8 dc) (J (F 0x4c65045857c3801882909987a08 dp) (J (F 0x301343442604646745909947a48 aA) (J (F 0x1851c62844824c3581909948a07 db) (J (F 0x460850844c3502581909988a07 aA) (J (F 0x1c62852c44c35825c1909a08a47 aA) g6)))))))))))
lemma fg:I 42540468672 3999 10:=F 0x1881852062c74844c15025c360c64968a74b7907cd80e8cf d1
lemma fh:O b6 (N 3999) 14 (N 3999):=N1 fg
lemma fi:I gZ 4015 10:=F 0x1841c22832c130c34a40b4494884c65875c561064e70f74d aB
lemma fj:O b6 (N 4015) 14 (N 4015):=N1 fi
lemma fk:I hq 4023 10:=F 0x804108a0cf18405020508c4864ce50d5477897c380b842 eo
lemma fl:O b6 (N 4023) 14 (N 4023):=N1 fk
lemma fm:I 664697280 4027 10:=F 0x1881852062c731034d38e44f4844c15025c360c64968a74b d1
lemma fn:O b6 (N 4027) 14 (N 4027):=N1 fm
lemma fo:I 51254397935 4029 11:=F 0x304e0050d11521811d420a20b2c460764c6826c674d7897c880f8508d3 aI
lemma fp:O b6 (N 4029) 14 (N 4029):=N1 fo
lemma fq:I 766774125 4030 10:=F 0x1008e0cd14f1882062452c74845025415c360c68a6c974b d1
lemma fr:O b6 (N 4030) 14 (N 4030):=N1 fq
abbrev ft:W Nat:=[63,4032,258048,16515072,1056964608,67645734912,139620524162,279241048324,558482096648,1116964193296,2233928386592]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fs:O b6 (N 4031) 14 (N 4031):=x6 4031 6 14 ft (fun w:Nat=>if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else if w=34905131040 then 2233928386592 else w) (v7 (L:=[(1305675117760,ha,8),(767725449227,620622815240,8),(767725404875,758061727816,8),(1717987020825,68719575048,7),(481038172608,412317646912,7),(1443114517824,1374389797952,7),(481036337607,137438953540,7),(1443114516501,1099511889924,7),(1717993574400,1168233562112,7)]) (by decide +kernel) (J (F 0x1861ca28430734b4034894c258190c948a05 dl) (J (F 0x304c0c530b3423c87817c784990a9449c6 dn) (J (F 0xa0c61891c11c578b7c384790c9449c8 dd) (J (F 0x63033c14029099c7a08 aG) (J (F 0x1861c42054834c1502909947988 dp) (J (F 0x183202281486505584909988a07 dp) (J (F 0x60440851831c1202909947988 aA) (J (F 0x6085084483502581909988a07 aA) (J (F 0x3063c54044835425819099c8a07 db) g6))))))))))
abbrev fv:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fu:O b6 (N 4063) 14 (N 4063):=x6 4063 6 14 fv (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else w) (v7 (L:=[(1320706113550,hs,8),(920196847168,618475390016,8),(492847497931,483183820872,8),(494994981709,347892351052,8),(911606879296,68719543360,7),(1449553035648,1380832509952,7),(2411724800006,2342904659972,7),(1464589092096,1103806596096,7),(2442259333154,140123308032,7)]) (by decide +kernel) (J (F 0x4a0820cb4c45015437c680984790c948a05 dl) (J (F 0x24c2823093c540878184388b90a9849c6 dn) (J (F 0x20c31861c524778a7c984b90c944988 dd) (J (F 0x70850c600320124278b80984a90c948984 dc) (J (F 0x1822813054047888879099839c6 aG) (J (F 0x1c42054c15027c7808909986a03 dp) (J (F 0x816456847c8807909943a46 dp) (J (F 0x204285501582807888909986a03 aA) (J (F 0x411426447457c78c8909943a46 aA) g6))))))))))
private def unitsfw:List H:=[⟨15,16777215,0x40408081010101,16711422,0x40408081fefefe,0x40408081000000,262208,0,262208,1090523137⟩,⟨240,549739036672,0x181810306060606,536753471488,0x181817cf9060606,0x181810000060606,1073745920,0,1073745920,17039425⟩,⟨3840,0x3fff8000000000,0x606060c18181818,0x39f98000000000,0x639f98c18181818,0x600000c18181818,16777217,0,16777217,1074008128⟩,⟨4369,0x3fc0000000000000,0x2c2c3858b0b0b0b,0x3d00000000000000,0x3d02c3858b0b0b0b,777928284244747,0,0,0,1090785345⟩,⟨8738,69821119070463,0x808081020202020,61024489177311,0x80837905f2020df,0x808001000202000,1090519040,0,1090519040,266305⟩,⟨17476,0x3fc0000000ff00,0x1111102244444444,0x2ec0000000bb00,0x112ed0224444bb44,0x1100102244440044,266240,0,266240,1090519105⟩,⟨34952,547625041920,0x2424244810909090,238377959424,0x24242437906f9090,0x2424240010009090,65,0,65,1090785280⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fw:c5 5806 gN [15,240,3840,4369,8738,gO,34952] 9:=seededMinor (Gm 64 0x31030f30e30c30930730530129028f28e28c28928728528125024f24e24c2492452411d01cf1ce1cc1c91c71c51c114f14e14c1491471451410d00cf0ce0cc0c90c70c50c109008f08e08c08908708508105004f04e04c049047045041) [(28791,7),(30576,7),(47883,7),(48048,7),(53469,7),(56589,7)] unitsfw 0x3fffffffffffffff 37086701730 (J (F 0x104145186307348389 b1) (J (F hA b1) (J (F hm b1) (J (F hB b1) (J (F hC b1) (J (F hf b1) g6))))))
private def unitsfx:List H:=[⟨15,262143,0x603018180c0603,260604,0x603018180ff9fc,0x603018180c0000,1074004033,0,1074004033,4466782769152⟩,⟨240,34359476224,0x180c0606030180c,32745717760,0x180c0679fcc180c,0x180c0600000180c,4398046515264,0,4398046515264,69810257921⟩,⟨3840,9007164895002624,0x603018080c06030,8161090697428992,0x61cfe7880c06030,0x600000080c06030,68736253953,0,68736253953,4399120519232⟩,⟨4369,0x3fe0000000000000,0x2a150a8a8542a15,0x3d40000000000000,0x3d4150a8a8542a15,370160285526549,0,0,0,4467856773185⟩,⟨8738,0xff807fc0000,0x844221111088442,0xde806f40000,0x8442de916f48442,0x844200110008442,4466765987840,0,4466765987840,1090785345⟩,⟨17476,8989607068697087,0x1108844242211088,6597069766656375,0x1117744242211177,0x1100044242211000,1090519105,0,1090519105,4466766254080⟩,⟨34952,34225782272,0x2412090404824120,17045765632,0x24120903fc81bf20,0x2412090004800120,266305,0,266305,4467856506880⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fx:c5 5804 gN [15,240,3840,4369,8738,gO,34952] 9:=seededMinor (Gm 64 0x31030f30e30c30930730530230129028f28e28c28928728528228125024f24e24c2492472452422411d01cf1ce1c91c71c51c21c115014f14e14c1491471451421410d00cf0ce0cc0c90c70c50c20c109008f08e08c089087085082081) [(12336,4),(13056,4),(30471,7),(30576,7),(hb,7),(48048,7),(53469,7),(56589,7)] unitsfx 0x3fffffffffffffff 0x8a28a28a2965 (J (F 17666310943556 b0) (J (F 35262791955268 b0) (J (F 0x4046085201243282307349388 b1) (J (F hA b1) (J (F 0x40460050431c23073493c8 b1) (J (F hB b1) (J (F hC b1) (J (F hf b1) g6))))))))
private def unitsfy:List H:=[⟨646,34091302912,5140433299,28991029248,29031188883,40159635,0,0,0,266305⟩,⟨329,16383,3246589452,14835,3246602739,3246587904,64,0,64,266241⟩,⟨3120,268419072,25972715616,65519616,25835335776,25769816160,1,0,1,266304⟩,⟨28,2097024,541098242,2064000,543129218,541065218,65,0,65,266240⟩,⟨98,266338304,1352745605,255852544,1598112389,1342259845,262145,0,262145,4160⟩,⟨2561,127,21643929680,47,21643929647,21643929600,4160,0,4160,262145⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fy:c5 185 4095 [646,329,3120,28,98,2561] 8:=seededMinor (Gm 64 0x1cc1cb1ca1c91c71c31c214c14b14a14914714314210c10b10a1091071031020cc0cb0ca0c90c70c30c200c00b00a009007003002) [(897,4),(1186,4),(1534,7),(3997,7)] unitsfy 34359738367 8788260 (J (F 145007592001 b0) (J (F 4472170099332 b0) (J (F 0x440810431021451861c7288 b1) (J (F 0x50810c21c72082442892c6 b1) g6))))
private def unitsfz:List H:=[⟨31,255,0x42083c2700f030f,240,0x42083c2700f03f0,0x42083c2700f0300,0,0,0,69810262081⟩,⟨992,268435200,0x8c1040401100c30,250606336,0x8c104040eeff330,0x8c1040400000030,68719476736,0,68719476736,1090785345⟩,⟨31744,0x7ffff0000000,0x1006181982603000,0x67e670000000,0x100667e672603000,0x1006000002603000,1073741824,0,1073741824,68736520257⟩,⟨1015808,0x3fff800000000000,0x231860200c80c0c0,0x1ce7800000000000,0x1ce7e0200c80c0c0,0x60200c80c0c0,16777216,0,16777216,69793484865⟩,⟨33825,8866470087950080,275146408193,8866469819514368,8866744697486849,274877972481,262144,0,262144,69809999937⟩,⟨67650,0x3e0003e00000000,0x441808200020612,0x3a0003c00000000,0x7a180bc00020612,0x401808000020612,68719480832,0,68719480832,1090781249⟩,⟨135300,0x3c00000000ff0000,0x10220908a0241004,0x2c00000000db0000,0x2c220908a0db1004,9580081856909316,1073741888,0,1073741888,68736520193⟩,⟨270600,0x7fc00f000000,74346778396737608,0x5dc00b000000,74412474333937736,74309394934284360,16777217,0,16777217,69793484864⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fz:c5 241072 gM [31,992,gQ,1015808,gR,gS,gT,gU] 11:=seededMinor (Gm 64 0x45444d44a44241441340a4074033d43d33cf3cd3c73c235435334f34d34a3443433423412d42cf2cd2ca2c228f28d28428328121421320f20a1d31cf1cd1ca1c41c31c21c115415314f14d14a14714214111411310a107104103102101) [(777975,10),(913275,10),(980925,10),(hj,10),(24311,9),(885627,9),(979997,9)] unitsfz 0x3fffffffffffffff 2373548644449 (J (F 0x4508904d1431cb24f1c42c804c25024240644a4ce fw) (J (F 0x450c904d1430cb24f0c22c634a3c440848c4d0 fw) (J (F 0x850c908d1421c60ca0ce2832870cb3c444848c4d0 fw) (J (F 0x410850c908d1821c60ca0ce2c32c70cb40444848c4d0 fx) (J (F 0x300a1081441011092852c630c38b fy) (J (F 0x30ca1081442011493c540648c4cb fy) (J (F 0x30020ca1082843073413893c544648c4cb fy) g6)))))))
lemma fA:I 50176122926 4079 11:=F 0x4708c0d114234638b4414c850d5525c364a68f6d47457c980e8538c4 fz
lemma fO:O b6 (N 4079) 14 (N 4079):=N1 fA
abbrev f4:W Nat:=[137438953535,274877910976,549756071936,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0:O b6 (N 4087) 14 (N 4087):=x6 4087 6 14 f4 (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(ht,ha,8),(481042105750,481036862468,8),(481043679004,343599481868,8),(893358523648,68719559680,7),(1718038048768,1649268236288,7),(481037123779,412317646912,7),(1718549352448,550292946944,7),(893357724736,618475619392,7),(481037910406,274878431236,7)]) (by decide +kernel) (J (F 0x1821ca3013444034894c658790c9889c5 dl) (J (F 0x411021c52072864c950b58a90c944988 dd) (J (F 0x860c50c720224128350a54958b90c948984 dc) (J (F 0x2052843824015085879099869c3 aG) (J (F 0x3023414884c76056449099c3a06 dp) (J (F 0x40451811c24874c8909946983 dp) (J (F 0x3014424875c86047459099c3a06 aA) (J (F 0x1842853014024875889099869c3 db) (J (F 0x440851c12024c7508909946983 aA) g6))))))))))
private def unitsga:List H:=[⟨15,511,19173961,438,19174326,19173888,64,0,64,1⟩,⟨240,261632,38347922,186880,38460050,38273170,1,0,1,64⟩,⟨273,1838592,19173961,1575936,20487241,18911305,64,0,64,1⟩,⟨546,14680071,38347922,10485765,44639381,34153616,1,0,1,64⟩,⟨1092,28728,76695844,12312,76691740,76679428,0,0,0,65⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ga:c5 3038 4095 [15,240,273,546,1092] 7:=seededMinor (Gm 64 0x2cb2c62c124b24624120b2062011cb1c61c118b18618110b1061010cb0c60c108b08608104b046041) [(3341,5),(3808,5)] unitsga 134217727 2210 (J (F 0x820c32042852c6 c3) (J (F 0x1411821c32442852c6 c3) g6))
private def unitsgb:List H:=[⟨31,262143,74344716749267040,237471,74344716749479839,74344716749242368,4097,0,4097,262208⟩,⟨992,137438691328,0x60000c181088181,130978938880,0x60000de7ef48181,0x60000c000008181,65,0,65,266240⟩,⟨31744,35046933135360,0x1833cf060e310e06,18554258718720,0x1833d0e60e310e06,0x1833c0060e310e06,262144,0,262144,4161⟩,⟨33825,0x7e000003c0000,0x818610002502222,0x78000002c0000,0x81f8100026c2222,0x818010002402222,4097,0,4097,262208⟩,⟨67650,0xf800000000001f,0x220824285088481,0xd800000000001e,0x2d882428508849e,0x200824285088480,65,0,65,266240⟩,⟨135300,35046933135360,0x54010a950844148,0xf4000000000,0x5400f4950844148,0x540000950844148,262144,0,262144,4161⟩,⟨270600,1069555680,0x3085041428031010,398462944,0x3085041417c30ff0,0x3085041400030010,1,0,1,266304⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gb:c5 627514 gM [31,992,gQ,gR,gS,gT,gU] 10:=seededMinor (Gm 64 0x4d34ce4cb4c84c74c341341240c40b4013d33cf3ce3cc3cb3c131230f30e30c30b30830730325325224e24c24824724321321220e20c20b20720320114f14b14714311310e1071031010d30cf0cc0cb0c80c70c30c105305204f04b047) [(675840,4),(979997,8),(1014720,8),(885627,8)] unitsgb 0x3fffffffffffffff 9054374 (J (F 52860348019908 aE) (J (F 0x820c31042853063473883c944a48b4cc ea) (J (F hy ea) (J (F 0xc31041451862072483c940a48b4cc ga) g6))))
abbrev gd:W Nat:=[137438953535,274877910976,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc:O b6 (N 4091) 14 (N 4091):=x6 4091 6 14 gd (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(ht,ha,8),(1993734044864,893890929728,10),(0xf000249249,68721868872,8),(0xf000492492,206159029248,8),(1443696359616,1443645890624,8),(1443411076224,1374389609472,7),(893357724736,618475619392,7),(893353996480,343598178368,7),(1718600482816,550292701184,7),(1443679578240,275414786048,7),(1443159355584,1099511636032,7)]) (by decide +kernel) (J (F 0x18b1ca1823073464094834c458190c9889c5 dl) (J (F 0x1841c12822c33133503094c65875c860e64b70c74d9149859caa0f gb) (J (F 0xc0c52493043c648254890a9439819cb dn) (J (F 0x411c22863444084c358790c94998a9cb dd) (J (F 0x1831c12c230b34944a60764574690c984a08 dd) (J (F 0x1c2281348407645704909983a06 dp) (J (F 0x1852843084074825819099869c3 db) (J (F 0x1821c13083474854c49099839c6 db) (J (F 0x3874485015c26847459099c3a06 aA) (J (F 0x1c12c2347448644745909983a06 aA) (J (F 0x1851c4308347602641909986a03 aA) g6))))))))))))
abbrev gf:W Nat:=[137438953535,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ge:O b6 (N 4093) 14 (N 4093):=x6 4093 6 14 gf (fun w:Nat=>if w=63 then 137438953535 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(ht,ha,8),(755917915022,618477912076,8),(755920012694,755914769412,8),(755916079559,206159216708,8),(755916866186,68722098184,7),(1443394294848,1374389601344,7),(1443662796864,275414777920,7),(755919488276,549755814916,7),(481036349635,137438961728,7)]) (by decide +kernel) (J (F 0x1861c728930a34b4024844c358190c9889c5 dl) (J (F 0x4c0870c21c320124b4c550954890a9449c6 dn) (J (F 0x1011ca20b4c650758590c9449c8 dd) (J (F 0x1891ca18b4854c650790c9449c8 dc) (J (F 0x452474c25419099469c3 aG) (J (F 0x188287302401605704909983a06 dp) (J (F 0x2c8301442604745909983a06 aA) (J (F 0x850842082875025819099469c3 aA) (J (F 0x304345909943986 aA) g6))))))))))
abbrev gh:W Nat:=[137438957504,274878164992,549772328960,1100568592384,2266668990464,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gg:O b6 (N 4094) 14 (N 4094):=x6 4094 6 14 gh (fun w:Nat=>if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else w) (v7 (L:=[(2832534601742,hs,8),(481036416211,343597458496,8),(755920012694,755914769412,8),(481036407889,68719543360,7),(755917390604,687196864524,7),(755919488276,549755814916,7),(3410875121704,2199560126472,7),(755916603977,206160789576,7),(1718072115205,1099511889924,7)]) (by decide +kernel) (J (F 0x470860c94cb50a5427c380484190c9c8a45 dl) (J (F 0x4310b1cc10230934540890a944986 dn) (J (F 0x4a08910b1c20811034c650558790c9449c8 dd) (J (F 0x8107102281305404909943986 aG) (J (F 0x880c72052445025419099469c3 dp) (J (F 0x871082042855015829099469c3 aA) (J (F 0xc71486c47458418c2909a06a43 aA) (J (F 0x80c70c22414855449099439c6 db) (J (F 0x80874855046026819099c6a03 aA) g6))))))))))
private def unitsgi:List H:=[planeWire 15 134217727 9024825935004161,planeWire 240 0xffff8000000 0xc0603030180c06,planeWire 3840 0x3ffff00000000000 0x30180c040603018,planeWire 4369 8989641294217727 0x402010080804020,planeWire 8738 0x3fe000000003fe00 0x844221111088442,planeWire 17476 0xff807fc0000 0x1108844202211088]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gi:c5 855 gN [15,240,3840,4369,8738,gO] 6:=bareMinor (Gm 64 0x25024f24e24d24c24b24824624421020f20e20d20c20b20820620419018f18e18d18c18b18818618411010f10e10d10c10810610409008f08e08d08c08b08808608405004f04e04d04c04b04804604401000f00e00d00c00b008006004) unitsgi 0x3fffffffffffffff
private def unitsgj:List H:=[planeWire 15 1048575 0xc0300c0300c03,planeWire 240 0xfffff00000 0x300c0300c0300c,planeWire 3840 0xfffff0000000000 0xc0300c0300c030,planeWire 4369 0x3ff003ff00000 73255032062018625,planeWire 8738 0xffc0000000003ff 0x210842108421084,planeWire 17476 0xffc00ffc00 0x441104411044110]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gj:c5 854 gN [15,240,3840,4369,8738,gO] 6:=bareMinor (Gm 64 0x25024f24e24d24c24b24824624424121020f20e20d20c20b20820620420119018f18e18d18c18b18818618418111010f10e10d10c10b10810610410109008f08e08d08c08b08808608408105004f04e04d04c04b048046044041) unitsgj 0xfffffffffffffff
private def unitsgk:List H:=[planeWire 7 4095 4161,planeWire 56 258048 24966,planeWire 73 258111 33288,planeWire 146 4032 74898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gk:c5 11 511 [7,56,73,146] 3:=bareMinor (Gm 64 0xc90c80c70c60c50c3049048047046045043009008007006005003) unitsgk 262143
private def unitsgl:List H:=[⟨15,8589934591,17600780175361,8585738238,17609361717246,17600775979008,0,0,0,4161⟩,⟨240,0xffe00000000,0xe01c0380700e,0xfe200000000,0xefe20380700e,0xe0000380700e,64,0,64,4097⟩,⟨3840,0x7ff00000000000,0x700e01c038070,0x78f00000000000,0x78f0e01c038070,962542665840,4097,0,4097,64⟩,⟨4369,0x7ff000000007ff,0x8210420841082,0x77d0000000077d,0x77d1042084177d,1117237022720,4096,0,4096,65⟩,⟨8738,0xffe003ff800,4787412207698192,0xdde00377800,4800322882468112,4785075744932112,64,0,64,4097⟩,⟨17476,8585740288,9645227536097828,6287261696,9645231524880932,9645225237619236,1,0,1,4160⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gl:c5 295 gN [15,240,3840,4369,8738,gO] 6:=seededMinor (Gm 64 0x21020f20e20d20c20b20a20820720520415014f14e14d14c14b14a14814714514409008f08e08d08c08b08a08808708508405004f04e04d04c04b04a04804704504401000f00e00d00c00b00a008007005004) [(hb,4),(56589,4),(57582,4)] unitsgl 0x7fffffffffffff he (J (F 0x20c31441c63083473c9 gk) (J (F hf gk) (J (F hl gk) g6)))
private def unitsgm:List H:=[⟨15,4194303,52802340526083,4188156,52802344708092,52802340519936,0,0,0,1⟩,⟨240,0xfffffc00000,0xc0180300600c,0xfe7fcc00000,0xcfe7fcc0600c,0xc0000000600c,0,0,0,1⟩,⟨3840,0x7ff00000000000,0x700e01c038070,0x78f00000000000,0x78f0e01c038070,962542665840,1,0,1,0⟩,⟨4369,0x7ff001ffc00000,0x8110220440881,0x77e001df800000,0x77e103df840881,1108101826689,0,0,0,1⟩,⟨8738,0xffe000007ff,4787412207698192,0xdde000006ef,4800322879391471,4785075745488896,0,0,0,1⟩,⟨17476,4192256,9645227536097828,3069952,9645227538045476,9645227534975524,1,0,1,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm:c5 310 gN [15,240,3840,4369,8738,gO] 6:=seededMinor (Gm 64 0x21020f20e20d20c20b20a20820720420115014f14e14d14c14b14a14814714414111010f10e10d10c10b10a10810710410109008f08e08d08c08b08a08808708408105004f04e04d04c04b04a048047044041) [(hb,4)] unitsgm 0x7fffffffffffff 34 (J (F 0x50440460021c33083473c9 gk) g6)
private def unitsgn:List H:=[⟨15,1073741823,0x4010040100401,1072692222,0x401007feffbfe,0x4010040000000,0,0,0,65⟩,⟨240,0x3ffffc0000000,6762002959570950,0x3f9fe40000000,7874694768236550,6755399447353350,1,0,1,64⟩,⟨3840,0xffc000000000000,0xe0380e0380e038,0xf1c000000000000,0xf1c380e0380e038,61632839475256,64,0,64,1⟩,⟨4369,0xffc00ffc00003ff,72128031568756800,0xefc00efc00003bf,0xefc40efc40103bf,70368811352064,0,0,0,65⟩,⟨8738,0x3ff00000ffc00,0x220882208822088,975266814745600,0x2237722088ddc88,0x220002208800088,64,0,64,1⟩,⟨17476,1072693248,0x449124491244912,785383424,0x4491244aed44912,0x449124480044912,1,0,1,64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gn:c5 311 gN [15,240,3840,4369,8738,gO] 6:=seededMinor (Gm 64 0x21020f20e20d20c20b20a20820720415014f14e14d14c14b14a14814714411010f10e10d10c10b10a10810710409008f08e08d08c08b08a08808708405004f04e04d04c04b04a04804704401000f00e00d00c00b00a008007004) [(47883,4),(53469,4)] unitsgn 0xfffffffffffffff 2210 (J (F hm gk) (J (F 0x820c31041851c63073883c9 gk) g6))
private def unitsgo:List H:=[⟨31,268435455,70437733146657,267378654,70437999468510,70437732089856,64,0,64,69810262017⟩,⟨992,70368475742208,0x7180e0e060c1c0,69402644971520,0x71bf1f1060c1c0,0x7180000060c1c0,4096,0,4096,69810257985⟩,⟨31744,0x3fffc00000000000,0x386030003870200,0x3c79c00000000000,0x3c79c30003870200,3298594062848,1,0,1,69810262080⟩,⟨33825,0xfc00ff000001f,0x408040104000402,0x7c00ef000001d,0x407c40ef400041d,0x400040004000400,68719476736,0,68719476736,1090785345⟩,⟨67650,0x3ff0000000001fe0,0x810082220004044,0x37e0000000001fa0,0x37e0082220005fa4,8942658797572,1073745920,0,1073745920,68736516161⟩,⟨135300,70300025741312,0x1082110408890808,51608327479296,0x10822ef40886e808,0x1082000408800808,16777281,0,16777281,69793484800⟩,⟨270600,267386880,82369090053866112,248512512,82369090283504256,82369090034991744,266305,0,266305,69809995776⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma go:c5 3247 gM [31,992,gQ,gR,gS,gT,gU] 8:=seededMinor (Gm 64 0x2d42d22d12d02cf2ce2cd2ca2c92c729028e28d28a2892851d31d21d11d01ce1cd1ca1c91c71c515415215115014a1491471450d20d00cf0ce0cd0ca0c90c509208f08e08d08a08708505405205004e04a049047045014012011010005) [(623219,4),(642656,4),(709653,4),(777975,7),(913275,7),(980925,7),(hj,7)] unitsgo 0x3fffffffffffffff 2303738661156 (J (F 0x1031441852463c74084c9 gk) (J (F 0x1441852462812c23833c74084c9 gk) (J (F hE gk) (J (F 0x1041451861c72482892ca30b38c3cd40e44f4d0 gi) (J (F 0xc310414918a14b18c1451863473883cd40e48f4d0 gn) (J (F 0x820c31041451c620724828930a34b38c3cd44e48f4d0 gn) (J (F hu gl) g6)))))))
private def unitsgp:List H:=[⟨31,2097151,0x604020c0618181,1998462,0x604020c07e7e7e,0x604020c0600000,262144,0,262144,69809999937⟩,⟨992,70368742080512,0x80804100820606,70089560817664,0x80bfbeff620606,0x80800000020606,4160,0,4160,69810257921⟩,⟨31744,0x3fffc00000000000,0x303038603040808,0x3cfcc00000000000,0x3cfcc38603040808,3874111096840,16777217,0,16777217,69793484864⟩,⟨33825,8936831582208127,0x4040004001010,7810931608256623,7815329654771823,4398046515200,68719476736,0,68719476736,1090785345⟩,⟨67650,0x3fe0001fc0000000,0x42048084028a081,0x3bc0001780000000,0x3bc048178028a081,79164839862401,17043456,0,17043456,69793218625⟩,⟨135300,70231305256832,0x909108209004020,52089363382144,0x9092f6209003fa0,0x909000209000020,16777281,0,16777281,69793484800⟩,⟨270600,2064384,0x1012014510060202,1671168,0x1012014510198202,0x1012014510000202,1074008129,0,1074008129,68736253952⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gp:c5 3309 gM [31,992,gQ,gR,gS,gT,gU] 8:=seededMinor (Gm 64 0x2d42d32d22d12cf2cd2ca2c52c229329229028e28d28a2821d41d21d11d01cf1ce1cd1c91c519419118e18d18918518215415315215014f14d14a1451420d40d10ce0c90c50c209209109008f08a08908508201401201000f00a009002) [(623219,4),(642067,4),(709653,4),(710304,4),(820025,4),(777975,7),(hj,7)] unitsgp 0x3fffffffffffffff 2303789779236 (J (F 0x40450460411822433c74084c9 gk) (J (F hF gk) (J (F hE gk) (J (F 0x1411c22432843053863c74484c9 gk) (J (F 0xc21031442052463c74884c9 gk) (J (F 0x50460870080410822442892ca30b38c3cd40e44f4d0 gi) (J (F hu gm) g6)))))))
private def unitsgq:List H:=[⟨403706384,0xfffffe000003fffff800000,0x610400c2080184100308200610400c2080184100308200610400c208018410030820061040,0xf3df7e000003cf7df800000,0x610400c2080184100308200610400c208018410030820061040f3df7e184103cf7df861040,0x610400c2080184100308200610400c20801841003082006104000000018410000000061040,0x1041000000000000000000041,0,0x1041000000000000000000041,0x1040000041041041041041041000⟩,⟨1086595073,0x1fffffc00000000000000000000000000007fffff,0x8608010c1002182004304008608010c1002182004304008608010c10021820043040086080,0x1de7dfc0000000000000000000000000000779f7f,0x8608010c1002182004304008608010c101de7dfc4304008608010c10021820043040779f7f,0x8608010c1002182004304008608010c1000000004304008608010c10021820043040000000,0x1040000000001040001041000041,0,0x1040000000001040001041000041,0x1041041040001040000041000⟩,⟨2684452932,0xfffffffffffc0000000000000000000000000000000000000001fffffc00000000000,0x602000c0400180800301000602000c0400180800301000602000c0400180800301000602,0xfff3fbffe7f40000000000000000000000000000000000000001ffe7f400000000000,0x602fff3fbffe7f400301000602000c0400180800301000602000c05ffe7f400301000602,0x60200000000000000301000602000c0400180800301000602000c0400000000301000602,0x40041000040000040000,0,0x40041000040000040000,0x1041041001000041001041001041⟩,⟨4347920386,0x3ffffffffffffffffe0000000000000000000000000000000000000000,0x108001210002420004840009080012100024200048400090800121000242000484000908001,0x37bfff6f7ffedefffc0000000000000000000000000000000000000000,0x1080012100024200077bfff6f7ffedefffc4200048400090800121000242000484000908001,0x108001210002420004000000000000000004200048400090800121000242000484000908001,0x41000041000000001000,0,0x41000041000000001000,0x1041041000041000041041040041⟩,⟨25836915720,0x7fffff00000000000000000000000000000000003fffffffffff00000000000000000000000,0x210004420008840011080022100044200088400110800221000442000884001108002210004,0x5efffb00000000000000000000000000000000002f7ffddefffb00000000000000000000000,0x5efffb42000884001108002210004420008840012f7ffddefffb42000884001108002210004,0x420008840011080022100044200088400100000000000042000884001108002210004,0x1040001041041041000,0,0x1040001041041041000,0x1041041040001040000000000041⟩,⟨139003008,0xfffffe000000000007fffff00000000000000000000000,0x22410044820089040112080224100448200890401120802241004482008904011208022410,0xfbb7de000000000007ddbef00000000000000000000000,0x2241004482008904011208022410fbb7de089040112087ddbef04482008904011208022410,0x22410044820089040112080224100000000890401120800000004482008904011208022410,0x1001000041000001001000041000,0,0x1001000041000001001000041000,0x40041000041040040041000041⟩,⟨3222276354,0xfffffe00000000000000000000000000003fffff80000000000000000000000000000,0x81021102042204084408108810211020422040844081088102110204220408440810881021,0xefdfbc00000000000000000000000000003bf7ef00000000000000000000000000000,0x81021efdfbc20408440810881021102042204087bf7ef08102110204220408440810881021,0x81021000000204084408108810211020422040840000008102110204220408440810881021,0x40040040040000040040041000,0,0x40040040040000040040041000,0x1001001001001041001001000041⟩,⟨38654738953,0xfffffe000000000007fffff,0x500204a0040940081280102500204a0040940081280102500204a0040940081280102500204,0x5ffbf6000000000002ffdfb,0x500204a0040940081280102500204a00409400812801025002045ffbf7400812801022ffdfb,0x500204a0040940081280102500204a004094008128010250020400000140081280102000000,0x1041041000001041040001000041,0,0x1041041000001041040001000041,0x41040000001040041000⟩,⟨645922864,0x1fffffffffff80000000000000000000000000000000000000003fffff800000,0x140080280100500200a0040140080280100500200a0040140080280100500200a004014008,0x1faffdff5ffb80000000000000000000000000000000000000003f5ffb800000,0x14008028011faffdff5ffb8140080280100500200a004014008028010050023f5ffb814008,0x14008028010000000000000140080280100500200a00401400802801005002000000014008,0x1001040000000000000001,0,0x1001040000000000000001,0x1041040040001041041041041040⟩,⟨8592314432,0x7fffff000000000000000007fffff000001fffffc00000000000000001fffffc00000000000,0x140000280000500000a0000140000280000500000a0000140000280000500000a0000140,0x7ffebf000000000000000007ffebf000001fffafc00000000000000001fffafc00000000000,0x7ffebf000280000500000a07ffebf000281fffafc000a0000140000281fffafc000a0000140,0x280000500000a0000000000280000000000a0000140000280000000000a0000140,0x1040001041000040,0,0x1040001041000040,0x1041041041040001040000041001⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gq:c5 11310730833 b6 [403706384,1086595073,2684452932,4347920386,25836915720,139003008,3222276354,38654738953,645922864,8592314432] 12:=seededMinor (Gm 299 0x86486386185f85d85c85b85985885785585285185084f84e84d8498488468448438427e47e37e17df7dd7dc7db7d97d87d77d57d27d17d07cf7ce7cd7c97c87c67c47c37c276476376175f75d75c75b75975875775575275175074f74e74d74974874674474374266466366165f65d65c65b65965865765565265165064f64e64d64964864664464364256456356155f55d55c55b55955855755555255155054f54e54d5495485465445435424e44e34e14df4dd4dc4db4d94d84d74d54d24d14d04cf4ce4cd4c94c84c64c44c34c24a44a34a149f49d49c49b49949849749549249149048f48e48d4894884864844834822e42e32e12df2dd2dc2db2d92d82d72d52d22d12d02cf2ce2cd2c92c82c62c42c32c22a42a32a129f29d29c29b29929829729529229129028f28e28d28928828628428328226426326125f25d25c25b25925825725525225125024f24e24d2492482462442432421a41a31a119f19d19c19b19919819719519219119018f18e18d18918818618418318212412312111f11d11c11b11911811711511211111010f10e10d10910810610410310202402302101f01d01c01b01901801701501201101000f00e00d009008006004003002) [(27936902598,7),(19982388646,7),(35173888629,7),(38984380977,7),(3139109302,7),(39645315764,7),(41659040566,7),(468611248,7),(4036391284,7),(20335234484,7),(17701670322,7),(39081374337,7),(37850903365,7),(60473897529,7),(29015109062,9),(26439804132,9),(29656246630,9),(26829608180,9),(28843334006,9)] unitsgq 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x238e38e3965965965965965965965 (J (F 0x4b08818508e20f2c320d4064504ca54960c7c7841884 gi) (J (F 0x4608404f1cd20e2892ca4014504c560864768b7437c288c gj) (J (F 0x708c10214e00924330114838d3cb4504855c670474a8cf gj) (J (F 0x710214e24330114838d4504855495c660c64a70480b8cf gj) (J (F 0x4a08d10314420c4054504c650b60e6426c770f7417c9 gl) (J (F 0x8f1011442493cb4074504c660e6426c570d74380a8cc gl) (J (F 0x4708e1011442082493ca45050560f64370d7427c680b8cc gl) (J (F 0x10610e1cf30530c1cd4504894c354158b5ca6046426c7708 gl) (J (F 0x8410610e18120f30530c20d4504895075ca70874278b7c3 gl) (J (F 0x8810914d08f10e2832c240745050a6816cb70c7457c6884 gm) (J (F 0x4710914d1ce10f2822c34504c650b6086456816ca70c884 gm) (J (F 0x51cf24930a3484504864c35425876046cb70c8018cd gm) (J (F 0x508418220f24930a34830e3c145048650b70c7877c38cd gm) (J (F 0x60ca10300f0c23013484504855c768b70484988c8ce gm) (J (F 0x4d0911821ca20f2862cb35320508745434444854358961278e7cc841890 go) (J (F 0x9114f1821ca2883531450874543444465415895ce61064b68d74c843892 go) (J (F 0x4709014f04120a2c83531454543445425ce61164c68d74b7897c6843892 go) (J (F 0x9210414518818f28c30918a40d09408b5466106416826ce713743847891 gp) (J (F 0x4d09010414518620f04904a45450e5486126436827137417cb847891 gp) g6)))))))))))))))))))
private def unitsgr:List H:=[planeWire 7 63 37449,planeWire 56 448 224694,planeWire 73 3591 74898,planeWire 146 28672 187245]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gr:c5 485 511 [7,56,73,146] 4:=bareMinor (Gm 64 0x2052042021c51c41c2185184182145144142085084082005004002) unitsgr 262143
private def unitsgs:List H:=[planeWire 15 16383 73759741928587651,planeWire 240 268419072 0x6183060c183060c,planeWire 3840 34091302912 0x38e1c3870e1c3870,planeWire 4369 4363688853504 0x822448912244891,planeWire 8738 558551906910335 0x1248912244891224,planeWire 17476 0xfe000000000000 0x25952a54a952a54a]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gs:c5 63642 gN [15,240,3840,4369,8738,gO] 7:=bareMinor (Gm 64 0x3cb3ca3c93c73c63c338b38a38938738638338134b34a34934734634334130b30a3093073063033012cb2ca2c92c72c62c32c11cb1ca1c91c71c61c31c110b10a1091071061031010cb0ca0c90c70c60c30c104b04a049047046043041) unitsgs 0x3fffffffffffffff
private def unitsgt:List H:=[⟨31,1023,0x630c983030605c7,568,0x630c98303060638,0x630c98303060400,16781312,0,16781312,4467839991873⟩,⟨992,16776192,0x1841060c1c383a08,13091840,0x1841060c1cc7c608,0x1841060c1c000208,262208,0,262208,4467856510977⟩,⟨31744,549739036672,0x218e3070e0c1c030,64944603136,0x218e300f1fc1c030,0x218e300000c1c030,1,0,1,4467856773184⟩,⟨33825,8250615398400,0x811428505080841,5501752442880,0x8114505fa080841,0x811400500080841,4398046511104,0,4398046511104,69810262081⟩,⟨67650,61572651285504,0x2202911020424482,43980465223680,0x2202a9102043b882,0x2202811020420082,68736520192,0,68736520192,4399120252993⟩,⟨135300,0xfc0000000003f,0x1084002848909018,0xbc00000000027,0x108bc02848909027,0x1080002848909000,1090781249,0,1090781249,4466765991936⟩,⟨270600,0x1f0000000000000,0x5682c4292252324,0x90000000000000,0x4982c4292252324,0x4082c4292252324,4161,0,4161,4467856769024⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gt:c5 1033812 gM [31,992,gQ,gR,gS,gT,gU] 9:=seededMinor (Gm 64 0x4cc4c84c64c44c248e48d48948448144e44d44c44644244140e40c4043c93c63c23c138e38d38c38838638438128e28d28c28928828628428124d24c24924824624424218e18d18c18918818618210910410210108e08d088084082081) [(623219,5),(642067,5),(710304,5),(844825,5),(845600,5),(913275,8),(980925,8),(hj,8)] unitsgt 0x3fffffffffffffff 0x861864924924 (J (F 0x50440060021812433c84074c9 gr) (J (F hF gr) (J (F 0x1441c52462813023833c74484c9 gr) (J (F 0x40050062813423833c74884c9 gr) (J (F 0x1442052462813423833c74884c9 gr) (J (F 0x904a0cb10c1411821431841851863473883cd40e48f4d0 gs) (J (F 0x820c31041491ca14b1cc1453063473883cd44e48f4d0 gs) (J (F hu gs) g6))))))))
private def unitsgu:List H:=[planeWire 15 511 1838599,planeWire 240 261632 14708792,planeWire 273 133955584 2363913,planeWire 546 261632 17335362,planeWire 1092 511 37822608]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gu:c5 292 4095 [15,240,273,546,1092] 6:=bareMinor (Gm 64 0x20c20b20a20820720520420220114c14b14a14814714514414214108c08b08a088087085084082081) unitsgu 134217727
private def unitsgv:List H:=[planeWire 15 16383 811647363,planeWire 240 268419072 3246589452,planeWire 273 34093383680 270549121,planeWire 546 266338431 4328785936,planeWire 1092 16256 9739768356]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gv:c5 310 4095 [15,240,273,546,1092] 6:=bareMinor (Gm 64 0x20c20b20a20820720420114c14b14a14814714414110c10b10a10810710410108c08b08a08808708408104c04b04a048047044041) unitsgv 34359738367
private def unitsgw:List H:=[⟨11522,8796092497920,0x841109084895040,8175393701888,0x841176f7b715040,0x841100000015040,0,0,0,4161⟩,⟨4300,524287,0x604a0490250a029,483286,0x604a04902575fd6,0x604a04902500000,65,0,65,4096⟩,⟨819744,8998403161718784,0x3112462431240614,0xdb80000000000,0x310dbe2431240614,0x3100062431240614,4096,0,4096,65⟩,⟨131170,0x3fe000000007f800,90159972807610372,0x3ea000000007e800,0x3ea05004802fe804,87980260196356,0,0,0,4161⟩,⟨49412,8998403161718784,316732507054209,8681743812919296,8681816971174017,73158254721,4096,0,4096,65⟩,⟨329736,8795019282431,0x1008030010000300,5496484398335,0x100804ffd00004ff,0x1008000010000000,64,0,64,4097⟩,⟨525456,1073217536,0x2290840a2044040a,532152320,0x2290840a1fbc040a,0x2290840a0004040a,1,0,1,4160⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gw:c5 166984 gM [11522,4300,819744,131170,49412,329736,525456] 9:=seededMinor (Gm 64 0x45445344e44d4484464454424413d43d13cd3ca3c93c83c63c33c23c12d42d32d12ce2cd2ca2c92c82c62c52c32c22c129429328f28e28d28a28928828628328219418f18e18d1891831821810d40d30d10cf0ce0cd0ca0c80c60c50c3) [(518947,7),(714547,7),(212187,7)] unitsgw 0x3fffffffffffffff he (J (F 0xc04114520224820334438a3c640b449487 gu) (J (F 0xc04110b14520224814334438a3c64494c7 gu) (J (F 0xc0410c610b1851c71c330834440a449 gv) g6)))
private def unitsgx:List H:=[⟨15,4095,286331153,3822,286334702,286330880,0,0,0,1⟩,⟨240,16773120,572662306,14536704,584962594,570425890,1,0,1,0⟩,⟨273,251719680,286331153,234938368,504488209,269549841,0,0,0,1⟩,⟨546,983055,1145324612,720907,1145783371,1145062464,0,0,0,1⟩,⟨1092,240,2863311530,80,2863311450,2863311370,1,0,1,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx:c5 2494 4095 [15,240,273,546,1092] 7:=seededMinor (Gm 64 0x2cb2ca2c72c120b20a2072011cb1ca1c71c114b14a14714110b10a1071010cb0ca0c70c108b08a08708104b04a047041) [(2827,5)] unitsgx 4294967295 34 (J (F 0xc32042452c6 c3) g6)
private def unitsgy:List H:=[⟨15,262143,0x606030180c0603,260604,0x606030180ff9fc,0x606030180c0000,1,0,1,0⟩,⟨240,133955584,0x38381c0e070381c,126615552,0x38381c0e78c381c,0x38381c0e000381c,1,0,1,0⟩,⟨3840,68585259008,0x1c0c0e070381c0e0,38520487936,0x1c0c0e08fb81c0e0,0x1c0c0e000381c0e0,0,0,0,1⟩,⟨4369,35115652612607,0x484824120904824,32641751450075,0x4849db1209049db,0x484800120904800,1,0,1,0⟩,⟨8738,8972014882652160,0x921249249249249,8655355533852672,0x93ec49249249249,0x920049249249249,1,0,1,0⟩,⟨17476,68585259008,0x22525128944a2512,31809601536,0x225251276c4a2512,0x22525120044a2512,0,0,0,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gy:c5 46217 gN [15,240,3840,4369,8738,gO] 8:=seededMinor (Gm 64 0x3cf3cc3ca3c93c73c63c53c33c234f34c34934734634534334230f30c30a30930730630530330228f28c28a2892872862852832821cf1cc1ca1c91c71c61c51c31c20cf0cc0ca0c90c70c60c50c30c200f00c00a009007006005003002) [(52224,4)] unitsgy 0x3fffffffffffffff 36 (J (F 44061032985540 aE) g6)
private def unitsgz:List H:=[⟨15,1023,3325135971,924,3325136796,3325135872,0,0,0,1⟩,⟨240,1047552,13300543884,642048,13300780428,13300138380,1,0,1,0⟩,⟨273,32537600,1108378657,31488000,1138817057,1107329057,1,0,1,0⟩,⟨546,1040187392,6650271942,838860800,7287806150,6448945350,0,0,0,1⟩,⟨1092,31,26601087768,7,26601087751,26601087744,0,0,0,1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gz:c5 2972 4095 [15,240,273,546,1092] 7:=seededMinor (Gm 64 0x2cb2c72c62c22c124b24724624224120b2072062022011cb1c71c61c21c110b1071061021010cb0c70c60c20c108b087086082081) [(3598,5)] unitsgz 34359738367 34 (J (F 0x410820c32442852c6 c3) g6)
private def unitsgA:List H:=[⟨15,1048575,0x81020408102041,1040318,0x810204081fdfbe,0x81020408100000,4096,0,4096,65⟩,⟨240,2199022206976,72624976668147842,2164391936000,72627106429812866,72624942037876866,64,0,64,4097⟩,⟨3840,0x3ffffe0000000000,0x204081020408104,0x3dfbf60000000000,0x3dfbf61020408104,69260574980,1,0,1,4160⟩,⟨4369,0xfe0007f00000,0x489122448912249,0xec0007600000,0x489ec244f612249,0x489002448012249,4096,0,4096,65⟩,⟨8738,0x7f00000000003f,0x912244891224482,0x6d00000000003d,0x96d2448912244bd,0x900244891224480,64,0,64,4097⟩,⟨17476,17045659584,0x1224489122448914,12213819072,0x12244892da4496d4,0x1224489002448014,1,0,1,4160⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:c5 3038 gN [15,240,3840,4369,8738,gO] 8:=seededMinor (Gm 64 0x2d02cf2ce2cd2cb2c62c125024f24e24d24b24624121020f20e20d20b2062011d01cf1ce1cd1cb1c61c119018f18e18d18b18618111010f10e10d10b1061010d00cf0ce0cd0cb0c60c109008f08e08d08b08608105004f04d04b046041) [(hb,6),(56589,6),(61152,6)] unitsgA 0x3fffffffffffffff he (J (F hr av) (J (F hf av) (J (F hG av) g6)))
private def unitsgB:List H:=[planeWire 7 255 69905,planeWire 56 65280 139810,planeWire 73 3840 349525,planeWire 146 15 699050]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:c5 302 511 [7,56,73,146] 5:=bareMinor (Gm 64 0x2082072052011481471451410c80c70c50c1088087085081048047045041) unitsgB 1048575
private def unitsgC:List H:=[⟨15,262143,0x41041041041041,257982,0x4104104107efbe,0x41041041040000,4096,0,4096,65⟩,⟨240,68719214592,0x82082082082082,66537652224,0x82082f7df42082,0x82082000002082,64,0,64,4097⟩,⟨3840,0x3ffff000000000,73201365371863300,0x3befb000000000,88928161220280580,72057598401069316,1,0,1,4160⟩,⟨4369,4329343549440,0x249249249249249,3710865899520,0x249276249d89249,0x249240249009249,4096,0,4096,65⟩,⟨8738,0xfc000000003f,0x492492492492492,0xb4000000002d,0x492b524924924ad,0x492012492492480,64,0,64,4097⟩,⟨17476,1056968640,0x924924924924924,452986560,0x92492491b9246e4,0x924924900924024,1,0,1,4160⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:c5 35806 gN [15,240,3840,4369,8738,gO] 8:=seededMinor (Gm 64 0x3cf3ce3cd3cb3c63c12cf2ce2cd2cb2c62c124f24e24d24b24624120f20e20d20b2062011cf1ce1cd1cb1c61c118f18e18d18b18618110f10e10d10b1061010cf0ce0cd0cb0c60c108f08e08d08b08608104f04e04d04b046041) [(hb,6),(56589,6),(61152,6)] unitsgC 0xfffffffffffffff he (J (F hr gB) (J (F hf gB) (J (F hG gB) g6)))
private def unitsgD:List H:=[planeWire 15 4095 3272356035,planeWire 240 16773120 13089424140,planeWire 273 1057222656 1090785345,planeWire 546 67645734975 4363141380,planeWire 1092 16519104 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gD:c5 854 4095 [15,240,273,546,1092] 7:=bareMinor (Gm 64 0x24c24b24824624424120c20b20820620420118c18b18818618418110c10b10810610410108c08b08808608408104c04b048046044041) unitsgD 68719476735
private def unitsgE:List H:=[planeWire 7 1023 33825,planeWire 56 31744 202950,planeWire 73 1015808 101475,planeWire 146 31 405900]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gE:c5 102 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x189188185184181149148145144141089088085084081049048045044041) unitsgE 1048575
private def unitsgF:List H:=[planeWire 7 63 12483,planeWire 56 4032 49932,planeWire 73 258048 20805,planeWire 146 4032 74898]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gF:c5 84 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x189188186184182181109108106104102101089088086084082081) unitsgF 262143
private def unitsgG:List H:=[planeWire 7 63 37449,planeWire 56 4032 74898,planeWire 73 29120 37449,planeWire 146 3591 149796]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gG:c5 350 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082062011881861811081061010c80c60c1088086081048046041) unitsgG 262143
private def unitsgH:List H:=[planeWire 7 1023 33825,planeWire 56 31744 202950,planeWire 73 31775 270600,planeWire 146 992 608850]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gH:c5 267 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x2082072062052030c80c70c60c50c3048047046045043008007006005003) unitsgH 1048575
private def unitsgI:List H:=[planeWire 7 255 69905,planeWire 56 3840 419430,planeWire 73 61455 139810,planeWire 146 983040 349525]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gI:c5 229 511 [7,56,73,146] 6:=bareMinor (Gm 64 0x1c91c51c41c2189185184182149145144142089085084082009005004002) unitsgI 1048575
abbrev gL:W Nat:=[137438953535,274877910976,549756071936,1099528142848,2200080220160,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,0x800410410410,281509881841696]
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
def route4095t0:CoverRoute:=.fork 42 (.leaf 0) (.leaf 3)
def route4095t1:CoverRoute:=.fork 44 route4095t0 (.leaf 12)
def route4095t2:CoverRoute:=.fork 48 (.leaf 8) (.leaf 37)
def route4095t3:CoverRoute:=.fork 41 route4095t2 (.leaf 88)
def route4095t4:CoverRoute:=.fork 43 route4095t1 route4095t3
def route4095t5:CoverRoute:=.fork 42 (.leaf 6) (.leaf 49)
def route4095t6:CoverRoute:=.fork 44 (.leaf 42) (.leaf 77)
def route4095t7:CoverRoute:=.fork 41 route4095t5 route4095t6
def route4095t8:CoverRoute:=.fork 48 route4095t7 (.leaf 83)
def route4095t9:CoverRoute:=.fork 40 route4095t4 route4095t8
def route4095t10:CoverRoute:=.fork 48 (.leaf 11) (.leaf 83)
def route4095t11:CoverRoute:=.fork 41 route4095t10 (.leaf 42)
def route4095t12:CoverRoute:=.fork 40 (.leaf 10) route4095t11
def route4095t13:CoverRoute:=.fork 44 route4095t12 (.leaf 45)
def route4095t14:CoverRoute:=.fork 42 route4095t13 (.leaf 76)
def route4095t15:CoverRoute:=.fork 46 route4095t9 route4095t14
def route4095t16:CoverRoute:=.fork 42 (.leaf 10) (.leaf 76)
def route4095t17:CoverRoute:=.fork 46 (.leaf 41) route4095t16
def route4095t18:CoverRoute:=.fork 41 (.leaf 4) route4095t17
def route4095t19:CoverRoute:=.fork 46 (.leaf 49) (.leaf 76)
def route4095t20:CoverRoute:=.fork 42 (.leaf 48) route4095t19
def route4095t21:CoverRoute:=.fork 40 route4095t18 route4095t20
def route4095t22:CoverRoute:=.fork 41 (.leaf 89) (.leaf 56)
def route4095t23:CoverRoute:=.fork 44 route4095t21 route4095t22
def route4095t24:CoverRoute:=.fork 48 route4095t23 (.leaf 92)
def route4095t25:CoverRoute:=.fork 37 route4095t15 route4095t24
def route4095t26:CoverRoute:=.fork 44 (.leaf 39) (.leaf 38)
def route4095t27:CoverRoute:=.fork 40 route4095t26 (.leaf 83)
def route4095t28:CoverRoute:=.fork 48 (.leaf 9) route4095t27
def route4095t29:CoverRoute:=.fork 41 route4095t28 (.leaf 82)
def route4095t30:CoverRoute:=.fork 43 route4095t29 (.leaf 47)
def route4095t31:CoverRoute:=.fork 45 route4095t25 route4095t30
def route4095t32:CoverRoute:=.fork 48 (.leaf 2) (.leaf 79)
def route4095t33:CoverRoute:=.fork 41 route4095t32 (.leaf 40)
def route4095t34:CoverRoute:=.fork 48 route4095t22 (.leaf 79)
def route4095t35:CoverRoute:=.fork 37 (.leaf 12) route4095t34
def route4095t36:CoverRoute:=.fork 45 route4095t35 (.leaf 38)
def route4095t37:CoverRoute:=.fork 44 route4095t33 route4095t36
def route4095t38:CoverRoute:=.fork 40 route4095t37 (.leaf 46)
def route4095t39:CoverRoute:=.fork 48 (.leaf 86) (.leaf 57)
def route4095t40:CoverRoute:=.fork 40 (.leaf 10) (.leaf 48)
def route4095t41:CoverRoute:=.fork 42 route4095t40 (.leaf 76)
def route4095t42:CoverRoute:=.fork 44 route4095t41 (.leaf 56)
def route4095t43:CoverRoute:=.fork 48 route4095t42 (.leaf 92)
def route4095t44:CoverRoute:=.fork 37 (.leaf 88) route4095t43
def route4095t45:CoverRoute:=.fork 45 route4095t44 (.leaf 82)
def route4095t46:CoverRoute:=.fork 46 (.leaf 52) route4095t45
def route4095t47:CoverRoute:=.fork 41 route4095t39 route4095t46
def route4095t48:CoverRoute:=.fork 43 route4095t38 route4095t47
def route4095t49:CoverRoute:=.fork 39 route4095t31 route4095t48
def route4095t50:CoverRoute:=.fork 45 (.leaf 5) (.leaf 36)
def route4095t51:CoverRoute:=.fork 42 route4095t50 (.leaf 90)
def route4095t52:CoverRoute:=.fork 42 (.leaf 5) (.leaf 90)
def route4095t53:CoverRoute:=.fork 45 route4095t52 (.leaf 38)
def route4095t54:CoverRoute:=.fork 44 route4095t51 route4095t53
def route4095t55:CoverRoute:=.fork 46 route4095t54 (.leaf 44)
def route4095t56:CoverRoute:=.fork 44 (.leaf 51) (.leaf 30)
def route4095t57:CoverRoute:=.fork 39 route4095t56 route4095t39
def route4095t58:CoverRoute:=.fork 41 route4095t57 (.leaf 68)
def route4095t59:CoverRoute:=.fork 43 route4095t55 route4095t58
def route4095t60:CoverRoute:=.fork 42 (.leaf 80) (.leaf 59)
def route4095t61:CoverRoute:=.fork 45 route4095t60 (.leaf 67)
def route4095t62:CoverRoute:=.fork 40 route4095t59 route4095t61
def route4095t63:CoverRoute:=.fork 47 route4095t49 route4095t62
def route4095t64:CoverRoute:=.fork 43 (.leaf 7) (.leaf 8)
def route4095t65:CoverRoute:=.fork 37 route4095t64 (.leaf 4)
def route4095t66:CoverRoute:=.fork 45 route4095t65 (.leaf 84)
def route4095t67:CoverRoute:=.fork 47 (.leaf 43) (.leaf 73)
def route4095t68:CoverRoute:=.fork 41 route4095t66 route4095t67
def route4095t69:CoverRoute:=.fork 48 route4095t68 (.leaf 87)
def route4095t70:CoverRoute:=.fork 41 route4095t39 (.leaf 52)
def route4095t71:CoverRoute:=.fork 43 (.leaf 50) route4095t70
def route4095t72:CoverRoute:=.fork 39 route4095t69 route4095t71
def route4095t73:CoverRoute:=.fork 39 (.leaf 51) route4095t39
def route4095t74:CoverRoute:=.fork 41 route4095t73 (.leaf 68)
def route4095t75:CoverRoute:=.fork 47 (.leaf 72) route4095t74
def route4095t76:CoverRoute:=.fork 43 (.leaf 58) route4095t75
def route4095t77:CoverRoute:=.fork 42 (.leaf 78) route4095t76
def route4095t78:CoverRoute:=.fork 46 route4095t72 route4095t77
def route4095t79:CoverRoute:=.fork 48 (.leaf 6) (.leaf 83)
def route4095t80:CoverRoute:=.fork 41 route4095t79 (.leaf 42)
def route4095t81:CoverRoute:=.fork 47 route4095t80 (.leaf 80)
def route4095t82:CoverRoute:=.fork 47 (.leaf 27) (.leaf 80)
def route4095t83:CoverRoute:=.fork 43 route4095t82 route4095t70
def route4095t84:CoverRoute:=.fork 39 route4095t81 route4095t83
def route4095t85:CoverRoute:=.fork 46 route4095t84 (.leaf 78)
def route4095t86:CoverRoute:=.fork 43 (.leaf 27) route4095t70
def route4095t87:CoverRoute:=.fork 39 (.leaf 49) route4095t86
def route4095t88:CoverRoute:=.fork 46 route4095t87 (.leaf 72)
def route4095t89:CoverRoute:=.fork 47 route4095t88 (.leaf 59)
def route4095t90:CoverRoute:=.fork 42 route4095t85 route4095t89
def route4095t91:CoverRoute:=.fork 45 route4095t90 (.leaf 70)
def route4095t92:CoverRoute:=.fork 40 route4095t78 route4095t91
def route4095t93:CoverRoute:=.fork 43 (.leaf 27) (.leaf 86)
def route4095t94:CoverRoute:=.fork 47 route4095t93 (.leaf 80)
def route4095t95:CoverRoute:=.fork 39 (.leaf 6) route4095t94
def route4095t96:CoverRoute:=.fork 47 route4095t93 (.leaf 59)
def route4095t97:CoverRoute:=.fork 39 (.leaf 49) route4095t96
def route4095t98:CoverRoute:=.fork 42 route4095t95 route4095t97
def route4095t99:CoverRoute:=.fork 40 route4095t64 route4095t98
def route4095t100:CoverRoute:=.fork 45 route4095t99 (.leaf 53)
def route4095t101:CoverRoute:=.fork 43 (.leaf 60) (.leaf 57)
def route4095t102:CoverRoute:=.fork 39 (.leaf 87) route4095t101
def route4095t103:CoverRoute:=.fork 48 route4095t100 route4095t102
def route4095t104:CoverRoute:=.fork 41 route4095t103 (.leaf 77)
def route4095t105:CoverRoute:=.fork 43 (.leaf 60) (.leaf 96)
def route4095t106:CoverRoute:=.fork 39 (.leaf 87) route4095t105
def route4095t107:CoverRoute:=.fork 48 route4095t22 route4095t106
def route4095t108:CoverRoute:=.fork 37 route4095t104 route4095t107
def route4095t109:CoverRoute:=.fork 39 (.leaf 64) route4095t39
def route4095t110:CoverRoute:=.fork 41 route4095t109 (.leaf 88)
def route4095t111:CoverRoute:=.fork 47 (.leaf 72) route4095t110
def route4095t112:CoverRoute:=.fork 45 route4095t111 (.leaf 53)
def route4095t113:CoverRoute:=.fork 37 route4095t112 (.leaf 96)
def route4095t114:CoverRoute:=.fork 43 (.leaf 58) route4095t113
def route4095t115:CoverRoute:=.fork 42 (.leaf 55) route4095t114
def route4095t116:CoverRoute:=.fork 46 route4095t108 route4095t115
def route4095t117:CoverRoute:=.fork 44 route4095t92 route4095t116
def route4095t118:CoverRoute:=.fork 38 route4095t63 route4095t117
def route4095t119:CoverRoute:=.fork 44 (.leaf 94) (.leaf 63)
def route4095t120:CoverRoute:=.fork 43 (.leaf 71) (.leaf 93)
def route4095t121:CoverRoute:=.fork 39 route4095t119 route4095t120
def route4095t122:CoverRoute:=.fork 37 (.leaf 95) (.leaf 61)
def route4095t123:CoverRoute:=.fork 45 route4095t122 (.leaf 66)
def route4095t124:CoverRoute:=.fork 42 route4095t123 (.leaf 75)
def route4095t125:CoverRoute:=.fork 44 route4095t124 (.leaf 29)
def route4095t126:CoverRoute:=.fork 39 route4095t125 (.leaf 13)
def route4095t127:CoverRoute:=.fork 43 (.leaf 62) route4095t126
def route4095t128:CoverRoute:=.fork 39 (.leaf 14) (.leaf 35)
def route4095t129:CoverRoute:=.fork 43 (.leaf 91) route4095t128
def route4095t130:CoverRoute:=.fork 40 route4095t127 route4095t129
def route4095t131:CoverRoute:=.fork 47 route4095t121 route4095t130
def route4095t132:CoverRoute:=.fork 43 (.leaf 69) route4095t124
def route4095t133:CoverRoute:=.fork 37 (.leaf 65) (.leaf 28)
def route4095t134:CoverRoute:=.fork 46 route4095t133 (.leaf 15)
def route4095t135:CoverRoute:=.fork 42 route4095t122 route4095t134
def route4095t136:CoverRoute:=.fork 43 (.leaf 16) (.leaf 33)
def route4095t137:CoverRoute:=.fork 37 (.leaf 85) route4095t136
def route4095t138:CoverRoute:=.fork 42 (.leaf 74) (.leaf 31)
def route4095t139:CoverRoute:=.fork 46 route4095t137 route4095t138
def route4095t140:CoverRoute:=.fork 45 route4095t135 route4095t139
def route4095t141:CoverRoute:=.fork 40 route4095t132 route4095t140
def route4095t142:CoverRoute:=.fork 42 (.leaf 54) (.leaf 65)
def route4095t143:CoverRoute:=.fork 45 route4095t142 (.leaf 85)
def route4095t144:CoverRoute:=.fork 45 (.leaf 26) (.leaf 16)
def route4095t145:CoverRoute:=.fork 37 route4095t143 route4095t144
def route4095t146:CoverRoute:=.fork 46 route4095t145 (.leaf 32)
def route4095t147:CoverRoute:=.fork 47 (.leaf 17) route4095t146
def route4095t148:CoverRoute:=.fork 40 (.leaf 81) route4095t147
def route4095t149:CoverRoute:=.fork 46 (.leaf 65) (.leaf 21)
def route4095t150:CoverRoute:=.fork 42 (.leaf 54) route4095t149
def route4095t151:CoverRoute:=.fork 37 route4095t150 (.leaf 20)
def route4095t152:CoverRoute:=.fork 39 (.leaf 18) (.leaf 34)
def route4095t153:CoverRoute:=.fork 41 (.leaf 19) (.leaf 23)
def route4095t154:CoverRoute:=.fork 41 (.leaf 22) (.leaf 24)
def route4095t155:CoverRoute:=.fork 48 route4095t153 route4095t154
def route4095t156:CoverRoute:=.fork 46 (.leaf 85) route4095t155
def route4095t157:CoverRoute:=.fork 46 (.leaf 33) route4095t153
def route4095t158:CoverRoute:=.fork 47 (.leaf 25) (.leaf 1)
def route4095t159:CoverRoute:=.fork 48 route4095t157 route4095t158
def route4095t160:CoverRoute:=.fork 37 route4095t156 route4095t159
def route4095t161:CoverRoute:=.fork 40 route4095t152 route4095t160
def route4095t162:CoverRoute:=.fork 45 route4095t151 route4095t161
def route4095t163:CoverRoute:=.fork 43 route4095t148 route4095t162
def route4095t164:CoverRoute:=.fork 44 route4095t141 route4095t163
def route4095t165:CoverRoute:=.fork 38 route4095t131 route4095t164
def route4095t166:CoverRoute:=.fork 36 route4095t118 route4095t165
def route4095List:W Ge:=[(0xfdf7c07df7df,6445458508,12),(476569585323446,476569571689476,9),(312055740381376,550293479488,9),(0x5cf2c000b2cb,4400194035784,9),(338306631622694,137976373252,9),(0xed5740740740,0x800100240440,9),(395391144214528,1104345612288,9),(364420083747433,275417137224,9),(399329646084141,8796632252428,9),(469286196043072,35184909042752,9),(0xf55780780780,70375189251072,9),(338306631622694,1100049047556,9),(0xb970005c05d7,17592186831940,9),(hk,0x889000050440,7),(hk,0x891000050440,7),(0x751380380000,75941466865664,7),(0x69300034000d,36490044506124,7),(0x9950004c04c0,19035295843392,7),(28381144690880,26731877244992,7),(390670974978816,0x615020200000,8),(62053687493063,26869315403844,7),(0x6c5340000340,83910776062016,7),(355486534732288,353287368867840,7),(327998683220288,46523622621248,7),(319340012374308,319202506309636,7),(457877873495348,317140385137668,7),(0xb07000000596,0x907000000404,7),(0xc9d000659640,1924147807296,8),(0x75338038000e,5710161641484,8),(0x99d0004d34c0,0x9810000d2440,8),(0x99d0004d34c0,0x9800000d2440,8),(0x751380380000,0x651180280000,7),(0xc95000640640,0xc15000240440,7),(0x69300034000d,45286137528332,7),(28381144690880,27281633058880,7),(hk,0x899000050440,7),(0xb51580580000,0xa00180080000,7),(361945494716457,290271072092168,7),(63015762002368,52776558919744,7),(335969531879424,316659349348352,7),(30305340370944,2748779864064,7),(91465793929226,2336464830472,7),(56693670567936,3298535432192,7),(0xc2d018018600,2473901261824,7),(0xc95000640640,0xc00000240440,7),(0x74338000000e,87967372673036,7),(hk,1649267770432,7),(0xa8d000015540,43980465194048,7),(58486718726150,1243393556484,7),(0x65930030c000,5501855252480,7),(81157704421952,824636112960,7),(0x9990004d3000,0x8800000d2000,7),(81982486777856,0xa8000008000,6),(53257594470790,53051436040196,6),(hv,17667347972100,6),(92713311535744,88237955612672,6),(301472914866210,19929185124352,6),(293089122062336,290821362417664,6),(83916144771648,75041668595776,6),(0xa51500500000,0x850100000000,6),(291164423067712,282299610431552,6),(hv,212600881156,6),(0x895000440440,0x801000040440,6),(0x90d000012480,17660905595904,6),(84191022714880,83562883743744,6),(0x64330000000c,4471060955148,6),(58349279772672,35259534540800,6),(0xa15000500500,0xa10000000400,6),(0x8b1011440000,0x8a0000040000,6),(27831388864704,343598170176,6),(54219668717952,36558762147840,6),(0x88d000011440,618475357248,6),(0xc45600000600,75041668596736,6),(0x931012480000,0x820000080000,6),(58349279772672,36359046168576,6),(31957778694144,0xc10800c0000,6),(0xc45600000600,74766790689792,6),(90366279680010,19791209299976,6),(92713311535744,70645769568256,6),(291164423067712,282024732524608,6),(0xa51500500000,0x810100000000,6),(27831388864704,17935784214592,6),(0xa25014000500,37383395345408,6),(423930464763904,282574488403968,6),(319202573420800,35459786866688,6),(0x61300030000c,36352605290508,6),(293089122062336,9346385707008,6),(352737074252288,281749854650368,6),(46385730682885,0xa0000000004,6),(301472914866210,17730161868800,6),(0xc51600600000,0x840000200000,6),(0x895000440440,0x811000040440,6),(422693501406256,281612415665152,6),(0x88d000011440,9414568379456,6),(0x90d000012480,68719551488,6),(hv,75161927684,6),(26869315403971,26800595927104,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem route4095OK:cubeOk route4095List route4095t166 b6 e9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem route4095Fit:route4095List.all (eL 13 14 gL)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:O b6 (N 4095) 14 (N 4095):=x6 4095 13 14 gL (fun w:Nat=>if w=63 then 137438953535 else if w=4032 then 274877910976 else if w=258048 then 549756071936 else if w=16515072 then 1099528142848 else if w=1056964608 then 2200080220160 else if w=67645734912 then 4465692246016 else if w=1090785345 then 8797183807553 else if w=2181570690 then 17594367615106 else if w=4363141380 then 35188735230212 else if w=8726282760 then 70377470460424 else if w=17452565520 then 140754940920848 else if w=34905131040 then 281509881841696 else w) (v7 (L:=route4095List) (cubeQc route4095t166 route4095Fit route4095OK) (J (F 0x1c05108b0d411718a1d02041a10813473a21d605304521e51b1da05879534c38289f9129489a49cfa06a89addb03b63b99bce gq) (J (F 0x411021441c62082872c94cb50d58c5ce91494598aa0fb10b52bd1c13 gt) (J (F 0x18b2d430234744648c4845d36096437509019859d2a11a4faceb0dc0a gw) (J (F 0x140480cb19004324931334418c7867c784290194598f9d1a92acab0db8e gw) (J (F 0x8734c3844534cb5085d46496837509019529d1a05a4fb0eb4dc0a gw) (J (F 0x18420324828748c50954b58279381085488690198da0ea8aad1b4fb85bd2 gw) (J (F 0x38c3c44535025475c66896c375080b8488d49019d1a12a4fa85b4eb8dc0a gw) (J (F 0x80cb1542422c648454c5d36036c9750901945992a11a4facdb8ec0a gw) (J (F 0x208b0cc1494875085445c36066946d375090194ea0da4aad2b45b91c0f gw) (J (F 0x18b20218c18930838740444361468671375090198e9cda4aac5b52bd1c0f gw) (J (F 0x1d32142462902045085475837cc80b84288990198aa0da8eb11b45b92bcf gw) (J (F 0x4808b15434438c4531475025c66436897509019459d1a12a4fb0db4ec0a gw) (J (F 0x1304609011418c1c200410750358890194a98ea0dad1b12b4fbc5 gw) (J (F 0x18228630140548358790c98a9c9a0bac4bc8 gx) (J (F 0x18628230740348558190c98a9cba09ac8bc4 gx) (J (F 0x4c65075457c280384190ca08a84b0ab4bb89 gx) (J (F 0x70850c648350154290c948a04acbb49b8a gx) (J (F 0x1821c12834864c558790c984a08acab09bcb gx) (J (F 0x1851c13073434864c290c9899cba0aac8b04 gx) (J (F 0x2062452c75025415c368a6c974b910988a04a4cb4eb8dc0f gy) (J (F 0x1851c620790c944988ac9b0ab4b gz) (J (F 0x18520724678180384290c988a84ac9b4bb8a gz) (J (F 0x2462c25455c16c774390c98aa09a4bb88c04 gz) (J (F 0x1852062c760168274390c988a44ac9b4ac0b gz) (J (F 0x1472022c668174590c94b98aa49b44c08 gz) (J (F 0x850872012832c290c948984b49bcbc0a gz) (J (F 0x1011c620728590c944988b0ab4bbc9 gz) (J (F 0x1822412833063c540748a54958b9109849c8a0caceb8dbcf gA) (J (F 0x410820c34c55065477c980a84b910944a08a8cb0db4eb8f gC) (J (F hH gC) (J (F hH gA) (J (F 0x4c35015427c780584690ca04a88b0bb49b8a ga) (J (F hI ga) (J (F 0x820c348550654790c944a08ac9b4ab8b ga) (J (F 0x1821c63013454834c790c98a9c9a0bac4b08 ga) (J (F hJ ga) (J (F 0x4c75055867c380188290ca08a84b0bb49bca ds) (J (F 0x50c74815435c290c948a04ac9b8bc0a ds) (J (F 0x1c52064834c150290c988a04acbb09b4a ds) (J (F 0x3433814424c75055c690c9c4a08b0bb49c0a ds) (J (F 0x3053414874c360664290c9c9a0ba4aac8b04 ds) (J (F 0x450c14c75436466c290c949a0ba4ab08b84 ds) (J (F 0x3433874c150564268690c9cba09a4ab04b48 ds) (J (F 0x2452813c74036c670290c9899cba4ab88bc4 ds) (J (F hI gD) (J (F 0x410c27c580784690c944a88b09b4bb8a gD) (J (F hJ gD) (J (F 0x18220128330638540790c9849c8acab49bcb gD) (J (F 0x410854c25067c380790c949a0aa8bb04b48 gD) (J (F 0x3833c750154580284690c9cba09a8ab44b88 gD) (J (F 0x1822463013c548354790c98a9c9a0bac4b88 gD) (J (F 0x3013434024854c758690c9c4a08ac9b0bbca gD) (J (F 0x3013c26046c59099c3a46ac7b88 gE) (J (F 0x450821c4201909948987b06b43 gE) (J (F 0x857c1804909948a87b03b46 en) (J (F 0x1c12447c2845909987a88b03b86 gE) (J (F 0x44145641742909946a43b07c08 gE) (J (F 0x3044416057429099c7a48ac6c03 gE) (J (F 0x182241785844909983a86ac8b87 gE) (J (F 0x505584802881909a06a83b48bc7 gE) (J (F 0x1822c13054449099839c6ac8c07 gE) (J (F 0x817c5804909943a86b08b47 en) (J (F 0x184281485582909987a08ac6bc3 en) (J (F 0x1c22853414049099889c7b03bc6 en) (J (F 0x3053c27848419099c8a87ac6b83 gE) (J (F 0x84085801842909946a83b47b88 en) (J (F 0x4c55027c4801909a08a87b06b43 en) (J (F 0x205282504581909988a07b46bc3 gE) (J (F 0x482585601704909a08a47ac3bc6 gE) (J (F 0x1811c24844c5909983a06ac7b08 en) (J (F 0x1c52044c2501909986a03b08b47 gE) (J (F 0x1852843024019099869c3ac8bc7 en) (J (F 0x241282844885909983a86b87bc8 gE) (J (F 0x4c5584642701909a06a43b08bc7 gF) (J (F 0x4c25017c5804909a03a86b08b47 gG) (J (F 0x4844c57817c2909a06a83ac7b08 gG) (J (F 0x244285841882909986a83b87bc8 gF) (J (F 0x440456416c2909946a43b07b88 gF) (J (F 0x1c22417c5844909983a86b08b87 gF) (J (F 0x1852c43024419099869c3ac8c07 gF) (J (F 0x502581805884909a03a86b48bc7 gF) (J (F 0x1821c14854c4909983a06ac8b07 gG) (J (F 0x204285681702909986a43b47bc8 gF) (J (F 0x4054445825c19099c6a03bc8c07 gF) (J (F 0x2012c2684745909983a46b47c08 gF) (J (F 0x84085501542909946a03b47b88 gG) (J (F 0x3014426047459099c3a46ac7c08 gF) (J (F 0x2422c13c54449099839c6b88c07 gF) (J (F 0x4085601682909946a43ac7b48 gF) (J (F 0x41142644745909943a46b07c08 gF) (J (F 0x545584842881909a06a83b88bc7 gF) (J (F 0x185284482581909986a03ac8bc7 gG) (J (F 0x1021412852c4909943986bc8c07 gF) (J (F 0x1842853014029099869c3ac7bc8 gG) (J (F 0x1c52843424019099869c3b08bc7 gH) (J (F 0x450847c2801909946a83b08b47 gH) (J (F 0x40451811c2909946983ac7b08 gI) g6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev fF:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
private def rootFrame : List H := [planeWire 63 428802112 428803083,planeWire 4032 574654597 574652432,planeWire 258048 69210370 69206052,planeWire 16515072 1057336 1048576,planeWire 1056964608 0 17344,planeWire 67645734912 17408 14336,planeWire 1090785345 33598125 2435757,planeWire 2181570690 67126546 4900114,planeWire 4363141380 142803008 1048640,planeWire 8726282760 287051776 4096,planeWire 17452565520 543162368 25165824,planeWire 34905131040 0 1040187392]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:Ac b6 14:=bareCover (d:=1073741823) (Gm 64 0x28c0c608635218c0c508528840d5550c20c10820811887da49f3e219f7c249935a19909b48d4c848118d342181) rootFrame fF (by decide +kernel) (by decide +kernel) (J aD (J aK (J aM (J a1 (J a3 (J bi (J cx (J cz (J c0 (J c2 (J dg (J di (J dk (J dq (J dw (J dy (J dA (J d0 (J d3 (J ed (J ee (J eh (J ej (J el (J eq (J es (J eu (J ev (J ey (J e0 (J e2 (J e4 (J fb (J fd (J fe (J fh (J fj (J fl (J fn (J fp (J fr (J fs (J fu (J fO (J f0 (J gc (J ge (J gg (J gJ g6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev D6:Nat:=6982329420
lemma Pg:D6≠0/\D6≠b6:=by decide +kernel
lemma dD:u9 (Qi.map (fun p=>(D6:ℕ).testBit (6*p.1.val+p.2.val)))=D6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Gp g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6982329420:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (6982329420:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.L_meta_133961_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
end
end PEqualNP.Outside.L_meta_133961_aux
open PEqualNP.Outside.L_meta_133961_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133961 : ¬ ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6982329420 (6 * i.val + j.val)) C)) := by
  rintro ⟨C, hb, hrb, hn, hs, hr⟩
  have hlb := iQ C hb hrb hn hr
  omega
