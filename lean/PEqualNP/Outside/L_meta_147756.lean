import PEqualNP.Defs
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125017__k15.lean (Apache-2.0; gbw and bose317),
PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645, Apache-2.0),
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044, Junko Tambo, Apache-2.0),
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075, Uwe Schwarz, Apache-2.0),
with 1-hot and 2-hot off-promise phantom extension covers (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.L_meta_147756_aux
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
   . rw[l,d];ext x;simp only[AX];tauto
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
lemma eW {β:Type} (L:W β) (f:β->aa) (c:ℕ) (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma fG {β:Type} (L:W β) (f:β->aa) (s c:ℕ) (d:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):(L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma Ej {β:Type} {L:W β} {f:β->aa} {c:ℕ} (e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true :=
 eW L f c e d
lemma v4 {β:Type} {L:W β} {f:β->aa} {s c:ℕ} (e:((L.drop s).take c).all f=true) (d:(L.drop (s+c)).all f=true):(L.drop s).all f=true :=
 fG L f s c e d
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
def i1 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*i1 K rest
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
lemma L1 (K:ℕ) (c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):i1 K c < 64^c.length/\∀ l < c.length,c7 (i1 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[i1],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (ca _ m));have i:32+K - p.2 < 64:=by omega
  unfold i1;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,cf,cg];omega
  . cases l with
    | zero=>rw[m8];simp only[BA];omega
    | succ l =>
     rw[m7];have f:((32+K - p.2)+64*i1 K d)/64=i1 K d:=by omega
     rw[f];simpa[BB] using e l (ct h)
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
def M5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Fy (pq:ℕ×ℕ):aa:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def n3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Fy (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Fy (p,q)).map fun q=>(p,q))
lemma Z4 (M c:ℕ) (d:W ℕ) (g:ℕ×ℕ):g ∈ n3 M c d<->g ∈ M5 M c d:=by
 simp only[n3,M5,bg,AZ,ar,bs];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩ | ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Fy (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma R8 (M c:ℕ) (e:W ℕ):∀ f ∈ n3 M c e,M.testBit f.1=true/\c.testBit f.1=true/\M.testBit f.2=true/\c.testBit f.2=false:=by intro f d;rw[Z4] at d;simp only[M5,AZ,ar,bs,af,cc] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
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
def N2 (a:aa):W H->W ℕ | []=>[] | _::tl=>let d:=N2 a tl;match tl,d with | [],_=>[0] | w2::_,f4::_=>lor (d8 a w2) f4::d | _,[]=>[0]
lemma eF (d:aa):∀ c:W H,N2 d c=match c with | []=>[] | _::e=>a8 d e::N2 d e:=by intro c;induction c with | nil=>rfl | cons _ e f =>{cases e with | nil=>rfl | cons w2 tl2 =>{conv_lhs =>{unfold N2};simp only[f];rfl}}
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
lemma v5 (o:ℕ)(k2:W H)(y v:m6):let S1 p m:=lor (c6 p) (c6 m);let S0 p m:=lor (a6 p) (a6 m);let Hit a b e c d:=(i6 o a.tt b.tt (land a.tt b.tt)=true/\y a b (S1 e c) (c6 d) (S0 e c) (a6 d) e c (U d) (land a.tt b.tt)=true)\/(i6 o a.tt b.tt (lor a.tt b.tt)=true/\v a b (S1 e c) (c6 d) (S0 e c) (a6 d) e c (U d) (lor a.tt b.tt)=true);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(p9 o y v (U k2)=true->Ex)/\((k2.map H.tt).Nodup->Ex->p9 o y v (U k2)=true):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh | ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(y5 y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _;simp[y5,U,d2] | cons b d ih =>{intro c o0;unfold y5 at ih ⊢;dsimp only[U];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) o0];have hp:∀ t,i6 o a.tt b.tt t=true:=fun t=>(Af ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(Q1 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[Q1,U,d2] | cons b d ih =>{intro c g l e1;unfold Q1 at ih ⊢;dsimp only[U];rw[f2,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) g l e1];apply or_congr_left;simp only[k5,fW,Hit,S1,S0];by_cases e4:beq b.tt o=true;{simp only[e4,f8,ad,Qh (beq_eq.mp e4),true_and]};{simp only[e4,h6];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[h6,M9 (I2 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩ | h2);exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1));exact h2}};{simp only[f8,ac,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩);{exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1))};{exact absurd (p3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(Q0 o y v a e (U f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with | nil=>intro c _ _ _;simp[Q0,U,d2] | cons b d ih =>{intro c g l e3;unfold Q0 at ih ⊢;dsimp only[U];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[x5,w9,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i6 o a.tt b.tt (lor a.tt b.tt)=true:=M9 (lt_of_lt_of_le e3 (Z6 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[k5];by_cases e4:beq b.tt o=true;{simp only[e4,f8,Qh (beq_eq.mp e4),true_and]};{simp only[e4,h6];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[h6];cases l1:ble (land a.tt b.tt) o;{simp only[h6,M9 (I2 l1),true_and]};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p3 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))}};{simp only[f8,ac,false_iff];rintro⟨i,_⟩;exact absurd (p3 i g l e2) (Nat.not_lt.mpr (le_trans (Es a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(F2 o v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->F2 o v a e (U f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold F2;simp only[U];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (g4 d))) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2;{left;simp only[k5] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,h6] at h1;exact inr ⟨M9 (I2 q),h1⟩};{simp only[q,f8,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[x5,w9] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact absurd (p3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (L2 a.tt c2.tt) e1))};{exact p3 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (g4 d))) o=false:=z9 (lt_of_lt_of_le m0 (cP b2));simp only[c3,f2,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3 | l2;{left;simp only[k5];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩;{exact absurd (p3 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (L2 a.tt b.tt) e1))};{simp only[z9 (p3 i g l (b1 b (by simp))),h6];exact h2}};{right;dsimp only[S1,S0];rw[x5,w9];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(E3 v a e (U f) c (S1 e c) (S0 e c)=true<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (c6 d) (S0 e (m1++c)) (a6 d) e (m1++c) (U d) (lor a.tt b.tt)=true):=by{intro a e f;induction f with | nil=>intro c _;simp only[E3,U,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h | cons b d ih =>{intro c e3;unfold E3 at ih ⊢;dsimp only[U];rw[f2,ad];dsimp only[S1,S0];rw[x5,w9,ih (b::c) e3];constructor;{rintro (h1 | ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(F1 o y v a e (U f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->F1 o y v a e (U f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with | nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩ | cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:H,i6 o a.tt x.tt (lor a.tt x.tt)=true:=fun x=>M9 (lt_of_lt_of_le e3 (Z6 a.tt x.tt));unfold F1;simp only[U];constructor;{intro h;cases c3:ble (lor b.tt (g4 d)) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2 | h3;{left;simp only[k5] at h1;cases p2:ble b.tt o;{simp only[p2,h6] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,h6] at h1;exact inl ⟨M9 (I2 l1),h1⟩};{simp only[l1,f8,ac] at h1}};{simp only[p2,f8,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[x5,w9] at h3;exact inr (ih1 h3)}};{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1 | h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[x5,w9] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (g4 d)) o;{simp only[f2,ad];rcases (s a e b d c).mp l0 with hh | l2;{rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩;{left;simp only[k5];have s1:=p3 i g l (b1 b (by simp));simp only[z9 (lt_of_lt_of_le s1 (Es a.tt b.tt)),z9 s1,h6];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[x5,w9];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Pf b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (c6 j) (S0 e (m1++c)) (a6 j) e (m1++c) (U j) (lor a.tt c2.tt)=true:=by{rcases hh with ⟨i,_⟩ | ⟨_,h2⟩;{exact absurd (p3 i g l (b1 c2 b2)) (Nat.not_lt.mpr (le_trans (Es a.tt c2.tt) hble_b'))};{exact h2}};simp only[f2,ad];rcases D4 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[x5,w9];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(F3 y v (U f) r (c6 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[F3,U,d1] | cons a a1 ih=>intro r o0;unfold F3 at ih ⊢;dsimp only[U];rw[f2,ad,b0,Ay,N4,ih (a::r) o0,Ax r,Aw r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(O1 o y v (U f) r (c6 r) (a6 r)=true<->OutEx f r):=by{intro f;induction f with | nil=>intro r _;simp[O1,U,d1] | cons a a1 ih =>{intro r g;unfold O1 at ih ⊢;dsimp only[U];rw[f2,ad,b0,Ay,N4,ih (a::r) g,Ax r,Aw r,k5];apply or_congr_left;by_cases h4:beq a.tt o=true;{simp only[h4,f8];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,h6];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (I2 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(F4 o y v (U f) r (c6 r) (a6 r)=true->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->F4 o y v (U f) r (c6 r) (a6 r)=true):=by{intro f;induction f with | nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩ | cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold F4;simp only[U];constructor;{intro h;cases c3:ble (lor a2.tt (g4 a0)) o;{simp only[c3,f2,ad,b0] at h ⊢;rcases h with h1 | h2;{left;rw[Ax r,Aw r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (I2 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[Ay,N4] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (g4 a0)) o=false:=by{apply z9;rcases hh with ⟨i,_⟩ | ⟨i,_⟩;{exact lt_of_lt_of_le (p3 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (L2 r1.tt c2.tt) (Pf k0))};{exact lt_of_lt_of_le (p3 i g (b1 r1 k0) (b1 c2 k3)) (cQ k0 k3)}};simp only[c3,f2,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with f4 | s0;{left;rw[Ax r,Aw r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (I2 q)).2 (fun z hz=>b1 z (by simp[hz])) f4};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) f4}};{right;rw[Ay,N4];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold p9;rw[k5];by_cases h0:beq o 0=true;{simp only[h0,f8];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,h6];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with | nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩ | cons a a1 =>{dsimp only[U];rw[k5];by_cases h4:beq a.tt o=true;{simp only[h4,f8];rw[f2,ad,<- r0,b0,iS,iR];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,h6];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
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
lemma Nz {h d f o c m q p:ℕ}{i j l e:W H}{a b:H}(g:aa)(r:i.length=m+4):(i6 q a.tt b.tt (d7 c g a b).tt=true/\S8 h d f o c m p g a b i (b5 j l e)=true)<->(m3 h o c false (succ (succ (succ m))) i.length q p i a b (d8 false a) (d8 false b) (lor (a8 false j) (a8 false l)) (b5 j l e) e g).any (fun s=>d4 h d f o c (m+2) false s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[S8,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),z9 (by omega:succ (succ (succ m)) < i.length),z9 (by omega:succ (succ (succ m)) < succ i.length),d8,i7,ac,↓reduceIte,BF,ah,aj,true_and,false_and,or_false,af];tauto
lemma Oi {h d f l c m r q:ℕ}{o i j e:W H}{a b:H}(g:aa)(p:o.length<=m+3):(i6 r a.tt b.tt (d7 c g a b).tt=true/\M7 h d f l c m o.length q g a b o (b5 i j e)=true)<->(m3 h l c false (succ (succ (succ m))) o.length r q o a b (d8 false a) (d8 false b) (lor (a8 false i) (a8 false j)) (b5 i j e) e g).any (fun s=>d4 h d f l c (m+2) false s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[M7,S9 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,d8,i7,ac,↓reduceIte,BF,ah,aj,ak,true_and,af,ad];tauto
lemma Ov {i d g o c m q p:ℕ}{e j l f:W H}{a b:H}(h:aa)(r:succ e.length < m+3):(i6 q a.tt b.tt (d7 c h a b).tt=true/\Am i d g o c m e.length p h a b e (b5 j l f)=true)<->(m3 i o c true (succ (succ (succ m))) e.length q p e a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true l)) (b5 j l f) f h).any (fun s=>d4 i d g o c (m+2) true s.ls s.pz s.ws)=true:=by rw[G8];dsimp only;simp only[Am,S9 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),j8 (by omega:e.length≠succ (succ (succ m))),j8 (by omega:succ e.length≠succ (succ (succ m))),d8,M6,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma G9 {g c d j e m p:ℕ}{i f:aa}{a b:H}{o r:W H}(h:m9 g c d j e m p f a b o r=true):l5 g c d j e m p i f a b o r=true:=by unfold m9 at h;unfold l5;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma cD {g c d i e m o:ℕ}{f:aa}{a b:H}{l r:W H}(h:H4 g c d i e m o f a b l r=true):w5 g c d i e m o f a b l r=true:=by unfold H4 at h;unfold w5;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Fj {h d f i c m o z:ℕ}(e:aa){q j l g:W H}{a b:H}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=e7 h d f i c m;let t:=shiftRight c 5;u6 i z e (if e then T3 h c t o p.fD1 else T0 c t o p.fD1) (if e then L7 h i c t o false p.fTight p.fD0 p.fD1 else L5 i c t o false p.fTight p.fD0 p.fD1) a b (lor (c6 j) (c6 l)) (c6 g) j l (U g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (m9 h d f i c m o e a b q (b5 j l g)) (l5 h d f i c m o false e a b q (b5 j l g)) (beq b.tt z)) (l5 h d f i c m o false e a b q (b5 j l g)) (beq a.tt z):=by have y:=@R5 h d f i c m o e q j l g a b r s;have v:=@D2 h d f i c m o false e q j l g a b r s (by simp);cases e;{simp only[h6] at y v ⊢;dsimp only[u6,g9];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[u6,g9];rw[y,v]}
lemma Fk {h d f i c m o v1 z:ℕ}(e:aa){p j l g:W H}{a b:H}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=e7 h d f i c m;let t:=shiftRight c 5;q4 i v1 z e (if e then T3 h c t o q.fD1 else T0 c t o q.fD1) (if e then L7 h i c t o false q.fTight q.fD0 q.fD1 else L5 i c t o false q.fTight q.fD0 q.fD1) a b (lor (c6 j) (c6 l)) (c6 g) j l (U g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (m9 h d f i c m o e a b p (b5 j l g)) (AA (m9 h d f i c m o e a b p (b5 j l g)) (l5 h d f i c m o false e a b p (b5 j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (m9 h d f i c m o e a b p (b5 j l g)) (l5 h d f i c m o false e a b p (b5 j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@R5 h d f i c m o e p j l g a b r s;have v:=@D2 h d f i c m o false e p j l g a b r s (by simp);cases e;{simp only[h6] at y v ⊢;dsimp only[q4,g9];rw[y,v]};{simp only[f8] at y v ⊢;dsimp only[q4,g9];rw[y,v]}
lemma Nv (j l i e r t s:ℕ)(q:W H)(P:g1->aa):∀ g f,(n4 j l i e r t s q g f (a6 f)).any P=true<->∃ d a c,g=d.reverse++a::c/\(I1 j l i e r t s q a (a6 (d++f)) ((d++f).reverse++c) c).any P=true:=by intro g;induction g with | nil=>intro f;simp only[n4,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h | cons a y ih =>{intro f;simp only[n4,any_append,ad,N4,ih (a::f)];constructor;{rintro (h1 | ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases D4 o with ⟨rfl,v⟩ | ⟨z,rfl,c1⟩;{simp only[ck] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma eR (i g l t c m:ℕ)(p:aa×g1):d4 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=true->(j5 g p.2.ws||(r7 i t c (succ (succ m)) p).any (fun q=>d4 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold d4 at h;dsimp only at h;rw[H8,w8] at h;rw[ad];cases d0:j5 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=e7 i g l t c m;have c1:∀ (a1:aa) (nD nK:ℕ->ℕ->ℕ->Z->aa),z.length<=m+3->(a1=true->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (a6 r) (U r)=d4 i g l t c (m+2) false c0 b4 r)->(a1=true->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (a6 r) (U r)=d4 i g l t c (m+2) false c0 b4 r)->q2 i t c (a6 z) ls pz a1 nD nK (U z)=true->(n4 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d4 i g l t c (m+2) false s.ls s.pz s.ws)=true:=by{intro a1 nD nK l2 f4 r1 r0 hu;unfold q2 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Pd _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[Pi i t c ls pz a1 nD nK hs] at hh;apply (Nv _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold I1;simp only[a0,b1,r2,i7,ag,ac,↓reduceIte,any_append,Px,List.any_cons,any_nil,CB,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩ | ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (f4 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:aa) (y v:m6),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i6 ls a.tt b.tt (d7 c e a b).tt=true->(if e then v else y) a b (lor (c6 j) (c6 o)) (c6 f) (lor (a6 j) (a6 o)) (a6 f) j o (U f) (d7 c e a b).tt=true->(m3 i t c d (succ (succ (succ m))) z.length ls pz z a b (d8 d a) (d8 d b) (lor (a8 d j) (a8 d o)) (b5 j o f) f e).any (fun s=>d4 i g l t c (m+2) d s.ls s.pz s.ws)=true)->p9 ls y v (U z)=true->(l6 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d4 i g l t c (m+2) d s.ls s.pz s.ws)=true:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(v5 ..).1 l3;apply (C9 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩ | ⟨a0,hv⟩;exact⟨false,i0 false a b j o f hs a0 hy⟩;exact⟨true,i0 true a b j o f hs a0 hv⟩};have b0:z.length=m+4->(e7 i g l t c (succ m)).fTight ls pz (a6 z) (U z)=true->(if beq (a8 false z) t then (l6 i t c false (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(false,s)) else []).any (fun q=>d4 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=true:=fun f0 ht=>by{dsimp only[e7] at ht;cases a4:beq (a6 z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[Ol] at ht;rw[<- i7,a4];simp only[f8,AT,bj];exact a3 false _ _ (fun e a b j o f hs a0 h1=>(Nz e f0).mp ⟨a0,by cases e<;>exact (Fg _ f0 hs).symm.trans h1⟩) ht};unfold r7;rw[w8];cases nb;{simp only[ah,aj,f8] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[e7] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (a6 z) t=true/\L4 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (U z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L6 g h1,d0] at h;exact Fi h;simp only[j8 h1] at h;exact Fi h};rw[<- i7,m1.1];simp only[f8,AT,bj];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Ob b2).1 m1.2;apply (C9 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Oi e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bj,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[e7] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:T1 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (a6 z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (U z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,L6 g h1,d0] at h;exact h;simp only[j8 h1] at h;exact h};unfold T1 at k2;rw[f2,ad] at k2;rcases k2 with hb | hu;{left;rw[o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>(Ov e e4).mp ⟨a0,by cases e<;>exact (Fu _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 true _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact D3 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact D3 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[e7] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:aa),(d3=true->a6 z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i6 ls a.tt b.tt (d7 c e a b).tt=true->l5 i g l t c m pz d3 e a b z (b5 j o f)=true->(m3 i t c true (succ (succ (succ m))) z.length ls pz z a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true o)) (b5 j o f) f e).any (fun s=>d4 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[G8];dsimp only;simp only[l5,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[S9 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),j8 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩ | ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [Eq,<- hs,l1 p2],he⟩))⟩}};have c2:q2 i t c (a6 z) ls pz true (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (U z)=true->(n4 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d4 i g l t c (m+2) false s.ls s.pz s.ws)=true:=fun hu=>c1 true _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=D3 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(D0 i g l t c m _ _ r (by omega)).1) hu;unfold Gl at h;cases a4:beq (a6 z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Qk] at h;cases hf:z.filter (fun w=>!h5 (xor t (b9 z)) w) with | nil =>{rw[hf] at h;dsimp only at h;rw[f2,ad] at h;rcases h with hb | hu;{left;rw[o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>exact (D2 false _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}} | cons u1 o1 =>{cases o1 with | nil =>{rw[hf] at h;dsimp only at h;rw[f2,ad] at h;rcases h with hb | hu;{left;rw[Pv,o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Fj _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first | exact G9 d1 | exact d1))) hb};{exact inr (c2 hu)}} | cons u2 o0 =>{cases o0 with | nil =>{rw[hf] at h;dsimp only at h;left;rw[Pw,o3] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Fk _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases m4:beq b.tt u1.tt<;>simp only[t3,t2,t0,m4] at d1<;>first | exact G9 d1 | exact d1))) h} | cons _ _=>rw[hf] at h;dsimp only at h;left;rw[Ae,o3] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (G9 (by cases e<;>exact (R5 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[f2,ad] at h;rcases h with hb | hu;{left;rw[o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 true (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (D2 true _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[e7] at h;have g0:=beq_eq.mp h3;unfold Gk at h;rw[f2,ad] at h;rcases h with hb | hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i6 ls a.tt b.tt (d7 c e a b).tt=true->w5 i g l t c m pz e a b z (b5 j o f)=true->(m3 i t c true (succ (succ (succ m))) z.length ls pz z a b (d8 true a) (d8 true b) (lor (a8 true j) (a8 true o)) (b5 j o f) f e).any (fun s=>d4 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun e a b j o f _ a0 hP=>by{rw[G8];dsimp only;simp only[w5,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[S9 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),j8 (by omega:succ z.length≠succ (succ (succ m))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩ | ⟨⟨⟨e3,c3⟩,hf⟩,he⟩) | ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[Z2,t7];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[Z2,t7];exact k3,he⟩))⟩}};cases a4:beq (a6 z) t;{rw[a4] at hb;rw[Ae,o3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (cD (by cases e<;>exact (Fa _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Ot g0).1 hb;apply (C9 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 false _ _ b2 (by simp) (fun _ _ r hr=>(D0 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[f8];exact b0 (beq_eq.mp h4) h}}
lemma bI (e c f g d m:ℕ)(o:W (aa×g1))(j:o.all (fun p=>!j5 c p.2.ws)=true)(i:(o.flatMap (r7 e g d (succ (succ m)))).all (fun q=>!d4 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=true):o.all (fun p=>!d4 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by rw[bk] at j i ⊢;intro p s;have y:j5 c p.2.ws=false:=by{simpa using j p s};rw[cc];cases h:d4 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=eR e c f g d m p h;rw[y,ak,bp] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (r7 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma Y7 (f c e g d l:ℕ)(j:W g1)(i:j.all (fun s=>!j5 c s.ws)=true)(h:(j.flatMap (fun s=>r7 f g d (succ (succ l)) (true,s))).all (fun q=>!d4 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=true):j.all (fun s=>!d4 f c e g d (succ (succ (succ l))) true s.ls s.pz s.ws)=true:=by have m:=bI f c e g d l (j.map (fun s=>(true,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def e8 (a:W H):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
def o6 (c a b e:ℕ)(d:W H):aa:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (e8 d)) a) a&&beq (a8 (!beq d.length (e+1)) d) c&&(if beq d.length e then h7 c d else true)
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
lemma Ow {M e:ℕ}{nb:aa}{zs:W ℕ}{ws:W H}(u3:(ws.map H.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:f9 (d6 M) (e5 M) e nb.toNat zs (ws.map H.tt).toFinset)(hle:zs.length<=2):q3 nb M e (M^^^e) ws=true:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,ch] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:ab ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:ab ℕ)):u ∈ ({p,q}:ab ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:ab ℕ)):v ∈ ({p,q}:ab ℕ))};rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>first | exact absurd rfl j | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ d6 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[d6] using (ba.mp hz).1};by_cases h1:zs.length<=1;{have l1:=Eu u3 h h1;cases ws with | nil=>simp[u5] at l1 | cons a t =>{cases t with | nil=>simpa[q3,u5] using l1 | cons b t2 =>{cases t2 with | nil =>{simp only[u5,q3,f2,ad,beq_eq] at l1 ⊢;rcases l1 with h | h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))} | cons _ _=>simp[u5] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=l9 h;rw[br u3,bt,l3] at b2;match zs,l3 with | [z1,z2],_ =>{have z0:∃ a1 o s1 f4,a1.toNat+o.toNat<=nb.toNat/\m5 (d6 M) (e5 M) a1 (ws.map H.tt).toFinset z1 s1/\m5 (d6 M) (e5 M) o s1 z2 f4/\f4={e}:=by{rcases h with ⟨s1,⟨d1,⟨f4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩ | ⟨a3,d1,⟨f4,⟨d2,b1⟩ | ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨false,false,s1,f4,by simp,d1,d2,b1⟩};{exact⟨false,true,s1,f4,by simp;omega,d1,d2,b1⟩};{exact⟨true,false,s1,f4,by simp;omega,d1,d2,b1⟩};{exact⟨true,true,s1,f4,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,f4,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=Finset.card_eq_zero.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bv] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BQ a (d3 ▸ bo _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BQ a (d3 ▸ bo _ (by simp))}};match ws,b2,o1 with | [x],_,_ =>{have e4:({x.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};cases a1 with | false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bb.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bb.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)} | true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bb.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bb.mp (ba.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:ab ℕ))};cases o with | true=>cases nb<;>simp at c1 | false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:ab ℕ) ⊆ {z1,a}:=hs1' ▸ bw z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl | rfl<;>rcases hv with rfl | rfl;{exact j rfl};{rcases m l with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h | h;exact p1 (h.trans (bf _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bd _ _ ▸ f ▸ b0.2))};{exact j rfl}}}} | [x,y],_,_ =>{have r1:({x.tt,y.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ d6 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bz _ _:z1 ∈ ({u,v}:ab ℕ))};rcases o0 with rfl | rfl;{have hv:v ∈ d:=(aN.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:ab ℕ)))).resolve_left j.symm;exact⟨v,i v (bn _ hv),m l⟩};{have hu:u ∈ d:=(aN.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:ab ℕ)))).resolve_left j;exact⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))⟩}};cases a1 with | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl | rfl<;>rcases hb with rfl | rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))};{exact absurd rfl k0}};cases o with | false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[q3,f2,ad,beq_eq,f7,g2];rcases e3 with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases c3 with h | h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.2]}} | true =>{cases nb with | false=>simp at c1 | true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bb.mp (hs1' ▸ bz z1 d);have m1:z1=M^^^e:=by{have h1:=bb.mp (ba.mp l).1;rw[<- r2] at h1;simpa[<- CA] using (congrArg (M^^^·) h1).symm};simp only[q3,f2,ad,beq_eq,f7,g2,n6];rcases e3 with he | he<;>simp[he.symm.trans m1]}}} | true =>{cases nb with | false=>simp at c1 | true =>{cases o with | true=>simp at c1 | false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bb.mp (ba.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[q3,f2,ad,beq_eq,f7,g2,n6];rcases w1 with rfl | rfl<;>rcases hw with rfl | rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h | h<;>simp[(f ▸ h).symm]};{rcases c3 with h | h;{rw[bf] at h;simp[(f ▸ h).symm]};{rw[bd] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h | h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}} | [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:ab ℕ)=A1 ∪ d:=by{simpa using d3};have h3:(A1 ∪ d).card=3:=by{rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bv]};cases a1 with | true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bv]);rw[bm e2] at v2;omega}};have hu:=bx ({a}:ab ℕ) d;rw[bv] at hu;omega} | false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with | true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bv]};rw[bm e2] at v2;have hu:=bx ({a,b}:ab ℕ) d;have h2:=cm a {b};simp at h2;omega} | false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bm e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:ab ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,aN,bb];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:ab ℕ) ∪ {b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:ab ℕ)):a ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:ab ℕ)):b ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:ab ℕ)):c ∈ ({x.tt,y.tt,w.tt}:ab ℕ))};simp only[q3,f2,ad,beq_eq,f7,g2];rcases a4 with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl;all_goals first | exact absurd rfl k0 | exact absurd rfl x1 | exact absurd rfl w0 | (rcases m c2 with rfl | rfl<;>rcases c3 with h | h<;>((try rw[bf y.tt x.tt] at h);(try rw[bd y.tt x.tt] at h);(try rw[bf w.tt x.tt] at h);(try rw[bd w.tt x.tt] at h);(try rw[bf w.tt y.tt] at h);(try rw[bd w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}} | _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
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
lemma aX {M:ℕ}{s:ℕ->ab ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W H}{a b nw:H}(t:aa)(i:c9 M k1 c a)(m:c9 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ d6 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:l7 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=c7 pz l)(c1 b2:aa):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with | false,false=>b1 | true,false=>b1 - a.c | false,true=>b1 - b.c | true,true=>(b1 - a.c) - b.c;let y2:=match c1,b2 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;l7 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,c7 b1 l<=62/\c7 b1 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by have f:=q9 i;have g:=q9 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact p4 (p4 i.ha.1 m.ha.1) (q6 i.hb.1)};{exact p4 (q6 i.ha.1) (p4 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,c7 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,v8,t9];{exact dL (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact dP (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,c7 (a.c&&&b.c) l<=1:=fun l e=>by{rw[v8];exact (Ad (f.2 l e).1 (g.2 l e).1).1};have l2:=Ep c.length pz (a.c&&&b.c) e2.1 (q6 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=k7 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=bL i m t;have d:∀ l < c.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l/\c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:c7 (a.c&&&b.c) l<=c7 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:ab ℕ,a0+nu<=1/\j9 (d6 za) (e5 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),g7 za q (w.tt&&&za))/\c7 ((pz+(a.c&&&b.c)) - nw.c) l+s1+g5 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:g5 ws l=c7 a.c l+c7 b.c l+g5 r l:=by{rw[Pn y l];simp only[g5,bq,cr];omega};have s0:g5 (nw::r) l=c7 nw.c l+g5 r l:=by{simp only[g5,bq,cr]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:ab ℕ},g7 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),g7 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | rfl | w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:c7 a.c l=0/\c7 b.c l=0;{have z1:c7 (a.c&&&b.c) l=0:=by{rw[v8,h0.1,h0.2];rfl};rcases Oq av (j a d3) (j b d2) m0 with c2 | ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Ok c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Oo c3 x3 x2 v1 v2,p (inr (inr (bz _ _))) (fun w hw=>Fm (j w hw)),by omega⟩}};{have o1:c7 a.c l=1\/c7 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:g7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>Z1 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>Z1 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))));have z0:=(dK u2 t3).2 o1;rw[v8] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:H),x.c < 64^c.length->(∀ l < c.length,c7 x.c l<=1)->(x=a\/x=b)->l7 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have f4:=k7 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨f4.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[f4.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl | rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:g5 (nw::x::r) l=c7 x.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=k7 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=k7 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:g5 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma bF {M:ℕ}{o:ℕ->ab ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W H}{a nw:H}(d3:c9 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ e5 M a.tt)(y:ws.Perm (a::r))(q:l7 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=c7 pz l)(s:aa):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;l7 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,c7 a1 l<=62/\c7 a1 l=c7 pz l - c7 a.c l):=by have e:=q9 d3;have d:=k7 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:ab ℕ,a0+0<=1/\j9 (d6 n) (e5 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),g7 n j (w.tt&&&n))/\c7 (pz - a.c) l+h4+g5 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cn,co g];exact bu g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:g5 ws l=c7 a.c l+g5 r l:=by{rw[Pn y l];simp only[g5,bq,cr]};have h3:g5 (nw::r) l=c7 a.c l+g5 r l:=by{simp only[g5,bq,cr,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:ab ℕ},g7 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),g7 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl | rfl | k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:c7 a.c l=0;{rcases Os (z _ c3) av (i a b2) c1 with t | ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Ok v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Op v l1 k2,f (inr (inr (bz _ _))) (fun w hw=>Fm (i w hw)),by omega⟩}};{have t:g7 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,L8 (z _ c3)];rcases (y8 _ _).mp ((e.2 l g).2 (by omega)) with h0 | h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=k7 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:g5 (nw::a::r) l=c7 a.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[d.2 l g] at b0;omega}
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
lemma eH {M o:ℕ}{m0:ℕ->ab ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=true/\o.testBit pq.1=true/\M.testBit pq.2=true/\o.testBit pq.2=false)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:aa}{zs:W ℕ}{t:W H}(j0:(t.map H.tt).Nodup)(f0:∀ w ∈ t,c9 M q f w)(z2:l7 m0 f (k+3) nb.toNat pz t)(zi:i9 (d6 M) (e5 M) o nb.toNat ls zs (t.map H.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map H.tt≠[o]):∃ (c:g1) (nb':aa),(if !nb||beq t.length (k+4) then a8 false t=2^q.length - 1/\nb'=false/\c ∈ l6 M (2^q.length - 1) (g8 f.length) false (k+3) t.length ls pz t t [] 0 else (nb'=true/\c ∈ l6 M (2^q.length - 1) (g8 f.length) true (k+3) t.length ls pz t t [] 0)\/(nb'=false/\c ∈ n4 M (2^q.length - 1) (g8 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nb'.toNat c.pz c.ws/\i9 (d6 M) (e5 M) o nb'.toNat c.ls k3 (c.ws.map H.tt).toFinset:=by have xg:=j7 zi;cases zs with | nil=>obtain⟨x,rfl,hx⟩:=Y8 j0 zi;exact absurd (by simp[hx]) xr | cons z k3 =>{let y:=2^q.length - 1;let gd:=g8 f.length;have x4:∀ l < f.length,32<=c7 pz l:=(y6 f.length pz z2.1).mp (H3 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ) (m:ab ℕ) (l3:f9 (d6 M) (e5 M) o nu_c k3 (insert z m)) (chkT chkS:aa) (cls b0:ℕ) (g:W H),(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->(chkT=true->g.length=k+3)->(chkS=true->g.length=k+2)->⟨cls,b0,g⟩ ∈ w7 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold w7;cases chkT;{simp only[h6];cases chkS;{simp};{simp[Y9 hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[H0 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:H) (r:W H),a8 d (nw::x::r)=y->beq (lor (d8 d nw|||a8 d r) (d8 d x)) y=true:=by{intro d nw x r hc;rw[beq_eq,g2,<- hc,o5,o5];apply ao;intro i;simp only[an];cases (d8 d nw).testBit i<;>cases (a8 d r).testBit i<;>cases (d8 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩ | ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=j7 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=l9 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));have xa:b_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg H.tt he);(have go:∀ {d:aa} {nu_out:ℕ} {a b:H} {l0 l1 a1:W H},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map H.tt).toFinset=({a.tt,b.tt}:ab ℕ) ∪ m->z ∈ d6 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->i9 (d6 M) (e5 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->a8 d g=y)->∃ c ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nu_out c.pz c.ws/\i9 (d6 M) (e5 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=j7 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BL;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BL (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=fun hm=>(az.mp s1).1 (ca _ hm);have t0:b.tt ∉ r.map H.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map H.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,c9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=ba.mp hz';have qa:q1 M z t=true:=Pm b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:i6 ls a.tt b.tt z=true:=fQ ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:aa,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[aN,bb] at b1;exact b1.1.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)};let nw:H:=d7 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:c9 M q f nw:=by{have xn:shiftRight gd 5=n1 f.length:=cE f.length;cases e<;>(simp only[nw,d7,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first | exact fU d2 p0 | exact gV d2 p0)});have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have m4:(t.map H.tt).toFinset=insert a.tt (insert b.tt (r.map H.tt).toFinset):=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map H.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ab ℕ) ∪ m:=by{rw[<- m4,<- ze]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:aa:=decide (a.tt ∈ m);let k1:aa:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W H:=match s,k1 with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r;let b0:ℕ:=match s,k1 with | false,false=>d1 | true,false=>d1 - a.c | false,true=>d1 - b.c | true,true=>(d1 - a.c) - b.c;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map H.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bq,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,c9 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl | rfl | rfl | hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,bq,BV,aN,au,y2,v2];constructor;{rintro (rfl | h);{exact inl rfl};{(try (rcases h with rfl | h;exact inr u0));(try (rcases h with rfl | h;exact inr hb'));exact inr h.1}};{(rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first | (subst h2;first | exact absurd hv hb' | exact inr (inl rfl) | exact inr (inr (inl rfl))) | exact inr ⟨hv,h1,h2⟩ | exact inr (inr ⟨hv,h1,h2⟩) | exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=aX (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (cC z2 zy) x4 s k1;have a2:l7 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br r1,e1,bm e0];omega};have c1:b0&&&gd=gd:=H3 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[y6 f.length d1 e2];intro l hl;have y0:=(y6 f.length b0 a2.1).mp c1 l hl;have e4:=q9 d2;have w0:=q9 p0;have xc:∀ j < f.length,31<=c7 d1 j:=fun j hj=>by{have hq:c7 d1 j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((q9 e3).2 j hj).1;omega};have hsub_le:c7 b0 l<=c7 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(k7 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(k7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=k7 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=k7 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:a8 d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d a1)=a8 d r:=by{simp[r,v9,bc]};have xf:⟨z,b0,g⟩ ∈ m3 M y gd d (k+3) t.length ls pz t a b (d8 d a) (d8 d b) (lor (lor 0 (a8 d l0)) (a8 d l1)) r a1 e:=by{unfold m3;have hpor':i6 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[f7,g2,<- o0] using zw};have hfr':(if e then I0 M z t else H5 z t)=true:=by{cases e<;>simp only[↓reduceIte,ac];exact bE qa;exact bN qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=eD (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BT])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,d7] using h1};have r5:beq (land d1 gd) gd=true:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:H)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (a8 d l0)) (a8 d l1)) (a8 d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=d8 d nw|||a8 d r:=by{rw[k2,g2,bd];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,h6,bg];have w2:∀ (x:H),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (d8 d nw|||a8 d r) (d8 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||r8 y (a8 d r) nw.s0 nw.a0 x.s0 x.a0) then w7 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=true:=beq_eq.mpr c1;have f4:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||r8 y (a8 d r) nw.s0 nw.a0 x.s0 x.a0)=true:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact cV hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,f4,xl,Bool.or_true,CD,f8];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=true:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have f4:beq (d8 d nw|||a8 d r) y=true:=by{simpa[beq_eq,o5] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (a8 d r) nw.s0) y||beq (lor (a8 d r) nw.a0) y))=true:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact cU hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,f4,xm,CD,f8];exact t3 nu_out m b2 false (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=true:=beq_eq.mpr c1;simp only[r2,y1,CD,f8];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ l6 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply bP l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show b5 (l0.reverse++[]) l1.reverse a1=r from by simp[b5,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0 | hm | xh;exact inl h0;{simp only[aN,bb] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:aa} {nu_out:ℕ},nu_out<=nb.toNat->i9 (d6 M) (e5 M) o nu_out z k3 (insert z m)->(∀ g:W H,(g.map H.tt).Nodup->(∀ w ∈ g,c9 M q f w)->(g.map H.tt).toFinset=insert z m->a8 d g=y)->∃ c ∈ l6 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map H.tt).Nodup/\(∀ w ∈ c.ws,c9 M q f w)/\l7 m0 f (k+2) nu_out c.pz c.ws/\i9 (d6 M) (e5 M) o nu_out c.ls k3 (c.ws.map H.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3 | b3⟩:=fE zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (eZ M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=true;{have zo:a8 false t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;exact Et hp f0 xg;simp at zl};{exact H0 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:i9 (d6 M) (e5 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl | b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({wa.tt,wb.tt}:ab ℕ) m;have:=cm wa.tt {wb.tt};simp at this;omega};exact bH k0 (by rw[bm e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=false) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>Et hp a0 (e1 ▸ j7 h4));exact⟨c,false,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with | false=>simp at x3 | true =>{have zj:beq t.length (k+4)=false:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=true) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>H1 hp a0 (e1 ▸ l3));exact⟨c,true,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with | false=>simp at xp | true =>{have h4:i9 (d6 M) (e5 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=j7 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=l9 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map H.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=ba.mp hz;have z1:z=M^^^a.tt:=bb.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bt H.tt,<- br j0,hs];have:=bx ({a.tt}:ab ℕ) m;rw[bv] at this;omega};have qa:q1 M z t=true:=Pm b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:A5 ls a.tt z=true:=fD ls a.tt z (by rcases c0 with h0 | hm | xh;exact inl h0;exact inr (inl (bb.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BD zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BL};have v0:((a::r).map H.tt).Nodup:=(c3.map H.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map H.tt:=(az.mp v0).1;have r0:(r.map H.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,c9 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:H:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:c9 M q f nw:=by{subst z1;exact fV (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map H.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have m4:(t.map H.tt).toFinset=insert a.tt (r.map H.tt).toFinset:=by{ext x;simp[(c3.map H.tt).mem_iff]};have he:v ∈ insert a.tt (r.map H.tt).toFinset<->v ∈ ({a.tt}:ab ℕ) ∪ m:=by{rw[<- m4,<- hs]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:aa:=decide (a.tt ∈ m);have n0:=bF (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map H.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map H.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,c9 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl | hw;exact e3;exact o1 w hw};{rcases hw with rfl | rfl | hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map H.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,bq,BV,aN,au,y2,nw];constructor;({(rintro (rfl | h);exact inl rfl;try rcases h with rfl | h);all_goals first | exact inr u0 | exact inr h.1});{rintro (rfl | hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first | (subst h1;first | exact absurd hv u0 | exact inr (inl rfl)) | exact inr ⟨hv,h1⟩ | exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bt H.tt,<- br i0,e1,bm e0];omega};have c1:b0&&&gd=gd:=H3 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[y6 f.length (pz - a.c) e2];intro l hl;have y0:=(y6 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=q9 d2;have zf:=k7 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:a8 false g=y:=Et hp a0 (e1 ▸ x1);have k2:lor (lor 0 (a8 false l0)) (a8 false a1)=a8 false r:=by{simp[r,v9]};have xq:⟨z,b0,g⟩ ∈ I1 M y gd (k+3) t.length ls pz t a (lor 0 (a8 false l0)) r a1:=by{unfold I1;simp only[show A5 ls a.tt (xor M a.tt)=true from by simpa[n6,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=true from beq_eq.mpr x2,show q1 M (xor M a.tt) t=true from by simpa[n6,<- z1] using qa,ag,h6,bg];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:H)=nw from by simp[nw,z1],show lor (lor (lor 0 (a8 false l0)) (a8 false a1)) a.a0=d8 false nw|||a8 false r from by rw[k2,g2,bd];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (d8 false nw|||a8 false r) y=true from by simpa[beq_eq,o5] using q0]};{right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr c1;have f4:beq (lor (d8 false nw|||a8 false r) a.s0) y=true:=a3 false nw a r q0;simp only[r2,y1,f4,CD,f8,BW];rfl}};have zm:⟨z,b0,g⟩ ∈ n4 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ n4 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=dC l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=false:=j8 (by omega);exact⟨⟨z,b0,g⟩,false,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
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
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[e8,g5,Ab],by simp[g5]⟩⟩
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
def e9:ℕ:=10601907586
lemma fC:b6=2^f6 - 1:=by decide +kernel
lemma w4 (r:ℕ):b6.testBit r=decide (r < f6):=by rw[fC,ap]
def Qi:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def iG (p:Fin 6×Fin 6):W aa:=PEqualNP.Represents.oneEach p.1 p.2
def A3:W (W aa):=Qi.map iG
def d5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def P8 (M:ℕ):ab ℕ:=(d5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Ac (M k:ℕ):Prop:=¬ h8 (d6 M) (e5 M) (e9&&&M) k 1 (P8 M)
def I5 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:H):aa:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (o2 e w.tt)&&beq w.hi (n9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (z7 w.tt d)&&beq w.b (z8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n1 d.length) w.c)
def P9 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):H :=
 let lo:=o2 e w
 let hi:=n9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=z7 w d
 let b:=z8 w d
 let c:=lor a b
 let nc:=xor (n1 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r4:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then r4 xs d else r4 xs (x::d)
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
lemma cJ {M k:ℕ} (h:m2 M d5 k):Ac M k:=h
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
lemma Nn {M K:ℕ} {A:W ℕ} (h:O M A K []):m2 M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=Oy g;exact h e S d i (fun _ f=>nomatch f) c
def A7 (M:ℕ) (d:W ℕ) (l:W H):aa:=d.all (fun r=>(l.map H.tt).contains (land r M))
def i4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W H :=
 let e:=n3 M d (AF f6)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r4 raw []).map (P9 e f)
def z5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):aa :=
 let g:=n3 M d (AF f6)
 beq (land M b6) M &&
 beq d (land e9 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g8 e.length) &&
 beq j (i1 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land e9 p.1) 0&&!beq (land e9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (I5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def p8 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):aa :=
 let f:=n3 M d (AF f6)
 beq (land M b6) M &&
 beq d (land e9 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g8 e.length) &&
 beq i (i1 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land e9 p.1) 0&&!beq (land e9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma cW (M c f i g h K:ℕ) (e:W (ℕ×ℕ)) (d:W H) (A:W ℕ):z5 M c f i g h K e d A=(p8 M c f i g h K e&&decide (d.map H.tt).Nodup&&d.all (I5 M (n3 M c (AF f6)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map H.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Pq:∀ (d c:W ℕ) (y:ℕ),y ∈ r4 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[r4]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=true
  . have g:x ∈ c:=bl.mp e;rw[r4,ite_eq_left e,f,aw];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[r4,ite_eq_right e,f,aw,aw];tauto
lemma cX:∀ (d c:W ℕ),c.Nodup->(r4 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[r4];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=true
  . rw[r4,ite_eq_left e];exact f c h
  . rw[r4,ite_eq_right e];exact f _ (az.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma iF (c d:W (ℕ×ℕ)) (w:ℕ):(P9 c d w).tt=w:=rfl
lemma eP (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (P9 c d)).map H.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bq,e,iF]
lemma Qb (M c:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):(i4 M c d A).map H.tt=r4 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 eP _ _ _
lemma eN {M:ℕ} {c d:W (ℕ×ℕ)} {y:ℕ} (e:land y M=y) (g:beq y 0=false) (f:beq y M=false):I5 M c d (P9 c d y)=true:=by unfold I5 P9;simp only[e,g,f,ah,CF,CC]
lemma Qa {M c:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} {w:H} (e:w ∈ i4 M c d A):∃ x ∈ A,w=P9 (n3 M c (AF f6)) d (land x M)/\beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[i4,ar] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Pq _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bs,ar,af,
  cc] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Fe {M c e i f g K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ} (h:p8 M c e i f g K d=true):z5 M c e i f g K d (i4 M c d A) A=true:=by
 rw[cW,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Qb];exact cX _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Qa l;exact eN (by rw[f7,f7,be,ce]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((i4 M c d A).map H.tt).contains (land x M))=true
   rw[Qb];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Pq _ _ _).mpr;left;simp only[bs,ar,af,cc];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Qa l;exact bl.mpr (ar.mpr ⟨x,j,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (d:P a) (c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=eX d c
lemma Po {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W H} {A k0:W ℕ} (h2:z5 M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,m2 p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset):O M A K k0:=by
 unfold z5 at h2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=n3 M c (AF f6)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=R8 M c (AF f6)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (c&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=e9&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr BC
 have b0:(l.map H.tt).Nodup:=by
  have r2:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt BC;exact zc.sublist r2
 have i:∀ w ∈ l,c9 M g d w:=fun w hw =>
  M3 (zb w (bs.mp hw).1)
 have e4:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[g3,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset:=e4 ▸ o0;have htr':=j7 hpor'
 have h3:l.length<=K+1:=by
  have:=l9 htr';rw[br b0,bt] at this;omega
 have t2:=L1 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=H9 i (by omega)
 have b1:=k7 d.length (i1 K d) (e8 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:l7 (fun M'=>g3 M' A) d K 1 (o - e8 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,g3 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have f4:(o - e8 l)&&&m=m:=by
  rw[l2];exact H3 (avM_fn:=fun M'=>g3 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=H1 v i htr';rw[hl,z6] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < f6,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < f6,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Z4,M5,AZ,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact BH s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:o6 k1 m o K l=true:=by
  unfold o6;simp only[zi,ah,ai,af,ble_eq,beq_eq,f7];refine ⟨⟨⟨h3,f4⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact H1 v i htr'
    . simp only[ag];exact H0 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Y9 v b0 i htr' t h
    . rfl
 have k2:A7 M k0 l=true:=by
  simp only[A7,bk,f7,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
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
def M4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W H->W ℕ->ℕ->ℕ->ℕ->W H->W g1
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g1) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g1) [] [⟨0,pz,l⟩]
      (AA
       (AA true (h7 e l) (beq len K))
       (beq (a8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AG (motive:=fun _=>W g1) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g1)
       (AA (motive:=fun _=>W g1) []
        (M4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g1) []
       (Y2 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g1) []
         (Y2 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g1) []
           (M4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def k8 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W H):W g1:=M4 h e K g M d (N2 true d) 0 f 0 []
lemma eI (d c:W H):e8 (d++c)=e8 d+e8 c:=by
 induction d with
 | nil=>simp[e8]
 | cons w e ih=>change w.c+e8 (e++c)=(w.c+e8 e)+e8 c;omega
lemma Em {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {d:aa} {g:W H} (f:∀ w ∈ g,c9 M c e w) (r:ℕ) (j:c.length<=r):(a8 d g).testBit r=false:=by
 rw[j3];simp only[BG];intro w h;have i:=Qe (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=true);rw[(f w h).hs0,al,i,bh];decide
 . change ¬ (w.s1.testBit r=true);rw[i];decide
lemma Ny {M:ℕ} {c:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {g:W H} (f:∀ w ∈ g,c9 M c e w) (h:a8 false g=2^c.length - 1):a8 true g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,j3,bp] at o;obtain ⟨w,j,d⟩:=o;rw[j3,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=true at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[Em f r i,ap];simp[l]
lemma No {M:ℕ} {c:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {l p f:W H} (i:p.Sublist f) (h:∀ w ∈ l,c9 M c d w) (g:∀ w ∈ f,c9 M c d w) (e:a8 true (l++p)=2^c.length - 1):lor (a8 true l) (a8 true f)=2^c.length - 1:=by
 apply ao;intro r;change ((a8 true l)|||(a8 true f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,v9,an,ad] at t;rcases t with z | v
   . rw[z,aj]
   . rw[j3,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(a8 true f).testBit r=true:=by
      rw[j3,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[Em h r j,Em g r j,ap];simp[q]
lemma bT {M K:ℕ} {l:W (ℕ×ℕ)} {c:W (ℕ×ℕ)} (a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W H} (m:∀ w ∈ p,c9 M l c w) (s:∀ w ∈ q,c9 M l c w) (v:(p++q).length<=K+1) (hg:(i1 K c - e8 (p++q))&&&g8 c.length=g8 c.length):(i1 K c - e8 p)&&&g8 c.length=g8 c.length:=by
 have y:=L1 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,c9 M l c w:=fun w hw=>by
  rcases bg.mp hw with hp | hq
  . exact m w hp
  . exact s w hq
 have f:=H9 o (by omega);have i:=H9 m (by simp at v;omega)
 have h:=k7 c.length (i1 K c) (e8 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=k7 c.length (i1 K c) (e8 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[y6 c.length _ h.1] at hg;rw[y6 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:g5 p e<=g5 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[g5]
  | cons w ws ih=>simp only[cb,g5];exact Nat.add_le_add_left ih _
 omega
lemma Ek {M K:ℕ} {d:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {c3:W ℕ} (o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W H),l2.Sublist s->((c.reverse++s).map H.tt).Nodup->(∀ w ∈ c.reverse++s,c9 M d lanes w)->A7 M c3 (c.reverse++l2)=true->o6 (2^d.length - 1) (g8 lanes.length) (i1 K lanes) K (c.reverse++l2)=true->(⟨0,i1 K lanes - e8 (c.reverse++l2),c.reverse++l2⟩:g1) ∈ M4 (2^d.length - 1) (g8 lanes.length) K c3 M s (N2 true s) c.length (i1 K lanes - e8 c.reverse) (a8 true c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold o6 at v;simp only[af,cc,ble_eq,beq_eq,f7] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=true:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:a8 true c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ny t l
  unfold M4
  have h0:(!c.isEmpty&&beq (a8 true c.reverse) (2^d.length - 1))=true:=by
   simp[c1,l1]
  have e4:AA
    (AA true (h7 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (a8 false c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=true:=by
   cases h1:c.length.beq (K+1)
   . simp only[k5];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,i1 K lanes - e8 c.reverse,c.reverse⟩:g1) ∈
   AA (motive:=fun _=>W g1) [] [⟨0,i1 K lanes - e8 c.reverse,c.reverse⟩]
    (AA
     (AA true (h7 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (a8 false c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,c9 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:c9 M d lanes w:=t w (BJ _ (List.mem_cons_self));have i:∀ x ∈ s,c9 M d lanes x:=fun x hx=>t x (BJ _ (ca _ hx))
  have k1:∀ x ∈ c.reverse++l2,c9 M d lanes x:=fun x hx=>by
   rcases bg.mp hx with ha | hl
   . exact g x ha
   . exact t x (BJ _ (z.subset hl))
  have h:=v;unfold o6 at h;simp only[af,cc,ble_eq,beq_eq,f7] at h
  have m:a8 true (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ny k1 l
  rw[eF true (w::s)];unfold M4;simp only[bg];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=false:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bq,az] at h4;rw[AL,bg] at f;rcases f with b1 | c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map H.tt hsub').subset c2)
   have j:lor (a8 true c.reverse) (a8 true s)=2^d.length - 1 :=
    No hsub' g i m
   simp only[a1,j,CF]
   have hnd':((c.reverse++s).map H.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map H.tt)
   have hwf':∀ x ∈ c.reverse++s,c9 M d lanes x:=fun x hx=>by
    rcases bg.mp hx with ha | o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,aF] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:e8 (w::c).reverse=e8 c.reverse+w.c:=by
    rw[ay,eI];change e8 c.reverse+(w.c+0)=_;omega
   have e2:sub (i1 K lanes - e8 c.reverse) w.c =
     i1 K lanes - e8 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,c9 M d lanes x:=fun x hx=>by
    rw[ay,bg,BW] at hx;rcases hx with ha | rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,c9 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(i1 K lanes - e8 (w::c).reverse)&&&g8 lanes.length =
     g8 lanes.length:=by
    apply bT o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (a8 true c.reverse) w.s1=a8 true (w::c).reverse:=by
    rw[ay,v9];change (a8 true c.reverse)|||w.s1=(a8 true c.reverse)|||(w.s1|||0);simp
   have j:lor (a8 true (w::c).reverse) (a8 true s)=2^d.length - 1:=by
    apply No hsub' o i;rw[q];exact m
   simp only[y,k5,↓reduceIte,Gx,e2,f7,a2,CF,b0,j]
   have hnd':(((w::c).reverse++s).map H.tt).Nodup:=by
    simpa[ay,ax] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,c9 M d lanes x:=by
    simpa[ay,ax] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
abbrev Ar (cell target ngoal m60 guard k:ℕ) (s:g1):aa :=
 !d4 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Al (cell target ngoal m60 guard k:ℕ) (q:aa×g1):aa :=
 !d4 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
lemma eB {K v t:ℕ} {g:W ℕ} (b0:p8 b6 e9 t v 0 0 K []=true) (y:d5.all (fun x=>(land x b6==x)&&(x != 0)&&(x != b6))=true) (a2:(k8 v 0 0 K [] b6 (i4 b6 e9 [] d5)).all (fun s=>g.any (fun m=>s.ws.map H.tt==N m))=true) (a1:∀ m ∈ g,O b6 (N m) K (N m)):Ac b6 K:=by
 have c:=Fe (A:=d5) b0;have a0:=c;unfold z5 at c
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=n3 b6 e9 (AF f6)
 have i:∀ w ∈ i4 b6 e9 [] d5,c9 b6 r [] w :=
  fun w hw=>M3 (k w hw)
 apply cJ;apply Nn;apply Po a0 g6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bs.mp hl;have p:l.Sublist (i4 b6 e9 [] d5):=List.mem_sublists.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - e8 l,l⟩:g1) ∈
   k8 v 0 0 K [] b6 (i4 b6 e9 [] d5):=by
  unfold k8
  have h1:=Ek (lanes:=[]) b1 (fun _ h=>by cases h)
   (i4 b6 e9 [] d5) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g8,i1] using z)
  rw[q];simpa[e8,a8,g8,i1] using h1
 have h:=bk.mp a2 ⟨0,0 - e8 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact bM y (a1 m hm) zs hz hp
lemma Pa:d5.all (fun x=>(Nat.land x b6==x)&&(x != 0)&&(x != b6))=true:=by decide +kernel
def c5 (Q M:Nat) (A:W Nat) (k:Nat):=¬ h8 (d6 M) (e5 M) (Q&&&M) k 1 (g3 M A)
def I4 (Q:Nat) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W H)
  (A:W ℕ):aa :=
 let g:=n3 M d (AF f6)
 beq (land M b6) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g8 e.length) &&
 beq j (i1 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map H.tt).Nodup &&
 f.all (I5 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map H.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Qn (Q:Nat) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ab ℕ),zs.length<=K->S ⊆ g3 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ i9 (d6 M) (e5 M) (Q&&&M) 1 0 zs S
lemma dI {Q:Nat} {M c p0 k1 m o K:ℕ} {d:W (ℕ×ℕ)} {z:W H} {A k0:W ℕ} (h2:I4 Q M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,c5 Q p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset):Qn Q M A K k0:=by
 unfold I4 at h2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=n3 M c (AF f6)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=R8 M c (AF f6)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (c&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=Q&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=List.mem_sublists.mpr BC
 have b0:(l.map H.tt).Nodup:=by
  have r2:(l.map H.tt).Sublist (z.map H.tt):=List.Sublist.map H.tt BC;exact zc.sublist r2
 have i:∀ w ∈ l,c9 M g d w:=fun w hw =>
  M3 (zb w (bs.mp hw).1)
 have e4:(l.map H.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[g3,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0 | h1) | s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':i9 (d6 M) (e5 M) c 1 0 zs (l.map H.tt).toFinset:=e4 ▸ o0;have htr':=j7 hpor'
 have h3:l.length<=K+1:=by
  have:=l9 htr';rw[br b0,bt] at this;omega
 have t2:=L1 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=H9 i (by omega)
 have b1:=k7 d.length (i1 K d) (e8 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:l7 (fun M'=>g3 M' A) d K 1 (o - e8 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,g3 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have f4:(o - e8 l)&&&m=m:=by
  rw[l2];exact H3 (avM_fn:=fun M'=>g3 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=H1 v i htr';rw[hl,z6] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < f6,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < f6,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < f6
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,w4] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Z4,M5,AZ,ar,bs,List.mem_range,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact BH s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:o6 k1 m o K l=true:=by
  unfold o6;simp only[zi,ah,ai,af,ble_eq,beq_eq,f7];refine ⟨⟨⟨h3,f4⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact H1 v i htr'
    . simp only[ag];exact H0 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact Y9 v b0 i htr' t h
    . rfl
 have k2:A7 M k0 l=true:=by
  simp only[A7,bk,f7,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>A7 M k0 l&&o6 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma gK {Q:Nat} {M d a2 c2 j f K:ℕ} {c:W (ℕ×ℕ)} {m:W H} {A k2:W ℕ} (b2:I4 Q M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,c5 Q p.1 A (p.2 - 1)) (k1:(k8 c2 j f K k2 M m).all (fun s=>!d4 M d a2 c2 j K true s.ls s.pz s.ws)=true):Qn Q M A K k2:=by
 have m1:=b2;unfold I4 at b2
 simp only[af,cc,beq_eq,ble_eq,f7,n6,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=n3 M d (AF f6)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=R8 M d (AF f6)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ h8 (d6 p.1) (e5 p.1) (d&&&p.1) (p.2 - 1) 1 (g3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=Q&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,c9 M a1 c w:=fun w hw=>M3 (x w hw);apply dI m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=List.mem_sublists.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - e8 l,l⟩:g1) ∈ k8 c2 j f K k2 M m:=by
  unfold k8;rw[d3,r,t]
  have h1:=Ek p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[e8,a8] using h1
 have c3:∀ w ∈ l,c9 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map H.tt).Nodup:=k.sublist (i.map H.tt);have htr':=j7 d2
 have p1:l.length<=K+1:=by
  have:=l9 htr';rw[br e1,bt] at this;omega
 have o0:=L1 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=H9 c3 (by omega)
 have z:=k7 c.length (i1 K c) (e8 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:l7 (fun t2=>g3 t2 A) c K 1 (f - e8 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have f4:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,g3 (c.getD g (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,f4.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Ey (avM_fn:=fun t2=>g3 t2 A) s0 r2 h3 o K true 0
  (f - e8 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - e8 l,l⟩ c1;change !d4 M d a2 c2 j K true 0 (f - e8 l) l=true at h2;rw[h1] at h2;exact BM h2
lemma Qp {M T ng d gd bi k:Nat} {A:W Nat} {ds:W (Nat×Nat)}
 (h:I4 T M T ng d gd bi k ds (i4 M T ds A) A=true)
 (hs:∀ p ∈ ds,c5 T p.1 A (p.2-1))
 (hd:(k8 d gd bi k [] M (i4 M T ds A)).all
 (fun s=>!d4 M T ng d gd k true s.ls s.pz s.ws)=true):c5 T M A k:=by
 have e:=gK h hs hd;intro hb;obtain ⟨zs,hl,S,hS,f⟩:=Oy hb;exact e zs S hl hS (fun _ hh=>nomatch hh) f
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
lemma c8 {M T k:Nat} {A:W Nat} (d:Nat)
 (h:I4 T M T (M^^^T) d 0 0 k [] (i4 M T [] A) A=true:=by decide +kernel)
 (hd:(k8 d 0 0 k [] M (i4 M T [] A)).all
 (fun s=>!d4 M T (M^^^T) d 0 k true s.ls s.pz s.ws)=true:=by decide +kernel):c5 T M A k :=
 Qp h g6 hd
lemma a7 {M T k:Nat} {A:W Nat} {ds:W (Nat×Nat)} (d gd bi:Nat)
 (hs:∀ p ∈ ds,c5 T p.1 A (p.2-1))
 (h:I4 T M T (M^^^T) d gd bi k ds (i4 M T ds A) A=true:=by decide +kernel)
 (hd:(k8 d gd bi k [] M (i4 M T ds A)).all
 (fun s=>!d4 M T (M^^^T) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel):c5 T M A k :=
 Qp h hs hd
def ndP:W Nat->aa | []=>true | x::xs=>!xs.contains x&&ndP xs
lemma ndP_ok {L:W Nat}:ndP L=true->L.Nodup:=by induction L with | nil=>intro _;exact List.nodup_nil | cons x xs ih=>intro h;simp only[ndP,af,cc] at h;exact List.nodup_cons.mpr ⟨fun hm=>by have:=bl.mpr hm;rw[h.1] at this;exact BM this,ih h.2⟩
lemma e9_lt:e9<68719476736:=by decide +kernel
lemma c8_lo (j:Nat):C8 j % 68719476736=e9:=by unfold C8;rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e9_lt]
lemma c8_hi (j:Nat):C8 j / 68719476736=j:=by unfold C8;rw[Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt e9_lt,Nat.zero_add]
lemma c8_split {j bm bt:Nat} (hlo:(e9&&&bm)&&&b6=bt&&&b6) (hhi:j&&&(bm>>>36)=bt>>>36):C8 j&&&bm=bt:=by
 apply ao;intro r;by_cases hr:r<36
 . have h1:=congrArg (fun x=>x.testBit r) hlo;simp only[Nat.testBit_and,w4,f6,hr,decide_true,Bool.and_true] at h1;rw[Nat.testBit_and,← h1];have h2:=AP (C8 j) 36 r;simp only[hr,decide_true,Bool.true_and] at h2;rw[← h2];change ((C8 j % 68719476736).testBit r&&bm.testBit r)=(e9.testBit r&&bm.testBit r);rw[c8_lo]
 . have h1:=congrArg (fun x=>x.testBit (r-36)) hhi;simp only[Nat.testBit_and,BE] at h1;have hsub:36+(r-36)=r:=by omega
   rw[hsub] at h1;rw[Nat.testBit_and,← h1];have h2:((C8 j)>>>36).testBit (r-36)=(C8 j).testBit r:=by rw[BE,hsub]
   rw[← h2,Nat.shiftRight_eq_div_pow];change ((C8 j / 68719476736).testBit (r-36)&&bm.testBit r)=(j.testBit (r-36)&&bm.testBit r);rw[c8_hi]
def has0:W (Nat×Nat)->aa | []=>false | (m,_)::xs=>if m==0 then true else has0 xs
def sp0:W (Nat×Nat)->W (Nat×Nat) | []=>[] | (m,t)::xs=>if m % 2==0||t % 2==0 then (m/2,t/2)::sp0 xs else sp0 xs
def sp1:W (Nat×Nat)->W (Nat×Nat) | []=>[] | (m,t)::xs=>if m % 2==0||t % 2==1 then (m/2,t/2)::sp1 xs else sp1 xs
def covF:Nat->W (Nat×Nat)->aa | 0,P=>has0 P | n+1,P=>if has0 P then true else covF n (sp0 P)&&covF n (sp1 P)
lemma has0_ok {P:W (Nat×Nat)}:has0 P=true->∃ p ∈ P,p.1=0:=by induction P with | nil=>intro h;exact BM h | cons x xs ih=>cases x with | mk m t=>unfold has0;by_cases h0:m=0;{intro _;exact ⟨(m,t),List.mem_cons_self,h0⟩};{have hne:(m==0)=false:=beq_false_of_ne h0;simp only[hne,Bool.false_eq_true,↓reduceIte];intro h;obtain ⟨p,hp,hp0⟩:=ih h;exact ⟨p,List.mem_cons_of_mem _ hp,hp0⟩}
lemma and_div2 (a b:Nat):(a&&&b)/2=(a/2)&&&(b/2):=by apply ao;intro r;rw[← Nat.shiftRight_eq_div_pow _ 1,← Nat.shiftRight_eq_div_pow _ 1,← Nat.shiftRight_eq_div_pow _ 1];simp only[Nat.testBit_and,BE]
lemma and_mod2 (a b:Nat):(a&&&b) % 2=(a % 2)&&&(b % 2):=by have h1:=@Nat.and_mod_two_pow a b 1;simpa using h1
lemma sp0_mem {P:W (Nat×Nat)} {q:Nat×Nat}:q ∈ sp0 P->∃ m t,(m,t) ∈ P/\(m % 2=0\/t % 2=0)/\q=(m/2,t/2):=by induction P with | nil=>intro h;cases h | cons x xs ih=>cases x with | mk m t=>unfold sp0;split;{rename_i hc;simp only[Bool.or_eq_true,beq_iff_eq] at hc;intro h;rcases List.mem_cons.mp h with rfl | ht;{exact ⟨m,t,List.mem_cons_self,hc,rfl⟩};{obtain ⟨m',t',hm',hc',he⟩:=ih ht;exact ⟨m',t',List.mem_cons_of_mem _ hm',hc',he⟩}};{intro h;obtain ⟨m',t',hm',hc',he⟩:=ih h;exact ⟨m',t',List.mem_cons_of_mem _ hm',hc',he⟩}
lemma sp1_mem {P:W (Nat×Nat)} {q:Nat×Nat}:q ∈ sp1 P->∃ m t,(m,t) ∈ P/\(m % 2=0\/t % 2=1)/\q=(m/2,t/2):=by induction P with | nil=>intro h;cases h | cons x xs ih=>cases x with | mk m t=>unfold sp1;split;{rename_i hc;simp only[Bool.or_eq_true,beq_iff_eq] at hc;intro h;rcases List.mem_cons.mp h with rfl | ht;{exact ⟨m,t,List.mem_cons_self,hc,rfl⟩};{obtain ⟨m',t',hm',hc',he⟩:=ih ht;exact ⟨m',t',List.mem_cons_of_mem _ hm',hc',he⟩}};{intro h;obtain ⟨m',t',hm',hc',he⟩:=ih h;exact ⟨m',t',List.mem_cons_of_mem _ hm',hc',he⟩}
lemma covF_ok:∀ n (P:W (Nat×Nat)) j,(∀ p ∈ P,p.2&&&p.1=p.2)->covF n P=true->∃ p ∈ P,j&&&p.1=p.2:=by
 intro n;induction n with
 | zero=>intro P j hsub hc;obtain ⟨p,hp,hp0⟩:=has0_ok hc;have ht0:p.2=0:=by{have:=hsub p hp;rw[hp0,BT] at this;exact this.symm};exact ⟨p,hp,by rw[hp0,BT,ht0]⟩
 | succ n ih=>
  intro P j hsub hc;unfold covF at hc;split at hc
  . rename_i hh;obtain ⟨p,hp,hp0⟩:=has0_ok hh;have ht0:p.2=0:=by{have:=hsub p hp;rw[hp0,BT] at this;exact this.symm};exact ⟨p,hp,by rw[hp0,BT,ht0]⟩
  . simp only[af] at hc
    have hsub0:∀ q ∈ sp0 P,q.2&&&q.1=q.2:=by{intro q hq;obtain ⟨m,t,hmt,_,rfl⟩:=sp0_mem hq;have:=hsub (m,t) hmt;dsimp only at this ⊢;rw[← and_div2,this]}
    have hsub1:∀ q ∈ sp1 P,q.2&&&q.1=q.2:=by{intro q hq;obtain ⟨m,t,hmt,_,rfl⟩:=sp1_mem hq;have:=hsub (m,t) hmt;dsimp only at this ⊢;rw[← and_div2,this]}
    by_cases hj:j % 2=0
    . obtain ⟨q,hq,heq⟩:=ih (sp0 P) (j/2) hsub0 hc.1;obtain ⟨m,t,hmt,hor,rfl⟩:=sp0_mem hq;dsimp only at heq
      have ht0:t % 2=0:=by{rcases hor with hm0 | ht0;{have htm:=hsub (m,t) hmt;dsimp only at htm;have:=congrArg (· % 2) htm;rw[and_mod2,hm0,BT] at this;exact this.symm};{exact ht0}}
      refine ⟨(m,t),hmt,?_⟩;dsimp only;have hd:(j&&&m)/2=t/2:=by rw[and_div2,heq]
      have hm:(j&&&m) % 2=t % 2:=by rw[and_mod2,hj,ht0,Nat.zero_and]
      omega
    . have hj1:j % 2=1:=by omega
      obtain ⟨q,hq,heq⟩:=ih (sp1 P) (j/2) hsub1 hc.2;obtain ⟨m,t,hmt,hor,rfl⟩:=sp1_mem hq;dsimp only at heq
      have hmt2:(j&&&m) % 2=t % 2:=by{rw[and_mod2,hj1];rcases hor with hm0 | ht1;{have htm:=hsub (m,t) hmt;dsimp only at htm;have:=congrArg (· % 2) htm;rw[and_mod2,hm0,BT] at this;rw[hm0,← this];decide};{have hm1:m % 2=1:=by{have htm:=hsub (m,t) hmt;dsimp only at htm;have:=congrArg (· % 2) htm;rw[and_mod2,ht1] at this;by_cases hm0:m % 2=0;{rw[hm0] at this;simp at this};{omega}};rw[hm1,ht1];decide}}
      refine ⟨(m,t),hmt,?_⟩;dsimp only;have hd:(j&&&m)/2=t/2:=by rw[and_div2,heq]
      omega
def eL2 (d K:Nat) (U':W Nat) (b:Ge):aa:=(b.1&&&x7 d==b.1)&&(b.2.1&&&b.1==b.2.1)&&(b.2.1 != 0)&&(b.2.1 != b.1)&&((e9&&&b.1)&&&b6==b.2.1&&&b6)&&Nat.ble K (b.2.2+(U'.filter (fun w=>f3 b.1 w)).length)
def Qc2 (d K:Nat) (U':W Nat) (L:W Ge):aa:=ndP U'&&L.all (eL2 d K U')&&covF d (L.map (fun b=>(b.1>>>36,b.2.1>>>36)))
lemma v7b {d K:Nat} {U':W Nat} {L:W Ge} (ok:Qc2 d K U' L=true) (proofs:∀ b ∈ L,c5 b.2.1 b.1 U' b.2.2):∀ j ∈ AF (2^d),Ai d j K U':=by
 simp only[Qc2,af] at ok;have hnd:=ndP_ok ok.1.1;have hall:=bk.mp ok.1.2
 have hsubP:∀ p ∈ L.map (fun b=>(b.1>>>36,b.2.1>>>36)),p.2&&&p.1=p.2:=by{intro p hp;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hp;have hb2:=hall b hb;unfold eL2 at hb2;simp only[af,beq_iff_eq] at hb2;apply ao;intro r;simp only[Nat.testBit_and,BE];have:=congrArg (fun x=>x.testBit (36+r)) hb2.1.1.1.1.2;simpa[Nat.testBit_and] using this}
 intro j _;obtain ⟨p,hp,hpeq⟩:=covF_ok d _ j hsubP ok.2;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hp;have hb2:=hall b hb;unfold eL2 at hb2;simp only[af,beq_iff_eq,bne_iff_ne,ble_eq] at hb2;have eq:C8 j&&&b.1=b.2.1:=c8_split hb2.1.2 hpeq
 apply dJ (m:=b.1) (k:=b.2.2)
 . unfold Gd;rw[eq];simp only[af,beq_iff_eq,bne_iff_ne,decide_eq_true_eq];refine ⟨⟨⟨hb2.1.1.1.1.1,hb2.1.1.1.2⟩,hb2.1.1.2⟩,?_⟩;rw[← List.toFinset_filter,List.toFinset_card_of_nodup (hnd.filter _)];exact hb2.2
 . have masked:b.2.1&&&b.1=C8 j&&&b.1:=by rw[← eq,be,ce]
   simpa only[c5,masked] using proofs b hb
def eqL (a:Nat) (U':W Nat) (f:Nat->Nat):aa:=let s:=(Ao b6 (N a)).map f;s.all (fun x=>U'.contains x)&&U'.all (fun x=>s.contains x)
lemma eqL_ok {a:Nat} {U':W Nat} {f:Nat->Nat} (h:eqL a U' f=true):(g3 b6 (N a)).image f=U'.toFinset:=by unfold eqL at h;dsimp only at h;simp only[af,bk,bl] at h;ext y;simp only[Finset.mem_image,List.mem_toFinset];constructor;{rintro ⟨x,hx,rfl⟩;exact h.1 _ (List.mem_map.mpr ⟨x,Nq.mpr hx,rfl⟩)};{intro hy;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h.2 y hy);exact ⟨x,Nq.mp hx,rfl⟩}
lemma x6b (a d K:Nat) (U':W Nat) (f:Nat->Nat) (all:∀ j ∈ AF (2^d),Ai d j K U') (sub:b6&&&x7 d=b6:=by decide +kernel) (ok:(N a).all (fun w=>f (w&&&b6)&&&b6==w&&&b6)=true:=by decide +kernel) (eq:eqL a U' f=true:=by decide +kernel):O b6 (N a) K (N a):=dZ a d K U' f sub ok (eqL_ok eq) all
abbrev aA:=[15,240,2457,2730]
abbrev aB:=[15,240,3840,4369,8738,17476]
abbrev aC:=[15,240,273,546,1092]
abbrev aD:=[7,56,73,146]
abbrev aE:=[31,992,31744,33825,67650,135300,270600]
abbrev aG:=[7,56,448,585,1170]
abbrev aH:=[15,240,3840,39321,43690]
abbrev aJ:=[29218,73968,151296,230468,258321]
abbrev aK:=[17476,131312,265984,585728,987409,991778]
abbrev aL:=[31,992,1057,2114,4228,8456]
abbrev aM:=[8248,16832,36352,62025,62610]
abbrev a5:=[991778,2228464,4460288,8974336,15746116,16716049]
abbrev a9:=[1080,2496,3657,3730]
abbrev b7:=[140,304,448,469]
abbrev b8:=[273,4111,20224,29218,29764]
abbrev cx:=[273,8432,20224,29218,29764]
abbrev cy:=[7,56,448,4681,9362,28672]
abbrev cz:=[546,8432,20224,28945,29764]
abbrev c4:=[1092,8432,20224,28945,29218]
abbrev da:=[4369,65551,265984,585728,991778,1000516]
abbrev db:=[8738,131312,265984,585728,987409,1000516]
abbrev dc:=[270600,15796290,35652576,71334912,143622144,251793540,267420705]
abbrev dd:=[519,2496,3657,3730]
abbrev de:=[1170,8248,16832,36352,61440,62025]
abbrev df:=[8659208,1042352194,2214593504,4429216768,8859385856,17749245952,33290326148,34327266337]
abbrev dg:=[73,1080,2496,3584,3730]
abbrev dh:=[15,240,3840,4369,8738,17476,34952]
abbrev di:=[4103,8248,36352,62610,63780]
abbrev dj:=[15,240,4369,8738,17476,61440]
abbrev dk:=[240,3840,4369,17476,34952,61440]
abbrev dl:=[4369,131312,265984,585728,991778,1000516]
abbrev dm:=[15,240,3840,69905,139810,279620,983040]
abbrev dn:=[524,1072,2240,3840,3925]
abbrev dp:=[4103,16832,36352,62025,62610]
abbrev dq:=[240,3840,4369,8738,17476,61440]
abbrev dr:=[585,8248,16832,36352,61440,62610]
abbrev dt:=[9284,28672,65776,134912,229649,234018]
abbrev du:=[4369,8738,17476,34952,131312,265984,585728]
abbrev dv:=[240,3840,61440,69905,139810,279620,983040]
abbrev dw:=[8456,231490,590816,1211392,1839236,2065441]
abbrev dx:=[279620,2097392,4198144,8450048,17760256,32575761,32645666]
abbrev dy:=[4473924,33554672,67112704,134279168,269418496,552599552,1058083089,1059201570]
abbrev dz:=[536,1248,1833,1858]
abbrev eb:=[802,2800,3140,3857]
abbrev ec:=[7,56,585,1170,3584]
abbrev ed:=[146,1080,2496,3657,3876]
abbrev ee:=[73,519,2496,3584,3730]
abbrev ef:=[15,240,273,1092,2184]
abbrev eg:=[7,56,585,2340,3584]
abbrev eh:=[580,1792,4336,6161,6434]
abbrev ei:=[1792,6434,20720,25156,30737]
abbrev ej:=[992,1057,4228,8456,16912,31744]
abbrev ek:=[56,448,3584,4681,9362,28672]
abbrev el:=[7,56,448,3584,4681,9362]
abbrev em:=[585,1170,2340,8248,16832,36352]
abbrev en:=[20224,29218,33860,41200,61713]
abbrev eo:=[15,240,4369,17476,34952,61440]
abbrev ep:=[992,31744,33825,67650,135300,270600,1015808]
abbrev er:=[992,31744,33825,135300,270600,541200,1015808]
abbrev et:=[33825,270600,1048607,2098144,9404416,15796290,15863940]
abbrev eu:=[1082401,8659208,33554463,67109856,269451264,569376768,1042352194,1044516996]
abbrev ev:=0x7fffffffffffffff
abbrev ew:=1048575
abbrev ex:=34359738367
abbrev ey:=0x7ffffffffffffffffffffffff
abbrev ez:=65535
abbrev fa:=0xffffffffffffffff
abbrev fb:=0xffffffffffffffffffffffff
abbrev fc:=0xffffffffffffff
abbrev fd:=0x260410820c31041451a51c62072482892ca32834b38c3cd40e44f4a74d05115525935d46296556966d77187597ab7ec82d86e8af
abbrev fe:=0xd04e08f0d01011421831c42052462872c8
abbrev ff:=68719476735
abbrev fg:=0xfffffffffffffff
abbrev fh:=0x130410820c31041511851c62072482922c930a34b38c3d4
abbrev fi:=0xfffffffffffffffffffffffff
abbrev fj:=0x210410820c31041451a01c62072482892ca32334b38c3cd40e44f4a24d05115525935d46246556966d7718759
abbrev fk:=32767
abbrev fl:=0x910c31041451941c62072482922c930a34b3933cc
abbrev fm:=0x10d14e18f1d02052462872c8
abbrev fn:=0x130410820c31121441851c62142472882c931134a38b3cc
abbrev fo:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fp:=0x1111531941d02052462872c830934a38b
abbrev fq:=0x3fffffffffffff
abbrev fs:=1073741823
abbrev ft:=0x120530940d01011421831c42052462872c830934a38b
abbrev fu:=262143
abbrev fv:=0x200410820c31271441a11c52062472a42c832a34938a3cb42644c4a84cd50e54f5a25d06256516926d3729754
abbrev fw:=4294967295
abbrev fx:=0xffffffffffffffffffff
abbrev fy:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev fz:=36087626527440
abbrev ga:=0x8d0c31041451901c620724828e2c9
abbrev gb:=0x15a1861c720824928a2e330b34c38d3ce40f45b49c4dd51f5605a15e2610
abbrev gc:=0x180410820c31041561851c62072482972c930a34b38c3d940d44e48f4d0
abbrev ge:=0x200620a40db11e15f1811c220324429c2c53063473883c941a44a48b4cc50d54e5a15cf610
abbrev gf:=0x910c31041451861d32072482892ca31434b38c3cd
abbrev gg:=34905131040
abbrev gi:=0xe0410820c310d1441851c620f2472882c9
abbrev gj:=0x540820c31041451921c62072482892d330a34b38c3cd
abbrev gk:=0x140410820c31131441851c62102472882c931234a38b
abbrev gl:=0xdc1041541951d821925b2852c63073573883c940a44b
abbrev gm:=0x210410820c31041451a01c62072482892ca32334b38c3cd40e44f4a24d05115525935d46246656a66e772876a
abbrev gn:=0x4d0820c310414518e1c62072482892cf
abbrev gp:=0x100410850c908f1421861ca0ce1c32872cb
abbrev gq:=16777215
abbrev gt:=0x1ffffffffffffffffffff
abbrev gu:=0xcf1041451861c720d2482892ca
abbrev gv:=0x8e0c31041451861cf2072482892ca
abbrev gw:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gx:=0x150580990d21131411971c22032442852d43063473883c9
abbrev gy:=0xb0410820c310a1441851c620c
abbrev gA:=33554431
abbrev gB:=133152
abbrev gC:=0xd21041451861c72142482892ca30b35138c3cd
abbrev gD:=2233928386592
abbrev gE:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gF:=0x540820c31041531851c62072512882c930a35238b3cc
abbrev gG:=0x2112522942d030934a38b
abbrev gH:=0x1111521931d42052462872c830934a38b3cc
abbrev gI:=0xffffffffffffffffffffffffffffffffffff
abbrev gJ:=0x1404d08f0d11121411821c32102442852c6
abbrev gL:=0x1171531941d52052462872c830934a38b3cc40d458
abbrev gM:=0x950c31041451861d72072482892ca31834b38c3cd40e45648f4d0
abbrev gN:=0xf0410820c310414d1851c620724828e2c9
abbrev gO:=0xa04c08e0d010114218d1c3204
abbrev gP:=0x1004408804c10f14314b20e241145049
abbrev gQ:=8521760
abbrev gR:=0xd41121531841c52062472882c930a34b38c3cd
abbrev gS:=0x910c31041451901c62072482922c930a34b394
abbrev gT:=0x1151571981d92052462872c830934a38b3cc40d44e48f4d0
abbrev gU:=0xffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gX:=545392672
abbrev gY:=0x1fffffffffffffffffff
abbrev gZ:=0x3ffffffffffff
abbrev hC:=0x11e15b19c1dd2052462872c830934a38b3cc40d44e48f4d05115525935d4615
abbrev hE:=0x1501911d22132542862c730834938a
abbrev hH:=0xdc10415e19f1e221925a2852c63073613883c940a44b49d4cc50d54e58f5e3
abbrev hI:=0x1131451861c72082512892ca30b34c3923cd
abbrev hJ:=0x930c310415418e1cf2102512852c6
abbrev hM:=0x100510920d31141411821c32042452862c730834938a
abbrev hO:=0x170410820c31041551851c62072482962c930a34b38c3d840d44e48f4d0
abbrev hQ:=0x1b0410820c312614419c1c520624729e2c831a34938a3cb42544c4a74e9
abbrev hV:=0xe04f0900c11021431841c52062472882c9
abbrev hW:=0x7fffffffffffffffffffffffffffffffff
abbrev hZ:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ia:=9150170671482912
abbrev ib:=0x7fffffffffffff
abbrev ic:=0x7ffffffffffffffffffffff
abbrev ie:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ig:=0xc04e08f0ca10b1411821c3210
abbrev ii:=0xf0410820c310e1441851c6210
abbrev ij:=0xfffffffffffffffffffff
abbrev ik:=0x820820820820820820
abbrev il:=65295
abbrev im:=0x820820820820
abbrev io:=0x900c310a14c18d1ce204
abbrev ip:=268435455
abbrev iq:=0x7fffffffffffffffffffffffffffffffffff
abbrev ir:=61695
abbrev is:=0x500820c310b14c18d1cf204
abbrev it:=0xfffffffffffffffffffffffffffffffffff
abbrev iu:=0x70450860e605a0a50031c120225b2992e9
abbrev iv:=0x70450860e60540a50031c12022552932e8
abbrev iw:=0x1551961d72182592862c730834938a3cb40c44d48e4cf
abbrev ix:=0x1121451861c720824928a2cb30c35038d
abbrev iy:=0xd210415418d1cf2102512852c6
abbrev iz:=0xd51041451861c72132482892ca30b35438c3cd40e44f
abbrev iA:=0x500820c310414f1851c620724d2882c9
abbrev iB:=0x520820c31041451901c62072482932d4
abbrev iC:=0xa0410820c310b14c18e1cf210
abbrev iD:=0x4408c04710214514a203
abbrev iE:=0xf04408804c10e14314b20d241145049
abbrev iH:=0x5205615a25dd61f6556966d7
abbrev iI:=0x450890d404d1421861ca0921ce2832c72cb1d13c4
abbrev iJ:=0x450940c904d1421861d10ca0ce2832c72d30cb3c4
abbrev iK:=0x4d0820c310414f1851c6210
abbrev iL:=0x4408d04710a14e0501cc202
abbrev iM:=0x3e042146349e4df5105515925d36146556966d7
abbrev iN:=67645734912
abbrev iO:=65520
abbrev iP:=0x960c31041451861d72072482892ca31534b38c
abbrev iQ:=1014750
abbrev iT:=0x2902d1312353394
abbrev iU:=2266668990464
abbrev iV:=0xfffffffffffffffffffffffffff
abbrev iW:=48059
abbrev iX:=0x2542912d230a34b38c3cd
abbrev iY:=0x1004b08c0cd10414f1851c6201
abbrev iZ:=0x4508d0c918e1ca0c31c72902cb
abbrev i5:=0x100410820cd10314418f1c520624e2872c8
abbrev ja:=4363141380
abbrev jb:=0xd0410820cc10314a1841c520f
abbrev jc:=0x904a08b0c50c60c70c11c20c31ce0cf2cd
abbrev jd:=0xe04f0910d211414d1811c22032442932c5
abbrev je:=0x29c2d631835939a3cb40c44d48e4cf510
abbrev jf:=0x820820820820820820820820
abbrev jg:=0x2112522932d430934a38b3cc
abbrev jh:=0x3153563973d940d44e48f4d0
abbrev ji:=0x820820820820820
abbrev jj:=0x530820c310414d18e1cf2102522852d4
abbrev jk:=0x4a0820c31041451861c7208
abbrev jl:=0x4c0820c310414b1851c6207
abbrev jm:=61166
abbrev jn:=0x18d1ce2102472882c9
abbrev jo:=1056964608
abbrev jp:=0x7df03efbefbe
abbrev jq:=0x8d0c310414518f1c620724828e2c9
abbrev jr:=0x8e0c310414518d1c62102512922d4
abbrev js:=1100568592384
abbrev jt:=777975
abbrev ju:=2181570690
abbrev jv:=47883
abbrev jw:=0xce1041451861cd2072482892cf
abbrev jx:=1031099
abbrev jy:=0xffffffffffffffffffffffffff
abbrev jz:=0xa04b08d0cf1011421831ce204
abbrev jA:=0xb04d08f0d010114c1821c3204
abbrev jB:=0x2502912d230a34b38c
abbrev jC:=16515072
abbrev jD:=8726282760
abbrev jE:=917263
abbrev jF:=1305787498951
abbrev jG:=2097151
abbrev jH:=17452565520
abbrev jI:=32494
abbrev jJ:=0x4d08408b10714210a1c520f
abbrev jK:=0x4a08f0c210314418b1ce205
abbrev jL:=0x4f0820c310d1441851ce206
abbrev jM:=134217727
abbrev jN:=0x210620e24d28f2d0
abbrev jO:=913275
abbrev jP:=0x904a0910cb1921c70d32c3
abbrev jQ:=549772328960
abbrev jR:=755916079559
abbrev jS:=137438953535
abbrev jT:=22683972301320
abbrev jU:=0xffffffffffff
abbrev jV:=1044206
abbrev jW:=0x8a0c310414518c1c6207
abbrev jX:=67628691390
abbrev jY:=4398046511103
abbrev jZ:=56797
abbrev j6:=48048
abbrev ka:=4333690175748
abbrev kb:=1048335
abbrev kc:=16383
abbrev kd:=0xffffffffff
abbrev ke:=562949953421311
abbrev kf:=30653
abbrev kg:=9884459727
abbrev kh:=980925
abbrev ki:=782591
abbrev kj:=9511126402
abbrev kk:=258048
abbrev kl:=274878164992
abbrev km:=1090785345
abbrev kn:=138529738817
abbrev ko:=274877910976
abbrev kp:=0xca10414518b1c6207
abbrev kq:=54096475792333
abbrev kr:=26869315403971
abbrev ks:=28539
abbrev kt:=24311
abbrev ku:=32711
abbrev kv:=29183
abbrev kw:=61152
abbrev kx:=56589
abbrev ky:=16610492415
abbrev kz:=68719477122
abbrev kA:=33806219231
abbrev kB:=10049570178
abbrev kC:=983024
abbrev kD:=232512535
abbrev kE:=163481953
abbrev kF:=9280401981768
abbrev kG:=0xfffffffffff
abbrev kH:=4379503160238
abbrev kI:=1116964193296
abbrev kJ:=57582
abbrev kK:=1016831
abbrev kL:=137438957504
abbrev kM:=277059477634
abbrev kN:=549756071936
abbrev kO:=0xf000555555
abbrev kP:=581234855555532
abbrev kQ:=37086697569
abbrev kR:=13173597075
abbrev kS:=68719476799
abbrev kT:=51266911168
abbrev kU:=10329276800
abbrev kV:=1047583
abbrev kW:=32760
abbrev kX:=56784
abbrev kY:=53469
abbrev kZ:=14548751
abbrev k4:=10195650
abbrev la:=31389600
abbrev lc:=32472030
abbrev ld:=137313
abbrev le:=141409
abbrev lf:=982983
abbrev lg:=912411
abbrev lh:=777952
abbrev li:=507375
abbrev lj:=978670
abbrev lk:=31710
abbrev ll:=26425
abbrev lm:=1039837
abbrev ln:W Nat:=[kS,kL,jQ,js,iU,km,ju,ka,4338053317128,jH]
abbrev lp:W Nat:=[kS,kl,jQ,js,iU,km,ju,ka,jD,4346779599888]
abbrev lq:W Nat:=[8933531979712,17867064209408,35734144417792,71469312770048,0x820fc0000000,km,0xfff082082082,ka,0xfc0208208208,jH]
abbrev lr:W Nat:=[63,4032,kk,jC,jo,iN,kn,kM,554118955268,1108237910536,2216475821072]
abbrev lt:W Nat:=[63,4032,kk,jC,jo,iN,kn,kM,554118955268,1108237910536,gD]
abbrev lu:W Nat:=[63,4032,kk,jC,jo,iN,kn,kM,554118955268,kI,gD]
abbrev lv:W Nat:=[63,4032,kk,jC,jo,iN,kn,kM,558482096648,kI,gD]
abbrev lw:W Nat:=[63,4032,kk,jC,jo,iN,kn,279241048324,558482096648,kI,gD]
abbrev lx:W Nat:=[kS,kL,kl,jQ,iU,4331508605058,ka,jD,jH,gg]
abbrev ly:W Nat:=[kS,kL,kl,js,iU,4331508605058,ka,jD,jH,gg]
abbrev lz:W Nat:=[63,4032,kk,jC,jo,iN,139620524162,279241048324,558482096648,kI,gD]
abbrev lA:W Nat:=[jS,ko,kN,1099528142848,2200080220160,km,ju,ja,jD,jH,gg]
abbrev lB:W Nat:=[jS,ko,kN,1099528142848,iU,km,ju,ja,jD,jH,gg]
abbrev lC:W Nat:=[jS,ko,kN,js,iU,km,ju,ja,jD,jH,gg]
abbrev lD:W Nat:=[jS,ko,jQ,js,iU,km,ju,ja,jD,jH,gg]
abbrev lE:W Nat:=[jS,kl,jQ,js,iU,km,ju,ja,jD,jH,gg]
abbrev lF:W Nat:=[kL,kl,jQ,js,iU,km,ju,ja,jD,jH,gg]
abbrev lG:W Nat:=[jS,ko,kN,1099528142848,2200080220160,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,0x800410410410,281509881841696]
abbrev ea:ℕ:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gh:ℕ:=58117569149
abbrev fF:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Ag:List (Nat×Nat):=[]
abbrev D6:Nat:=10601907586
abbrev lH (L:W (aa×g1)) (f:aa×g1->aa) (c:Nat):=PLift ((L.take c).all f=true)
abbrev lI (L:W (aa×g1)) (f:aa×g1->aa) (s c:Nat):=PLift (((L.drop s).take c).all f=true)
abbrev lJ (L:W (aa×g1)) (f:aa×g1->aa) (s:Nat):=PLift ((L.drop s).all f=true)
abbrev lK (M d gd k:Nat) (ix:W g1):=ix.flatMap (fun s=>r7 M d gd k (true,s))
abbrev tx:=k8 ff 0 0 8 [] 4095 (i4 4095 3401 [] aA)
abbrev ty:=lK 4095 ff 0 7 tx
abbrev tz:=Al 4095 3401 (4095^^^3401) ff 0 7
abbrev vD:=k8 fq 0 0 9 [] fk (i4 fk 11144 [] ek)
abbrev vE:=lK fk fq 0 8 vD
abbrev vF:=Al fk 11144 (fk^^^11144) fq 0 8
abbrev vQ:=k8 fq 0 0 9 [] fk (i4 fk 19233 [] c4)
abbrev vR:=lK fk fq 0 8 vQ
abbrev vS:=Al fk 19233 (fk^^^19233) fq 0 8
abbrev we:=k8 fq 0 0 9 [] fk (i4 fk 27601 [] cz)
abbrev wf:=lK fk fq 0 8 we
abbrev wg:=Al fk 27601 (fk^^^27601) fq 0 8
abbrev yX:=k8 ev 0 0 9 [] ez (i4 ez 2237 [] aB)
abbrev yY:=lK ez ev 0 8 yX
abbrev yZ:=Al ez 2237 (ez^^^2237) ev 0 8
abbrev zE:=k8 ev 0 0 9 [] ez (i4 ez 2477 [] aB)
abbrev zF:=lK ez ev 0 8 zE
abbrev zG:=Al ez 2477 (ez^^^2477) ev 0 8
abbrev Bj:=k8 ev 0 0 9 [] ez (i4 ez 35261 [] aB)
abbrev Bk:=lK ez ev 0 8 Bj
abbrev Bl:=Al ez 35261 (ez^^^35261) ev 0 8
abbrev B5:=k8 ev 0 0 9 [] ez (i4 ez 37037 [] aH)
abbrev B6:=lK ez ev 0 8 B5
abbrev B7:=Al ez 37037 (ez^^^37037) ev 0 8
abbrev EG:=k8 ey 2080 2145 10 [] ew (i4 ew 11749 [(jE,9),(iW,9)] db)
abbrev EH:=lK ew ey 2080 9 EG
abbrev EI:=Al ew 11749 (ew^^^11749) ey 2080 9
abbrev EW:=k8 ey gB 145570 10 [] ew (i4 ew 99535 [(lh,8),(jO,8),(951229,7)] aE)
abbrev EX:=lK ew ey gB 9 EW
abbrev EY:=Al ew 99535 (ew^^^99535) ey gB 9
abbrev FD:=k8 ey gB 145570 10 [] ew (i4 ew 179489 [(ki,8),(jm,8),(462301,7)] db)
abbrev FE:=lK ew ey gB 9 FD
abbrev FF:=Al ew 179489 (ew^^^179489) ey gB 9
abbrev FK:=k8 ey gg 37086701729 10 [] ew (i4 ew 184945 [(ez,9),(jV,8),(462847,8),(kC,8),(4095,8),(965552,8)] da)
abbrev FL:=lK ew ey gg 9 FK
abbrev FM:=Al ew 184945 (ew^^^184945) ey gg 9
abbrev GB:=k8 fb gB ld 10 [] ew (i4 ew 499506 [(1015800,9),(lf,9),(917055,9)] [32775,65592,131520,552960,1025170,1034532])
abbrev GC:=lK ew fb gB 9 GB
abbrev GD:=Al ew 499506 (ew^^^499506) fb gB 9
abbrev GI:=k8 ey ia 0x238e28a2861860 10 [] ew (i4 ew 507169 [(jx,10),(ki,9),(749687,9),(jV,9),(lm,8),(jm,8),(1022361,8),(774365,7),(757913,7)] db)
abbrev GJ:=lK ew ey ia 9 GI
abbrev GK:=Al ew 507169 (ew^^^507169) ey ia 9
abbrev GR:=k8 ey gB 141474 10 [] ew (i4 ew 568881 [(16366,8),(294671,8),(981247,8)] [67328,145408,248098,557296,791108,1032209])
abbrev GS:=lK ew ey gB 9 GR
abbrev GT:=Al ew 568881 (ew^^^568881) ey gB 9
abbrev G6:=k8 fi 2080 2145 10 [] ew (i4 ew 727906 [(jV,9),(jE,9)] dl)
abbrev G7:=lK ew fi 2080 9 G6
abbrev Hf:=Al ew 727906 (ew^^^727906) fi 2080 9
abbrev Hn:=k8 ey gQ 9054370 10 [] ew (i4 ew 774881 [(15358,8),(604013,8),(917391,8),(785535,8)] [51346,131184,263040,572416,987428,1033217])
abbrev Ho:=lK ew ey gQ 9 Hn
abbrev Hp:=Al ew 774881 (ew^^^774881) ey gQ 9
abbrev HB:=k8 fb gB 145570 10 [] ew (i4 ew 965937 [(jm,8),(jE,8),(461755,7)] aK)
abbrev HC:=lK ew fb gB 9 HB
abbrev HD:=Al ew 965937 (ew^^^965937) fb gB 9
abbrev HV:=k8 fi gg kQ 11 [] ew (i4 ew 187925 [(1044735,10),(kb,10),(768955,10),(768944,9),(987135,9),(lj,9)] [15,240,3840,61440,69905,139810,279620])
abbrev HW:=lK ew fi gg 10 HV
abbrev HX:=Al ew 187925 (ew^^^187925) fi gg 10
abbrev Iz:=k8 iV gg 38160443552 10 [] jG (i4 jG 179489 [(ew,10),(jm,8),(jx,8),(1965839,8),(1511423,8),(766139,7)] [131312,585728,991778,1066052,1314560,2035985])
abbrev IA:=lK jG iV gg 9 Iz
abbrev IB:=Al jG 179489 (jG^^^179489) iV gg 9
abbrev IG:=k8 jy ia 0x238a28a28a1820 10 [] jG (i4 jG 2080033 [(520191,10),(ew,10),(1048351,9),(jx,8),(jm,8),(240315,8),(1831167,8),(1511423,8),(461755,7)] [265984,585728,991778,1066052,1179888,2035985])
abbrev IH:=lK jG jy ia 9 IG
abbrev II:=Al jG 2080033 (jG^^^2080033) jy ia 9
abbrev Jd:=k8 it 0x20820820820820820 0x238a28a1861861860 11 [] gq (i4 gq 9341281 [(16641915,11),(16506615,10),(16743390,10),(15728608,10),(jO,10),(16371315,10),(15593312,10),(14408727,9),(15458016,9),(15694784,9),(14374934,8)] et)
abbrev Je:=lK gq it 0x20820820820820820 10 Jd
abbrev Jf:=Al gq 9341281 (gq^^^9341281) it 0x20820820820820820 10
abbrev Jk:=k8 iq im 0x8e1861861861 12 [] gq (i4 gq 4969009 [(ew,11),(16715775,11),(16773375,11),(16776975,11),(16777200,11),(12303291,11),(15658734,11),(12303115,9)] [15,240,3840,61440,1118481,2236962,4473924,15728640])
abbrev Jl:=lK gq iq im 11 Jk
abbrev Jm:=Al gq 4969009 (gq^^^4969009) iq im 11
abbrev Jq:=k8 gI ia 0x238e38e38a2861 10 [] gA (i4 gA 31586 [(16742263,9),(33423344,9),(31522800,8),(1900528,8),(16216183,7),(24886027,7),(29220304,7),(30346990,7),(31190542,7)] [131087,262384,528128,1110016,2101521,4203042,8406084,16812168])
abbrev Jr:=lK gA gI ia 9 Jq
abbrev Js:=Al gA 31586 (gA^^^31586) gI ia 9
abbrev JU:=k8 gI gg 37069658209 11 [] gA (i4 gA 111842 [(15794175,10),(25104383,10),(29356287,10),(31457039,10),(ew,10),(32995191,9)] [69905,139810,279620,559240,2097392,4198144,8450048,17760256])
abbrev JV:=lK gA gI gg 10 JU
abbrev JW:=Al gA 111842 (gA^^^111842) gI gg 10
abbrev J8:=k8 fy gQ 9316449 11 [] gA (i4 gA 4969009 [(31457039,10),(25104383,10),(15776699,9),(975086,8)] dx)
abbrev J9:=lK gA fy gQ 10 J8
abbrev Ka:=Al gA 4969009 (gA^^^4969009) fy gQ 10
abbrev Kf:=k8 gw ik 0x8a28a2861861860820 11 [] gA (i4 gA 11844897 [(32995191,11),(33414621,11),(33484526,11),(15794175,10),(25104383,10),(31457039,10),(31317261,10),(lj,10),(33274811,9),(ez,9),(kb,9),(31387150,9)] dx)
abbrev Kg:=lK gA gw ik 10 Kf
abbrev Kh:=Al gA 11844897 (gA^^^11844897) gw ik 10
abbrev Kw:=k8 gw im 0x8e38a1861861 12 [] gA (i4 gA 25006786 [(ew,11),(24895223,11),(lc,11),(32538623,11),(33553439,11),(16220655,10),(24871671,9),(32441310,9)] [992,31744,1015808,1082401,4329604,8659208,17318416,32505856])
abbrev Kx:=lK gA gw im 11 Kw
abbrev Ky:=Al gA 25006786 (gA^^^25006786) gw im 11
abbrev KH:=k8 gU gB 145569 11 [] ip (i4 ip 112063841 [(124813311,10),(kD,9),(196838135,8)] dc)
abbrev KI:=lK ip gU gB 10 KH
abbrev KJ:=Al ip 112063841 (ip^^^112063841) gU gB 10
abbrev KW:=k8 0xfffffffffffffffffffffffffffffffffffffffffffffffff im 0x9248e28a1861 11 [] ip (i4 ip 150899041 [(268164855,10),(197100543,10),(16641915,10),(kD,9),(196838135,9),(16371315,8),(161185815,7),(14273555,7)] dc)
abbrev KX:=lK ip 0xfffffffffffffffffffffffffffffffffffffffffffffffff im 10 KW
abbrev KY:=Al ip 150899041 (ip^^^150899041) 0xfffffffffffffffffffffffffffffffffffffffffffffffff im 10
abbrev Lh:=k8 0x7ffffffffffffffffffffffffffffffffffffffffffffffff gB le 11 [] ip (i4 ip 184453473 [(197100543,10),(16641915,10),(kD,9)] dc)
abbrev Li:=lK ip 0x7ffffffffffffffffffffffffffffffffffffffffffffffff gB 10 Lh
abbrev Lj:=Al ip 184453473 (ip^^^184453473) 0x7ffffffffffffffffffffffffffffffffffffffffffffffff gB 10
abbrev LB:=k8 gU gB 145569 11 [] ip (i4 ip 267225441 [(197100543,10),(kD,9),(7368571,8)] dc)
abbrev LC:=lK ip gU gB 10 LB
abbrev LD:=Al ip 267225441 (ip^^^267225441) gU gB 10
abbrev LX:=k8 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff gX 613566561 12 [] fs (i4 fs 542017889 [(504365055,11),(29224827,11),(963336192,8),(1030445760,8),(971995136,8)] eu)
abbrev LY:=lK fs 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff gX 11 LX
abbrev LZ:=Al fs 542017889 (fs^^^542017889) 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff gX 11
abbrev MF:=k8 gE gX 613558369 12 [] ex (i4 ex 767461729 [(ky,11),(lc,11),(32136485911,10),(27707277335,8),(234909563,8)] df)
abbrev MG:=lK ex gE gX 11 MF
abbrev MH:=Al ex 767461729 (ex^^^767461729) gE gX 11
abbrev MX:=k8 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff gg 39234181217 12 [] ex (i4 ex 9357396321 [(25500352511,11),(ky,11),(lc,11),(32136485911,10),(29921870583,10),(14395628567,8)] df)
abbrev MY:=lK ex 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff gg 11 MX
abbrev MZ:=Al ex 9357396321 (ex^^^9357396321) 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff gg 11
lemma lL {β:Type} {L:W β} {f:β->aa} {c:Nat} (e:PLift ((L.take c).all f=true)) (d:(L.drop c).all f=true):L.all f=true:=Ej e.down d
lemma lM {β:Type} {L:W β} {f:β->aa} {s c:Nat} (e:PLift (((L.drop s).take c).all f=true)) (d:(L.drop (s+c)).all f=true):(L.drop s).all f=true:=v4 e.down d
lemma lN (M T d gd l:Nat) (ix:W g1) (h:(ix.flatMap (fun s=>r7 M d gd (l+2) (true,s))).all (Al M T (M^^^T) d gd (l+2))=true) (i:ix.all (fun s=>!j5 T s.ws)=true:=by decide +kernel):ix.all (Ar M T (M^^^T) d gd (l+3))=true:=Y7 M T (M^^^T) d gd l ix i h
lemma lO {T M2 T2 m1 k:Nat} {A A2:W Nat} {L:W (Nat×Nat)} (c:Nat) (h:c5 T2 M2 A2 (k-1)) (ht:∀ p ∈ L,c5 T p.1 A (p.2-1)) (ok:At c m1 M2 T T2 A A2=true:=by decide +kernel):∀ p ∈ (m1,k)::L,c5 T p.1 A (p.2-1):=J (F c h ok) ht
lemma lP {t1 t2 m1 m2 k:Nat} {a1 a2:W Nat} {L:W Ge} (c:Nat) (h:c5 t2 m2 a2 k) (ht:∀ b ∈ L,c5 b.2.1 b.1 a1 b.2.2) (ok:At c m1 m2 t1 t2 a1 a2=true:=by decide +kernel):∀ b ∈ (m1,t1,k)::L,c5 b.2.1 b.1 a1 b.2.2:=J (F c h ok) ht
lemma lQ {M T k:Nat} {A:W Nat} (ds:W (Nat×Nat)) (d gd bi:Nat) (hs:∀ p ∈ ds,c5 T p.1 A (p.2-1)) (h:I4 T M T (M^^^T) d gd bi k ds (i4 M T ds A) A=true:=by decide +kernel) (hd:(k8 d gd bi k [] M (i4 M T ds A)).all (fun s=>!d4 M T (M^^^T) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel):c5 T M A k:=a7 (ds:=ds) d gd bi hs h hd
lemma lR (a bm bt k code:Nat) {T2 M2:Nat} {A2:W Nat} (h:c5 T2 M2 A2 k) (ok:At code bm M2 bt T2 (N a) A2=true:=by decide +kernel) (qc:Qc2 0 14 (N a) [(bm,bt,k)]=true:=by decide +kernel) (eq:eqL a (N a) (fun w=>w)=true:=by decide +kernel):O b6 (N a) 14 (N a):=x6b a 0 14 (N a) (fun w=>w) (v7b qc (J (F code h ok) g6)) (by decide +kernel) (List.all_eq_true.mpr (fun w _=>by simp)) eq
lemma lS:c5 24 63 [3,12,42] 4:=c8 255
lemma lT:c5 30 63 [3,42,48] 4:=c8 255
lemma lU:c5 33 63 [7,9,18] 4:=c8 255
lemma lV:c5 43 63 [7,9,18] 4:=c8 255
lemma lW:c5 46 63 [7,9,18] 4:=c8 255
lemma lX:c5 54 63 [3,12,21] 4:=c8 255
lemma lY:c5 57 63 [3,12,21] 4:=c8 255
lemma lZ:c5 88 127 [4,28,41,96] 4:=c8 4095
lemma ma:c5 92 127 [14,19,36,112] 4:=c8 4095
lemma mb:c5 41 127 [7,76,85] 5:=c8 4095
lemma md:c5 73 127 [19,76,112,117] 5:=c8 4095
lemma me:c5 113 127 [15,74,89] 5:=c8 4095
lemma mf:c5 113 127 [15,25,42] 5:=c8 4095
lemma mg:c5 113 127 [15,73,90] 5:=c8 4095
lemma mh:c5 121 127 [7,76,85] 5:=c8 1023
lemma mi:c5 121 127 [7,77,84] 5:=c8 1023
lemma mj:c5 94 255 [71,210,228] 4:=c8 fk
lemma ml:c5 184 255 [28,36,73,224] 4:=c8 ez
lemma mm:c5 36 255 [3,48,76,192,213] 5:=c8 4095
lemma mn:c5 36 255 [48,67,140,192,213] 5:=c8 4095
lemma mo:c5 147 255 [15,17,34,68] 5:=c8 ez
lemma mq:c5 156 255 [15,17,34,68] 5:=c8 ez
lemma mr:c5 146 255 [1,38,152,224,234] 6:=c8 fk
lemma ms:c5 164 255 [3,76,176,192,213] 6:=c8 fk
lemma mt:c5 177 255 [184,201,210] 6:=c8 ez
lemma mu:c5 241 255 [15,153,170] 6:=c8 fk
lemma mv:c5 12 511 aD 4:=c8 kc
lemma mw:c5 28 511 aD 4:=c8 fu
lemma mx:c5 29 511 aD 4:=c8 ew
lemma my:c5 289 511 [34,273,324,496] 4:=c8 fu
lemma mz:c5 485 511 aD 4:=c8 fu
lemma mA:c5 46 511 [3,224,330,400] 5:=c8 ew
lemma mB:c5 46 511 aD 5:=c8 ew
lemma mC:c5 46 511 [3,224,328,402] 5:=c8 ew
lemma mD:c5 85 511 aD 5:=c8 ew
lemma mE:c5 101 511 aD 5:=c8 ew
lemma mF:c5 110 511 aD 5:=c8 ew
lemma mG:c5 137 511 [106,344,404,481] 5:=c8 fu
lemma mH:c5 174 511 [96,131,400,458] 5:=c8 ew
lemma mI:c5 177 511 b7 5:=c8 ew
lemma mJ:c5 184 511 [3,156,392,466] 5:=c8 ew
lemma mK:c5 269 511 [140,368,405,416] 5:=c8 ew
lemma mL:c5 270 511 aD 5:=c8 ew
lemma mM:c5 271 511 aD 5:=c8 ew
lemma mN:c5 276 511 [35,68,280,480,493] 5:=c8 fu
lemma mO:c5 287 511 aD 5:=c8 fu
lemma mP:c5 302 511 aD 5:=c8 ew
lemma mQ:c5 318 511 [224,263,338,388] 5:=c8 fu
lemma mR:c5 326 511 aD 5:=c8 ew
lemma mS:c5 337 511 [24,289,330,480] 5:=c8 ew
lemma mT:c5 340 511 aD 5:=c8 ew
lemma mU:c5 344 511 [42,140,304,448,469] 5:=c8 ew
lemma mV:c5 344 511 b7 5:=c8 ew
lemma mW:c5 353 511 [18,368,385,420] 5:=c8 ew
lemma mX:c5 358 511 aD 5:=c8 ew
lemma mY:c5 374 511 aD 5:=c8 fu
lemma mZ:c5 375 511 aD 5:=c8 kc
lemma na:c5 379 511 [100,350,392,483] 5:=c8 kc
lemma nd:c5 385 511 [192,265,312,338] 5:=c8 fu
lemma nf:c5 401 511 [192,265,312,338] 5:=c8 ew
def ni:PLift (true=true):=⟨rfl⟩
lemma nh:c5 417 511 [224,280,297,338] 5:=c8 ew
lemma nj:c5 433 511 b7 5:=c8 ew
lemma nk:c5 441 511 [28,72,224,257,294] 5:=c8 fu
lemma nl:c5 458 511 [7,56,73,146,292] 5:=c8 ew
lemma nm:c5 471 511 [100,350,392,483] 5:=c8 kc
lemma nn:c5 35 511 [15,25,112,170] 6:=c8 fu
lemma no:c5 84 511 aD 6:=c8 fu
lemma np:c5 86 511 aD 6:=c8 ew
lemma nq:c5 86 511 [7,56,73,146,292] 6:=c8 ew
lemma nr:c5 88 511 b7 6:=c8 fu
lemma ns:c5 94 511 [7,192,292,402] 6:=c8 ew
lemma nt:c5 102 511 aD 6:=c8 ew
lemma nv:c5 108 511 b7 6:=c8 ew
lemma nx:c5 121 511 b7 6:=c8 ew
lemma ny:c5 153 511 [15,48,265,346] 6:=c8 ew
lemma nz:c5 164 511 [3,28,304,341] 6:=c8 fu
lemma nA:c5 168 511 [15,74,112,217] 6:=c8 fu
lemma nB:c5 172 511 [7,24,292,333] 6:=c8 ew
lemma nC:c5 190 511 [96,135,388,466] 6:=c8 fu
lemma nE:c5 216 511 [67,140,448,490] 6:=c8 ew
lemma nF:c5 229 511 [7,56,73,146,448] 6:=c8 ew
lemma nG:c5 229 511 aD 6:=c8 ew
lemma nH:c5 229 511 [7,56,73,146,292] 6:=c8 ew
lemma nI:c5 241 511 b7 6:=c8 ew
lemma nJ:c5 267 511 aD 6:=c8 ew
lemma nL:c5 274 511 [33,70,280,480,491] 6:=c8 fu
lemma nM:c5 285 511 aD 6:=c8 ew
lemma nN:c5 301 511 [140,304,469,490] 6:=c8 ew
lemma nO:c5 333 511 b7 6:=c8 ew
lemma nP:c5 334 511 aD 6:=c8 ew
lemma nQ:c5 342 511 aD 6:=c8 ew
lemma nR:c5 350 511 [192,263,292,402] 6:=c8 fu
lemma nS:c5 350 511 aD 6:=c8 fu
lemma nT:c5 393 511 [7,76,120,213] 6:=c8 ew
lemma nU:c5 453 511 [3,60,294,363] 6:=c8 ew
lemma nV:c5 453 511 [3,60,292,361] 6:=c8 ew
lemma nW:c5 482 511 [1,30,306,340] 6:=c8 ew
lemma nX:c5 482 511 [1,30,307,341] 6:=c8 ew
lemma nY:c5 483 511 [1,30,306,341] 6:=c8 fu
lemma nZ:c5 84 511 aD 7:=c8 fu
lemma n8:c5 84 511 [7,56,292,365] 7:=c8 fu
lemma oa:c5 104 511 [15,48,266,345] 7:=c8 fu
lemma ob:c5 140 511 [7,56,292,365] 7:=c8 fu
lemma oc:c5 166 511 [3,28,306,343] 7:=c8 ew
lemma od:c5 229 511 aD 7:=c8 ew
lemma oe:c5 265 511 b7 7:=c8 fu
lemma og:c5 267 511 aD 7:=c8 ew
lemma oh:c5 281 511 [15,73,112,218] 7:=c8 ew
lemma oi:c5 350 511 aD 7:=c8 fu
lemma oj:c5 801 1023 [290,580,752,785] 4:=lQ [(767,5)] gq 32 31 (lO 522 my g6)
lemma ol:c5 977 1023 [56,448,585,658] 4:=c8 gq
lemma oo:c5 585 1023 [24,736,801,842] 5:=c8 gq
lemma oq:c5 696 1023 [74,268,624,912,933] 5:=lQ [(1007,6)] gA 32 31 (lO 74894684179952136 mU g6)
lemma os:c5 698 1023 [72,270,624,914,933] 5:=c8 gq
lemma ot:c5 721 1023 [34,752,785,836] 5:=c8 gA
lemma ou:c5 721 1023 [192,568,777,850] 5:=c8 gA
lemma ov:c5 793 1023 [312,576,914,969] 5:=c8 gA
lemma ow:c5 809 1023 [264,624,921,930] 5:=c8 gA
lemma ox:c5 833 1023 [448,568,585,658] 5:=lQ [(991,6),(959,6)] gq 2080 2015 (lO jT nh (lO 6612087304 nd g6))
lemma oy:c5 89 1023 [24,736,801,842] 6:=c8 gq
def oA:PLift (true=true):=⟨rfl⟩
lemma oz:c5 94 1023 [7,448,658,804] 6:=lQ [(767,7),(511,7),(1021,6),(1019,6),(219,5)] gA gX 562169823 (lO 522 ns (lO 134762697 nQ (lO jk mC (lO 0x8a0c31041451861c7208 mA (lO kF lT g6)))))
lemma oB:c5 130 1023 [33,132,264,528,992] 6:=c8 ez
lemma oC:c5 163 1023 [15,112,153,298] 6:=lQ [(895,7)] gq 32 31 (lO 1876488 nn g6)
lemma oD:c5 209 1023 [192,696,786,969] 6:=c8 gq
lemma oE:c5 350 1023 [192,263,804,914] 6:=lQ [(991,7),(767,7),(511,7),(1019,6),(831,5),(219,5)] gq gg 35995645919 (lO jT nC (lO 522 ns (lO 0 nR (lO 0x8a0c31041451861c7208 mH (lO 1610186 mj (lO kF lT g6))))))
lemma oF:c5 384 1023 [3,12,48,341,768] 6:=c8 ez
lemma oG:c5 444 1023 [129,270,932,969] 6:=lQ [(894,5)] gq 32 33 (lO 0x90410820c31041451861ca mj g6)
lemma oH:c5 545 1023 [34,752,785,836] 6:=c8 jG
lemma oI:c5 590 1023 [3,60,615,682] 6:=c8 gA
lemma oJ:c5 606 1023 [448,519,658,804] 6:=lQ [(767,7),(511,7),(991,6),(219,5)] gq gQ 8783839 (lO 522 nR (lO 134762697 nQ (lO jT mQ (lO kF lT g6))))
lemma oL:c5 653 1023 [268,624,917,928] 6:=lQ [(991,7),(895,6)] gA 2080 2079 (lO jT nO (lO 1876488 mK g6))
lemma oM:c5 665 1023 [280,608,898,937] 6:=lQ [(1021,7)] gA 32 31 (lO jk nO g6)
lemma oN:c5 722 1023 [17,752,802,836] 6:=c8 gA
lemma oO:c5 168 1023 [15,112,586,729] 7:=lQ [(1021,8),(959,8),(511,7)] jG gB 133087 (lO jk n8 (lO 6612087304 oa (lO 0 nA g6)))
lemma oR:c5 369 1023 [17,271,802,836] 7:=c8 gA
lemma oS:c5 519 1023 [17,752,802,836] 7:=c8 gq
lemma oT:c5 548 1023 [67,140,560,960,981] 7:=lQ [(1021,7),(958,7),(703,7),(956,6),(1015,6),(447,6),(255,6)] jG gD 2303738644512 (lO jk nL (lO 0xa0410820c31041451891c6 mr (lO 1614279 ms (lO 0x80490810c210314418a md (lO 0xca1041451861c7208 mN (lO 1610183 mm (lO 0 mn g6)))))))
lemma oU:c5 586 1023 [3,60,615,682] 7:=c8 gq
lemma oV:c5 725 1023 [34,752,785,836] 7:=c8 gq
lemma oW:c5 593 2047 [402,1392,1572,1921] 5:=lQ [(1975,6)] ip 32 31 (lO kp mG g6)
lemma oX:c5 600 2047 [401,1400,1570,1928] 5:=c8 ip
lemma oY:c5 601 2047 [400,1400,1570,1929] 5:=c8 fs
lemma oZ:c5 601 2047 [402,1400,1572,1929] 5:=lQ [(1975,6)] fs 32 31 (lO kp mG g6)
lemma o7:c5 601 2047 [402,1400,1568,1929] 5:=c8 fs
lemma o8:c5 689 2047 [290,1520,1604,1809] 5:=c8 fs
lemma o9:c5 689 2047 [290,1264,1604,1809] 5:=c8 fs
lemma pa:c5 1201 2047 [752,802,1092,1809] 5:=c8 fs
lemma pb:c5 1937 2047 [568,1216,1801,1874] 5:=lQ [(767,6)] fs 32 31 (lO 522 nf g6)
lemma pc:c5 1953 2047 dz 5:=c8 fs
lemma pe:c5 291 2047 [15,240,409,682] 6:=lQ [(1663,7)] ip 32 31 (lO 1876491 nn g6)
lemma pf:c5 394 2047 [15,240,1194,1433] 6:=c8 ip
lemma pg:c5 606 2047 [448,519,1682,1828] 6:=lQ [(1759,7),(1279,7),(767,7),(511,7),(1787,6),(1533,6),(1531,6),(991,6),(1599,5),(219,5)] fs ji 0x8618208207df7df (lO 22683972301323 nC (lO 523 ns (lO 522 nR (lO 134762697 nQ (lO 0x8a0c31041451861c720b mH (lO 0x4b0820c31041451861c7208 mC (lO 0x8b0c31041451861c7208 mA (lO jT mQ (lO 1614283 mj (lO kF lT g6))))))))))
lemma ph:c5 737 2047 dz 6:=c8 fs
lemma pk:c5 888 2047 [259,540,1864,1938] 6:=lQ [(1975,7),(1727,6),(1788,5),(183,5)] fs gQ 8787999 (lO kp nE (lO 6612087307 mJ (lO 0xa04b0810c21031441851c6 mj (lO 3356508485 lS g6))))
lemma pl:c5 1059 2047 [15,240,1177,1450] 6:=c8 ip
lemma pm:c5 1187 2047 [15,112,1177,1322] 6:=c8 fs
lemma pn:c5 1305 2047 dz 6:=lQ [(1981,7),(1789,6)] fs 2080 2079 (lO 0x4a0820c310414518b1c6207 nO (lO 0x4a0820c31041451861c720b mK g6))
lemma po:c5 1361 2047 [536,1248,1825,1866] 6:=lQ [(2014,6),(1279,6)] fs 2080 2080 (lO 0xb0410820c310414a1851c6207 mV (lO 523 mS g6))
lemma pp:c5 1489 2047 [17,240,290,580,1792] 6:=c8 fs
lemma pr:c5 1489 2047 [290,1520,1604,1809] 6:=lQ [(1775,6)] fs 32 32 (lO 74894684179952139 mW g6)
lemma ps:c5 1513 2047 [402,1400,1568,1929] 6:=c8 ip
lemma pt:c5 1713 2047 [290,1264,1604,1809] 6:=c8 fs
lemma pu:c5 1873 2047 [56,73,448,658,1536] 6:=c8 fs
lemma pv:c5 238 2047 aG 7:=c8 fs
lemma pw:c5 534 2047 aG 7:=c8 ip
lemma py:c5 540 2047 aG 7:=c8 ip
lemma pA:c5 662 2047 aG 7:=c8 fs
lemma pB:c5 1620 2047 aG 7:=c8 fs
lemma pC:c5 1637 2047 aG 7:=c8 fs
lemma pD:c5 1638 2047 aG 7:=c8 fs
lemma pE:c5 1765 2047 aG 7:=c8 ip
lemma pF:c5 665 2047 [15,112,1225,1370] 8:=lQ [(1918,8),(895,8),(2042,8),(2038,7),(1982,7),(1855,7),(2032,6)] fs gD 2372458121248 (lO 0xb0410820c31041451861ca207 ob (lO 1876488 oh (lO 0xa04108b0c21031441851c6207 oc (lO 0xb0410820ca1031441851c6207 nz (lO 0xa0410820c310414518b1c6207 nB (lO 6628876807 ny (lO 0x904a08b0c8101142183 mb g6)))))))
lemma pG:c5 1620 2047 aG 8:=c8 fs
lemma pH:c5 1929 2047 [7,120,1228,1365] 8:=lQ [(2040,7),(1915,7),(895,7),(2044,7),(2041,7),(1917,7),(2042,7),(2024,6),(1784,6),(1912,6),(1016,6),(1927,6)] fs ik 0x8a28a28a1861861861 (lO 0xa04b0890c11021431841c5 mu (lO 0x8b0c31041451861ca207 nV (lO 1876488 nT (lO 0xb04a0810c21031441851c6207 nX (lO 0x4a08b0c21031441851c6207 nY (lO 0x4b0820c31041451861ca207 nU (lO 0xa04108b0c21031441851c6207 nW (lO 0x804a08b0c1109142183 mi (lO 0xb04808a0c1102143184 me (lO 0xb04908a0c1102143184 mg (lO 0xa0480890c1102143184 mf (lO 0xc810914a18b mh g6))))))))))))
lemma pI:c5 723 4095 aG 5:=c8 ff
lemma pJ:c5 1201 4095 eb 5:=lQ [(3943,6)] ex 32 31 (lO 0xcc10a1441851cb206 mG g6)
lemma pK:c5 3225 4095 a9 5:=c8 ff
lemma pL:c5 3713 4095 [896,1026,2160,2340,3217] 5:=lQ [(3005,6),(2941,6)] ex 2080 2015 (lO 0x4a0820c310414518c1c6207 nh (lO 0x4c0820c31041451861ca207 nd g6))
lemma pM:c5 3977 4095 aC 5:=c8 ex
lemma pN:c5 3979 4095 aC 5:=c8 fw
def pP:PLift (true=true):=⟨rfl⟩
lemma pO:c5 3994 4095 aC 5:=c8 fw
lemma pQ:c5 136 4095 dd 6:=c8 ew
lemma pR:c5 292 4095 aC 6:=c8 jM
lemma pS:c5 294 4095 aC 6:=c8 fw
lemma pT:c5 295 4095 aC 6:=c8 ex
lemma pU:c5 310 4095 aC 6:=lQ [(3003,5)] ex 32 33 (lO 0x200508c0c814418a147203 mx g6)
lemma pV:c5 363 4095 aC 6:=c8 ff
lemma pW:c5 465 4095 ec 6:=c8 ex
lemma pX:c5 689 4095 a9 6:=c8 ex
lemma pY:c5 833 4095 eb 6:=c8 fw
lemma pZ:c5 851 4095 a9 6:=c8 ff
lemma qb:c5 1203 4095 [15,273,546,1092,3840] 6:=c8 ff
lemma qc:c5 1345 4095 ec 6:=c8 fw
lemma qd:c5 1435 4095 aA 6:=c8 ex
lemma qe:c5 1436 4095 aA 6:=c8 ff
lemma qf:c5 1489 4095 a9 6:=c8 ff
lemma qg:c5 1610 4095 aG 6:=c8 ex
lemma qh:c5 1846 4095 aC 6:=c8 ex
lemma qi:c5 1857 4095 a9 6:=c8 ex
lemma qj:c5 1873 4095 a9 6:=c8 ff
lemma qk:c5 2105 4095 a9 6:=c8 ex
lemma ql:c5 2158 4095 aG 6:=lQ [(4039,6)] ff 32 32 (lO 0xca10b14c1841c5206 mL g6)
lemma qm:c5 2203 4095 aC 6:=c8 ff
lemma qn:c5 2333 4095 aA 6:=c8 ff
lemma qo:c5 2339 4095 aA 6:=lQ [(1663,7)] ex 32 31 (lO 1876491 nn g6)
lemma qp:c5 2391 4095 aA 6:=c8 ex
lemma qq:c5 2441 4095 dd 6:=c8 ex
lemma qr:c5 2477 4095 aA 6:=c8 ex
lemma qs:c5 2665 4095 [24,1120,2432,3586,3753] 6:=lQ [(4069,7)] ff 32 31 (lO 0x4c0820ca10b1431841c5206 nO g6)
lemma qt:c5 2824 4095 aA 6:=c8 fw
lemma qu:c5 2840 4095 aC 6:=lQ [(3549,6),(3003,6)] ex 2080 2080 (lO 0x4c08408710214b085203 mR (lO iD mX g6))
lemma qv:c5 2845 4095 aC 6:=lQ [(3822,6)] ex 32 32 (lO gy mR g6)
lemma qw:c5 2849 4095 aC 6:=c8 ex
lemma qx:c5 2956 4095 aC 6:=c8 ff
lemma qy:c5 3034 4095 aC 6:=lQ [(3808,5)] fw 32 33 (lO 0xc0470880ca10b141 lW g6)
lemma qz:c5 3151 4095 [136,1054,2528,3619,3652] 6:=c8 ex
lemma qA:c5 3361 4095 [240,546,1092,2184,3840] 6:=c8 ex
lemma qB:c5 3417 4095 a9 6:=c8 ex
lemma qC:c5 3495 4095 [384,1038,2160,3603,3748] 6:=c8 fw
lemma qD:c5 3497 4095 [384,1032,2160,3609,3746] 6:=c8 ex
lemma qE:c5 3500 4095 aA 6:=c8 ex
lemma qF:c5 3553 4095 [112,548,2177,2322,3968] 6:=lQ [(1918,6),(1916,5),(1906,5),(1660,5)] ex gQ 8788064 (lO 0xa0470880c910114214314b mB (lO 0xa0490810c21031441851cb ml (lO 0x904108a0cb102143184 ma (lO 0xb04a0810c2103144185 lZ g6))))
lemma qG:c5 3553 4095 [112,548,1920,2177,2322] 6:=lQ [(1918,6),(3955,6),(1916,5),(1906,5),(1660,5)] ex gX 562436128 (lO 0xa0470880c910114214314b mB (lO 0x8a0cc1031441851cb206 nk (lO 0xa0490810c21031441851cb ml (lO 0x904108a0cb102143184 ma (lO 0xb04a0810c2103144185 lZ g6)))))
lemma qH:c5 3761 4095 eb 6:=c8 ex
lemma qI:c5 3809 4095 [112,292,2944,3073,3218] 6:=lQ [(1022,6),(2035,6),(1020,5),(1010,5),(892,5)] ex gX 562436128 (lO 0xa0470880c9101142143144145 mB (lO 0x8b0ca1031441851c6207 nk (lO 0x904a0810c21031441851c6 ml (lO 0x80410890ca102143184 ma (lO 0xa0490810c2103144185 lZ g6)))))
lemma qJ:c5 3824 4095 [56,274,3008,3136,3209] 6:=lQ [(959,6),(958,5),(953,5),(830,5)] ex gQ 8788064 (lO 0x70480890c11021430ca104145 mB (lO 0xa0410820c31041451891c6 ml (lO 0x490880c210314418a ma (lO 0x90410820c310414518a lZ g6))))
lemma qK:c5 3996 4095 aA 6:=c8 fw
lemma qL:c5 177 4095 a9 7:=c8 fw
lemma qM:c5 298 4095 aC 7:=c8 fw
lemma qN:c5 313 4095 dn 7:=c8 ex
lemma qO:c5 314 4095 aA 7:=c8 ex
lemma qP:c5 317 4095 aA 7:=c8 ff
lemma qQ:c5 364 4095 dn 7:=c8 ex
lemma qR:c5 429 4095 aA 7:=c8 ff
lemma qS:c5 592 4095 dg 7:=c8 jM
lemma qT:c5 600 4095 dd 7:=c8 fw
lemma qU:c5 610 4095 [73,1080,2496,3730,3876] 7:=c8 fw
lemma qV:c5 648 4095 dg 7:=c8 jM
lemma qW:c5 662 4095 aG 7:=c8 ex
lemma qX:c5 732 4095 aG 7:=lQ [(4039,7)] ff 32 32 (lO 0x4408704a10c14b0821c5208 np g6)
def qZ:PLift (true=true):=⟨rfl⟩
lemma qY:c5 785 4095 ed 7:=c8 fw
lemma q5:c5 790 4095 aC 7:=c8 ex
lemma rb:c5 837 4095 aC 7:=c8 ex
lemma rc:c5 851 4095 ee 7:=c8 ff
lemma rd:c5 851 4095 dg 7:=c8 ff
lemma re:c5 898 4095 aG 7:=c8 fw
lemma rf:c5 1002 4095 [56,448,585,1170,3584] 7:=c8 ex
lemma rg:c5 1233 4095 ed 7:=c8 ex
lemma rh:c5 1322 4095 aC 7:=c8 ex
lemma ri:c5 1322 4095 ef 7:=c8 ex
lemma rj:c5 1421 4095 eg 7:=c8 ff
lemma rk:c5 1466 4095 aC 7:=lQ [(3549,8)] ex 32 31 (lO 0x404c08500608108b1821c3207 od g6)
lemma rl:c5 1468 4095 aA 7:=c8 ex
lemma rm:c5 1810 4095 aC 7:=c8 ex
lemma rn:c5 1931 4095 a9 7:=c8 ex
lemma ro:c5 1946 4095 aA 7:=c8 ex
lemma rp:c5 1947 4095 aA 7:=c8 fw
lemma rq:c5 1974 4095 [15,240,273,546,2184] 7:=c8 fw
lemma rr:c5 2001 4095 [146,1080,2496,3584,3657] 7:=c8 ex
lemma rs:c5 2033 4095 dn 7:=c8 fw
lemma rt:c5 2072 4095 dd 7:=c8 jM
lemma ru:c5 2075 4095 aC 7:=lQ [(3003,6)] ex 32 33 (lO jW mM g6)
lemma rv:c5 2090 4095 dg 7:=c8 fw
lemma rx:c5 2105 4095 aC 7:=lQ [(3003,7)] ex 32 32 (lO jW nM g6)
lemma ry:c5 2225 4095 a9 7:=c8 ex
lemma rz:c5 2237 4095 aC 7:=c8 ex
lemma rA:c5 2287 4095 aG 7:=lQ [(4088,7),(4039,6)] fw 2080 2144 (lO 0xa04b08c0c11021431841c5206 nM (lO 0xca10b14c1841c5206 mO g6))
lemma rB:c5 2341 4095 aA 7:=c8 ex
lemma rC:c5 2343 4095 aA 7:=c8 ff
lemma rD:c5 2346 4095 aC 7:=lQ [(3003,7)] ex 32 32 (lO jW nQ g6)
lemma rE:c5 2348 4095 aC 7:=c8 ex
lemma rF:c5 2353 4095 dn 7:=c8 ex
lemma rG:c5 2362 4095 aA 7:=c8 ff
lemma rH:c5 2414 4095 aC 7:=lQ [(3549,7),(3822,6)] ex 2080 2144 (lO jl nQ (lO gy mO g6))
lemma rI:c5 2420 4095 ef 7:=lQ [(3822,7)] ff 32 32 (lO 0xb04608508c0431821c120a np g6)
lemma rJ:c5 2424 4095 aC 7:=lQ [(3549,7)] ff 32 32 (lO 0x4c08408710214b085203 nQ g6)
lemma rK:c5 2427 4095 aC 7:=lQ [(3822,7)] fw 32 32 (lO gy nM g6)
lemma rL:c5 2440 4095 dd 7:=c8 fw
lemma rM:c5 2456 4095 dd 7:=c8 ex
lemma rN:c5 2467 4095 [33,527,2528,3650,3732] 7:=c8 ff
lemma rO:c5 2477 4095 aC 7:=c8 ex
lemma rP:c5 2478 4095 aC 7:=c8 ex
lemma rQ:c5 2494 4095 aC 7:=c8 fw
lemma rR:c5 2579 4095 ee 7:=c8 ex
lemma rS:c5 2713 4095 ec 7:=lQ [(4039,7)] ff 32 32 (lO 0x504408604a00b08c188 np g6)
lemma rT:c5 2829 4095 aA 7:=c8 ff
lemma rU:c5 2844 4095 aC 7:=lQ [(3549,7)] ff 32 32 (lO jl nP g6)
lemma rV:c5 2876 4095 aC 7:=lQ [(3549,7),(3822,7),(3003,6)] ex gB 137248 (lO jl nP (lO gy nP (lO iD mY g6)))
lemma rW:c5 2877 4095 aC 7:=lQ [(3822,7),(3003,6)] fw 2080 2144 (lO gy nP (lO iD mZ g6))
lemma rX:c5 2904 4095 aC 7:=lQ [(3003,6)] ff 32 33 (lO iD mX g6)
lemma rY:c5 2909 4095 aC 7:=lQ [(3822,7)] fw 32 32 (lO gy nQ g6)
lemma rZ:c5 2936 4095 aC 7:=lQ [(3822,7),(3003,6)] ex 2080 2144 (lO 0xb04108408710a14208520c nQ (lO iD mY g6))
lemma sc:c5 2953 4095 dd 7:=c8 ff
lemma sd:c5 2953 4095 aG 7:=c8 ff
lemma se:c5 2957 4095 aC 7:=c8 ex
lemma sf:c5 2957 4095 eg 7:=c8 ex
lemma sg:c5 2957 4095 aA 7:=c8 ex
lemma sh:c5 2972 4095 aC 7:=c8 ex
lemma si:c5 2974 4095 aA 7:=c8 fw
lemma sj:c5 3021 4095 aC 7:=lQ [(3822,6)] fw 32 33 (lO gy mY g6)
def sl:PLift (true=true):=⟨rfl⟩
lemma sk:c5 3138 4095 dg 7:=c8 fw
lemma sn:c5 3417 4095 [24,96,2944,3201,3370] 7:=c8 ex
lemma so:c5 3499 4095 aA 7:=c8 fw
lemma sp:c5 3516 4095 aA 7:=c8 fw
lemma sq:c5 3553 4095 [15,273,1092,2184,3840] 7:=c8 ex
lemma sr:c5 3985 4095 [192,768,2104,3081,3410] 7:=c8 ex
lemma ss:c5 4028 4095 aA 7:=c8 jM
lemma st:c5 296 4095 aA 8:=c8 jM
lemma su:c5 301 4095 aA 8:=c8 ex
lemma sv:c5 302 4095 aA 8:=c8 ex
lemma sw:c5 339 4095 eg 8:=lQ [(511,8)] ex 32 32 (lO 1125147081 od g6)
lemma sx:c5 360 4095 aC 8:=c8 fw
lemma sy:c5 362 4095 aC 8:=c8 ex
lemma sA:c5 428 4095 aC 8:=c8 ex
lemma sB:c5 478 4095 aA 8:=c8 ex
lemma sC:c5 532 4095 aG 8:=lQ [(3647,8)] jM 32 32 (lO 6612103692 nZ g6)
lemma sD:c5 679 4095 aG 8:=lQ [(4088,8)] ff 32 32 (lO 0xa04b08c0c11021431841c5206 nZ g6)
lemma sE:c5 744 4095 dg 8:=c8 ex
lemma sF:c5 845 4095 [14,802,2800,3140,3857] 8:=c8 ff
lemma sG:c5 858 4095 aC 8:=c8 ff
lemma sH:c5 905 4095 aA 8:=c8 ex
lemma sI:c5 909 4095 aA 8:=c8 ff
lemma sJ:c5 945 4095 [448,1164,2352,3584,4053] 8:=c8 ff
lemma sK:c5 1002 4095 [56,448,585,2340,3584] 8:=c8 ex
lemma sL:c5 1299 4095 aA 8:=c8 ex
lemma sM:c5 1307 4095 aA 8:=c8 ff
lemma sN:c5 1321 4095 aA 8:=lQ [(4079,9)] ex 32 31 (lO 0x10c1451861c720824928a pF g6)
lemma sO:c5 1337 4095 aA 8:=c8 ff
lemma sP:c5 1393 4095 [56,448,1170,2340,3584] 8:=c8 ff
lemma sQ:c5 1401 4095 aA 8:=c8 ex
lemma sR:c5 1458 4095 [15,240,273,546,2184] 8:=c8 ff
lemma sS:c5 1458 4095 ef 8:=c8 ff
lemma sT:c5 1490 4095 [240,273,1092,2184,3840] 8:=c8 ff
lemma sU:c5 1745 4095 ed 8:=c8 ff
lemma sV:c5 1811 4095 aA 8:=c8 ff
lemma sW:c5 1818 4095 aA 8:=c8 ff
lemma sX:c5 1818 4095 aC 8:=c8 ff
lemma sY:c5 1819 4095 aA 8:=c8 ex
lemma sZ:c5 1849 4095 aA 8:=c8 ex
lemma s3:c5 2109 4095 aC 8:=c8 ff
lemma s4:c5 2257 4095 [56,448,585,2340,3584] 8:=c8 ex
lemma s5:c5 2341 4095 [259,1072,2240,3840,3925] 8:=c8 ex
lemma s6:c5 2349 4095 aA 8:=c8 ff
lemma s7:c5 2350 4095 aA 8:=c8 ff
lemma s8:c5 2350 4095 aC 8:=c8 ff
lemma s9:c5 2364 4095 aC 8:=lQ [(3549,7),(3003,7),(3822,6),(4080,6),(3855,6),(3808,5),(2992,5),(3341,5),(2457,5)] ff ia 0x238e38e28a2861 (lO jl nP (lO iD nQ (lO gy mL (lO 0x904a08b0cc1011421831c4 mo (lO 18216199434700 mq (lO 0xc0470880ca10b141 lU (lO 0xa04c0880c9101142 lV (lO 0x490820c310b14c lW (lO 0x480890c210314c lX g6)))))))))
lemma ta:c5 2365 4095 aA 8:=c8 ex
lemma tb:c5 2387 4095 ee 8:=c8 ff
lemma tc:c5 2398 4095 aA 8:=c8 ex
lemma td:c5 2413 4095 aA 8:=c8 ex
lemma te:c5 2429 4095 aA 8:=c8 fw
lemma tf:c5 2443 4095 [146,519,2496,3584,3657] 8:=c8 ff
lemma tg:c5 2476 4095 aC 8:=c8 ff
lemma th:c5 2478 4095 aC 8:=c8 ex
lemma ti:c5 2617 4095 [524,1072,2240,3925,4010] 8:=c8 ff
lemma tj:c5 2701 4095 [448,1164,2352,3584,4053] 8:=c8 ff
lemma tk:c5 2846 4095 aA 8:=c8 ex
lemma tm:c5 2904 4095 aA 8:=c8 ff
lemma tn:c5 2937 4095 aA 8:=c8 fw
lemma tp:c5 3347 4095 aA 8:=c8 ff
def ts:PLift (true=true):=⟨rfl⟩
lemma tq:c5 3355 4095 aA 8:=c8 ex
lemma tu:c5 3369 4095 aA 8:=c8 ff
lemma tv:c5 3385 4095 aA 8:=c8 ex
def tA:lH ty tz 7:=⟨by decide +kernel⟩
def tB:lI ty tz 7 7:=⟨by decide +kernel⟩
def tC:lJ ty tz 14:=⟨by decide +kernel⟩
lemma tw:c5 3401 4095 aA 8:=c8 ff (by decide +kernel) (lN 4095 3401 ff 0 5 tx (lL tA (lM tB tC.down)))
lemma tD:c5 3449 4095 aA 8:=c8 fw
lemma tE:c5 3859 4095 aA 8:=lQ [(4094,9)] ex 32 31 (lO 0xc0410820c31041451861c720824928a pH g6)
lemma tF:c5 3866 4095 aA 8:=c8 ex
lemma tG:c5 3867 4095 aA 8:=c8 fw
lemma tH:c5 3897 4095 aA 8:=c8 fw
lemma tI:c5 2772 4095 [7,56,448,2340,2925] 9:=c8 ff
lemma tJ:c5 4465 8191 eh 6:=c8 jY
lemma tK:c5 5425 8191 eh 6:=c8 jY
lemma tL:c5 5681 8191 [290,1792,4336,6161,6724] 6:=c8 jY
lemma tM:c5 337 8191 [930,2312,4720,7236,8089] 7:=c8 ff
lemma tN:c5 369 8191 [896,2312,4720,7202,8089] 7:=c8 kd
lemma tO:c5 4401 8191 [112,548,6016,6273,6418] 7:=c8 kd
lemma tP:c5 5409 8191 eh 7:=c8 kd
lemma tQ:c5 5777 8191 [112,274,6016,6273,6692] 7:=lQ [(8079,6)] jY 32 33 (lO 0x10b14c18d1c5206247 ot g6)
lemma tR:c5 4441 8191 [73,519,1080,4544,7680,7826] 8:=lQ [(8118,8)] jY 32 32 (lO 0xb0410820cc10314418d1c5206247 oT g6)
lemma tS:c5 4504 8191 [146,519,1080,4544,7680,7753] 8:=c8 kd
lemma tT:c5 13977 kc [1536,4152,8640,14409,14994] 6:=lQ [(14847,6),(14799,6),(14463,6),(10743,6),(12231,6)] jU gX gX (lO 9901232842 pK (lO 0x10d14c1851c620724e ow (lO 7719670350 ov (lO 0xcc1041451861c720824e oo (lO 0xce10b14c1841c5206247 ou g6)))))
lemma tU:c5 8968 kc [1031,2104,9088,15497,15698] 7:=c8 kd
lemma tV:c5 15137 kc [3840,4642,8432,9284,12561] 7:=lQ [(11613,6),(11485,6),(11741,6),(15839,6),(8447,5),(12543,5),(7099,5)] ke gD 2373548644449 (lO 0x4b0820c310414e1851cc206 nh (lO 0x4b0820c310414c1851c620e nd (lO 0x4c0820c310414b1851c620724e ox (lO 0x14d1861c720824e2892ca pL (lO 526 my (lO 2150990 oj (lO 0x8d0c310414518c1c6207248 ol g6)))))))
lemma tW:c5 6520 kc [1792,2051,4124,14920,15506] 8:=lQ [(14519,7),(13180,7),(9212,7),(5116,7),(2044,7),(14332,7),(14591,7),(14590,7),(13308,7),(10236,7),(6140,7),(13292,6)] ke ik 0x8a1861861861861861 (lO 0xcd10414518c1c620e nE (lO 0xa04e0810c21031441851cd206 nC (lO 0xe04a0810c21031441851c6207 ns (lO 0xd04a0810c21031441851c6207 nR (lO 0xa04b0880c2149183186 nQ (lO 0xe04d0810c21031441851c6207248289 pg (lO 8793674382 pk (lO 0xc0410820c31041451861c720d24e oG (lO 0xd04e0810c21031441851c6207248 oE (lO 0xb04e0810c21031441851c6207248 oz (lO 0xb04d0810c21031441851c6207248 oJ (lO 0xe04a0810c210d1431841c5206 mH g6))))))))))))
lemma tX:c5 10457 kc [56,4288,9984,14665,14866] 8:=lQ [(15813,7),(16327,7),(16325,7),(15815,7),(15855,7),(14277,6)] ke gg 37069658209 (lO 0x4c0820cd10e14b1831c4205 nO (lO 0xcd10e14c1841c5206247288 pn (lO 0x4b0820cc10d14e1831c4205246 oL (lO 0xcb10c14d1841c520624e oM (lO 0x10d1451861c720824e2892ca qs (lO 0x4b0820cd10e14a1831c4205 mK g6))))))
lemma tY:c5 11380 kc [1170,1792,4124,8416,14628,14921] 8:=lQ [(14555,6),(14589,6),(14587,6)] ke gB 141474 (lO 0x8c0c310414d1851c620e mU (lO 0x4c0820c31041451861c720d24e os (lO 0x8c0c31041451861c720d24e oq g6)))
lemma tZ:c5 2698 kc [15,240,1792,9386,11673] 9:=lQ [(16336,8),(15344,8),(16141,8),(16368,8),(8176,7),(14591,7)] 35184372088831 gg 37086435425 (lO 0xa04c08d0ce10114b1821c3204 n8 (lO 0xe04a08c0cd1011421831c4205 oa (lO 0x4e0820c310a14b18c1cd204 n8 (lO 0xd04e08b0cc1011421831c4205246 oO (lO 0xd04a08b0cc1011421831c4205 nA (lO 8793674382 pf g6))))))
lemma t1:c5 9358 kc [3,60,960,9831,10922] 9:=lQ [(16323,8),(6652,7),(16380,7),(15868,7),(8188,7),(15356,7),(7676,7),(15423,7)] jU im 0x8a28a28a28a1 (lO 0x8b0cc10d14e1831c4205246 oU (lO 0xd04c0810c21031441851c6207 nn (lO 0xd04e0810c21031441851c62072482892ca qo (lO 0xc04e0810c21031441851c620724d288 pm (lO 0xd04c0810c21031441851c6207248289 pe (lO 0xc04d0810c21031441851c620724828e pl (lO 0xc04b0810c21031441851c620724d oC (lO 27151912981070 oI g6))))))))
lemma t4:c5 32306 fk aL 6:=lQ [(lk,6),(kf,6),(ks,6),(kt,6),(11627,6),(7399,6),(27482,5),(23254,5),(ll,5),(22197,5)] fq ji 0x861861820820820 (lO gN pM (lO 0x504e0860c70080810cd0822032442892cf pM (lO gv pO (lO gu pO (lO 0x8e0c310b1441851cc206 nl (lO 0xcc10b1441851c620d nl (lO 0xc04108f0c210314a1841ce205 mz (lO jb mz (lO 0x404f08a00500618b1ce202 mz (lO 0x404d08500a08608118b1c220f mz g6))))))))))
lemma t5:c5 533 fk [1092,4111,20224,28945,29218] 7:=c8 kG
lemma ua:c5 1057 fk b8 7:=lQ [(jI,7)] ff 32 32 (lO gi pQ g6)
lemma ub:c5 1059 fk b8 7:=c8 kG
lemma uc:c5 1102 fk aL 7:=lQ [(ks,7),(kt,7),(11627,7),(7399,7)] gZ gQ gQ (lO gv pS (lO gu pS (lO 0x8e0c310b1441851cc206 nq (lO 0xcc10b1441851c620d nq g6))))
lemma ud:c5 1166 fk aL 7:=lQ [(kf,7),(kt,7)] gZ 2080 2080 (lO gn pS (lO 0x430cd1041451c620f2482892cb pS g6))
lemma ue:c5 1262 fk aL 7:=lQ [(kf,7),(ks,7),(20083,5)] fc gB 141344 (lO gn pU (lO gv pU (lO 0x200508b0ca00814118414c20f mx g6)))
lemma uf:c5 1441 fk [3650,9232,18912,28804,32305] 7:=c8 gZ
lemma ug:c5 1489 fk ei 7:=c8 fq
lemma uh:c5 1974 fk [273,546,1092,2184,4111,8432,20224] 7:=c8 fc
lemma ui:c5 2223 fk [31,992,1057,2114,4228,8456,31744] 7:=c8 fc
lemma uj:c5 4418 fk cx 7:=lQ [(32221,8),(30583,8)] kG 2080 2015 (lO 0x4f0820c310414e1851c620724d2882c9 qS (lO jw qU g6))
lemma uk:c5 5153 fk cz 7:=lQ [(jI,8),(30583,8)] kG 2080 2015 (lO gi qV (lO jw qY g6))
lemma ul:c5 5586 fk cx 7:=lQ [(4095,8),(jI,7),(3003,7),(3822,7)] fc gQ 8521759 (lO 0x60430490cc1041ca0451c2288 qX (lO gi pX (lO 0x804708c0c910214110a1430c5 np (lO 0xc0470880c910b1410ca np g6))))
lemma um:c5 7463 fk cx 7:=lQ [(31675,8),(jI,7)] fc 2080 2079 (lO jq rd (lO 0xe0810c310d1451841c620f2482872c9 pZ g6))
lemma uo:c5 8817 fk b8 7:=lQ [(4095,8)] fq 32 31 (lO kP rm g6)
lemma up:c5 10761 fk cy 7:=lQ [(kW,7),(ku,7),(32319,7),(28086,7),(32312,6),(32263,6)] gZ gg 35995650080 (lO 0xd04e08f0c11021431841c52062472882c9 qc (lO 0xcd10e14f1841c52062472882c9 qc (lO 0xb0470cc10814404f10e20d249005141 qA (lO 0xc0410820ce10314418b1c520624f oF (lO 0xd04e08a0c214818f14b20c mL (lO 0x20050880ce00d14b18f08a20c mL g6))))))
lemma uq:c5 10824 fk cy 7:=lQ [(kW,7),(ku,7),(32319,7),(28086,7),(32704,6),(32312,6)] gZ gg 35995650080 (lO 0xd04f08e0cb10714310c204249245241 qA (lO 0x404508600d04e08f1811c22032472882c9 qc (lO 0x404508618d1ce20f2472882c9 qc (lO 0xc0410820ce10314418b1c520624f oF (lO 0xd04f08a0ce10c14b1821c5208 mL (lO 0xd04e08a0c214818f14b20c mL g6))))))
lemma ur:c5 11041 fk cz 7:=lQ [(30583,8),(12543,7)] fq 2080 2079 (lO jw rg (lO 2150990 oH g6))
lemma ut:c5 11313 fk [3618,9456,18688,28740,32529] 7:=lQ [(4027,6)] fq 32 33 (lO 0x8c0c310414518b1c6207248 ov g6)
lemma uu:c5 12582 fk cx 7:=c8 fq
lemma uv:c5 15654 fk cx 7:=lQ [(jI,8),(31948,7)] fc 2080 2079 (lO gi rn (lO 0xd04e0810c210b14c1831c420f nI g6))
lemma uw:c5 16945 fk c4 7:=lQ [(31675,8),(29491,7)] gZ 2080 2079 (lO 0x904a08d0cb18e1c70cf2c3 qO (lO 0x8f0ca10314418d1ce205 nN g6))
lemma ux:c5 17121 fk c4 7:=lQ [(31675,8)] fq 32 31 (lO jq ry g6)
lemma uy:c5 21809 fk ei 7:=c8 fc
lemma uz:c5 24258 fk ej 7:=lQ [(ks,7),(15855,7)] fc 2080 2080 (lO 0xa04c08e0cb10918818f1070050c2 qm (lO 0xa04c0890cb10e18818508700d0c2 qm g6))
lemma uA:c5 25201 fk c4 7:=c8 fc
lemma uB:c5 27425 fk c4 7:=c8 fc
lemma uC:c5 27601 fk c4 7:=c8 fq
lemma uD:c5 27953 fk cz 7:=c8 fc
lemma uE:c5 28239 fk [1160,3584,8222,16864,28707,29252] 7:=lQ [(kv,7),(31607,7)] gZ 2080 2080 (lO kg qz (lO 0xcf1041451861cd20724828e2c9 qC g6))
lemma uF:c5 30001 fk ei 7:=c8 fc
lemma uG:c5 31832 fk ek 7:=lQ [(4095,7)] fc 32 32 (lO 0x404808c00210610a18300720b101205 pU g6)
lemma uH:c5 32073 fk [3584,9272,18880,28818,32329] 7:=c8 fq
lemma uI:c5 32113 fk [3650,9232,18912,28804,32305] 7:=lQ [(23535,7)] gZ 32 32 (lO 0x10f1451861c720824928d2ca qH g6)
lemma uJ:c5 725 fk cz 8:=c8 fq
def uL:PLift (true=true):=⟨rfl⟩
lemma uK:c5 3737 fk cy 8:=lQ [(4095,8)] fc 32 32 (lO 0x304700b0c11491c61ca1c4 rz g6)
lemma uM:c5 3921 fk cy 8:=lQ [(4095,8)] fc 32 32 (lO 0x304700b0c210610a0c11c51c4 rO g6)
lemma uN:c5 3923 fk cy 8:=lQ [(4095,8)] fc 32 32 (lO 0x608a0c710300b0c51c10c8 rQ g6)
lemma uO:c5 3929 fk cy 8:=c8 fc
lemma uQ:c5 4802 fk ej 8:=c8 gZ
lemma uR:c5 5155 fk b8 8:=c8 gZ
lemma uS:c5 7278 fk aL 8:=lQ [(kf,8),(kt,7),(22197,6)] fc gB 141408 (lO gn q5 (lO gu qh (lO jJ mB g6)))
lemma uT:c5 7467 fk aL 8:=lQ [(lk,8)] fc 32 32 (lO gN rb g6)
lemma uU:c5 7618 fk el 8:=lQ [(ku,8),(32319,8),(32263,7)] fc gB 137248 (lO 0xb04a08c0ce10d14f188045004086 rf (lO 0x18d1ce20f2472882c9 re (lO 0x404508600a04b08c18d1ce20f np g6)))
lemma uV:c5 10945 fk [2096,7298,21440,24836,31825] 8:=lQ [(7931,7),(10127,6),(7801,6),(30671,6),(30670,6),(30669,6),(30667,6),(30663,6),(30607,6),(29647,6),(26575,6),(14287,6)] fq ik 0x8a28a28a28a28a28a1 (lO 0x8c0c31041451861c720d248289 ph (lO 0x60480870c910b00e08a0c1 mB (lO 0x4a08b0c21031441851cc20d mI (lO 0x10e14d1851c62072482892cf pJ (lO 0xe0410820c310f14d1841c5206247288 oX (lO 0x4e0820c310f14d1841c5206247288 oY (lO 0x8e0c310f14d1841c5206247288 o7 (lO 0xce10f14d1841c5206247288 oZ (lO 0x10f14d18e1c5206247288 oW (lO 0x10d14e1851c620724828f o8 (lO 0x10f14e1851c6207248289 o9 (lO 0x10e14d1851c6207248289 pa g6))))))))))))
lemma uW:c5 11145 fk [7,56,3584,4681,18724,28672] 8:=c8 fc
lemma uX:c5 11149 fk cy 8:=lQ [(kW,9)] fc 32 31 (lO 0xe04d08f0c310714b1011c5244148 s9 g6)
lemma uY:c5 11149 fk [7,56,3584,4681,18724,28672] 8:=lQ [(kW,8),(ku,8),(kv,8),(4095,8),(32704,7),(4088,7),(29127,7),(511,7)] fc im 0x861861820820 (lO 0xd04e08f2412822c3 rj (lO 0x604a0820ce10d00f18818c204087 rH (lO kg rj (lO 0 sf (lO 0xf04c08b0cd10a14e1861c91c3 nQ (lO 0xc04b08a0c50c81421860c90c3 nM (lO 0x50480820cd00f14e186089 nQ (lO 0x4047081085088142089 nM g6))))))))
lemma uZ:c5 11505 fk [2060,4144,8384,17152,31744,32085] 8:=lQ [(7231,7)] fc 32 33 (lO 6628885005 nI g6)
lemma u7:c5 15137 fk cz 8:=c8 fc
lemma u8:c5 17651 fk aL 8:=lQ [(lk,8),(kt,8),(23254,7)] fc gB 137248 (lO gN rx (lO gu rK (lO jb nM g6)))
lemma va:c5 18302 fk aL 8:=lQ [(kf,8),(kt,8),(20083,6),(ll,6)] gZ gQ 9054240 (lO 0x4d0c210414518e1c72062482892cf rQ (lO gu rQ (lO 0x404508a00b0460411821cc20f mZ (lO 0x404f08a00500618b1ce202 mZ g6))))
lemma vb:c5 19249 fk c4 8:=c8 fc
lemma vc:c5 19637 fk aL 8:=lQ [(lk,8),(kt,8),(23254,7)] fc gB 137248 (lO gN rD (lO gu rY (lO jb nQ g6)))
lemma vd:c5 19745 fk b8 8:=lQ [(jI,8)] fq 32 32 (lO gi rL g6)
lemma ve:c5 19745 fk [273,1092,4111,20224,28672,29218] 8:=lQ [(3003,7)] fq 32 33 (lO 0x504408c04600804704a009002 np g6)
lemma vf:c5 19747 fk b8 8:=lQ [(28384,7)] fc 32 33 (lO 0xc04e08f0ca10b1411821c3 mt g6)
lemma vg:c5 19989 fk [1092,4111,20224,28945,29218] 8:=lQ [(27568,7)] fc 32 33 (lO 0xa04c08f0c910114218e1c3 mt g6)
lemma vh:c5 20914 fk cx 8:=c8 fc
lemma vi:c5 21073 fk [2322,8304,18304,29220,30849] 8:=lQ [(30445,7),(30316,6),(18157,6)] fq gB 141473 (lO 0x4f0820c310e1441851c620d247288 po (lO 0xb04d0810c210a1431841ce20f mV (lO 0x4b0820c310a1441851c620f mS g6)))
lemma vj:c5 23624 fk ek 8:=lQ [(ku,8),(32319,8),(32263,6)] fq gB 141344 (lO 0x404808c00f10d14e18304720b241205049 q5 (lO 0x404808c00310714b10e04d20f241145249 q5 (lO 0x70480890cd10e14f00a04b08c mB g6)))
lemma vk:c5 23682 fk ej 8:=lQ [(lk,8),(15855,8)] fq 2080 2080 (lO 0xd04c0890cb10a14e1881850870860cf044 ru (lO 0xa04c0890cb10e18818508700d0c2 ru g6))
lemma vl:c5 24401 fk [2104,7314,21440,24832,31817] 8:=lQ [(7935,7),(30663,7),(30657,6),(2751,6),(767,6),(7919,6),(7871,6)] fq gD 2373548910689 (lO 0x904a08b0c50c60c70c11c20cd1c31cc qr (lO 0xce10f14d1841c5206247288 ps (lO 0x4d08e0cf10a14b1821c3204 na (lO 6612087308 nf (lO 482244857994 mD (lO 0x10c1451861c720d248289 pc (lO 0x18c1c720d248289 pb g6)))))))
lemma vm:c5 24898 fk cx 8:=c8 gZ
lemma vn:c5 28017 fk [546,1092,8432,20224,28672,28945] 8:=c8 fq
lemma vo:c5 28305 fk [2322,8304,20352,29220,30849] 8:=lQ [(24463,7),(22287,6)] fc 2080 2209 (lO 0x10f14c18d1c5206247288 pr (lO 76302402744799749 mW g6))
lemma vp:c5 30097 fk [112,6418,22400,25124,30849] 8:=lQ [(32655,7)] fc 32 33 (lO 0x10e14f18d1c52062472882c9 qH g6)
lemma vq:c5 31425 fk [2096,7298,21440,24836,31825] 8:=lQ [(30671,7),(26575,7),(30657,6),(7801,6)] fc gQ 9054305 (lO 0x10e14d1851c62072482892cf qH (lO 0x10f14e1851c6207248289 pt (lO 0x4d08e0cf10a14b1821c3204 nm (lO 0x4a08b0c21031441851cc20d nj g6))))
lemma vr:c5 31681 fk [224,1092,8208,20224,28945,29218] 8:=lQ [(24558,7),(20463,7),(8175,7),(24303,7),(3822,6),(7907,6),(3820,5),(3810,5),(3308,5)] fq ia 0x238e38a2861861 (lO 0xf0410820c310d1441851c62072482892ca qJ (lO 0x10f1451861c720824928a2cb qF (lO 0x10d1451861c720824928a2cb qG (lO 0x10f1451861c720d2482892ca qI (lO 0xc0470880c910b1410ca mB (lO 0x8a0cb10c1431841c520d nk (lO 0xa04b0810c210c1431841c5 ml (lO 0xb04108c0c810a142183 ma (lO 0xb04c0810c2108143184 lZ g6)))))))))
lemma vt:c5 4721 fk b8 9:=lQ [(jI,8),(12543,8)] fq 2080 2145 (lO gi qT (lO 2150990 oR g6))
lemma vu:c5 6753 fk [112,6418,22400,25124,30849] 9:=lQ [(32753,9),(32655,7),(32397,7),(26349,7)] fq gQ 9054368 (lO 0x4e08f0cd1021431841c52062472882c9 sF (lO 0x10e14f18d1c52062472882c9 pY (lO 0x4d0820c310f14b18c1c420e245 oD (lO 0x4b0820c310f1441851c620e247 oy g6))))
lemma vw:c5 7478 fk aL 9:=lQ [(kf,9),(ks,9),(ll,7)] fc gB 141344 (lO gn sG (lO gv sG (lO 0x4e08b10714210f1ca205 np g6)))
lemma vx:c5 7542 fk aL 9:=lQ [(kf,9),(ks,8),(ll,7),(29596,6)] fq gQ 9316448 (lO gn sG (lO 0x504808f0cb00214400e20a2012c9 rf (lO 0x4e08b10714210f1ca205 np (lO 0xf04e0810c210314a18d1c4205 mD g6))))
lemma vy:c5 7618 fk [7,56,3584,9362,18724,28672] 9:=lQ [(ku,9)] fc 32 32 (lO 0xb0430470cd10f14e04c1c4208002006 th g6)
lemma vz:c5 8022 fk cy 9:=lQ [(kW,8),(32319,8)] fq 2080 2145 (lO 0xe04f08d0c210610a1811c51c4288 rO (lO 0x50410890c704314b0cd1cf04e248144 rO g6))
lemma vA:c5 8662 fk cx 9:=lQ [(jI,8)] fc 32 33 (lO 0xf04408504608e04704804904d2412822c3 rM g6)
lemma vB:c5 8917 fk cz 9:=lQ [(12543,8)] fc 32 33 (lO 2150990 oV g6)
def vG:lH vE vF 17:=⟨by decide +kernel⟩
def vH:lI vE vF 17 17:=⟨by decide +kernel⟩
def vI:lJ vE vF 34:=⟨by decide +kernel⟩
lemma vC:c5 11144 fk ek 9:=c8 fq (by decide +kernel) (lN fk 11144 fq 0 6 vD (lL vG (lM vH vI.down)))
lemma vJ:c5 11145 fk el 9:=lQ [(kW,9),(ku,9),(32319,8),(32312,7),(32263,7)] fc gX 579475488 (lO 0xe04d08f0c710314b0c61c220a2050c12c9 sG (lO 0x704304b0ce10f14d0061c220a2051c12c9 sG (lO 0x504408604800708900d04e08f2422812c3 qW (lO 0xb04a08c0c518e1cd20f np (lO 0x504408604a00b08c18e1cd20f np g6)))))
lemma vK:c5 11145 fk cy 9:=lQ [(ku,9)] fc 32 32 (lO 0x304700b0cf10d14e0411c5244048 s9 g6)
lemma vL:c5 16497 fk b8 9:=lQ [(jI,8),(28656,8)] gZ 2080 2145 (lO gi rt (lO 0xe04f08b0cc1011421831c4205246 oS g6))
lemma vM:c5 17630 fk aL 9:=lQ [(kf,9),(ks,9),(kt,8),(22197,7),(20083,7),(ll,6),(23254,6),(27482,6),(29596,6)] fc ia 0x238e38e28a1820 (lO gn s8 (lO gv s8 (lO gu rH (lO 0x4d0820ca10314418b1c520f nQ (lO 0x8b0ca1031441851cc20f nQ (lO jK mR (lO jb mO (lO 0xc04108f0c210314a1841ce205 mM (lO 0xf04e0810c210314a18d1c4205 mM g6)))))))))
lemma vN:c5 17656 fk aL 9:=lQ [(kf,9),(ks,9),(kt,8),(22197,7),(ll,7),(20083,7)] fc gg 37086697504 (lO gn s9 (lO gv s9 (lO gu rJ (lO jJ nQ (lO jK nP (lO 0x4408b04c1071421ca20f nQ g6))))))
def vT:lH vR vS 10:=⟨by decide +kernel⟩
def vU:lI vR vS 10 10:=⟨by decide +kernel⟩
def vV:lJ vR vS 20:=⟨by decide +kernel⟩
lemma vO:c5 19233 fk c4 9:=c8 fq (by decide +kernel) (lN fk 19233 fq 0 6 vQ (lL vT (lM vU vV.down)))
lemma vW:c5 19640 fk aL 9:=lQ [(kf,9),(lk,8),(ks,8),(kt,8),(22197,7),(ll,7)] fc gg 37086435424 (lO gn s9 (lO gN rE (lO gv rU (lO gu rX (lO jJ nQ (lO jK nP g6))))))
lemma vX:c5 19751 fk [273,1092,4111,20224,28672,29218] 9:=lQ [(31675,9)] fc 32 32 (lO jq tb g6)
lemma vY:c5 20152 fk aL 9:=lQ [(lk,9),(kf,8),(ks,8),(kt,8)] fc gQ 8788064 (lO gN tg (lO 0x504d0870c60080c108e0c32022442892cf rO (lO gv sh (lO 0x50460870cf00804108220d2442892ca se g6))))
lemma vZ:c5 23841 fk [240,273,3840,4642,9284,28672] 9:=lQ [(jI,8),(23483,7),(32527,7),(3003,6),(32270,6)] fc gX 596519073 (lO iE q5 (lO 0x8d0c310414518c1c620724828f pu (lO 0x10d14e18f1cc205246287 pp (lO 0x704808c0c910414500a046041 mD (lO 0xa0470880c910e14f04b08c0cd mB g6)))))
lemma v3:c5 23843 fk b8 9:=lQ [(jI,8)] fc 32 33 (lO gi sc g6)
lemma wc:c5 25777 fk c4 9:=c8 fc
def wh:lH wf wg 1:=⟨by decide +kernel⟩
def wi:lI wf wg 1 1:=⟨by decide +kernel⟩
def wj:lI wf wg 2 1:=⟨by decide +kernel⟩
def wk:lI wf wg 3 1:=⟨by decide +kernel⟩
def wl:lI wf wg 4 1:=⟨by decide +kernel⟩
def wm:lI wf wg 5 1:=⟨by decide +kernel⟩
def wn:lI wf wg 6 1:=⟨by decide +kernel⟩
def wo:lI wf wg 7 1:=⟨by decide +kernel⟩
def wp:lI wf wg 8 1:=⟨by decide +kernel⟩
def wq:lI wf wg 9 1:=⟨by decide +kernel⟩
def wr:lI wf wg 10 1:=⟨by decide +kernel⟩
def wt:lI wf wg 11 1:=⟨by decide +kernel⟩
def wu:lI wf wg 12 1:=⟨by decide +kernel⟩
def wv:lI wf wg 13 1:=⟨by decide +kernel⟩
def ww:lI wf wg 14 1:=⟨by decide +kernel⟩
def wx:lI wf wg 15 1:=⟨by decide +kernel⟩
def wy:lI wf wg 16 1:=⟨by decide +kernel⟩
def wz:lI wf wg 17 1:=⟨by decide +kernel⟩
def wA:lI wf wg 18 1:=⟨by decide +kernel⟩
def wB:lI wf wg 19 1:=⟨by decide +kernel⟩
def wC:lI wf wg 20 1:=⟨by decide +kernel⟩
def wD:lI wf wg 21 1:=⟨by decide +kernel⟩
def wE:lI wf wg 22 1:=⟨by decide +kernel⟩
def wF:lI wf wg 23 1:=⟨by decide +kernel⟩
def wG:lI wf wg 24 1:=⟨by decide +kernel⟩
def wH:lI wf wg 25 1:=⟨by decide +kernel⟩
def wI:lI wf wg 26 1:=⟨by decide +kernel⟩
def wJ:lJ wf wg 27:=⟨by decide +kernel⟩
lemma wd:c5 27601 fk cz 9:=c8 fq (by decide +kernel) (lN fk 27601 fq 0 6 we (lL wh (lM wi (lM wj (lM wk (lM wl (lM wm (lM wn (lM wo (lM wp (lM wq (lM wr (lM wt (lM wu (lM wv (lM ww (lM wx (lM wy (lM wz (lM wA (lM wB (lM wC (lM wD (lM wE (lM wF (lM wG (lM wH (lM wI wJ.down))))))))))))))))))))))))))))
lemma wK:c5 27937 fk cz 9:=c8 fc
lemma wL:c5 29142 fk cx 9:=lQ [(jI,8)] fq 32 33 (lO 0xd04a0890cb10e1421811c31cf0c52c7 sg g6)
lemma wM:c5 31385 fk el 9:=lQ [(kW,8),(ku,8),(kv,8)] fq gB ld (lO 0xf04e08d0c61020ca1c320b0c52012c9 rQ (lO 0x304700b0cd10f14e1c620a2012052c9 rO (lO 0x304700b0c11491c61ca1ce0cd2cf rz g6)))
lemma wN:c5 295 ez aB 6:=c8 ib
lemma wO:c5 311 ez aB 6:=c8 fg
lemma wP:c5 2736 ez em 6:=c8 ib
lemma wQ:c5 63913 ez aB 6:=lQ [(iO,6),(ir,6),(jm,6),(jZ,6),(30576,6),(kw,5),(kX,5),(kJ,5),(kY,5)] fg ia 9436113487923232 (lO fe pO (lO jN pO (lO 0xe0860ca1100811851c91cf0c32872cb pM (lO 0x4d0850c914f1cb0c22501c62ca pN (lO jz nl (lO ig mz (lO iY mz (lO 0xe04408504608f0411821c3210 mz (lO iK mz g6)))))))))
lemma wR:c5 337 ez aM 7:=c8 jU
lemma wS:c5 378 ez aB 7:=c8 fg
lemma wT:c5 818 ez em 7:=c8 ib
lemma wU:c5 1974 ez dh 7:=c8 fa
lemma wV:c5 2745 ez em 7:=c8 ev
lemma wW:c5 3025 ez en 7:=c8 ev
lemma wX:c5 3921 ez aM 7:=c8 ev
lemma wY:c5 4134 ez aB 7:=lQ [(ir,7)] jU 32 32 (lO fz pS g6)
lemma wZ:c5 4150 ez aB 7:=lQ [(ir,7),(jv,5)] ib 2080 2208 (lO fz pU (lO iL mv g6))
lemma xt:c5 4683 ez aB 7:=c8 fg
lemma xu:c5 4903 ez aB 7:=lQ [(ir,7),(iW,6),(j6,5),(45243,5)] ev gQ 9054304 (lO fz pT (lO ga pI (lO 0x1004e08d0ca10214518c201 mx (lO 0x4408d04710214514e210 mx g6))))
lemma xv:c5 11352 ez dp 7:=lQ [(61432,7)] fg 32 32 (lO 0xf04e0900c21011431851c42062482872c9 pZ g6)
lemma xw:c5 11553 ez [8432,29218,33860,52992,61713] 7:=c8 fg
lemma xx:c5 12113 ez aM 7:=lQ [(48703,7)] fa 32 32 (lO jn qf g6)
lemma xy:c5 12583 ez aB 7:=lQ [(j6,6)] ev 32 33 (lO 0xa05008d0ce10114418c1c7202 mB g6)
lemma xz:c5 12625 ez aM 7:=lQ [(kv,7),(29037,7)] fg 2080 2080 (lO kg qj (lO jL nI g6))
lemma xA:c5 31681 ez aM 7:=lQ [(64365,8),(48703,7),(47661,7)] ev gB 133151 (lO 0x4d0820c310e1441851d020624728f2c8 rs (lO jn qi (lO 0x4c0820c310a14418d1ce210 nI g6)))
lemma xB:c5 33953 ez [480,2116,4232,48640,49665,50210] 7:=c8 ib
lemma xC:c5 34185 ez dp 7:=lQ [(61432,8)] fg 32 31 (lO hV ry g6)
lemma xD:c5 35912 ez [4103,8248,36352,62025,62610] 7:=c8 ib
lemma xE:c5 38193 ez [9984,14626,37104,49732,63505] 7:=c8 ev
lemma xF:c5 39341 ez aB 7:=c8 ev
lemma xG:c5 43313 ez [1792,4676,14336,33008,49169,51490] 7:=c8 ev
lemma xH:c5 46145 ez [2180,4360,15360,33760,49185,50242] 7:=lQ [(58995,6)] fg 32 33 (lO 0x8b0d01031441851ce20f246 ou g6)
lemma xI:c5 46433 ez [2180,4360,15360,33760,49185,50242] 7:=c8 fa
lemma xJ:c5 47457 ez [1090,4360,15360,33760,49185,51332] 7:=c8 fa
lemma xK:c5 47473 ez [1792,4676,14336,33008,49169,51490] 7:=c8 ev
lemma xL:c5 47697 ez [6418,16496,38784,57892,63617] 7:=c8 fa
lemma xM:c5 48977 ez aM 7:=lQ [(kv,7)] fg 32 32 (lO kg qj g6)
lemma xN:c5 56848 ez dq 7:=lQ [(iW,8),(jv,6)] ev 2080 2143 (lO 0x404809000c10314714e04b20124504d q5 (lO 0x704808c0c910e15000d04a0c1 mB g6))
lemma xO:c5 63642 ez aB 7:=lQ [(iO,6),(il,6),(ir,6),(jm,6),(jZ,6),(iW,6),(28791,6),(kX,5),(j6,5),(60942,5),(jv,5),(kJ,5),(kY,5)] ev 0x20820820820820820820 0x228a28a28a1861861861 (lO fe pM (lO 0x210d14e18f1d02062452872c8 pM (lO fz pO (lO gp pM (lO 0x20100860ca10108f1851c91c30cd2872cb pM (lO iZ pO (lO 0xcd1041451861ce20f nl (lO jA mz (lO gO mz (lO iC mz (lO 0x208a0c311014c18e1cd205 mz (lO ii mz (lO 0x404d08500608108f1821c3210 mz g6)))))))))))))
lemma xP:c5 63883 ez aB 7:=lQ [(iO,6),(ir,6),(jm,6),(jZ,6),(kX,5),(j6,5),(60942,5),(kJ,5),(kY,5)] fg ia 9722056338184289 (lO 0xd04e08f0d02012422832c4 pM (lO fz pN (lO gp pM (lO 0x4d0850c914f1cb0c22501c62ca pN (lO iY mz (lO 0x1004a08c0ce10414518d1c6201 mz (lO iC mz (lO ii mz (lO iK mz g6)))))))))
lemma xQ:c5 63917 ez aB 7:=lQ [(iO,6),(jm,6),(30576,6),(kw,5),(kX,5),(60942,5)] ib gg kQ (lO fe pO (lO gp pO (lO jz nl (lO ig mz (lO iY mz (lO 0xb0810c310a14c18f1ce210 mz g6))))))
lemma xR:c5 64097 ez [6418,16496,38784,57892,63617] 7:=c8 ev
lemma xS:c5 64153 ez aM 7:=lQ [(57287,7)] fg 32 32 (lO 0x904a08b0d010d14f1851c60070410822c3 qr g6)
lemma xT:c5 64289 ez en 7:=lQ [(40959,8)] ev 32 31 (lO 848 tV g6)
lemma xU:c5 64801 ez en 7:=lQ [(31675,7)] ev 32 32 (lO 0x904a08d0cb18e1c70cf2c3 qr g6)
lemma xV:c5 65361 ez aM 7:=lQ [(kv,7)] ib 32 32 (lO jc qr g6)
lemma xW:c5 856 ez aB 8:=c8 ib
lemma xX:c5 857 ez aB 8:=c8 fg
lemma xY:c5 889 ez aB 8:=c8 ev
lemma xZ:c5 1416 ez dp 8:=lQ [(61432,8)] jU 32 32 (lO hV qL g6)
lemma x8:c5 2494 ez aB 8:=c8 fa
lemma x9:c5 4715 ez aB 8:=c8 ev
lemma ya:c5 4717 ez aB 8:=c8 ev
lemma yb:c5 4731 ez aB 8:=c8 fa
lemma yc:c5 4733 ez aB 8:=c8 fa
lemma yd:c5 4734 ez dh 8:=lQ [(jv,7),(30471,7)] fa 2080 2145 (lO io nq (lO 0xcf10a14b18d1ce204 nq g6))
lemma ye:c5 4765 ez aB 8:=c8 ev
lemma yf:c5 5489 ez aM 8:=lQ [(57287,8)] ev 32 32 (lO 0x904a08b0cf11014d1811c21831c51862c7 rB g6)
lemma yg:c5 5513 ez dp 8:=lQ [(61432,8)] fg 32 32 (lO hV qL g6)
lemma yh:c5 6590 ez aB 8:=c8 ev
lemma yi:c5 12566 ez aB 8:=lQ [(ir,8),(il,8),(iW,7),(jv,6),(45243,6)] fg gX 579475488 (lO fz q5 (lO fm q5 (lO ga qg (lO iL mB (lO 0x4408d04710214514e210 mB g6)))))
def yk:PLift (true=true):=⟨rfl⟩
lemma yj:c5 12683 ez aM 8:=lQ [(kv,8)] ev 32 32 (lO kg rn g6)
lemma yl:c5 13026 ez di 8:=c8 ev
lemma ym:c5 13042 ez di 8:=lQ [(32765,9)] fa 32 31 (lO 0x4f0820c31041451861c720824928a2cb30c34d tW g6)
lemma yn:c5 13704 ez de 8:=c8 fg
lemma yo:c5 19097 ez aM 8:=lQ [(kv,8)] ev 32 32 (lO jc qO g6)
lemma yp:c5 19233 ez dj 8:=c8 fg
lemma yq:c5 19249 ez dj 8:=c8 ev
lemma yr:c5 19409 ez dq 8:=lQ [(jm,8)] fa 32 32 (lO 0x1004808408c10e18218a20f185281089 q5 g6)
lemma yu:c5 20121 ez aM 8:=lQ [(kv,8)] fa 32 32 (lO jc qO g6)
lemma yv:c5 21872 ez de 8:=lQ [(4095,8)] ev 32 32 (lO 0x804408c04610210a185283 q5 g6)
lemma yw:c5 22761 ez [2340,8248,16832,36352,62025,62610] 8:=lQ [(32766,9)] fa 32 31 (lO 0xf0410820c31041451861c720824928a2cb30c34d tY g6)
lemma yx:c5 23338 ez dj 8:=lQ [(kx,7)] fa 32 33 (lO 0x4d08408710f14b08c1d0203 nQ g6)
lemma yy:c5 23968 ez dq 8:=c8 ev
lemma yz:c5 28990 ez dh 8:=c8 ev
lemma yA:c5 29666 ez di 8:=c8 ev
lemma yB:c5 29670 ez di 8:=c8 fg
lemma yC:c5 29682 ez di 8:=c8 fg
lemma yD:c5 29794 ez dk 8:=lQ [(il,8)] ev 32 32 (lO 0xa04c0890cb10e15018d1cf0860080c5047 ru g6)
lemma yE:c5 30514 ez [4103,8248,16832,62610,63780] 8:=c8 ev
lemma yF:c5 31624 ez dr 8:=lQ [(4095,8)] fa 32 32 (lO 0x404808c00310714b101045242 q5 g6)
lemma yG:c5 33692 ez aB 8:=lQ [(iO,8),(j6,7)] ev 2080 2144 (lO fe rx (lO gO nM g6))
lemma yH:c5 37788 ez aB 8:=lQ [(jv,7)] fa 32 33 (lO iL nQ g6)
lemma yI:c5 41922 ez dr 8:=lQ [(48703,8)] ev 32 32 (lO jn sk g6)
lemma yJ:c5 43281 ez [112,4644,14336,34688,49281,51474] 8:=lQ [(60811,6),(50651,6)] fg 2080 2210 (lO 0x8e0c310f14b18c1c4205250 ou (lO 0x8f0c310414b1851c6207250 oo g6))
lemma yK:c5 45401 ez aM 8:=lQ [(57215,9)] fa 32 31 (lO 0x1cf20824928a2cb30c350 tX g6)
lemma yL:c5 45617 ez aB 8:=lQ [(iW,8)] ev 32 32 (lO 0x30470100cb10114504e1c91c22460cd2ca rz g6)
lemma yM:c5 45745 ez [240,3840,8738,17476,34952,61440] 8:=lQ [(il,8)] fa 32 32 (lO 0xc04908b0ca10d14e18f1d00480c5087006 ru g6)
lemma yN:c5 47409 ez [112,4644,14336,34688,49281,51474] 8:=lQ [(60811,6)] fa 32 34 (lO 0x8e0c310f14b18c1c4205250 ou g6)
lemma yO:c5 47777 ez [480,1058,4232,48640,49665,51268] 8:=lQ [(60951,6)] fa 32 34 (lO 0xd010414b18c1ce20f245 ot g6)
lemma yP:c5 48008 ez de 8:=lQ [(4095,8)] fa 32 32 (lO 0x404808c00310714b101045242 q5 g6)
lemma yQ:c5 48561 ez [240,3840,8738,17476,34952,61440] 8:=lQ [(il,8)] fg 32 32 (lO 0xc04a08b0c911014e18f1cd rz g6)
lemma yR:c5 53873 ez [15,3840,4369,8738,17476,61440] 8:=lQ [(4095,8)] fa 32 32 (lO kP rm g6)
lemma yS:c5 56912 ez dq 8:=lQ [(iW,8)] fa 32 32 (lO 0x404809000c10314714e04b20124504d q5 g6)
lemma yT:c5 61733 ez dh 8:=lQ [(j6,6),(30576,6),(kJ,6)] fa gB 141474 (lO gO nl (lO jz nl (lO ii nl g6)))
lemma yU:c5 62690 ez dk 8:=c8 ev
lemma yV:c5 64482 ez dk 8:=c8 ib
def y3:lH yY yZ 10:=⟨by decide +kernel⟩
def y4:lI yY yZ 10 10:=⟨by decide +kernel⟩
def zA:lI yY yZ 20 10:=⟨by decide +kernel⟩
def zB:lI yY yZ 30 10:=⟨by decide +kernel⟩
def zC:lJ yY yZ 40:=⟨by decide +kernel⟩
lemma yW:c5 2237 ez aB 9:=c8 ev (by decide +kernel) (lN ez 2237 ev 0 6 yX (lL y3 (lM y4 (lM zA (lM zB zC.down)))))
def zH:lH zF zG 16:=⟨by decide +kernel⟩
def zI:lI zF zG 16 16:=⟨by decide +kernel⟩
def zJ:lJ zF zG 32:=⟨by decide +kernel⟩
lemma zD:c5 2477 ez aB 9:=c8 ev (by decide +kernel) (lN ez 2477 ev 0 6 zE (lL zH (lM zI zJ.down)))
lemma zK:c5 4686 ez dh 9:=lQ [(jv,7),(30471,7)] fg 2080 2210 (lO io nq (lO 0xcf10a14b18d1ce204 nq g6))
lemma zL:c5 4713 ez aB 9:=c8 fg
lemma zM:c5 4734 ez aB 9:=lQ [(jv,7)] fa 32 34 (lO io np g6)
lemma zN:c5 4797 ez aB 9:=lQ [(jv,6)] fa 32 35 (lO io mD g6)
lemma zO:c5 5037 ez aH 9:=lQ [(ir,8),(il,8),(iO,8)] fa gB ld (lO fz qR (lO fm qP (lO fe qO g6)))
lemma zP:c5 5098 ez dr 9:=lQ [(4095,8),(64950,8),(3647,7),(29110,7)] fa gQ 9054305 (lO 0 rf (lO i5 qN (lO 0x80470890c21011430cb10a14c np (lO 0xe0410820cf10314418d1c5206 nx g6))))
lemma zQ:c5 5770 ez aH 9:=lQ [(56831,10)] fg 32 31 (lO 0x24f28a2cb30c350 tZ g6)
lemma zR:c5 5787 ez aB 9:=lQ [(jm,8),(il,7),(3822,7),(j6,6),(kx,6)] fa gX 596519073 (lO gp rb (lO fm pV (lO gy nF (lO gO mD (lO is mD g6)))))
lemma zS:c5 5790 ez aB 9:=lQ [(kx,7)] fa 32 34 (lO is np g6)
lemma zT:c5 6008 ez dr 9:=lQ [(57287,9),(64950,8),(56710,7),(29110,7)] fa gQ 9054304 (lO 0xcd10f1501841c52062472882c9 sE (lO i5 qQ (lO 0xf0410820d010b14c18d1c3204 nr (lO 0xe0410820cf10314418d1c5206 nv g6))))
lemma zU:c5 6042 ez aB 9:=c8 fa
lemma zV:c5 6061 ez aH 9:=c8 ev
lemma zW:c5 6318 ez aH 9:=c8 ev
lemma zX:c5 6573 ez aB 9:=lQ [(kX,6),(j6,6),(kJ,6)] fa gB 145635 (lO iY mE (lO gO mF (lO ii mB g6)))
lemma zY:c5 8118 ez [15,240,4369,8738,34952,61440] 9:=lQ [(jZ,9)] fg 32 32 (lO 0x4d0890c50c214f18a1c608419028c288 th g6)
lemma zZ:c5 11541 ez aB 9:=c8 ev
lemma Au:c5 11749 ez [15,3840,4369,17476,34952,61440] 9:=lQ [(jm,9),(iO,8),(ir,8),(iW,8),(30583,8),(4095,8),(j6,7),(30576,7),(28791,7),(3003,7)] ev ji 0x8a28a2861861860 (lO 0xf04b0c711014c20e th (lO 0xf05008d0ce10b14c1891ca rZ (lO 0x70480850c608b0cc00904a00f05008d0ce rX (lO 0x404509000604700804d00924228e2c3 rj (lO 0x604a0820ce10800c18410d20708b00f rH (lO 0x804b0820c50c914c1830060c70c1 rA (lO 0x1004c08a0cd10610918e1c3 nQ (lO 0xf04b08e0cd1061091831ca nQ (lO 0x50480820cd00600918318e00f nQ (lO 0x504808c0c200600918a0c3004 nM g6))))))))))
lemma Av:c5 13690 ez aB 9:=lQ [(il,9),(jZ,8),(ir,8),(kY,7),(kx,7)] ev gX 579475552 (lO fm sG (lO iA qX (lO 0x504808b0c200414714a20e14d0902cf rf (lO 0x4d08408710214f085210 np (lO 0x5008408710b14f08d1cc202 np g6)))))
lemma Az:c5 13761 ez de 9:=lQ [(29037,7)] ev 32 34 (lO jL nI g6)
lemma AB:c5 14673 ez [2340,8248,16832,36352,62025,62610] 9:=c8 ev
lemma AC:c5 19411 ez eo 9:=c8 ev
lemma A6:c5 19411 ez dj 9:=lQ [(jm,9)] ev 32 32 (lO 0xf0430470cb10e1410451c91d0244248 s9 g6)
lemma Ba:c5 21881 ez de 9:=c8 ev
lemma Bb:c5 22972 ez aH 9:=lQ [(ir,8),(iO,7),(il,7)] ev gB 141473 (lO fz rl (lO fe qd (lO fm qe g6)))
lemma Bc:c5 23514 ez dj 9:=lQ [(kx,7),(kw,7),(4095,7),(iW,7)] fg gQ 9054370 (lO 0x4d08408710f14b08c1d0203 nQ (lO 0x1004a08b0ce10f1411821c320c nQ (lO 0 qy (lO 0x608e0ca18d1c9290 qy g6))))
lemma Bd:c5 31147 ez aH 9:=lQ [(iO,8),(il,8),(ir,8)] fg gB ld (lO fe ro (lO fm rp (lO jN rp g6)))
lemma Be:c5 31586 ez dk 9:=lQ [(il,8)] ev 32 33 (lO 0x904c08a0cb10d14f1901ce084082 rz g6)
lemma Bf:c5 32593 ez de 9:=lQ [(64365,8),(48703,8),(47661,7)] fg gB le (lO 0x4d0820c310e1441851d020624728f2c8 rs (lO jn rr (lO 0x4c0820c310a14418d1ce210 nI g6)))
lemma Bg:c5 33214 ez aB 9:=lQ [(ir,8),(iO,8),(jZ,7),(jv,6),(j6,6),(kY,6),(kx,6)] fa gD 2443359168609 (lO jN rz (lO fe ru (lO iA ql (lO io mL (lO gO mM (lO iK mP (lO is mL g6)))))))
lemma Bh:c5 33759 ez aB 9:=lQ [(iO,9),(iW,8),(j6,7),(kw,6),(jv,6),(kx,6),(60942,6)] fg gD 2443359168608 (lO fe s3 (lO ga rA (lO gO nM (lO ig mL (lO io mO (lO is mM (lO iC mM g6)))))))
def Bm:lH Bk Bl 4:=⟨by decide +kernel⟩
def Bn:lI Bk Bl 4 4:=⟨by decide +kernel⟩
def Bo:lI Bk Bl 8 4:=⟨by decide +kernel⟩
def Bp:lI Bk Bl 12 4:=⟨by decide +kernel⟩
def Bq:lI Bk Bl 16 4:=⟨by decide +kernel⟩
def Bs:lI Bk Bl 20 4:=⟨by decide +kernel⟩
def Bt:lI Bk Bl 24 4:=⟨by decide +kernel⟩
def Bw:lI Bk Bl 28 4:=⟨by decide +kernel⟩
def Bx:lI Bk Bl 32 4:=⟨by decide +kernel⟩
def Bz:lI Bk Bl 36 4:=⟨by decide +kernel⟩
def B0:lI Bk Bl 40 4:=⟨by decide +kernel⟩
def B1:lJ Bk Bl 44:=⟨by decide +kernel⟩
lemma Bi:c5 35261 ez aB 9:=c8 ev (by decide +kernel) (lN ez 35261 ev 0 6 Bj (lL Bm (lM Bn (lM Bo (lM Bp (lM Bq (lM Bs (lM Bt (lM Bw (lM Bx (lM Bz (lM B0 B1.down))))))))))))
lemma B2:c5 35481 ez [585,4103,8248,36352,61440,62610] 9:=lQ [(4095,8),(4039,7)] ev 2080 2209 (lO 0 rS (lO 0x504408604a00b08c188 np g6))
lemma B3:c5 35928 ez [1170,4103,8248,36352,61440,62025] 9:=lQ [(61432,9)] fg 32 32 (lO hV tf g6)
def B8:lH B6 B7 6:=⟨by decide +kernel⟩
def B9:lI B6 B7 6 6:=⟨by decide +kernel⟩
def Ca:lI B6 B7 12 6:=⟨by decide +kernel⟩
def Cb:lI B6 B7 18 6:=⟨by decide +kernel⟩
def Cc:lJ B6 B7 24:=⟨by decide +kernel⟩
lemma B4:c5 37037 ez aH 9:=c8 ev (by decide +kernel) (lN ez 37037 ev 0 6 B5 (lL B8 (lM B9 (lM Ca (lM Cb Cc.down)))))
lemma Cd:c5 37293 ez aH 9:=lQ [(ir,7),(il,7)] fa 2080 2210 (lO fz qr (lO fm qn g6))
lemma Ce:c5 37432 ez aH 9:=lQ [(65529,10)] fg 32 31 (lO 0x5008f0c21031441851c62072482892ca30b34c t1 g6)
lemma Cf:c5 37463 ez aH 9:=lQ [(il,8),(iO,8),(ir,7)] fa gB le (lO fm rC (lO fe rB (lO fz qp g6)))
lemma Cg:c5 37548 ez aB 9:=c8 ev
lemma Ch:c5 37722 ez aH 9:=lQ [(il,8)] fa 32 33 (lO fm rG g6)
lemma Ci:c5 37820 ez aB 9:=lQ [(il,9)] ev 32 32 (lO fm s9 g6)
lemma Cj:c5 38250 ez aH 9:=lQ [(jZ,10)] fa 32 31 (lO iA tI g6)
lemma Ck:c5 38266 ez aH 9:=c8 ev
lemma Cl:c5 38538 ez aB 9:=c8 ev
lemma Cm:c5 38590 ez aB 9:=c8 fg
lemma Cn:c5 38840 ez aB 9:=lQ [(iO,8),(il,8),(iW,8),(kw,7),(kx,7),(jv,7)] ev gg kQ (lO fe rK (lO fm rJ (lO 0x200608e0ca10118d1c91c30c72902cb rY (lO ig nM (lO 0x5008408710b14f08d1cc202 nQ (lO iL nQ g6))))))
lemma Co:c5 39646 ez aH 9:=c8 fg
lemma Cp:c5 45197 ez aH 9:=lQ [(il,8),(ir,8),(iO,7)] ev gB le (lO fm rT (lO fz sg (lO fe qt g6)))
lemma Cq:c5 45214 ez aH 9:=lQ [(il,8),(ir,8)] fa 2080 2145 (lO 0x210d14e18f1d02062452872c8 rT (lO fz si g6))
lemma Cr:c5 45453 ez aB 9:=lQ [(iW,8),(ir,8),(jZ,7),(jm,7),(il,7),(j6,6),(kX,6),(kJ,6)] fa im 0x8e38e28a2861 (lO iZ se (lO fz se (lO 0x4d0850c90821501861ca0c31cf2872cb qv (lO gp qu (lO fm qv (lO 0xa05008d0ce10114418c1c7202 mX (lO 0xb05008d0cc10114f1841c7202 mR (lO ii mX g6))))))))
lemma Cs:c5 45454 ez aB 9:=lQ [(iW,8),(ir,8),(kx,7),(iO,7)] fa gQ 9054305 (lO iZ sh (lO jN se (lO is nP (lO fe qu g6))))
lemma Ct:c5 46221 ez aB 9:=lQ [(60942,7)] fa 32 34 (lO iC nQ g6)
lemma Cu:c5 46236 ez aB 9:=lQ [(ir,8),(kx,7),(kw,6)] fa gB 145569 (lO fz sh (lO is nQ (lO ig mT g6)))
lemma Cv:c5 46477 ez aB 9:=c8 ev
lemma Cw:c5 47309 ez aB 9:=lQ [(il,8),(iO,7),(28791,7),(kY,6)] ev gQ 9316513 (lO fm se (lO fe qx (lO 0xcd1041451861ce20f nH (lO iK mZ g6))))
lemma Cx:c5 48065 ez de 9:=lQ [(29037,7)] ev 32 34 (lO jL nI g6)
lemma Cy:c5 48417 ez aB 9:=lQ [(iW,8),(kw,7),(ir,7),(il,7),(43680,5)] fa gX 613034145 (lO 0x30470100cb10210e1ca2011c50cd2c9 rO (lO 0xa04b08c0cf10e1441851c6210 nP (lO fz qw (lO 0x50460870c800d04e08f0d02012422832c4 qv (lO 0x1004808a0cc10e141 lY g6)))))
lemma Cz:c5 48419 ez aB 9:=lQ [(il,8),(jm,8),(iW,8)] ev gB ld (lO 0x50460870c800d04e08f0d02012422832c4 rW (lO 0xf0410820c310e1441851c62102472882c9 sd (lO 0x608e0ca1070031101cb2050c11cd2c9 rQ g6)))
lemma CH:c5 55996 ez aH 9:=lQ [(iO,8),(ir,8),(il,7)] fg gB le (lO fe so (lO fz sp (lO fm qE g6)))
lemma CI:c5 56853 ez eo 9:=c8 ev
lemma CJ:c5 63932 ez aH 9:=lQ [(ir,8),(il,7)] ib 2080 2209 (lO fz ss (lO fm qK g6))
lemma CK:c5 4714 ez aB 10:=lQ [(ir,9),(jZ,9),(kY,8),(il,8),(iW,8),(jv,7),(45243,7)] fg gD 2443342129249 (lO fz sy (lO iA sC (lO iK nZ (lO fm qM (lO ga qW (lO io np (lO 0x8e0c310414518d1c6210 np g6)))))))
lemma CL:c5 5771 ez aB 10:=lQ [(iO,9),(jZ,9),(iW,9),(j6,8),(kX,8),(jm,8)] ev gg kQ (lO fe sx (lO 0x70500890c810414d00608a08f28c s4 (lO ga sD (lO gO nZ (lO jA nZ (lO gp rb g6))))))
lemma CM:c5 17073 ez [15,3840,4369,8738,34952,61440] 10:=lQ [(30583,9),(4095,8),(kY,7),(kw,7)] fg gQ 9320609 (lO 0x304700b0ce10414804c14d20224600a20f sA (lO 0x208410a14918c1cb rm (lO 0x200d0880c50c31501890c618f nt (lO 0xe04a08b0d010c1431891c618f nt g6))))
lemma CN:c5 19747 ez eo 10:=lQ [(il,9),(iW,9)] ev 2080 2145 (lO 0x200408110f14d1901ce20a20c289 sX (lO ga sw g6))
lemma CO:c5 23338 ez aB 10:=lQ [(kx,8),(ir,8),(il,8),(iO,8),(45243,7),(kJ,7),(kw,7)] fa gD 2443358906530 (lO 0x404b08500608c01018d1cf201 od (lO fz rh (lO fm rk (lO 0xd04e08f0d01011431841c22052472882c6 rI (lO 0x8e0c310414518d1c6210 np (lO 0xf0810c310e1451841c6210 np (lO 0xb04a08c0cf10e1451841c6210 np g6)))))))
lemma CP:c5 23338 ez [15,240,3840,4369,17476,34952] 10:=lQ [(iO,9),(30471,8),(ir,8)] fa gB 141473 (lO fe sS (lO 0x404608500e08a04b18d1cf201 od (lO fz ri g6)))
lemma CQ:c5 23338 ez [15,240,3840,4369,8738,34952] 10:=lQ [(iO,9),(kJ,8),(jZ,8),(30471,7)] fa gQ 9316513 (lO fe sR (lO 0xe0410c21101441861c520f og (lO 0x201008a0c61030cd18b1c720110f1c92c5 rx (lO 0x20050880ca00f14e18b08d201 nM g6))))
lemma CR:c5 23338 ez [15,240,3840,8738,17476,34952] 10:=lQ [(iO,9),(45243,8),(il,8)] fa gB 141473 (lO 0x1004e08d0cf1081852042422812c3 s8 (lO 0x30410500c210610418e1c520d og (lO 0x80460850c708d04e0cf0102042422812c3 rH g6)))
lemma CS:c5 23506 ez dk 10:=lQ [(iW,9),(jm,9),(ir,9),(il,9)] ev gQ 8788065 (lO ga sK (lO 0xf0410820c310e1441851c62102472882c9 sP (lO fz sT (lO 0x904c08a0cb10d14f1901ce084082 s3 g6))))
lemma CT:c5 37203 ez [585,4103,16832,36352,61440,62610] 10:=lQ [(64950,9),(60848,8),(61432,8),(48703,8),(kv,8)] ev gX 579479713 (lO i5 s5 (lO 0xb04c08f0d010114218e1c3204 oe (lO hV rv (lO jn rR (lO kg rc g6)))))
lemma CU:c5 38449 ez [3840,8716,17456,35008,61440,65365] 10:=lQ [(65365,9),(56819,9),(30527,9),(ir,8),(56657,7),(30485,7),(53491,7)] ev gD 2443358902369 (lO 0xc04e08a0cd10915018b1cf108086185007 s9 (lO 0x900cf1031441851c620724d2882c9 tj (lO 0x18e1cd2072482892cf sJ (lO fz rF (lO 0x905008d0cb10714f10810c006 nP (lO 0x904b0860ce10310a18d1cf008 nQ (lO 0x8d0cf1031441851c6210 nO g6)))))))
lemma CV:c5 46029 ez aB 10:=lQ [(iO,8),(il,8),(ir,8),(jm,8),(jZ,8),(iW,8),(kX,7),(60942,7),(kw,7),(jv,6),(kJ,6)] fg 0x20820820820820820 0x249238e38a28a28a2 (lO fe rV (lO fm rW (lO fz sj (lO gp rV (lO 0x4d0850c90821501861ca0c31cf2872cb rW (lO iZ sj (lO jA nP (lO iC nP (lO ig nP (lO iL mZ (lO ii mY g6)))))))))))
lemma CW:c5 128929 131071 [2180,16400,33248,73216,123441,123970] 8:=lQ [(98271,9)] 0x3ffffffffffffffff 32 31 (lO 0x1511861c720824928a2cb30c34d38e vr g6)
lemma CX:c5 11553 fu aJ 7:=c8 0xffffffffffffffffff
lemma CY:c5 19409 fu aJ 7:=c8 fx
lemma CZ:c5 92977 fu aJ 7:=c8 gt
lemma C1:c5 142625 fu aJ 7:=c8 gY
lemma C3:c5 199009 fu [4228,8456,66528,162816,230433,231490] 7:=lQ [(257915,8),(257889,7),(249459,6)] gY gB 137247 (lO 0x910c31041451861d22072482892ca31034b38c uA (lO 0x510920cf1101421831ce2042452862c7 qz (lO 0x910d01031441851d220f2462872c8 pK g6)))
lemma C4:c5 4171 fu [1057,8456,32799,162816,231490,233604] 8:=lQ [(261086,8),(253687,8)] 0x1ffffffffffffffff 2080 2080 (lO 0x120410820c31041501851c62072482912c930a34b38c t5 (lO 0xd21041451861c72102482892ca30b35138c ub g6))
lemma C5:c5 11537 fu [112,29202,73856,151296,230436,258433] 8:=lQ [(262031,8)] 0xffffffffffffffffff 32 32 (lO 0x1111521901c52062472882c930a34b38c uf g6)
lemma C6:c5 11921 fu [112,14336,51474,165760,201252,245889] 8:=lQ [(262031,8)] gY 32 32 (lO 0x1111521901c52062472882c930a34b38c ug g6)
lemma C7:c5 39577 fu [15634,34872,69696,140160,245760,261321] 8:=c8 fx
lemma Da:c5 39761 fu [15490,34832,69664,140224,246020,261233] 8:=lQ [(227311,8)] fx 32 32 (lO 0x1121451861c720824928a2d130b34c38d uf g6)
lemma Db:c5 39817 fu [15360,34872,69696,140160,246034,261321] 8:=c8 fx
lemma Dc:c5 43809 fu aJ 8:=lQ [(196511,9)] gY 32 31 (lO 0x1501921c62072482892ca30b34c38d uV g6)
lemma Dd:c5 76721 fu [3584,29250,73744,147936,230532,258097] 8:=lQ [(188399,8)] gt 32 32 (lO ix ug g6)
lemma De:c5 84945 fu aJ 8:=c8 gt
lemma Df:c5 89393 fu dt 8:=lQ [(jI,8)] gt 32 32 (lO iE q5 g6)
lemma Dg:c5 93233 fu [3584,29218,73968,147712,230468,258321] 8:=lQ [(258559,8)] fx 32 32 (lO jB ut g6)
lemma Dh:c5 163105 fu aJ 8:=lQ [(196539,9)] gt 32 31 (lO 0x900c31041451921c62072482892ca30b34c38d vl g6)
lemma Di:c5 163121 fu aJ 8:=lQ [(188175,7)] fx 32 33 (lO 0x810f14d1900122052492c1 qH g6)
lemma Dj:c5 165041 fu aJ 8:=lQ [(237551,9)] gY 32 31 (lO 0x1101451861c720824928a2cb30c351392 vi g6)
lemma Dk:c5 217649 fu dt 8:=lQ [(252859,7),(232379,6),(232219,6),(229819,6),(166827,6),(187147,6)] fx gg 37086701729 (lO 0x910c31041451901c620724828f2c930a352 tT (lO 0x900c31041451921c62072482912c9 pK (lO 0x910c310415218c1d0205246 ow (lO 0x900c31041451911c6207252 ov (lO 0x900c310c1441921c5206247 oo (lO 0x900c311214c18d1cf204245 ou g6))))))
lemma Dl:c5 223393 fu [4356,8712,30720,65568,133056,229473,231554] 8:=lQ [(187863,8),(196575,8),(249075,7),(183507,6)] fx gQ 9050144 (lO 0xd010414f1851c62072522882c930a tP (lO 0x1521861c720824928a2cb30c34d38e3cf xH (lO 0x910d21031441851c620f2502872c8 qD (lO 0x8f0cc10314b1841c5210252 ou g6))))
def Dn:PLift (true=true):=⟨rfl⟩
lemma Dm:c5 225905 fu dt 8:=lQ [(233471,8)] fx 32 32 (lO 13156815762 uA g6)
lemma Dp:c5 228657 fu aJ 8:=lQ [(249839,9)] gY 32 31 (lO 0x1121451861c720824928a2cb31035138c vo g6)
lemma Dq:c5 256801 fu aJ 8:=lQ [(196511,9)] fx 32 31 (lO 0x1501921c62072482892ca30b34c38d vq g6)
lemma Dr:c5 256817 fu aJ 8:=lQ [(188399,9),(261919,8),(261597,8),(114431,8),(188175,7)] gY gX 562169887 (lO ix vp (lO 0x1521901d12062472882c930a34b38c uI (lO 0x520820c31041511851c62072502882c930a34b38c uH (lO 0x21024928a2cb30c34d391 uF (lO 0x10d14f1901d22052462872c8 qH g6)))))
lemma Ds:c5 9249 fu aJ 9:=c8 fc
lemma Dt:c5 11169 fu [3584,29250,73744,147936,230532,258097] 9:=lQ [(258559,8),(188399,8),(258493,8),(258295,8)] gY gQ 8788065 (lO jB uf (lO ix ug (lO 0x520820c310414518e1c620724f2902d1308 tN (lO 0xd21041451861c720e24f2902d1308 tM g6))))
lemma Du:c5 29905 fu aJ 9:=lQ [(188399,10)] fx 32 31 (lO ix vu g6)
lemma Dv:c5 39577 fu [15634,34872,69696,140160,246308,261321] 9:=c8 fx
lemma Dw:c5 89393 fu [4642,28672,65776,134912,229649,238660] 9:=lQ [(jI,8)] gt 32 33 (lO iE q5 g6)
lemma Dx:c5 92721 fu [3584,29218,73968,147712,230468,258321] 9:=lQ [(258559,8),(114431,8),(29115,6)] fx gB 145505 (lO jB ut (lO 0x21024928a2cb30c34d391 uy (lO 0x8d0c310414518e1c620724f ov g6)))
lemma Dy:c5 160843 fu [1057,8456,32799,162816,231490,233604] 9:=lQ [(261086,9)] gt 32 32 (lO 0x120410820c31041501851c62072482912c930a34b38c vg g6)
lemma Dz:c5 160977 fu aJ 9:=c8 gt
lemma DA:c5 175665 fu [1792,14336,51490,164080,201284,245777] 9:=lQ [(260351,8)] gt 32 33 (lO 0x2122502912c930a34b38c uy g6)
lemma DB:c5 223383 fu [4360,8720,30720,65598,133056,229443,231556] 9:=lQ [(257783,8),(231159,7),(249063,7)] fx gB 141473 (lO 0xd21041451861c72112482892ca31034b38c uE (lO 0xd01041451861c72112482892d2 qz (lO 0xd21111441851c620f2502872c8 qC g6)))
lemma DC:c5 226657 fu [2114,8456,66528,162816,230433,233604] 9:=lQ [(196575,9),(257915,9),(253687,8),(188119,8),(130047,8),(121591,7),(187415,6)] fx gD 2442251343904 (lO 0x1521861c720824928a2cb30c34d38e3cf yO (lO 0x910c31041451861d22072482892ca31034b38c vn (lO 0xd21041451861c72102482892ca30b35138c uD (lO 0xd210414f1851c62102472882c930a tQ (lO 0x2912cb30c34d38e3cf xJ (lO 0xd11041451861c721024828f2c930a tL (lO 0xcb10414c18d1cf210252 ot g6)))))))
lemma DD:c5 240417 fu aJ 9:=c8 gt
lemma DE:c5 253217 fu dt 9:=lQ [(fk,10)] fx 32 31 (lO 0 vZ g6)
lemma DF:c5 31385 fu [7,56,448,3584,37449,74898,229376] 10:=lQ [(fk,10),(262136,9),(262087,9),(261695,9),(258559,9),(kW,8),(ku,8),(kv,8)] gt im 0x8a28a1861860 (lO 0 wM (lO 0x100510920c11021431841c52062472882c930a34b38c uN (lO 0xd01111521841c52062472882c930a34b38c uM (lO 0x1901d12122472882c930a34b38c uO (lO jB uK (lO 0xf04e08d0c61020ca1c320b0c52012c9 rQ (lO 0x304700b0cd10f14e1c620a2012052c9 rO (lO 0x304700b0c11491c61ca1ce0cd2cf rz g6))))))))
lemma DG:c5 89160 fu [7,56,448,3584,37449,74898,229376] 10:=lQ [(262136,10)] gY 32 32 (lO 0x100510920c11021431841c52062472882c930a34b38c vK g6)
lemma DH:c5 428385 524287 [992,1057,31744,34882,69764,139528,491520] 8:=c8 0xffffffffffffffffffffff
lemma DI:c5 1974 ew [8207,16624,36608,65809,131618,263236,526472] 8:=c8 fb
lemma DJ:c5 3826 ew [8199,16440,33216,69120,131657,263314,526628] 8:=c8 fb
lemma DK:c5 5938 ew [4681,9362,18724,65592,131520,265728,552960] 8:=lQ [(lf,8),(782847,8)] ic 2080 2080 (lO 0x30d411315218c1cb20a2061c51843093483873cd wT (lO iX wT g6))
lemma DL:c5 8528 ew [17476,65551,131312,585728,987409,991778] 8:=lQ [(kC,8)] fa 32 32 (lO ft t5 g6)
lemma DM:c5 364369 ew [65592,131520,265728,552960,1020489,1025170] 8:=lQ [(1039213,9),(782847,8),(495615,8),(229887,7),(229741,7)] fi gX 562432031 (lO 0x520820c31141441851d12062472902c830935338a uZ (lO iX xz (lO kq xM (lO 9934803666 qj (lO 0x520820c31101441851d1206 nI g6)))))
lemma DN:c5 5346 ew du 9:=c8 ij
lemma DO:c5 6978 ew du 9:=c8 ij
lemma DP:c5 7138 ew du 9:=lQ [(899851,7)] fb 32 34 (lO 0xa0490910cb10e14d1901d40d32c3 pT g6)
lemma DQ:c5 11797 ew [17476,65551,265984,585728,987409,991778] 9:=lQ [(965552,8)] ic 32 33 (lO 0x1205408e0d010114218d1c32042452932c6 qL g6)
lemma DR:c5 19233 ew aK 9:=c8 ij
lemma DS:c5 19409 ew aK 9:=lQ [(jm,8)] fb 32 33 (lO 0x1004808408c10e18218a20f185281089 q5 g6)
lemma DT:c5 19745 ew da 9:=lQ [(jV,9)] ij 32 32 (lO fn xZ g6)
lemma DU:c5 34991 ew aE 9:=lQ [(777239,7),(lg,7),(fk,8),(iQ,7),(642067,5)] fb gX 613030050 (lO iy pT (lO hJ pT (lO 0 ui (lO fh wN (lO 0x4409004b10715110c1cf214 mx g6)))))
lemma DV:c5 36047 ew aE 9:=lQ [(jO,8),(lh,7),(951229,7),(iQ,7)] ey gQ 9054369 (lO gf xu (lO gJ pU (lO iB pT (lO fh wO g6))))
lemma DW:c5 46306 ew du 9:=lQ [(jV,8),(lm,7)] fb 2080 2209 (lO fn wV (lO gF wP g6))
lemma DX:c5 48417 ew aK 9:=lQ [(jx,8)] fb 32 33 (lO fl wX g6)
lemma DY:c5 111842 ew [240,3840,61440,69905,139810,279620,559240,983040] 9:=c8 ey
lemma DZ:c5 179489 ew aK 9:=lQ [(jx,8)] ey 32 33 (lO fl xx g6)
lemma Ea:c5 216353 ew aK 9:=c8 fb
lemma Eb:c5 307761 ew aK 9:=lQ [(jx,9)] fb 32 32 (lO fl yu g6)
lemma Ec:c5 347089 ew aK 9:=lQ [(lm,10)] fi 32 31 (lO gF Ba g6)
lemma Ed:c5 455281 ew aK 9:=c8 ey
lemma Ee:c5 578097 ew [4369,65551,131312,585728,991778,1000516] 9:=lQ [(jx,10),(kC,9),(jE,9),(912910,8),(1028283,9),(jV,8),(iW,8),(980208,8),(1041646,8),(978656,7),(851712,7),(jv,7)] fb ik 0x8a28a186186086081f (lO fl B2 (lO ft vf (lO fp vd (lO 0x110410820c311315418e1cf2102442852c6 rL (lO 0x8e0c31041451941c62102512922d3307 tR (lO fn xD (lO ga rS (lO 0x1304d08e0cf1011421831c42102522852d4 rN (lO 0x140410820c31111441851c620f2502872d2313348 tU (lO 0x1404e08f0d21131411821c32102442852c6 qq (lO 0x1305408b0cc10d14e18f1d0201242 oN (lO 0x504409004600e04d18a1cc208 np g6))))))))))))
lemma Ef:c5 581968 ew [17476,65551,131312,585728,987409,991778] 9:=lQ [(kC,9)] ic 32 32 (lO ft vg g6)
lemma Eg:c5 738465 ew [480,34884,69768,245760,540160,786945,803874] 9:=lQ [(1013691,9),(978807,9),(978455,8),(800699,8),(1048095,8),(802815,8),(943635,6)] fb gD 2441177602080 (lO 0x910c31041451921c62072482892d330a34b38c3d4 yN (lO 0xd21041451861d32072482892ca31434b38c3cd yJ (lO 0xd01041521931ce20f2452862c7314 tP (lO 0x940c310414518e1c62072482892d330a tO (lO 0x1521931d42112462872c830934a38b3cc xH (lO 3748820 xB (lO 0x8b0d410314e18f1d2213244 ou g6)))))))
lemma Eh:c5 738657 ew [15360,34948,69896,245760,525280,786465,803906] 9:=lQ [(1013627,8),(1033215,8),(978679,8),(967415,7),(800635,7)] ey gX 579475553 (lO 0x920c31041451861d12072482892d330a34b38c3d4 xK (lO 0x2932d431135238b3cc xI (lO 0xd31041451861c72122482892ca31434b38c3cd xG (lO 0xd01041451861c720f2482922d3314 tK (lO 0x8e0c31041451861d42072482892d330a tJ g6)))))
lemma EA:c5 769313 ew aK 9:=lQ [(lm,10)] ey 32 31 (lO gF Cx g6)
lemma EB:c5 782018 ew ep 9:=lQ [(kh,9)] fb 32 32 (lO 0xe05408d0cf11014a1931c91cb14c1c2152081106 x8 g6)
lemma EC:c5 1031457 ew aK 9:=lQ [(520191,10),(1048351,9),(jx,8),(jm,8),(240315,8),(461755,7)] fb gg 37069658143 (lO 0x31334d38e3cf410451 DE (lO 0x1521931d42062472882c930a34b38c3cd40e CW (lO fl xV (lO gP q5 (lO 0x920c31041451901c620e2472912c8 sr (lO jP qr g6))))))
lemma ED:c5 1033813 ew aE 9:=lQ [(li,9),(jt,8),(kh,8),(iQ,8),(jO,7),(1048544,7),(744150,6),(845625,6),(879450,6),(913248,6),(951229,6),(980896,6),(1013790,6)] fb 0x20820820820820820820 0x238e38e38e38a2861860 (lO hI yT (lO gC xQ (lO gj xP (lO fh xO (lO gf wQ (lO hM t4 (lO 0xd0410850d10891521821c609428f2c3 pO (lO 0x4f08e0c50c91431901d30c724b2422d4 pN (lO 0xe0940c610a0d11811d320528f2c3 pM (lO 0x1404e0900d11131411821cf2032442852c6 pO (lO iB pN (lO 0x1304d08e0cf1121451901c62072482812d4 pM (lO 0xd0810c310415418e1cf2122512932c6 pM g6)))))))))))))
lemma EE:c5 1036913 ew aK 9:=lQ [(899851,7)] fb 32 34 (lO 0x904a0900cb10d14e1911d30050460d42c7 qr g6)
def EJ:lH EH EI 8:=⟨by decide +kernel⟩
def EK:lI EH EI 8 8:=⟨by decide +kernel⟩
def EL:lJ EH EI 16:=⟨by decide +kernel⟩
lemma EF:c5 11749 ew db 10:=lQ [(jE,9),(iW,9)] ey 2080 2145 (lO fp uJ (lO 0x404808d00c10114518e049246290 sG g6)) (by decide +kernel) (lN ew 11749 ey 2080 7 EG (lL EJ (lM EK EL.down)))
lemma EM:c5 34958 ew aE 10:=lQ [(li,10),(jt,9),(kh,8),(kK,8),(754423,7),(lh,7),(lg,7),(236551,7),(371723,7)] ij ia 0x238e38e38a2860 (lO hI zK (lO iI xW (lO gj wY (lO iT ud (lO 0x430d21041451c62102482912d4 pS (lO gJ pR (lO hJ pS (lO 0xcb10c14d1901d1212 nq (lO 0x8b0c310c14e1901d1213 nq g6)))))))))
lemma EN:c5 35054 ew aE 10:=lQ [(jt,9),(li,9),(jO,8),(kh,8),(kK,8),(kV,8),(777239,7),(lh,7),(lg,7)] fb ia 0x238e38a28a2861 (lO 0x200608a0d410e1851c91d108d2832c72d23c4 xY (lO hI yd (lO iJ wS (lO gj wZ (lO iT ue (lO hE uc (lO iy pS (lO gJ pT (lO hJ pS g6)))))))))
lemma EO:c5 39281 ew aE 10:=lQ [(iQ,9),(jO,9),(jt,9),(642067,6),(709653,6),(721622,5),(852826,5)] fb gD 2582962640993 (lO fh xW (lO iJ x9 (lO 0x450890d404d1431cb15224f1c22c61ca3511ce3c4 ya (lO 0x8c0cb10314f1901d1214 mD (lO 0x4d0820cb10314f1901d2214 mD (lO 0x120410820d110314a1841c5214 mv (lO 0x110410940c210314a1841d3205 mw g6)))))))
lemma EP:c5 39283 ew aE 10:=lQ [(iQ,9),(jO,9),(jt,9),(kh,8)] ey gQ 9050209 (lO fh xX (lO gf yb (lO 0x450890d404d1431cb15224f1c22c61ca3511ce3c4 yc (lO 0x520850c908d1421941c60ca0ce2832d32870cb3c4 xt g6))))
lemma EQ:c5 53873 ew [15,240,61440,69905,139810,279620,983040] 10:=lQ [(ez,10)] fb 32 32 (lO 0xa04908b0cc10604e00d08f0d0002 zM g6)
lemma ER:c5 72514 ew dl 10:=lQ [(462574,8),(ki,8)] ic 2080 2210 (lO 0x1104908a0cb1121451861c70530810c22c3 rB (lO gG uj g6))
lemma ES:c5 84769 ew db 10:=lQ [(908557,8),(ki,8)] ic 2080 2210 (lO 0x905308a0cb10d14f1901d40910c22c3 rB (lO gG uk g6))
lemma ET:c5 85283 ew da 10:=lQ [(jV,9),(ki,9),(978656,8)] fb gB le (lO fn yg (lO gG uR (lO 0x1404e08f0d21131411821c32102442852c6 qL g6)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma EU:c5 89042 ew dl 10:=lQ [(ez,10),(jx,10),(lm,10),(jV,9),(908557,9),(912910,8),(ki,8),(iW,8),(ir,8),(1026730,8),(778478,7),(45243,7),(kJ,7),(461482,7),(462028,7),(904204,7)] fi jf 0x8e38e38e38a28a28a1860820 (lO 0x804408c05014118914d18624228a08e38b Av (lO fl zP (lO gF zT (lO fn yf (lO 0x500820c311315418d1cf2042512852c6 sE (lO 0x1104908a0cb10e14f1901d40530810c22c3 rB (lO gG ul (lO ga rf (lO 0x60430490cc1041ca04e1cf29010d qX (lO 0x100410940c211214318e1c42112452932c6 qN (lO 0xf0410820c310e1441851c62102512922d4 pX (lO 0x80470900c910214110d1430ce np (lO 0x100470880c910f1410ce np (lO 0x1204108c0c210a1431911c4213 nx (lO 0x110520810c210b14c1831c4213 nv (lO 0xb04c0810c210f1501911d3214 nr g6))))))))))))))))
def EZ:lH EX EY 8:=⟨by decide +kernel⟩
def E5:lI EX EY 8 8:=⟨by decide +kernel⟩
def E6:lI EX EY 16 8:=⟨by decide +kernel⟩
def E7:lI EX EY 24 8:=⟨by decide +kernel⟩
def E8:lJ EX EY 32:=⟨by decide +kernel⟩
lemma EV:c5 99535 ew aE 10:=lQ [(lh,8),(jO,8),(951229,7)] ey gB 145570 (lO gJ q5 (lO gf xy (lO iB pT g6))) (by decide +kernel) (lN ew 99535 ey gB 7 EW (lL EZ (lM E5 (lM E6 (lM E7 E8.down)))))
lemma E9:c5 102573 ew aE 10:=lQ [(777239,8),(lh,8),(984030,7)] fb gB 145570 (lO iy rb (lO gJ rb (lO 0x110410820c31041521851c62072482932d4 pS g6)))
lemma FA:c5 119409 ew da 10:=lQ [(462847,10)] ey 32 32 (lO kR vt g6)
lemma FB:c5 130018 ew dv 10:=lQ [(987135,10)] fb 32 32 (lO 0xe04d08f0d01021411831c42062452872c82512122932d4 zN g6)
def FG:lH FE FF 11:=⟨by decide +kernel⟩
def FH:lI FE FF 11 11:=⟨by decide +kernel⟩
def FI:lJ FE FF 22:=⟨by decide +kernel⟩
lemma FC:c5 179489 ew db 10:=lQ [(ki,8),(jm,8),(462301,7)] ey gB 145570 (lO gG ur (lO gP q5 (lO 0x530820c31071521081091042512852c6 qk g6))) (by decide +kernel) (lN ew 179489 ey gB 7 FD (lL FG (lM FH FI.down)))
def FN:lH FL FM 8:=⟨by decide +kernel⟩
def FO:lI FL FM 8 8:=⟨by decide +kernel⟩
def FP:lI FL FM 16 8:=⟨by decide +kernel⟩
def FQ:lI FL FM 24 8:=⟨by decide +kernel⟩
def FR:lJ FL FM 32:=⟨by decide +kernel⟩
lemma FJ:c5 184945 ew da 10:=lQ [(ez,9),(jV,8),(462847,8),(kC,8),(4095,8),(965552,8)] ey gg 37086701729 (lO 0 yR (lO fn xv (lO kR uo (lO ft um (lO kP rm (lO 0x1205408e0d010114218d1c32042452932c6 rd g6)))))) (by decide +kernel) (lN ew 184945 ey gg 7 FK (lL FN (lM FO (lM FP (lM FQ FR.down)))))
lemma FT:c5 204070 ew dl 10:=lQ [(jV,9),(462574,8),(462847,8),(ki,8),(il,8),(jv,7)] ey gg 38160443553 (lO fn yj (lO 0x120410820c31111441851c62132472882c9 rn (lO kR uv (lO gG uu (lO 0xb04c0890ca10f15018d1ce0870c8005046 rI (lO 0x804708c0c910d15004e00a0c2 np g6))))))
lemma FU:c5 230510 ew aE 10:=lQ [(jt,9),(kh,9),(kK,9),(lg,8),(979997,8),(li,9),(710325,7),(754423,7)] ey im 0x8e38628a1861 (lO iI x8 (lO gj yi (lO iT uS (lO hJ q5 (lO jj q5 (lO hI yz (lO 0x4d0820d01031441921c520f2462872d4 qg (lO 0xd11041451861c72102482922d4 qh g6))))))))
lemma FV:c5 235314 ew [32775,65592,131520,552960,1025170,1034532] 10:=lQ [(lf,9),(917055,9),(495615,9)] fi gB ld (lO gR yl (lO 0x1941d12132472882c930a34b38c3cd ym (lO kq yE g6)))
lemma FW:c5 269664 ew da 10:=lQ [(kC,10)] ic 32 32 (lO ft vA g6)
lemma FX:c5 273744 ew [8738,65551,265984,585728,987409,1000516] 10:=lQ [(kC,10)] ic 32 32 (lO ft vB g6)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma FY:c5 307761 ew dm 10:=lQ [(ez,9),(1044735,9),(kb,9),(1048560,9),(768955,9),(908765,8),(lj,8),(766139,7),(768779,7),(768944,7),(905437,7),(908752,7),(975086,7),(978656,7),(1044720,7),(838860,7)] fb jf 0x8e38e38e38e38e28a1861861 (lO 0 yL (lO jg yq (lO gH yp (lO 0x120510930d41062022412832c430a34938b3cc yq (lO gS uK (lO 0x500820c31041541851c62072512882c930a35338b up (lO gk uq (lO 0x20060910ca1011921c91ce0cd2942d0 qm (lO 0x900c311115418d1ce2042452922c6 pW (lO 0xd0500920ce1411911c91c62422942ca qm (lO 0xb0540870c310c1530c820d25101010f qA (lO 0x1304d08f0d01011541821c32042512852c6 qc (lO 0xe04408504608f0411821c32102522932d4 qc (lO 0x100540930d210f14b1c320e24c148244 qA (lO 0xd04e08f0d01011421831c42112522932d4 qb (lO 0xf0500810c210b14c1831c4213254 oF g6))))))))))))))))
lemma FZ:c5 310561 ew dm 10:=lQ [(ez,10)] ey 32 32 (lO 0 Cy g6)
lemma F0:c5 310563 ew dm 10:=lQ [(kb,10)] fi 32 32 (lO gH A6 g6)
lemma F5:c5 310577 ew dm 10:=lQ [(1048560,10)] fi 32 32 (lO 0x110520930d41011421831c42052462872c830934a38b3cc A6 g6)
lemma F6:c5 310705 ew dv 10:=lQ [(kb,10)] ey 32 32 (lO 0xd04f08e0d01111521931d42052472862c8 zN g6)
lemma F7:c5 319330 ew ep 10:=lQ [(iQ,10)] ey 32 32 (lO 0x1404d08f0ce1101511851c72062482922c10430c2253 zN g6)
lemma F8:c5 323266 ew ep 10:=lQ [(iQ,10)] fi 32 32 (lO 0x1104d08f0ce1101531811c32022442922c52072462d4 zN g6)
lemma F9:c5 371592 ew [9362,65592,131520,265728,552960,1015808,1020489] 10:=lQ [(fk,10),(lf,9),(782847,9),(495615,9),(ku,8)] ey gX 579213408 (lO 0 vC (lO gR yv (lO iX yn (lO kq yP (lO 0x804408c04f10e14d18600220a205281089 q5 g6)))))
lemma Gr:c5 371649 ew [9362,65592,131520,265728,552960,1015808,1020489] 10:=lQ [(lf,10),(782847,10),(495615,10),(1039213,9),(229741,7)] fi gX 595986464 (lO gR Ba (lO iX Az (lO kq Cx (lO 0x520820c31141441851d12062472902c830935338a uZ (lO 0x520820c31101441851d1206 nI g6)))))
lemma Gy:c5 376224 ew dv 10:=lQ [(905437,8),(921326,8)] fi 2080 2210 (lO 0x404f08800c10215318608a21009129400d rb (lO 0x1204808408c11314518104905424628208a q5 g6))
lemma Gz:c5 378705 ew [18724,65592,131520,265728,552960,1020489,1025170] 10:=lQ [(782847,10),(lf,9)] fi 2080 2144 (lO iX AB (lO gR yw g6))
def GE:lH GC GD 5:=⟨by decide +kernel⟩
def GF:lI GC GD 5 5:=⟨by decide +kernel⟩
def GG:lJ GC GD 10:=⟨by decide +kernel⟩
lemma GA:c5 499506 ew [32775,65592,131520,552960,1025170,1034532] 10:=lQ [(1015800,9),(lf,9),(917055,9)] fb gB ld (lO 0x110520930c11021431841c52062472882c930a34b38c3d4 yB (lO gR yA (lO 0x1941d12132472882c930a34b38c3cd yC g6))) (by decide +kernel) (lN ew 499506 fb gB 7 GB (lL GE (lM GF GG.down)))
def GM:lH GJ GK 9:=⟨by decide +kernel⟩
def GN:lI GJ GK 9 9:=⟨by decide +kernel⟩
def GO:lJ GJ GK 18:=⟨by decide +kernel⟩
lemma GH:c5 507169 ew db 10:=lQ [(jx,10),(ki,9),(749687,9),(jV,9),(lm,8),(jm,8),(1022361,8),(774365,7),(757913,7)] ey ia 0x238e28a2861860 (lO fl Bf (lO gG u7 (lO 0xcd1041451861ce20f2512922d4 sU (lO fn yF (lO gF xA (lO gP q5 (lO 0x500910c210315418d1c42052522932c6 rs (lO 0x4d0820c310414f1851c62102512922d4 qi (lO 0x5208d0c21031501911c4214 nI g6))))))))) (by decide +kernel) (lN ew 507169 ey ia 7 GI (lL GM (lM GN GO.down)))
lemma GP:c5 524913 ew da 10:=lQ [(ki,10)] ij 32 32 (lO gG vL g6)
def GU:lH GS GT 11:=⟨by decide +kernel⟩
def GV:lI GS GT 11 11:=⟨by decide +kernel⟩
def GW:lJ GS GT 22:=⟨by decide +kernel⟩
lemma GQ:c5 568881 ew [67328,145408,248098,557296,791108,1032209] 10:=lQ [(16366,8),(294671,8),(981247,8)] ey gB 141474 (lO 0xd04408804c10e14314b201245149 q5 (lO 0xb04408804c10e14d19308f201245 rm (lO 0x2132542922c930a34b38c3cd xE g6))) (by decide +kernel) (lN ew 568881 ey gB 7 GR (lL GU (lM GV GW.down)))
lemma GX:c5 569905 ew aK 10:=lQ [(jE,10)] fb 32 32 (lO fp vO g6)
lemma GY:c5 576185 ew aE 10:=lQ [(lh,8),(lg,8),(jt,8),(878618,6),(918428,6)] fi gX 613558434 (lO gJ rO (lO hJ rO (lO 0x904a08b0d410c1411821c31521841c51c63073513883cd xF (lO 0xc04108e0c210314f1911d3214 mP (lO 0x140530810c210314a1921c4205 mP g6)))))
lemma GZ:c5 578161 ew [4369,17476,65551,131312,585728,983040,991778] 10:=lQ [(ez,10),(jV,10),(jx,10),(kC,10),(jE,9),(1040622,9),(1028283,9),(iW,8),(jv,7)] ey ia 0x238a1861820820 (lO 0xa04908b0cc10604e00d08f0d0002 zM (lO fn B3 (lO fl B2 (lO ft vX (lO fp ve (lO 0xf0410820c310e1441851c62102512922d3314 tS (lO 0x8e0c31041451941c62102512922d3307 tR (lO ga rS (lO 0x504409004600e04d18a1cc208 np g6)))))))))
lemma G0:c5 609571 ew da 10:=lQ [(jx,11)] ey 32 31 (lO fl CT g6)
lemma G1:c5 615745 ew [61440,139320,278976,560640,984210,1045065] 10:=lQ [(1047405,11)] fb 32 31 (lO 0x510820c31121441851d42062472932c830934a38b3cc CU g6)
lemma G2:c5 663362 ew dl 10:=lQ [(ki,9),(1009254,9),(jx,9),(766139,8),(462574,7),(912910,7)] ey gg 38177216609 (lO gG vm (lO 0x130410820ce1121431841cf2112452862d4 ti (lO fl yI (lO jr sk (lO 0x120410820c31111441851c62132472882c9 qf (lO 0x110410820c311315418e1cf2102442852c6 qk g6))))))
lemma G3:c5 700977 ew aK 10:=lQ [(jE,10)] ey 32 32 (lO fp vO g6)
lemma G4:c5 709169 ew [4369,65551,131312,585728,991778,1000516] 10:=lQ [(kC,10)] ey 32 32 (lO ft v3 g6)
def Hg:lH G7 Hf 8:=⟨by decide +kernel⟩
def Hh:lI G7 Hf 8 8:=⟨by decide +kernel⟩
def Hi:lJ G7 Hf 16:=⟨by decide +kernel⟩
lemma G5:c5 727906 ew dl 10:=lQ [(jV,9),(jE,9)] fi 2080 2145 (lO fn yK (lO fp vh g6)) (by decide +kernel) (lN ew 727906 fi 2080 7 G6 (lL Hg (lM Hh Hi.down)))
lemma Hj:c5 758466 ew er 10:=lQ [(li,9),(jt,9),(iQ,9),(fk,9),(kV,9),(kK,8),(885627,7),(31775,7)] ey im 0x8e38a1861861 (lO hI yD (lO gC yU (lO fh yM (lO 0 uQ (lO hE vk (lO iT uz (lO 0xa04c0930cb1091881941070050d1050 qm (lO 93195437940466255 oB g6))))))))
lemma Hk:c5 774705 ew [15,240,3840,61440,69905,139810,279620] 10:=lQ [(1048560,10)] fi 32 32 (lO 0x110520930d41011421831c42052462872c830934a38b3cc Cz g6)
lemma Hl:c5 774833 ew [240,3840,61440,139810,279620,559240,983040] 10:=lQ [(kb,10)] ey 32 32 (lO 0x1004d08f0ce1121541931d120c249044041 Bg g6)
def Hq:lH Ho Hp 11:=⟨by decide +kernel⟩
def Hr:lI Ho Hp 11 11:=⟨by decide +kernel⟩
def Hs:lJ Ho Hp 22:=⟨by decide +kernel⟩
lemma Hm:c5 774881 ew [51346,131184,263040,572416,987428,1033217] 10:=lQ [(15358,8),(604013,8),(917391,8),(785535,8)] ey gQ 9054370 (lO 0xd04808408c10610218a20118928e087 q5 (lO 0x4d0820c310e1441851d12062472882d4 sn (lO 0x1111531941c52062472882c930a34b38c3cd xL (lO 0x1d12122542882c930a34b38c3cd xR g6)))) (by decide +kernel) (lN ew 774881 ey gQ 7 Hn (lL Hq (lM Hr Hs.down)))
lemma Ht:c5 781442 ew er 10:=lQ [(iQ,10)] fi 32 32 (lO 0x1205008d0cf10e15418c1c91cb1d1184081103182193 Bg g6)
lemma Hu:c5 832049 ew aK 10:=lQ [(ki,9),(461755,8),(462847,8),(jE,8)] ey gQ 9054369 (lO gG vb (lO jP qO (lO kR uw (lO fp uB g6))))
lemma Hv:c5 834865 ew db 10:=lQ [(jE,10)] ey 32 32 (lO fp wd g6)
lemma Hw:c5 840241 ew db 10:=lQ [(jE,10)] ey 32 32 (lO fp wK g6)
lemma Hx:c5 889538 ew er 10:=lQ [(iQ,10)] ey 32 32 (lO 0x1205008d0cf10e15118818520724629308908b0ca054 Bg g6)
lemma Hy:c5 909648 ew dv 10:=lQ [(1044735,9),(768955,9),(768779,8),(kb,8),(908765,8),(jZ,7)] ey gg 38160443489 (lO jg yS (lO gS vj (lO 0x404809000c10e15219405120324728d00b q5 (lO gH xN (lO 0x500820c31041541851c62072512882c930a35338b uG (lO 0x404f08800c10214d18608a20321028700b pU g6))))))
lemma Hz:c5 936753 ew aK 10:=lQ [(jE,10)] fi 32 32 (lO fp wc g6)
def HE:lH HC HD 4:=⟨by decide +kernel⟩
def HF:lI HC HD 4 4:=⟨by decide +kernel⟩
def HG:lI HC HD 8 4:=⟨by decide +kernel⟩
def HH:lI HC HD 12 4:=⟨by decide +kernel⟩
def HI:lI HC HD 16 4:=⟨by decide +kernel⟩
def HJ:lI HC HD 20 4:=⟨by decide +kernel⟩
def HK:lI HC HD 24 4:=⟨by decide +kernel⟩
def HL:lI HC HD 28 4:=⟨by decide +kernel⟩
def HM:lJ HC HD 32:=⟨by decide +kernel⟩
lemma HA:c5 965937 ew aK 10:=lQ [(jm,8),(jE,8),(461755,7)] fb gB 145570 (lO gP q5 (lO fp uC (lO 0x910c31041451931c62072482922c9 qB g6))) (by decide +kernel) (lN ew 965937 fb gB 7 HB (lL HE (lM HF (lM HG (lM HH (lM HI (lM HJ (lM HK (lM HL HM.down)))))))))
lemma HN:c5 965937 ew db 10:=lQ [(jE,10)] fb 32 32 (lO fp wd g6)
lemma HO:c5 971313 ew db 10:=lQ [(jE,10)] fi 32 32 (lO fp wK g6)
lemma HP:c5 990560 ew da 10:=lQ [(kC,10)] fi 32 32 (lO ft wL g6)
lemma HQ:c5 1029346 ew [240,3840,61440,69905,279620,559240,983040] 10:=lQ [(ez,10)] fb 32 32 (lO 0xf05008d0ce10714820b24c Bg g6)
lemma HR:c5 39451 ew aE 11:=lQ [(jt,11)] fb 32 32 (lO gC CL g6)
lemma HS:c5 103829 ew aE 11:=lQ [(iQ,11)] ey 32 32 (lO fh CK g6)
lemma HT:c5 103860 ew aE 11:=lQ [(iQ,11)] ey 32 32 (lO fh CK g6)
def HY:lH HW HX 6:=⟨by decide +kernel⟩
def HZ:lI HW HX 6 6:=⟨by decide +kernel⟩
def Ia:lJ HW HX 12:=⟨by decide +kernel⟩
lemma HU:c5 187925 ew [15,240,3840,61440,69905,139810,279620] 11:=lQ [(1044735,10),(kb,10),(768955,10),(768944,9),(987135,9),(lj,9)] fi gg kQ (lO jg zZ (lO 0xb0430470cf1121510541d320a2020062ce3092c10c53cd Av (lO gS vJ (lO 0xe0540900d210714310d1cb2062421d12ca sG (lO 0x60450870c804a00908b0cc0023123513933d4 ya (lO gk uU g6)))))) (by decide +kernel) (lN ew 187925 fi gg 8 HV (lL HY (lM HZ Ia.down)))
lemma Ib:c5 187925 ew [15,240,61440,69905,279620,559240,983040] 11:=lQ [(ez,10),(987135,10),(kb,10),(lj,10),(489335,9),(768955,9),(iO,8),(489328,8),(768779,8),(768944,8)] fi ji 0x8e38e38a2861861 (lO 0 CI (lO 0xa04e0820c610b0cf1831c720c010104208312211114013 Cl (lO gH Au (lO gk vy (lO 0xd21041451861d12072482892d330a34b38c uY (lO gS uW (lO fe sq (lO 0xd04e08f0d21041451861d12072482892d3 rj (lO 0x404509000604e00d1941d12072482922c9 rj (lO 0xd04e0900d11041451941c62072482922c9 rj g6))))))))))
lemma Ic:c5 230480 ew aE 11:=lQ [(jt,11)] ij 32 32 (lO 0xe04d0900d210f1421811c421124328a2c914c19410b106 CM g6)
lemma Ie:c5 238966 ew aE 11:=lQ [(jO,10),(kh,10),(iQ,10),(kK,10),(kV,10),(951229,9),(jt,9),(1048544,9),(845625,8),(885627,8),(1014720,8),(844825,7)] ey ik 0x9238e38a28a1861861 (lO gf Av (lO 0x520850c908d1421941c60ca0ce2832d32870cb3c4 zS (lO 0x130410850c908d1521821c60ca0ce2912c32c70cb3d4 zR (lO iT vx (lO hE vw (lO iB sG (lO iI yh (lO hM uT (lO 0x5008f0c21031441931ce2052462872d4 qX (lO 0x50480940cb00214401120a2011502d3 rf (lO jd rb (lO 0x4b09010715310e1cf214 np g6))))))))))))
lemma Ig:c5 319334 ew [31,992,33825,67650,270600,541200,1015808] 11:=lQ [(li,10),(jt,10),(kh,10),(iQ,10),(15855,8),(kf,8),(979997,8),(980896,8)] fb im 0x8e38e3861861 (lO 0x4508d0c90511421861ce0ca0d32842c8090392 Cm (lO gC zY (lO 0xf05208e0cd11014b1941ca1cc1471d30c6085008 Au (lO fh AC (lO 0x10d1451861c720824e2892ca rq (lO 0x4f08410214518e2072462892cd rZ (lO 0x500841021541931d220e24f2892cd rX (lO 0xf0500920d311414118e1ca2071c42832cd rA g6))))))))
lemma Ih:c5 376106 ew dm 11:=lQ [(kb,10),(768955,10),(978656,9),(1044735,9),(lj,9),(766139,8),(905437,8),(908557,8),(kw,7),(978432,7)] ey ji 0x9248e38e28a2861 (lO gH Bc (lO gS vz (lO 0x140520930ce10f1431cb2102411c52c9 s9 (lO jg yx (lO gk uX (lO 0x50410910c90471430521cb0ce2541cd2d0 rO (lO 0x510850c91531cb0cd2541cf2d0 rD (lO 0x20100860ca1140911931cf2010cd2852c9 rY (lO 0xa04b08c0cf10e1441851c6210 nP (lO 0xa04b08c0d211315418e1cf210 nQ g6))))))))))
lemma Ii:c5 564094 ew aE 11:=lQ [(jt,10),(iQ,10),(kV,10),(lg,9),(979997,9),(1014720,9),(kK,9),(744150,8),(754423,8),(777239,8),(951229,8),(709653,7)] fb ik 0x9238e38e28a28a1861 (lO gC Cm (lO fh Bh (lO hE vM (lO hJ s8 (lO jj s8 (lO jd s3 (lO iT va (lO 0xd0410820d41031511841c520f2462922c7 rA (lO 0xd11041451861c72102482922d4 rQ (lO iy rH (lO 0x500c21041451931c72062482922d4 rQ (lO 0x4d0820cb10314f1901d2214 nQ g6))))))))))))
lemma Ij:c5 564856 ew aE 11:=lQ [(jt,10),(jO,10),(kV,10),(979997,9),(kh,9),(iQ,9),(1048544,9),(642675,8),(777239,8),(885627,8),(1014720,8),(642067,7)] fi ik 0x9238e38e28a28a1861 (lO gC Cn (lO gf Ci (lO hE vN (lO jj s9 (lO gj yH (lO fh yG (lO hM u8 (lO 0x200608f0d010a1851d12141892832c7 rY (lO iy rJ (lO 0x50470900c60080c10430d32022442912d4 rO (lO jd rx (lO 0x4409004b10715110c1cf214 nQ g6))))))))))))
lemma Ik:c5 628408 ew aE 11:=lQ [(jt,10),(jO,10),(kh,10),(iQ,10),(kK,10),(kV,10),(1048544,9)] fi gD 2372458125409 (lO 0x50460870d20080410822142442892ca30b35138c3cd Cv (lO iJ Cs (lO gj Ci (lO fh Cg (lO iT vY (lO hE vW (lO hM vc g6)))))))
lemma Il:c5 757533 ew aE 11:=lQ [(jO,11)] fb 32 32 (lO gf CV g6)
lemma Im:c5 318001 jG [123938,278768,557312,1121792,1968196,2089745] 9:=lQ [(1818383,8),(975359,8)] iV 2080 2145 (lO 0x1121541901d12052462872c830934a395 uf (lO 0x2532942d031234a38b ut g6))
lemma Io:c5 613681 jG [28672,234018,590064,1183488,1844292,2064657] 9:=lQ [(jI,8)] 0x3fffffffffffffffffffffffffff 32 33 (lO iE q5 g6)
lemma Ip:c5 1308001 jG dw 9:=lQ [(2088695,9),(1498135,7)] iV 2080 2208 (lO iz Di (lO 0x80cd10415019300f2152522852c9 qH g6))
lemma Iq:c5 1668449 jG dw 9:=lQ [(1867775,10)] 0x3fffffffffffffffffffffffffff 32 31 (lO 16429171797 DC g6)
lemma Ir:c5 1832289 jG dw 9:=lQ [(2088695,9)] jy 32 32 (lO iz Dp g6)
lemma Ix:c5 2059617 jG dw 9:=lQ [(2088695,9)] jy 32 32 (lO iz Dr g6)
def IC:lH IA IB 10:=⟨by decide +kernel⟩
def ID:lI IA IB 10 10:=⟨by decide +kernel⟩
def IE:lJ IA IB 20:=⟨by decide +kernel⟩
lemma Iy:c5 179489 jG [131312,585728,991778,1066052,1314560,2035985] 10:=lQ [(ew,10),(jm,8),(jx,8),(1965839,8),(1511423,8),(766139,7)] iV gg 38160443552 (lO 0 DZ (lO gP q5 (lO fl xx (lO 0x1111531941d52052462872c830934a38b3cc wW (lO 53959053620181 xw (lO jr qf g6)))))) (by decide +kernel) (lN jG 179489 iV gg 7 Iz (lL IC (lM ID IE.down)))
def IJ:lH IH II 11:=⟨by decide +kernel⟩
def IK:lI IH II 11 11:=⟨by decide +kernel⟩
def IL:lJ IH II 22:=⟨by decide +kernel⟩
lemma IF:c5 2080033 jG [265984,585728,991778,1066052,1179888,2035985] 10:=lQ [(520191,10),(ew,10),(1048351,9),(jx,8),(jm,8),(240315,8),(1831167,8),(1511423,8),(461755,7)] jy ia 0x238a28a28a1820 (lO 0x31334d38e3cf410451 DE (lO 0 EC (lO 0x1521931d42062472882c930a34b38c3cd40e CW (lO fl xV (lO gP q5 (lO 0x920c31041451901c620e2472912c8 sr (lO 0x2112522942d530934a38b3cc xT (lO 53959053620181 xU (lO jP qr g6))))))))) (by decide +kernel) (lN jG 2080033 jy ia 7 IG (lL IJ (lM IK IL.down)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma IM:c5 3574113 4194303 [69764,139528,491520,1049568,2128896,3671073,3704898] 10:=lQ [(3145695,10),(2096127,10),(4194273,10),(4124539,9),(3075931,9),(3006167,9),(4054775,9),(3698555,8),(3005463,8),(2649947,8),(524287,9),(4193343,9),(3702783,8),(3144735,8),(2026363,8),(2065407,8)] 0xffffffffffffffffffffffffffffff jf 0x8a28a28618a28a1861860820 (lO 0x1561861c720824928a2cb30c34d38e3cf4104514924d3 Eg (lO 0x2952cb30c34d38e3cf4104514924d3 Eh (lO 0x560930d41151421831c42052462872c830934a38b3cc40d44e DB (lO 0x960c31041451861d32072482892ca31434b38c3cd41544e Dm (lO 0x930c31041561851d42062472882c931234a38b3cc yN (lO 0xd11041541851c62162472882c930a35338b3cc yJ (lO 0xd31041451861c72142482892ca30b35538c3cd40e456 Dk (lO 0x950c31041451861d62072482892ca31434b38c uA (lO 0xd31041541961cf2102512852c6307 tP (lO 0x8e0c31041541851cf2062472882c9316 tO (lO 0 DH (lO 0x1931d42152562872c830934a38b3cc40d44e Dl (lO 16445953110 C3 (lO 0x1561911d22132542862c730834938a3cb xH (lO 0x950c31041451861d32072482942c931234a38b3cc xK (lO 0x2952d13123533943cb xI g6))))))))))))))))
lemma IN:c5 703777 gq a5 9:=c8 it
lemma IP:c5 4373793 gq a5 9:=lQ [(766139,7)] it 32 34 (lO jr qf g6)
lemma IQ:c5 4373809 gq a5 9:=c8 iq
lemma IR:c5 4898081 gq a5 9:=lQ [(kZ,9)] iq 32 32 (lO gL De g6)
lemma IS:c5 4898097 gq a5 9:=lQ [(kZ,9)] gI 32 32 (lO gL De g6)
lemma IT:c5 9425457 gq a5 9:=lQ [(kZ,9)] gI 32 32 (lO gL Dh g6)
lemma IU:c5 133473 gq et 10:=lQ [(16743390,9),(15728608,9),(14408727,8),(ks,7)] iV gQ 9316449 (lO hO DL (lO 0x160570980d31141411821c32042452862c730834938a3cb40c44d C4 (lO 0xd21041541951d82102512852c6307357388 ua (lO 0x604508f0c70480020c10ce20324428a2c9 pT g6))))
lemma IV:c5 160843 gq [33825,270600,1048607,4226048,9404416,15796290,15863940] 10:=lQ [(16743390,10)] hW 32 32 (lO hO DQ g6)
lemma IW:c5 179489 gq a5 10:=lQ [(5242879,11)] hW 32 31 (lO 1303 Iy g6)
lemma IX:c5 952673 gq et 10:=lQ [(jO,10)] hW 32 32 (lO 0xa0490930cb10c1851d10470080ce04d0540cf0d00c2 zM g6)
lemma IY:c5 6470961 gq a5 10:=lQ [(4189951,11)] gI 32 31 (lO 0x21624928a2cb31534c38d3ce40f4504914d2 GQ g6)
lemma IZ:c5 9587489 gq a5 10:=lQ [(kZ,9),(7802879,9)] hW 2080 2145 (lO gL Dj (lO 0x3163573933d540d44e Dc g6))
lemma I7:c5 9849633 gq a5 10:=lQ [(16768477,11)] it 32 31 (lO 0x580820c31041571851c62072552882c930a35638b3cc40d44e48f4d0 G1 g6)
lemma I8:c5 12536785 gq a5 10:=lQ [(16383727,11)] hW 32 31 (lO 0x1181451861c72152482892ca30b34c38d3ce40f4564974d0 Hm g6)
lemma I9:c5 16760097 gq a5 10:=lQ [(3145727,11)] 0xffffffffffffffffffffffffffffffff 32 31 (lO 1302 IF g6)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma Ja:c5 2538033 gq [57344,992290,2228464,4456704,8920576,15747140,16712465] 11:=lQ [(16719871,10),(12320511,10),(kZ,10),(7856639,10),(11599615,10),(3407103,10),(16715639,10),(12320287,9),(10092271,9),(786175,9),(16719647,9),(16718813,9),(16717755,9),(14491631,9),(7806463,9),(64750,8)] iq jf 0x8e28a28a28a28a1861861861 (lO 0x3573983d640e44f4904d1512 Im (lO 0x21624928a2cb30c34d38e3cf4104514984d2513 Io (lO gL Dt (lO 0x2572932d531634a38b3cc40d44e Dx (lO 0x21524928a2cb30c34d38e3cf416458 Dw (lO 0x2152562892ca30b34c38d3ce40f450 DA (lO 0xd71041451861d82072482892ca3133543953d640b44c Dv (lO 0x1581941d52162462872c830934a38b3cc40d44e Dd (lO 0x1141451861c72152482892ca30b34c38d3ce40f458 C6 (lO 0x21424928a2cb30c34d38e3cf410451 Df (lO 0x1581931d72062472882c930a3543953d640b44c Da (lO 0x580820c31041531851c62072482972c930a3543953d640b44c Db (lO 0x930c31041451971c62072482892d830a3543953d640b44c C7 (lO 0x1171451861c720824928a2cb30c3533943d540d458 C5 (lO 0x25628a2cb30c3573933d540d44e Dg (lO 0xf04408804c10e14314b20d250141045 q5 g6))))))))))))))))
def Jg:lH Je Jf 4:=⟨by decide +kernel⟩
def Jh:lI Je Jf 4 4:=⟨by decide +kernel⟩
def Ji:lJ Je Jf 8:=⟨by decide +kernel⟩
lemma Jc:c5 9341281 gq et 11:=lQ [(16641915,11),(16506615,10),(16743390,10),(15728608,10),(jO,10),(16371315,10),(15593312,10),(14408727,9),(15458016,9),(15694784,9),(14374934,8)] it 0x20820820820820820 0x238a28a1861861860 (lO gM GZ (lO 0xd61041451861c72182482892ca30b35538c3cd40e44f4974d0 Ee (lO hO Ef (lO 0x160570980d31141411821c32042452862c730834938a3cb40c44d Dy (lO 0xa0490930cb10c1851d10470080ce04d0540cf0d00c2 zM (lO 0x910d81031441851d42172462872c83153563893ca B2 (lO 0x140570900d11131411821d82032442852c6316347388 vX (lO 0xd21041541951d82102512852c6307357388 vd (lO 0x140560980d11121411821c32102442852c6307357388 vf (lO 0x170580910d21141561811c22032442932c5306347388 vg (lO 0xd0410820d810314f1911d22142552972c4 rL g6))))))))))) (by decide +kernel) (lN gq 9341281 it 0x20820820820820820 8 Jd (lL Jg (lM Jh Ji.down)))
def Jn:lH Jl Jm 4:=⟨by decide +kernel⟩
def Jo:lJ Jl Jm 4:=⟨by decide +kernel⟩
lemma Jj:c5 4969009 gq [15,240,3840,61440,1118481,2236962,4473924,15728640] 12:=lQ [(ew,11),(16715775,11),(16773375,11),(16776975,11),(16777200,11),(12303291,11),(15658734,11),(12303115,9)] iq im 0x8e1861861861 (lO 0 Hk (lO 0x3153563973d840d44e48f4d0 FY (lO 0x2152562972d830934a38b3cc40d44e48f4d0 F5 (lO 0x1151561971d82052462872c830934a38b3cc40d44e48f4d0 FZ (lO 0x150560970d81011421831c42052462872c830934a38b3cc40d44e48f4d0 F0 (lO 0x960c31041451951c62072482982c930a34b3943cc40d44e DF (lO 0x140410820c31131441851c62162472882c931834a38b3cc41744d DG (lO 0x900c31111541951d62042452922c6307348398 uM g6)))))))) (by decide +kernel) (lN gq 4969009 iq im 9 Jk (lL Jn Jo.down))
def Jt:lH Jr Js 2:=⟨by decide +kernel⟩
def Ju:lI Jr Js 2 2:=⟨by decide +kernel⟩
def Jv:lI Jr Js 4 2:=⟨by decide +kernel⟩
def Jw:lI Jr Js 6 2:=⟨by decide +kernel⟩
def Jx:lI Jr Js 8 2:=⟨by decide +kernel⟩
def Jy:lI Jr Js 10 2:=⟨by decide +kernel⟩
def Jz:lI Jr Js 12 2:=⟨by decide +kernel⟩
def JA:lI Jr Js 14 2:=⟨by decide +kernel⟩
def JB:lI Jr Js 16 2:=⟨by decide +kernel⟩
def JC:lI Jr Js 18 2:=⟨by decide +kernel⟩
def JD:lI Jr Js 20 2:=⟨by decide +kernel⟩
def JE:lI Jr Js 22 2:=⟨by decide +kernel⟩
def JF:lI Jr Js 24 2:=⟨by decide +kernel⟩
def JG:lI Jr Js 26 2:=⟨by decide +kernel⟩
def JH:lI Jr Js 28 2:=⟨by decide +kernel⟩
def JI:lI Jr Js 30 2:=⟨by decide +kernel⟩
def JJ:lI Jr Js 32 2:=⟨by decide +kernel⟩
def JK:lI Jr Js 34 2:=⟨by decide +kernel⟩
def JL:lI Jr Js 36 2:=⟨by decide +kernel⟩
def JM:lI Jr Js 38 2:=⟨by decide +kernel⟩
def JN:lI Jr Js 40 2:=⟨by decide +kernel⟩
def JO:lI Jr Js 42 2:=⟨by decide +kernel⟩
def JP:lJ Jr Js 44:=⟨by decide +kernel⟩
lemma Jp:c5 31586 gA [131087,262384,528128,1110016,2101521,4203042,8406084,16812168] 10:=lQ [(16742263,9),(33423344,9),(31522800,8),(1900528,8),(16216183,7),(24886027,7),(29220304,7),(30346990,7),(31190542,7)] gI ia 0x238e38e38a2861 (lO 0xd61041451861d52072482892d730a34b38c3d840d44e48f4d0 DJ (lO 0x160580990d51011421831c42052462872c830934a38b3cc40d45748e4cf DI (lO 0x160570980d91011421831c42052462872c830934a38b3cc wU (lO 0x130540950d01011421831c42052462872c830934a38b uh (lO 0xb04908a0d51071451d30560970182d23033413823d1 wO (lO 0xa0490920cb1161571911d50d42c33063453993c7 wO (lO 0x130540950d810415118a1c72051d92c830635638c3c9 wP (lO 0x1804304b0c71191410c91c50d72422c63133543923d1 wN (lO 0x110430470cb1171520551d82192410c52c93143423863ca wN g6))))))))) (by decide +kernel) (lN gA 31586 gI ia 7 Jq (lL Jt (lM Ju (lM Jv (lM Jw (lM Jx (lM Jy (lM Jz (lM JA (lM JB (lM JC (lM JD (lM JE (lM JF (lM JG (lM JH (lM JI (lM JJ (lM JK (lM JL (lM JM (lM JN (lM JO JP.down)))))))))))))))))))))))
lemma JQ:c5 188752 gA [279620,1048591,2097392,8450048,17760256,32575761,32645666] 10:=lQ [(32505840,10)] 0x3fffffffffffffffffffffffffffffff 32 32 (lO 0x160570980d91011421831c42052462872c830934a38b3cc40d44e48f4d0 DQ g6)
lemma JR:c5 3574113 gA [139528,491520,3704898,9438176,18906112,29429892,33031201] 10:=lQ [(4194303,11)] 0x3fffffffffffffffffffffffffffffffffffff 32 31 (lO 0 IM g6)
lemma JS:c5 7328369 gA dx 10:=lQ [(25104383,10)] fy 32 32 (lO jh Ed g6)
def JX:lH JV JW 4:=⟨by decide +kernel⟩
def JY:lI JV JW 4 4:=⟨by decide +kernel⟩
def JZ:lI JV JW 8 4:=⟨by decide +kernel⟩
def J0:lI JV JW 12 4:=⟨by decide +kernel⟩
def J2:lI JV JW 16 4:=⟨by decide +kernel⟩
def J3:lI JV JW 20 4:=⟨by decide +kernel⟩
def J4:lI JV JW 24 4:=⟨by decide +kernel⟩
def J5:lJ JV JW 28:=⟨by decide +kernel⟩
lemma JT:c5 111842 gA [69905,139810,279620,559240,2097392,4198144,8450048,17760256] 11:=lQ [(15794175,10),(25104383,10),(29356287,10),(31457039,10),(ew,10),(32995191,9)] gI gg 37069658209 (lO 71830480712920 DW (lO jh DN (lO 0x2152562982d930934a38b3cc40d44e48f4d0 DP (lO gT DO (lO 0 DY (lO 0xd71041451861d62072482892d830a34b38c3d540d44e48f4d9 DK g6)))))) (by decide +kernel) (lN gA 111842 gI gg 8 JU (lL JX (lM JY (lM JZ (lM J0 (lM J2 (lM J3 (lM J4 J5.down))))))))
lemma J6:c5 310561 gA dx 11:=lQ [(31457039,10),(29356287,10),(15794175,10),(lj,10),(24841147,8)] gI gX 595990625 (lO gT DS (lO 0x2152562982d930934a38b3cc40d44e48f4d0 DR (lO 71830480712920 DX (lO gk vC (lO 0x910c31041451941c62072482922c93153563973d9 wR g6)))))
def Kb:lH J9 Ka 6:=⟨by decide +kernel⟩
def Kc:lI J9 Ka 6 6:=⟨by decide +kernel⟩
def Kd:lJ J9 Ka 12:=⟨by decide +kernel⟩
lemma J7:c5 4969009 gA dx 11:=lQ [(31457039,10),(25104383,10),(15776699,9),(975086,8)] fy gQ 9316449 (lO gT DZ (lO jh Eb (lO 0x950c31041451981c62072482962c930a34b3973cc yo (lO 0xe04408804c10f14314b210254153052 q5 g6)))) (by decide +kernel) (lN gA 4969009 fy gQ 8 J8 (lL Kb (lM Kc Kd.down)))
def Ki:lH Kg Kh 6:=⟨by decide +kernel⟩
def Kj:lI Kg Kh 6 6:=⟨by decide +kernel⟩
def Kk:lJ Kg Kh 12:=⟨by decide +kernel⟩
lemma Ke:c5 11844897 gA dx 11:=lQ [(32995191,11),(33414621,11),(33484526,11),(15794175,10),(25104383,10),(31457039,10),(31317261,10),(lj,10),(33274811,9),(ez,9),(kb,9),(31387150,9)] gw ik 0x8a28a2861861860820 (lO 0xd71041451861d62072482892d830a34b38c3d540d44e48f4d9 Gz (lO 0x550820c31041591851c62072562882c930a35838b3cc40d45748e4cf Gr (lO 0x190410820c31181441851c62152472882c931734a38b3cc41644d48e4cf F9 (lO 71830480712920 EA (lO jh Ea (lO gT Ec (lO 0x590820c31131541951d82042512852c63073573883c9 Ba (lO gk vC (lO 0x960c31041451951c62072482972c930a34b3993cc40d44e4984cf DM (lO 0x4310d14f18e1d024b yr (lO gH yr (lO 0x120410820c31131541971d82192442852c63153473883c9 yv g6)))))))))))) (by decide +kernel) (lN gA 11844897 gw ik 8 Kf (lL Ki (lM Kj Kk.down)))
lemma Kl:c5 k4 gA [31,992,31744,1015808,1082401,2164802,4329604,8659208] 12:=lQ [(la,11)] fy 32 33 (lO gx CO g6)
lemma Km:c5 k4 gA [31,992,31744,1015808,1082401,2164802,8659208,17318416] 12:=lQ [(la,11)] fy 32 33 (lO gx CP g6)
lemma Kn:c5 k4 gA [31,992,31744,1015808,1082401,4329604,8659208,17318416] 12:=lQ [(16236000,11)] fy 32 33 (lO 0x150510960d71131411841c22032522852c83063473983c9 CO g6)
lemma Ko:c5 k4 gA [31,992,31744,1015808,2164802,4329604,8659208,17318416] 12:=lQ [(la,11)] fy 32 33 (lO gx CR g6)
lemma Kp:c5 k4 gA [31,992,31744,1015808,1082401,2164802,4329604,17318416] 12:=lQ [(la,11)] fy 32 33 (lO gx CQ g6)
lemma Kq:c5 10218630 gA [31,31744,1015808,1082401,2164802,8659208,17318416,32505856] 12:=lQ [(la,11)] gw 32 33 (lO gx CS g6)
lemma Kr:c5 10218630 gA [31,992,31744,1082401,2164802,8659208,17318416,32505856] 12:=lQ [(33553439,12)] gw 32 32 (lO iw Ig g6)
lemma Ks:c5 10218630 gA [31,992,1015808,1082401,2164802,8659208,17318416,32505856] 12:=lQ [(31488990,11)] gw 32 33 (lO 0x180410820c31041561851c62072482972c930a34b38c3d9 CN g6)
lemma Kt:c5 10218630 gA [992,31744,1015808,1082401,2164802,8659208,17318416,32505856] 12:=lQ [(31388701,11)] gw 32 33 (lO 0x530820c31041551971d82192522852d43063473883c9 CS g6)
lemma Ku:c5 10219202 gA [992,31744,1015808,1082401,2164802,4329604,8659208,32505856] 12:=lQ [(24895223,11),(31389629,11),(lc,11),(32538623,11),(33553439,11),(29197179,10),(ew,10),(30439357,9)] fy im 0x8e28a1861861 (lO 0xd61041451861c72192482892ca30b35538c3cd40e44f4974d0 FB (lO 0x590820c31041451971c62072482892d830a34b38c3cd41544e48f4d0 Gy (lO gc F6 (lO 0x3d54164574984d9 F8 (lO iw F7 (lO 0xe04d0930cf1101851d52072482982d90560110d4202 zR (lO 0 EB (lO 0x550820c31041451971c62072482892d830a34b38c3d9 yy g6))))))))
def Kz:lH Kx Ky 4:=⟨by decide +kernel⟩
def KA:lJ Kx Ky 4:=⟨by decide +kernel⟩
lemma Kv:c5 25006786 gA [992,31744,1015808,1082401,4329604,8659208,17318416,32505856] 12:=lQ [(ew,11),(24895223,11),(lc,11),(32538623,11),(33553439,11),(16220655,10),(24871671,9),(32441310,9)] gw im 0x8e38a1861861 (lO 0 Hx (lO 0xd61041451861c72192482892ca30b35538c3cd40e44f4974d0 HQ (lO gc Hl (lO 0x3d54164574984d9 Hj (lO iw Ht (lO 0x1181451861c72082512922d33153563973c9 Be (lO 0xd11041451861c72192482922d43153563973c9 yV (lO 0x110410820c31041521851c62072482932d43163573983d9 yQ g6)))))))) (by decide +kernel) (lN gA 25006786 gw im 9 Kw (lL Kz KA.down))
lemma KB:c5 20304433 jM [458752,7938594,17826032,35655424,71364608,125977668,133697809] 11:=lQ [(134214143,12)] 0xfffffffffffffffffffffffffffffffffffffffffffff 32 31 (lO 0x25929a2db30a34b38c3cd40e44f4904d15125535945d5 Ja g6)
lemma KC:c5 7178593 ip dc 10:=lQ [(16641915,10)] 0x7ffffffffffffffffffffffffffffffffffffffffffffff 32 32 (lO gM Ed g6)
lemma KD:c5 7244129 ip dc 10:=lQ [(kD,8),(7368571,8)] 0x7ffffffffffffffffffffffffffffffffffffffffffffff 2080 2210 (lO gl CX (lO iP uA g6))
lemma KE:c5 15567201 ip dc 10:=lQ [(125796351,11)] gU 32 31 (lO 0x3db4104514924d35145555965da617 JR g6)
lemma KF:c5 141461857 ip dc 10:=lQ [(kD,8),(7368571,8)] gU 2080 2210 (lO gl C1 (lO iP uA g6))
def KK:lH KI KJ 2:=⟨by decide +kernel⟩
def KL:lI KI KJ 2 2:=⟨by decide +kernel⟩
def KM:lI KI KJ 4 2:=⟨by decide +kernel⟩
def KN:lI KI KJ 6 2:=⟨by decide +kernel⟩
def KO:lI KI KJ 8 2:=⟨by decide +kernel⟩
def KP:lI KI KJ 10 2:=⟨by decide +kernel⟩
def KQ:lI KI KJ 12 2:=⟨by decide +kernel⟩
def KR:lI KI KJ 14 2:=⟨by decide +kernel⟩
def KS:lI KI KJ 16 2:=⟨by decide +kernel⟩
def KT:lI KI KJ 18 2:=⟨by decide +kernel⟩
def KU:lJ KI KJ 20:=⟨by decide +kernel⟩
lemma KG:c5 112063841 ip dc 11:=lQ [(124813311,10),(kD,9),(196838135,8)] gU gB 145569 (lO 0x3db4164574994da510 Iq (lO gl De (lO 0xda1041451861c721924829c2d43153563983c940a44b CZ g6))) (by decide +kernel) (lN ip 112063841 gU gB 8 KH (lL KK (lM KL (lM KM (lM KN (lM KO (lM KP (lM KQ (lM KR (lM KS (lM KT KU.down)))))))))))
def KZ:lH KX KY 1:=⟨by decide +kernel⟩
def K0:lI KX KY 1 1:=⟨by decide +kernel⟩
def K1:lI KX KY 2 1:=⟨by decide +kernel⟩
def K2:lI KX KY 3 1:=⟨by decide +kernel⟩
def K3:lI KX KY 4 1:=⟨by decide +kernel⟩
def K4:lI KX KY 5 1:=⟨by decide +kernel⟩
def K5:lI KX KY 6 1:=⟨by decide +kernel⟩
def K6:lI KX KY 7 1:=⟨by decide +kernel⟩
def K7:lI KX KY 8 1:=⟨by decide +kernel⟩
def K8:lI KX KY 9 1:=⟨by decide +kernel⟩
def K9:lI KX KY 10 1:=⟨by decide +kernel⟩
def La:lI KX KY 11 1:=⟨by decide +kernel⟩
def Lb:lI KX KY 12 1:=⟨by decide +kernel⟩
def Lc:lI KX KY 13 1:=⟨by decide +kernel⟩
def Ld:lI KX KY 14 1:=⟨by decide +kernel⟩
def Le:lI KX KY 15 1:=⟨by decide +kernel⟩
def Lf:lJ KX KY 16:=⟨by decide +kernel⟩
lemma KV:c5 150899041 ip dc 11:=lQ [(268164855,10),(197100543,10),(16641915,10),(kD,9),(196838135,9),(16371315,8),(161185815,7),(14273555,7)] 0xfffffffffffffffffffffffffffffffffffffffffffffffff im 0x9248e28a1861 (lO 0xda1041451861c721c2482892ca30b35938c3cd40e44f49b4d05115525935d4 IT (lO je Ip (lO gM EE (lO gl Dh (lO 0xda1041451861c721924829c2d43153563983c940a44b Di (lO 0x910d81031441851d42172462872c83153563893ca xS (lO 0x80d01041551990142112582922dc qH (lO 0x904a0940d810b15518f1d70100512c6 qr g6)))))))) (by decide +kernel) (lN ip 150899041 0xfffffffffffffffffffffffffffffffffffffffffffffffff im 8 KW (lL KZ (lM K0 (lM K1 (lM K2 (lM K3 (lM K4 (lM K5 (lM K6 (lM K7 (lM K8 (lM K9 (lM La (lM Lb (lM Lc (lM Ld (lM Le Lf.down)))))))))))))))))
def Lk:lH Li Lj 1:=⟨by decide +kernel⟩
def Ll:lI Li Lj 1 1:=⟨by decide +kernel⟩
def Lm:lI Li Lj 2 1:=⟨by decide +kernel⟩
def Ln:lI Li Lj 3 1:=⟨by decide +kernel⟩
def Lo:lI Li Lj 4 1:=⟨by decide +kernel⟩
def Lp:lI Li Lj 5 1:=⟨by decide +kernel⟩
def Lq:lI Li Lj 6 1:=⟨by decide +kernel⟩
def Lr:lI Li Lj 7 1:=⟨by decide +kernel⟩
def Ls:lI Li Lj 8 1:=⟨by decide +kernel⟩
def Lt:lI Li Lj 9 1:=⟨by decide +kernel⟩
def Lu:lI Li Lj 10 1:=⟨by decide +kernel⟩
def Lv:lI Li Lj 11 1:=⟨by decide +kernel⟩
def Lw:lI Li Lj 12 1:=⟨by decide +kernel⟩
def Lx:lI Li Lj 13 1:=⟨by decide +kernel⟩
def Ly:lI Li Lj 14 1:=⟨by decide +kernel⟩
def Lz:lJ Li Lj 15:=⟨by decide +kernel⟩
lemma Lg:c5 184453473 ip dc 11:=lQ [(197100543,10),(16641915,10),(kD,9)] 0x7ffffffffffffffffffffffffffffffffffffffffffffffff gB le (lO je Ir (lO gM EE (lO gl Dh g6))) (by decide +kernel) (lN ip 184453473 0x7ffffffffffffffffffffffffffffffffffffffffffffffff gB 8 Lh (lL Lk (lM Ll (lM Lm (lM Ln (lM Lo (lM Lp (lM Lq (lM Lr (lM Ls (lM Lt (lM Lu (lM Lv (lM Lw (lM Lx (lM Ly Lz.down))))))))))))))))
def LE:lH LC LD 2:=⟨by decide +kernel⟩
def LF:lI LC LD 2 2:=⟨by decide +kernel⟩
def LG:lI LC LD 4 2:=⟨by decide +kernel⟩
def LH:lI LC LD 6 2:=⟨by decide +kernel⟩
def LI:lI LC LD 8 2:=⟨by decide +kernel⟩
def LJ:lI LC LD 10 2:=⟨by decide +kernel⟩
def LK:lI LC LD 12 2:=⟨by decide +kernel⟩
def LL:lI LC LD 14 2:=⟨by decide +kernel⟩
def LM:lI LC LD 16 2:=⟨by decide +kernel⟩
def LN:lI LC LD 18 2:=⟨by decide +kernel⟩
def LO:lJ LC LD 20:=⟨by decide +kernel⟩
lemma LA:c5 267225441 ip dc 11:=lQ [(197100543,10),(kD,9),(7368571,8)] gU gB 145569 (lO je Ix (lO gl Dq (lO iP uA g6))) (by decide +kernel) (lN ip 267225441 gU gB 8 LB (lL LE (lM LF (lM LG (lM LH (lM LI (lM LJ (lM LK (lM LL (lM LM (lM LN LO.down)))))))))))
lemma LP:c5 275501617 fs [32645666,69206256,138415872,276885504,554631168,1040467012,1072763153] 10:=lQ [(1004535567,10)] 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 (lO 0x11a15d19e1d92052462872c830934a38b3cc40d44e48f4d051155c5925d3 IP g6)
lemma LQ:c5 90952241 fs [32645666,69206256,138415872,276885504,554631168,1040467012,1072763153] 11:=lQ [(520028159,12)] fo 32 31 (lO 0x41c4514924d35145555965d761d658699 KB g6)
lemma LR:c5 4969009 fs dy 12:=lQ [(1040187151,12)] 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 (lO hC J6 g6)
lemma LS:c5 5146977 fs eu 12:=lQ [(1072659422,11),(1040187360,11),(804290559,11),(504365055,11),(29224827,11),(997973015,10)] 0xffffffffffffffffffffffffffffffffffffffffffffffffff gg 37069658209 (lO 0x1d0410820c310415b1851c620724829c2c930a34b38c3de40d44e48f4d051a5515925d3614 JQ (lO 0x1b05c09d0de1191411821c32042452862c730834938a3cb40c44d48e4cf5105515925d3 IV (lO 0x3da41b45c49e4d95105515925d3 IU (lO 89770644063709 IX (lO 0x950c31041451861d82072482892ca31934b38c3cd40e45648f4d0 EQ (lO 0xdc10415e1951d721925a2852c63073563883c940a44b49d4cc DT g6))))))
lemma LT:c5 38523441 fs dy 12:=lQ [(1040187151,12)] ie 32 32 (lO hC J6 g6)
lemma LU:c5 72077873 fs dy 12:=lQ [(521142271,12)] ie 32 32 (lO 0x51d55a59b5dc615 J7 g6)
lemma LV:c5 390844977 fs dy 12:=lQ [(1040187151,12)] hZ 32 32 (lO hC Ke g6)
def Ma:lH LY LZ 1:=⟨by decide +kernel⟩
def Mb:lI LY LZ 1 1:=⟨by decide +kernel⟩
def Mc:lI LY LZ 2 1:=⟨by decide +kernel⟩
def Md:lI LY LZ 3 1:=⟨by decide +kernel⟩
def Mf:lI LY LZ 4 1:=⟨by decide +kernel⟩
def Mg:lI LY LZ 5 1:=⟨by decide +kernel⟩
def Mh:lI LY LZ 6 1:=⟨by decide +kernel⟩
def Mi:lI LY LZ 7 1:=⟨by decide +kernel⟩
def Mj:lI LY LZ 8 1:=⟨by decide +kernel⟩
def Mk:lI LY LZ 9 1:=⟨by decide +kernel⟩
def Ml:lI LY LZ 10 1:=⟨by decide +kernel⟩
def Mm:lI LY LZ 11 1:=⟨by decide +kernel⟩
def Mn:lI LY LZ 12 1:=⟨by decide +kernel⟩
def Mo:lI LY LZ 13 1:=⟨by decide +kernel⟩
def Mp:lJ LY LZ 14:=⟨by decide +kernel⟩
lemma LW:c5 542017889 fs eu 12:=lQ [(504365055,11),(29224827,11),(963336192,8),(1030445760,8),(971995136,8)] 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff gX 613566561 (lO 89770644063709 IX (lO 0x950c31041451861d82072482892ca31934b38c3cd40e45648f4d0 EQ (lO 0x1e04d08f0d11121541961d721925c29d2c1 ry (lO 0x110520960d911b15d1811c22142432972c430535c3863de xC (lO 0x1905c09d0de1111521931d42162572982c1302343384 ux g6))))) (by decide +kernel) (lN fs 542017889 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff gX 9 LX (lL Ma (lM Mb (lM Mc (lM Md (lM Mf (lM Mg (lM Mh (lM Mi (lM Mj (lM Mk (lM Ml (lM Mm (lM Mn (lM Mo Mp.down)))))))))))))))
lemma Mq:c5 810453345 fs eu 12:=lQ [(504365055,12)] ie 32 32 (lO 89770644063709 Jc g6)
lemma Mr:c5 kE fs [992,31744,1015808,32505856,34636833,69273666,277094664,554189328,1040187392] 13:=lQ [(795892759,11)] fo 32 34 (lO 0x404809001a10c15619b05521e25928310730f35730b31c CK g6)
lemma Ms:c5 kE fs [31,31744,1015808,32505856,34636833,69273666,277094664,554189328,1040187392] 13:=lQ [(503332335,11)] fo 32 34 (lO 0x11a1451861c720825b2892ca30b34c39c3dd CM g6)
lemma Mt:c5 kE fs [31,992,31744,1015808,34636833,69273666,277094664,554189328,1040187392] 13:=lQ [(795892759,11)] fo 32 34 (lO 0xd51041561971d921a25c2892ca30b35b38c3de CM g6)
lemma Mu:c5 kE fs [31,992,1015808,32505856,34636833,69273666,277094664,554189328,1040187392] 13:=lQ [(795892759,11)] fo 32 34 (lO 0x704304f0d610b15501b1da21e2591082c431035704c31c CK g6)
lemma Mz:c5 kE fs [31,992,31744,32505856,34636833,69273666,277094664,554189328,1040187392] 13:=lQ [(1039104960,12)] fo 32 33 (lO 0x1705809b0dc11e1561811c220324429d2c53063473883d940944a48b4cc Ib g6)
lemma MA:c5 kE fs [31,992,31744,1015808,32505856,34636833,69273666,138547332,277094664] 13:=lQ [(1039104960,12)] fo 32 33 (lO 0x1705809b0dc11e1561811c220324429d2c53063473883d940944a48b4cc HU g6)
lemma MB:c5 326996162 fs [31,992,31744,1015808,34636833,69273666,138547332,277094664,1040187392] 13:=lQ [(1039104990,13)] fo 32 32 (lO 0x1e0410820c310415c1851c620724829d2c930a34b38c3d940d44e48f4d051b5515925d3 Jj g6)
lemma MC:c5 326996674 fs [31,992,31744,1015808,34636833,69273666,138547332,277094664,1040187392] 13:=lQ [(1004468128,12)] hZ 32 33 (lO 0x150580990dc11d1411971c22032442852de3063473883c941a44a48b4cc Ih g6)
lemma MD:c5 326996674 fs [992,31744,1015808,32505856,34636833,69273666,277094664,554189328,1040187392] 13:=lQ [(519060495,11)] hZ 32 34 (lO 0xe04d0900cf11c15d1961d521b25a2862c50480070d7098 CL g6)
def MI:lH MG MH 2:=⟨by decide +kernel⟩
def MJ:lI MG MH 2 2:=⟨by decide +kernel⟩
def MK:lI MG MH 4 2:=⟨by decide +kernel⟩
def ML:lI MG MH 6 2:=⟨by decide +kernel⟩
def MM:lI MG MH 8 2:=⟨by decide +kernel⟩
def MN:lI MG MH 10 2:=⟨by decide +kernel⟩
def MO:lI MG MH 12 2:=⟨by decide +kernel⟩
def MP:lI MG MH 14 2:=⟨by decide +kernel⟩
def MQ:lI MG MH 16 2:=⟨by decide +kernel⟩
def MR:lI MG MH 18 2:=⟨by decide +kernel⟩
def MS:lI MG MH 20 2:=⟨by decide +kernel⟩
def MT:lI MG MH 22 2:=⟨by decide +kernel⟩
def MU:lJ MG MH 24:=⟨by decide +kernel⟩
lemma ME:c5 767461729 ex df 12:=lQ [(ky,11),(lc,11),(32136485911,10),(27707277335,8),(234909563,8)] gE gX 613558369 (lO iH KD (lO gc Hy (lO hH IN (lO 0xdf1041621a31d42152562972d931a35d39e3c5406447 CY (lO 0x9b0c31041451861dc2072482892ca31a34b38c uA g6))))) (by decide +kernel) (lN ex 767461729 gE gX 9 MF (lL MI (lM MJ (lM MK (lM ML (lM MM (lM MN (lM MO (lM MP (lM MQ (lM MR (lM MS (lM MT MU.down)))))))))))))
lemma MV:c5 8820525409 ex df 12:=lQ [(34351079159,11),(25500352511,11),(ky,11),(1069412219,11),(lc,11),(32136485911,10),(29921870583,10),(14395628567,8),(234909563,8),(23812118,8)] gE ji 0x9249228a1861861 (lO 0xe01041451861c72232482892ca30b35f38c3cd40e44f4a14d05115525935e26146556966d7718759 LP (lO iM KC (lO iH KF (lO 0x9a0c31041451861dd2072482892ca31e34b38c3cd40e45b48f4d051155259c5d3614 JS (lO gc Hy (lO hH IP (lO 0xda1041451861c721924829b2de31f3603a23c940a44b49d4cc50d54e58f5e3 IQ (lO 0xe210415419a1dd21f2612852c630735c3883c940a44b C1 (lO 0x9b0c31041451861dc2072482892ca31a34b38c uA (lO 0x1104408805610c15718d09221425928f103 q5 g6))))))))))
def Na:lH MY MZ 1:=⟨by decide +kernel⟩
def Nb:lI MY MZ 1 1:=⟨by decide +kernel⟩
def Nc:lI MY MZ 2 1:=⟨by decide +kernel⟩
def Nd:lI MY MZ 3 1:=⟨by decide +kernel⟩
def Nf:lI MY MZ 4 1:=⟨by decide +kernel⟩
def Ng:lI MY MZ 5 1:=⟨by decide +kernel⟩
def Nh:lI MY MZ 6 1:=⟨by decide +kernel⟩
def Ni:lI MY MZ 7 1:=⟨by decide +kernel⟩
def Nj:lI MY MZ 8 1:=⟨by decide +kernel⟩
def Nl:lI MY MZ 9 1:=⟨by decide +kernel⟩
def NA:lI MY MZ 10 1:=⟨by decide +kernel⟩
def NB:lI MY MZ 11 1:=⟨by decide +kernel⟩
def NC:lJ MY MZ 12:=⟨by decide +kernel⟩
lemma MW:c5 9357396321 ex df 12:=lQ [(25500352511,11),(ky,11),(lc,11),(32136485911,10),(29921870583,10),(14395628567,8)] 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff gg 39234181217 (lO iM KE (lO iH KF (lO gc Hy (lO hH IR (lO 0xda1041451861c721924829b2de31f3603a23c940a44b49d4cc50d54e58f5e3 IS (lO 0xe210415419a1dd21f2612852c630735c3883c940a44b C1 g6)))))) (by decide +kernel) (lN ex 9357396321 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff gg 9 MX (lL Na (lM Nb (lM Nc (lM Nd (lM Nf (lM Ng (lM Nh (lM Ni (lM Nj (lM Nl (lM NA (lM NB NC.down)))))))))))))
lemma ND:c5 9659386209 ex df 12:=lQ [(ky,12)] gE 32 32 (lO iH KV g6)
lemma NE:c5 11504879969 ex df 12:=lQ [(29930521599,12)] 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 (lO 0x2a02e231d35e39f3cb40c44d48e4cf5105515925d36146556966e3 KG g6)
lemma NF:c5 11806869857 ex df 12:=lQ [(ky,12)] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 (lO iH Lg g6)
lemma NG:c5 34053458273 ex df 12:=lQ [(25500352511,12)] 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 (lO iM LA g6)
lemma NH:O b6 (N 2015) 14 (N 2015):=lR 2015 jX kj 13 fj MA
lemma NI:O b6 (N 2031) 14 (N 2031):=lR 2031 51266911215 10329276802 13 0x11f1451861c72082492a42ca30b34c38d3ce42144f4904d15125535a05d46156566976d8722759 MB
lemma NJ:O b6 (N 2039) 14 (N 2039):=lR 2039 50176125824 9238495616 11 0x1c05809e0e211615a1a11c720c24229b21131534838d3c32204a44ca Ij
lemma NK:O b6 (N 2043) 14 (N 2043):=x6b 2043 6 14 ln (fun w:Nat=>if w=63 then kS else if w=4032 then kL else if w=jC then jQ else if w=jo then js else if w=ja then ka else if w=jD then 4338053317128 else if w=iN then iU else w) (v7b (L:=[(3621395808256,1108705558528,8),(3070913331200,833234157568,8),(3070913331200,558356250624,8),(2589865459756,77309427712,8),(1924895260672,825248202752,8),(1924895260672,1375004016640,8),(1924895260672,1649881923584,8),(4171163156480,2483105579008,9),(4171163156480,4132373020672,9),(4172253941760,285173104640,10),(3210500303744,2345063170432,10),(3210500303744,146039914880,10),(3139632807980,2276343169024,9),(3139632807980,2826098982912,9),(0xf000baebae,687205794178,10),(3296403910590,2207628412290,12),(3296403910590,8605156738,12),(3296403910590,2757384226178,12)]) (by decide +kernel) (lP 0x1b05c09e0e91211621a41ea20f2502922e7 su (lP 0x150560980e81211621a41ea20f2502922e7 s7 (lP 0x150560980e81211621a41ea20f2502922e7 sv (lP 0x220650810c21211431a41ea20f2502922e7 st (lP 0x150560980e811b15c19e1e920f2502922e7 tc (lP 0x1b05c09e0e91151561981e820f2502922e7 td (lP 0x150560980e811b15c19e1e920f2502922e7 sB (lP 0x210620a40ea1151561981e821b25c29e2e931236738d3ce Cj (lP 0x150560980e811b15c19e1e92212622a42ea31236738d3ce Co (lP 0x1f0620a40e81291551961d821925b29c2de3013613823c34274444854ea EU (lP 0x2706a0950d81211621a41c12022432962c43203453863c74264484a84c9 G0 (lP 0x2706a0950d81211621a41c12022432962c43203453863c74264484a84c9 ET (lP 0x210620850c60a40c70ea1e52152562982e831236738d3ce zQ (lP 0x150560890ca12114b1a41ea0980e81622e531236738d3ce zW (lP 0x150410820c31261441961c52062472982c832834938a3cb42544c4a74cd G4 (lP gm LW (lP gm LS (lP gm Mq g6)))))))))))))))))))
lemma NL:O b6 (N 2045) 14 (N 2045):=x6b 2045 6 14 lp (fun w:Nat=>if w=63 then kS else if w=kk then kl else if w=jC then jQ else if w=jo then js else if w=ja then ka else if w=jH then 4346779599888 else if w=iN then iU else w) (v7b (L:=[(2942066232576,2748791653632,8),(2942066232576,2336474793216,8),(2667174907136,2473901180160,8),(1512701119744,413189293312,8),(962086522112,687207367936,8),(755927878964,206171014400,8),(755927878964,618487874816,8),(481036553524,343597401344,8),(4051176525568,9477031168,10),(3570124459836,1108973978880,10),(3218018360640,413403464960,10),(3010785709364,755926828288,9),(3011859713397,550842402048,10),(3011859713397,2956024087808,10),(2738041875894,2199023273346,10),(0xf000d34d34,962085274880,9),(0xf000db6db6,68732601730,10),(0xf000db6db6,137452078466,10)]) (by decide +kernel) (lP 0x170550980e81231611a41ea20a2262892cb sI (lP 0x230610a40ea1171551981e820a2262892cb tm (lP 0xf0510920e71211631a41ea26628a2cb sH (lP 0xf0510920e711b15d19e1e926628a2cb tn (lP 0x150570980e810f1511921e726628a2cb tk (lP 0x170550820e51011431981e820a2262892cb tm (lP 0x170550860e80870981e520a2262892cb sI (lP 0xf0510850e70860870921e526628a2cb sH (lP 0x1b05c09d0de1151561971d82012422832c43213623a33e44264684a94ea EF (lP 0x1b05c0810c210314419d1de2052462872c83213623a33e44254664a94ea FX (lP 0x260680970d811f1631811e72022552832c43053613863e44074484894ea FT (lP 0x170550860e80870981e520e26128d2cf2a42232ea3e6 Cp (lP 0x570820e81031441851d82062552872c831f3613a33e44254664894ea FW (lP 0x570820e81031441851d82062552872c831f3613a33e44254664894ea HP (lP 0x260410820e11031441a51c52062632872c832034938a3e440b44c4a74ea GP (lP 0x150570890e810a14b1921e708d12514e2cf0981512c53e6 Cq (lP 0x260410820d51031441a51c52062572872c832834938a3d840b44c4a74cd FA (lP 0x260410820d51031441a51c52062572872c832834938a3d840b44c4a74cd FJ g6)))))))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma NM:O b6 (N 2046) 14 (N 2046):=x6b 2046 12 14 lq (fun w:Nat=>if w=4032 then 8933531979712 else if w=kk then 17867064209408 else if w=jC then 35734144417792 else if w=jo then 71469312770048 else if w=ju then 0xfff082082082 else if w=ja then ka else if w=jD then 0xfc0208208208 else if w=iN then 0x820fc0000000 else w) (v7b (L:=[(0xc40aaa00002a,70377904537602,8),(0xc40aaa00002a,74775951048706,8),(0x940a8002a02a,17600775979010,8),(0x64002aa8002a,74767372124162,8),(2583422984230,2199023271938,8),(1718634414118,619121737730,8),(893363314726,549764743170,8),(893363314726,618484219906,8),(755924208038,618484203906,8),(0xe40aaaa8002a,4407217881090,9),(0xe40aaaa8002a,0x840222a80002,9),(0xe40aaaa8002a,0xc00222a80002,9),(0xd40aaa02a02a,0xc40222000002,9),(0xd40bae02e02e,4407273996290,10),(0xcc0aaa000aaa,0xc40222000082,9),(0x74002ebae02e,57175253204994,10),(0x74002ebae02e,17592834605058,10),(0x6c002eb80bae,0x600026a80182,10),(0x6c002eb80bae,0x680026a80182,10),(65970709916590,52776569160066,10),(65970709916590,61572662182274,10),(3684662669351,2475629232130,10),(3554857192366,3445201305986,10),(3133188759590,893362126850,9),(3134262767655,69802409986,10),(2996823656935,2406264603010,10),(2720861940134,2267742749058,9),(1993512476710,69365940226,9),(1993512476710,344243847170,9),(1993512476710,825280184322,9),(1856209685422,1787354939778,10),(1581319908270,1375027085698,10),(1581319908270,1100149178754,10),(1581319908270,1237588132226,10),(0xf0009a69a6,343606313346,9),(0xf0009a69a6,824642650498,9),(0xa69b80b8002e,2826099490818,9),(0xa69b80b8002e,0x829200a80002,9),(0x965b8002e02e,283467857922,9),(93802857685038,92634492190722,9),(kH,9238495618,12),(kH,146677449090,12),(kH,1589786460546,12),(kH,284116402562,12),(0xe79baeb8002e,0xa79226a80002,10),(0xd75bae02e02e,0x854226004002,10),(0xd75bae02e02e,0x844226004002,10),(0x75d02ebae02e,275526467586,10),(0x75d02ebae02e,0x75d026a84002,10),(0x6db02eb80bae,44118552609154,10),(0x7df02ebaebae,0x96026a84182,11),(jp,46111690081666,12),(jp,1512749680002,12),(jp,35597610141058,12),(jp,36697121768834,12),(jp,45493214791042,12),(jp,0x7d6036e84582,12),(jp,37315597059458,12)]) (by decide +kernel) (lP 0x1a04909e0ca12014b1a41f005c0ef1622eb su (lP 0x1a04909e0ca12014b1a41f005c0ef1622eb s6 (lP 0xe0490920ca12014b1a41f00500ed1622eb st (lP 0x1a04909e0ca11414b1981ee05c0ef1562eb te (lP 0x2004908a0ea10e14b1921e70610a414f2e5 st (lP 0x1404908a0e811a14b19e1e905509815b2e5 te (lP 0x1404908a0e810e14b1921e705509814f2e5 su (lP 0x1404908a0e810e14b1921e705509814f2e5 s6 (lP 0x1404908a0e812614b1a51c50460980552c7 ta (lP 0x1404d0980ce11a14f19e1ef2202622a42f00560ee15c3eb Cf (lP 0x2004d0a40ce11414f1981ee21a25c29e2ef0620f01563eb Ck (lP 0x1a04d09e0ce12014f1a41f02142562982ee05c0ef1623eb zV (lP 0x1a04d09e0ce12014f1a41f022f26b2922ed05c0c91623ca B4 (lP 0x220410820c31211441a41ed21a25b29c2de3203453863c742b4484af4f0 ES (lP 0x1a04d09e0ce12014f1a41c91f02ac2cb05c0ef1623eb Cd (lP 0x1c0410820c311b14419e1ed22f2552962d831a3453863c742b4484ae4c9 GH (lP 0x1c0410820c311b14419e1ed22f2552962d831a3453863c742b4484ae4c9 FC (lP 0x2f0410820c31181441951c52062472962c831a35b39c3de42b46c4ae4c9 Hv (lP 0x2f0410820c31181441951c52062472962c831a35b39c3de42b46c4ae4c9 HN (lP 0x150410820c312c1441961c52062472982c832e34938a3cb42b44c4ad4cd Hw (lP 0x150410820c312c1441961c52062472982c832e34938a3cb42b44c4ad4cd HO (lP 0xe011f1441a11e721925a29b2de3053463873e44254484a94ea G2 (lP 0x1a0410820c311e14419b1c520624729c2c83203613a23e44254664a94ea Hz (lP 0x1404d08e0e811814f1921e72202612a42ea0550853e5 B4 (lP 0xe011f1441a11e722826a2952d83053463873e44254484894ca ER (lP 0xd81281441851c620726a2952c831f3603a13e44254664894ca G5 (lP 0x2004d08e0ea12614f1a71c52062642922c706108908a3e5 Ce (lP 0x1a04d08e0e911414f1981e821e2552922e705b08914a3e5 Cf (lP 0x1204d08e0e711a14f19e1e92142552982e805b0811423e5 Ck (lP 0x1404d08e0e811814f1921e721a25b29e2e90550853e5 zV (lP 0x290410820c31181441951c52062472962c831a35b39c3de4254664a84c9 HA (lP hQ Hu (lP hQ GX (lP hQ G3 (lP 0x1204d08e0e711414f1981c91ca1e82a62cb0550811423e5 Ch (lP 0x1404d08e0e811814f1921c91ca1e72a62cb0550853e5 zO (lP 0x150410820c31141441961d82202612a22e43253683aa3eb42e470 Du (lP 0x150410820c31141441961d82202612a22e43253683aa3eb42e470 Dz (lP 0x2a0410820c31271441ab1f02202612a22e43253453863c742d448 Ds (lP 0x290410820c31271441ab1ef21a25b29c2de3253453863c742d448 DD (lP fv LR (lP fv LT (lP fv LV (lP fv LU (lP 0x2b0410820c312a1441ae1f021a25b29c2de3203613a23e44254684a94c55065475af5c8 I8 (lP 0x220410820c31211441a41e721a25b29c2de3203453863c74254484a94ea52b56d5af5f0 I7 (lP 0x220410820c31211441a41e721a25b29c2de3203453863c74254484a94ea52b56d5af5f0 IZ (lP 0x1c0410820c311b14419e1e722926b2ad2ef31a3453863c74254484a84c950a54b5ae5cc IW (lP 0x1c0410820c311b14419e1e722926b2ad2ef31a3453863c74254484a84c950a54b5ae5cc I9 (lP 0x290410820c312f1441ab1c52062472ac2c831a35b39c3de4254664a84c950a54b5ae5cc IY (lP 0x250410820c312c1441a61c52062472a82c832f34938a3cb42b44c4ad4cd50e54f5a75d06296516926d372e754 LQ (lP fd NF (lP fd ME (lP fd MV (lP fd MW (lP fd NE (lP fd NG (lP fd ND g6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma NN:O b6 (N 2047) 14 (N 2047):=x6b 2047 6 14 lr (fun w:Nat=>if w=km then kn else if w=ju then kM else if w=ja then 554118955268 else if w=jD then 1108237910536 else if w=jH then 2216475821072 else w) (v7b (L:=[(2817512180992,618487874816,7),(1718736653056,1100126093568,8),(1765981290496,558960214016,8),(893353200038,kz,7),(893363161472,618484203904,7),(893353355686,343597400450,8),(3092376677814,3092376470914,9),(1993648824320,275526467584,9),(1992876886958,1649278452098,9),(1992865016750,1924145365378,9),(1993648638894,648544642,10)]) (by decide +kernel) (lP 0x150570980e510b14c1a81ea204 oi (lP 0x1c0560980e911b15519e1e82072432a52cb sG (lP 0x1505b0a10e811615c1a21e921825e2a42e5 sG (lP 0x2804408506508c1a71c1202 og (lP 0x150540980e512714c1a81c5204 oi (lP 0x280430470e712514b04e1c120525214f2c9 s3 (lP 0x110460820e810a08e1921c52011e72892cd2ea0873833e5 Bi (lP 0x140550960d811a15b19c1de2282692a52d232734938a3cb zN (lP 0x1504b0c711614f0e81ca2021c62142ce3182e71e93e5 zU (lP 0x280460820ca12708e1921c52010c92a52cd2e90873833cb yW (lP 0x2504408904e12715319b1c324d2962d226805a3a93d841e2dc1554c1 EV g6))))))))))))
lemma NO:O b6 (N 3039) 14 (N 3039):=lR 3039 kA kB 12 gb Kl
lemma NP:O b6 (N 3055) 14 (N 3055):=lR 3055 33814345695 10056648066 13 0x1601861c720824928a2df30b34c38d3ce40f4624904d15125535945e16156566976d8719763 MC
lemma NQ:O b6 (N 3063) 14 (N 3063):=lR 3063 66537656128 10567812352 11 0x1905c09e0db11d15f1861e224728a2c83243613a33d54164584904d7 Il
lemma NR:O b6 (N 3067) 14 (N 3067):=lR 3067 31632774976 10022569216 11 0x1505b09f0e111716318819920324d2922dc3623853cf41429648641d Ie
lemma NS:O b6 (N 3069) 14 (N 3069):=lR 3069 66537656128 10567812352 11 0x1505f0960d811715b1911dc2102522942d33223643a321e19925d2c22a1 Ii
lemma NT:O b6 (N 3070) 14 (N 3070):=lR 3070 33814218719 10056631682 12 0x15c1861c720824928a2dd31f3603a13e341a45b48b4cc50d54e58f5e2610 Ku
lemma NU:O b6 (N 3071) 14 (N 3071):=x6b 3071 6 14 lt (fun w:Nat=>if w=km then kn else if w=ju then kM else if w=ja then 554118955268 else if w=jD then 1108237910536 else if w=gg then gD else w) (v7b (L:=[(2457795038272,2200096998400,7),(1748059031296,558352041216,8),(1748059144192,627071533056,8),(1717994374912,1099517936896,8),(1306089489984,1237235794944,7),(1332933033984,1178179993600,7),(755919836480,137443427584,8),(778462909760,207232189696,8),(501437433043,207232173186,8),(1887050924032,78735474688,8),(1886564386624,1658931119360,8),(1855920133952,358892800,10),(1609538995904,1384053212288,8),(0xf5c00175d7,0xf040004582,10)]) (by decide +kernel) (lP 0xc06a08b0e411f1631821e6225 nZ (lP 0x150570a10e81161631a21e920224628a2e5 sG (lP 0x1506108f0e81161621901e92172632912e5 s9 (lP 0x170560900e911115518f1e82052412892e5 sG (lP 0x1905c09d0e610a14b1841e9225 od (lP 0x1c05909d0e211f1631a91e6225 oi (lP 0xf05308d0e61111551811e82052572892e5 sG (lP 0x2104d09f0e612314f1811e82052512892e5 s9 (lP 0x200609f0e610a0201811c52231e72892e5 s9 (lP 0x1905c09b0dd11f1621a11e32262692a82e5 s3 (lP 0x2806909f0e61221611831e32022412842e5 sG (lP 0x1505b0a60e912815d18819920324d2922dc2493573843ce4132964064e5 FU (lP 0x2706309f0e61221601831c22292412842e5 sG (lP 0xe04408906011316618b1c10862681902df1c33881a14124231274e5 GY g6)))))))))))))))
lemma NV:O b6 (N 3551) 14 (N 3551):=lR 3551 kA kB 12 gb Kp
lemma NW:O b6 (N 3567) 14 (N 3567):=lR 3567 jX kj 13 fj Mt
lemma NX:O b6 (N 3575) 14 (N 3575):=lR 3575 jX kj 13 fj Mz
lemma NY:O b6 (N 3579) 14 (N 3579):=lR 3579 jX kj 13 fj Mu
lemma NZ:O b6 (N 3581) 14 (N 3581):=lR 3581 jX kj 13 fj Ms
lemma N1:O b6 (N 3582) 14 (N 3582):=lR 3582 jX kj 13 fj Mr
lemma N3:O b6 (N 3583) 14 (N 3583):=x6b 3583 6 14 lu (fun w:Nat=>if w=km then kn else if w=ju then kM else if w=ja then 554118955268 else if w=jH then kI else if w=gg then gD else w) (v7b (L:=[(839666163726,833223671810,8),(2864743189248,2207613190400,7),(1471026298906,1108101562370,7),(893353198478,kz,7),(908385583118,558345748482,7),(893356868480,618477912448,7),(908385640448,283467857920,7),(893353255822,343597400450,8),(2025084946334,8596751746,10)]) (by decide +kernel) (lP 0x210450840860600a218f1ce2102682a7 pG (lP 0x240610a20cc12514a1aa1e8205 nZ (lP 0x230450a20c60440601a91e7225 nZ (lP 0x2804408504608a0651a71c1202 og (lP 0x210450840860600a21a81e7225 nZ (lP 0x150540960e512714a1a81c5204 oi (lP 0x200610a20ce10f1501a71e8225 nZ (lP 0x280430470cb11014f04e1c12052490e72e5 s3 (lP 0x2504408e0531091571a31c310d2522882e11272953a83d64222690604c1 E9 g6))))))))))
lemma N5:O b6 (N 3807) 14 (N 3807):=lR 3807 kA kB 12 gb Km
lemma N6:O b6 (N 3823) 14 (N 3823):=lR 3823 kT kU 12 ge Kr
lemma N7:O b6 (N 3831) 14 (N 3831):=lR 3831 kT kU 12 ge Ks
lemma N8:O b6 (N 3835) 14 (N 3835):=lR 3835 kT kU 12 ge Kq
lemma OA:O b6 (N 3837) 14 (N 3837):=lR 3837 kT kU 12 ge Kt
lemma OB:O b6 (N 3838) 14 (N 3838):=lR 3838 33814345695 10056648066 13 0x1601861c720824928a2df30b34c38d3ce40f4624904d15125535945e16156566976d8719763 MD
lemma OC:O b6 (N 3839) 14 (N 3839):=x6b 3839 6 14 lv (fun w:Nat=>if w=km then kn else if w=ju then kM else if w=jD then 558482096648 else if w=jH then kI else if w=gg then gD else w) (v7b (L:=[(419833081863,413390618626,8),(2444910135616,2200096997632,7),(1443109101590,1099511644162,7),(893353254926,549755830274,7),(481036365831,137438969858,7),(481038172167,68720263170,7),(481038172608,206159217024,7),(488552558592,275951665152,7),(481038200839,343598186498,8),(1580554089943,4998530,10)]) (by decide +kernel) (lP 0x404508600d04e08f19f1e02212662a7 pG (lP 0xc06a0a50e411f1611821e6203 nZ (lP 0x110450860ce04408f1a91e7225 nZ (lP 0x1004508604e08f1a81e7225 nZ (lP 0x404508600d04e08f1a61e7225 nZ (lP 0x50440860530140951a71e6225 og (lP 0x260670a50d31141551811c2203 oi (lP 0xe04d08f0e011f1611a71e6225 nZ (lP 0x704304b0e710d15300e1e620f2550542e5 s8 (lP 0xe04409305710916618b1c11102691862e530c1c239112738745508d4c3 E9 g6)))))))))))
lemma OD:O b6 (N 3935) 14 (N 3935):=lR 3935 kA kB 12 gb Kn
lemma OE:O b6 (N 3951) 14 (N 3951):=lR 3951 16361779215 9784016898 11 0x70510820cc11b15a0151df2222592960dc3093533843ce0a14603c64d0 Ik
lemma OF:O b6 (N 3959) 14 (N 3959):=lR 3959 51266718656 10329260416 11 0x1905c09e0db11a1621861ca1c729f2c83243613a03d5416458490 Il
lemma OG:O b6 (N 3963) 14 (N 3963):=lR 3963 33806217247 10049568770 11 0x704a0860c810909c01b0dd11a0592a12df3113543903923133a0322363 HR
lemma OH:O b6 (N 3965) 14 (N 3965):=lR 3965 51266718656 10329260416 11 0x1505f0960d811c15b1911d42102522a12d33223643a021e19925a2c21c5 Ii
lemma OI:O b6 (N 3966) 14 (N 3966):=lR 3966 528349151 392971650 12 0x15b1861c720824928a2da30b34c38d3ce40f45d4904d15125535945dc615 Kv
lemma OJ:O b6 (N 3967) 14 (N 3967):=x6b 3967 6 14 lw (fun w:Nat=>if w=km then kn else if w=ja then 279241048324 else if w=jD then 558482096648 else if w=jH then kI else if w=gg then gD else w) (v7b (L:=[(419833081863,413390618626,8),(1443109101590,1099511644162,7),(893353254926,549755830274,7),(767909953536,628189298688,7),(481036365831,137438969858,7),(488552529927,275951648770,7),(488552559040,207232188800,8),(488554393600,344671928320,8),(1580553995735,4982146,9),(0xf3cf000000,78500593664,8)]) (by decide +kernel) (lP 0x430cd10f14e19f1e12202662a7 pG (lP 0xf0430d110114e1a91e7225 nZ (lP 0x100430c110f14e1a81e7225 nZ (lP 0x1c05909a0e211f1601a81e6225 oi (lP 0x430cd10f14e1a61e7225 nZ (lP 0x20030e111f1601a71e6225 nZ (lP 0x2104d09f0e612714f1811c91c524e2a02e5 s9 (lP 0x1506108f0e711315f18d1e621426028e2e5 s9 (lP 0xa04c08b0d41091531821c41030171011953293663a73e5 yW (lP 0x1905c09b0da11f1621a11e02262682a72e5 s3 g6)))))))))))
lemma OK:O b6 (N 3999) 14 (N 3999):=lR 3999 kA kB 12 gb Ko
lemma OL:O b6 (N 4015) 14 (N 4015):=x6b 4015 6 14 lx (fun w:Nat=>if w=63 then kS else if w=4032 then kL else if w=kk then kl else if w=jC then jQ else if w=ju then 4331508605058 else if w=ja then ka else if w=iN then iU else w) (v7b (L:=[(1443226480647,68836933634,8),(1443226480647,1168348561410,8),(jF,117440898,8),(jF,68836917634,8),(jF,137556394370,8),(jF,1099629068674,8),(jF,1168348545410,8),(jF,1237068022146,8),(3512326947271,3505884496258,9),(1580665434567,481153794434,9),(3787204882887,1581739164034,10)]) (by decide +kernel) (lP 0x30e510f14e18d1e721b25a2992e9 sW (lP 0x30e510f14e18d1e721b25a2992e9 tF (lP iu sV (lP 0x30410e512615a1c520625b2992e9 sZ (lP iu sY (lP iu tE (lP 0x30410e512615a1c520625b2992e9 tH (lP iu tG (lP 0xb04908a0ea1261611c504609f0202e531a35b3993e9 CJ (lP 0x70460850e60990650031c220125a29b2e730b34a3893e9 Bd (lP 0xdf1201611841c520625929a2db3073483893e54264674a94ea GA g6))))))))))))
lemma OM:O b6 (N 4023) 14 (N 4023):=x6b 4023 6 14 ly (fun w:Nat=>if w=63 then kS else if w=4032 then kL else if w=kk then kl else if w=jo then js else if w=ju then 4331508605058 else if w=ja then ka else if w=iN then iU else w) (v7b (L:=[(2825016573959,619549818882,8),(1718106193927,68837703682,8),(1718106193927,618593517570,8),(893355061255,68720279554,8),(893355061255,618476093442,8),(jR,786818,8),(jR,68720263554,8),(jR,137439740290,8),(jR,549756600706,8),(jR,618476077442,8),(jR,687195554178,8),(3168613986752,3162170474880,9),(2962455527879,2406256214402,9),(3237333463495,482110882178,10)]) (by decide +kernel) (lP 0x30410e512016119f1ea2142552932e8 tw (lP 0x30410e511a15b1991e92142552932e8 sQ (lP 0x30410e511a15b1991e92142552932e8 tD (lP 0x30410e510e14f18d1e72142552932e8 sN (lP 0x30410e510e14f18d1e72142552932e8 tu (lP iv sL (lP 0x30410e51261541c52062552932e8 sO (lP iv sM (lP iv tp (lP 0x30410e51261541c52062552932e8 tv (lP iv tq (lP 0x2006109f0ea1261551c52062532942e730b34938a3e8 CH (lP 0xb04908a0ea1261611c504609f0202e53143553933e8 Bb (lP 0xdf1201611841c52062682aa2d53073483893e542646748a4cb FV g6)))))))))))))))
lemma ON:O b6 (N 4027) 14 (N 4027):=lR 4027 24702186967 1078740354 11 0x130490840a110e15719204325f28d2e329410a3853d540f1a0010286 HT
lemma OO:O b6 (N 4029) 14 (N 4029):=lR 4029 59056029175 1073759618 11 0xa0470860e41080890541110900212922d330f34c30b0a310d10e11f060 Ic
lemma OP:O b6 (N 4030) 14 (N 4030):=lR 4030 24702186967 1078740354 11 0x1404508a0df04f1551921c320822028d2e32933440493d740e1a1290 HS
lemma OQ:O b6 (N 4031) 14 (N 4031):=x6b 4031 6 14 lz (fun w:Nat=>if w=ju then 139620524162 else if w=ja then 279241048324 else if w=jD then 558482096648 else if w=jH then kI else if w=gg then gD else w) (v7b (L:=[(419833081863,413390618626,8),(2582349089088,2200096997632,7),(1326071152659,1100585369602,7),(767909953547,559469821954,8),(481036337607,kz,7),(488552529927,275951648770,7),(481038172608,343598170496,7),(488552558592,138512711680,7),(481036366279,206158446978,8),(0xf00f3c03cf,120324482,10)]) (by decide +kernel) (lP 0x604508409f06002118f1ce20d2672a6 pG (lP 0x2406109f0cc12516a1861e7205 nZ (lP 0x604509f0e00440231a91e6225 nZ (lP 0xb0470a80c311a1600621e621925f01c2e5 sG (lP 0x60440850650a60271831c1202 og (lP 0x604508409f0600211a71e6225 nZ (lP 0x150540930e51261671861c5204 oi (lP 0x2006109f0ce10f14d1a61e7225 nZ (lP 0xb0430470e610e14f0491c104524d1e72e5 s3 (lP 0x1304408904e1261551921c324d2962dc26705a3a83e541919b0104c1 EV g6)))))))))))
lemma OR:O b6 (N 4063) 14 (N 4063):=x6b 4063 6 14 lA (fun w:Nat=>if w=63 then jS else if w=4032 then ko else if w=kk then kN else if w=jC then 1099528142848 else if w=jo then 2200080220160 else w) (v7b (L:=[(694710988807,688268525570,8),(2552435311168,2483581616128,7),(2586241403392,284004712448,7),(2408453242883,207282503682,7),(2420448952334,2413872283650,8),(1308892069891,207232958466,7),(759135481859,550829555714,7),(761282973701,138512711680,7),(487478788486,kz,7),(488552530375,344671125890,8),(0xf5c00175d7,1073759618,10)]) (by decide +kernel) (lP 0x20050880ce00d16018f09f2212682a6 pG (lP 0x1905c0aa0df10a1671841e2225 od (lP 0xa04c0a70dc11e16a1a21e4225 nZ (lP 0xa60d911a16a19f1e0225 oi (lP 0x1c0460870c50ea05a09b1e62222602a12e5 th (lP 0xa60d311416919f1e0225 oi (lP 0x40450a800d04e16619f1e0225 nZ (lP 0x660820cd10f16819f1e1225 nZ (lP 0x210440850650a71661a01c1202 og (lP 0x50460870e701f0660811c22032602a12e5 s8 (lP 0x60480870e11090270810431022662842e830b34d38c3df40e4604a34e5 EM g6))))))))))))
lemma OT:O b6 (N 4079) 14 (N 4079):=x6b 4079 6 14 lB (fun w:Nat=>if w=63 then jS else if w=4032 then ko else if w=kk then kN else if w=jC then 1099528142848 else if w=iN then iU else w) (v7b (L:=[(3378162171904,2276368842752,7),(2578607769664,2475528552448,7),(2586241403392,284004712448,7),(2580788807872,2200684200064,8),(2418267914252,146095996928,7),(756031713287,549873270786,8),(481120223557,412400746752,7),(3930099597312,1176890261504,8),(3515601125386,77345587202,8),(3535235186716,3513625083904,9),(2958209069059,619599364098,8),(2685512188229,207316058368,8),(2686602707334,2267843395970,8),(2694236341069,490783899904,9),(2725861395114,2551780999298,9),(0xf0070071c7,117457282,9)]) (by decide +kernel) (lP 0x200620aa0d411616919a1dc225 oi (lP 0x1f0640aa0d910c1671841de225 od (lP 0xc04a0a70e412216a19e1dc225 nZ (lP 0x2005f0a40ea1271651861c521a25929e2c7 sX (lP 0x260610810c212216a19b1dc225 nZ (lP 0x70450860e804f08d00e1e621a25b2992e5 sX (lP 0x505b0840a70251661821d9201 od (lP 0x1506108f0db1161621901dc22926a2a82e5 s9 (lP 0x140430600c71161620da1dc22926a2a62e5 s3 (lP 0x1705508a0cb1091611a21ea1230960e92e631d35b39c3e5 Cw (lP 0x200609f0d910e00d1a01da2282662aa2e5 tg (lP 0x610850d909f1661821db2062672aa2e5 tg (lP 0x200430470da12116a05b1c22062672a62e5 th (lP 0x20210860ca11909f1811db2050c92a22dc3273663aa3e5 Cu (lP 0x2004305e0cb12414715c1c22220da2c632a3673a63e5 Cs (lP 0xa0460820db11a0a81891c51811a62a72d930b3473833e5 yW g6)))))))))))))))))
lemma OU:O b6 (N 4087) 14 (N 4087):=x6b 4087 6 14 lC (fun w:Nat=>if w=63 then jS else if w=4032 then ko else if w=kk then kN else if w=jo then js else if w=iN then iU else w) (v7b (L:=[(2580210780352,275960823936,8),(2425587761171,2200101978114,8),(1443194208576,343681532160,7),(893354795392,618475831680,7),(481037648197,137439215872,7),(481040794705,412321317888,7),(3097746493760,344671404288,8),(2958159523843,619549818882,8),(2700465669331,1078723714,9),(2720871745958,2542629552514,9),(0xf000186186,68720017794,8),(kO,206162904320,9),(kO,0xf000444500,9),(kO,481040811264,9)]) (by decide +kernel) (lP 0x2406a0a50e711f1601811c22132542982c3 sX (lP 0x60450a30ea04702005f1e62142532972e5 sX (lP 0x130650a70d911b1691811d5202 oi (lP 0xe04f0a80d51251671941c4205 oi (lP 0x660820d31251671841d5205 nZ (lP 0x50570a70cb0041661821d3225 od (lP 0x2104d09f0d312714f1811d52052682aa2e5 s9 (lP 0x200609f0d310e00d1a01d42282662aa2e5 tg (lP 0x70430600d410b15f0051c12132631c92d732736a3a63e5 zD (lP 0x2a04908b0e712014a1a11c10431640662c23143583953e5 Cr (lP 0x150430470d412714f04e1c12052682a62e5 s3 (lP 0x50680890d71661861d308a0912822d530736738b3e5 Cl (lP 0xa05508b0e71091571821e81030111012e63063533873e5 Cw (lP 0x60510870e70150821e62032572812e830a35338b3e5 Ct g6)))))))))))))))
lemma OV:O b6 (N 4091) 14 (N 4091):=x6b 4091 6 14 lD (fun w:Nat=>if w=63 then jS else if w=4032 then ko else if w=jC then jQ else if w=jo then js else if w=iN then iU else w) (v7b (L:=[(2343978430471,2337535967234,8),(2820720570368,69794004992,7),(2825016602624,619549835264,8),(2410550415365,138512711680,7),(2411624161286,2199023271938,7),(755915042819,68720263170,7),(755916107783,618476093442,8),(481036412050,68719477890,7),(3097746493760,825707741440,8),(3132114753856,275960316160,9),(0xf000596596,549760550274,9),(0xf0005d75d7,4998530,10)]) (by decide +kernel) (lP 0x404708108f11f14d0611e020e2662aa pG (lP 0x130540a80df12016a18d1ce225 og (lP 0x150530940e812115f1a01ea20f24d28e2e5 s8 (lP 0x20260810e111f16a18f1cd225 nZ (lP 0x210450840aa06016618f1ce225 nZ (lP 0x50440a805301416618e1cd225 og (lP 0x70460850e80930540151e620f24e28d2e5 s8 (lP 0x110440a704b16618e1c1225 og (lP 0x150680a10cf11315f1861cd2022672aa2e5 sG (lP 0x210580aa0e71151531821e820125f2a42c330e31238d3e5 zL (lP 0x1504a0890e810b1671971c60850540872e631138d3e5 zM (lP 0xe04c08b0e810d1571891c71c62670880651130113903a60120151044c2 EN g6)))))))))))))
lemma OW:O b6 (N 4093) 14 (N 4093):=x6b 4093 6 14 lE (fun w:Nat=>if w=63 then jS else if w=kk then kl else if w=jC then jQ else if w=jo then js else if w=iN then iU else w) (v7b (L:=[(3411965643328,1178448429056,8),(2820720558272,2268817260672,7),(2857236695360,2818580939008,8),(1718072115520,618559439104,7),(1718140273216,68738613248,7),(481036412050,412316861570,7),(481036428694,137438971266,8),(481036428694,274877924738,8),(2686502068614,2199023272322,8),(0xf000596596,4736386,9),(0xf000596596,549760550274,9)]) (by decide +kernel) (lP 0x1905c09e0e911f1621891ea1a42a52cb s3 (lP 0x2005f0aa0d4113168188225 oi (lP 0x150530980e812115f18a1ea1a42a52cb th (lP 0x150530a80db1191691881a5207 oi (lP 0x130560a80d911c1691ca225 og (lP 0x110410a60ce10216718b1c7225 od (lP 0xf0810e610314e1911ca1e72e5 sX (lP 0xe0450860e704709104f1c91ca1e62e5 sX (lP 0x200430470ea12114f04e1c42082672a62e5 sA (lP 0x140430470d710b1660671c420825110c1153283423863e5 zD (lP 0x140430470d710b1660671c420825110c1153283423863e5 zX g6))))))))))))
lemma OX:O b6 (N 4094) 14 (N 4094):=x6b 4094 6 14 lF (fun w:Nat=>if w=4032 then kL else if w=kk then kl else if w=jC then jQ else if w=jo then js else if w=iN then iU else w) (v7b (L:=[(2481417383943,2474974920706,8),(3381431107597,1177978667008,8),(2835756613649,69797675008,7),(2820720558083,2268817260546,7),(2545841876995,275951648770,7),(2549063114758,2199023271938,7),(1718208430093,618561536000,8),(481036420372,68719494400,7),(3516689023691,1246664589442,9),(3551585635051,147689832578,10),(1993103433742,1649370742786,9),(kO,755918718208,9),(4199523577863,550947799042,10),(3254517593559,1078740354,11)]) (by decide +kernel) (lP 0x60430490cd11f00e18f1e10602672aa pG (lP 0x905c08b0ca11f1621a11ea0190e909b2e5 s3 (lP 0x70570a80df10816a013123225 og (lP 0x80470aa0d411316805f020225 oi (lP 0x80470a70e011f16a04d00e225 nZ (lP 0x200470880ce10f1670610aa225 nZ (lP 0x905508a0cb11915b19c1e90130960e82e5 s3 (lP 0x2504b0870cf1081670a6111201 og (lP 0xe04d09c0cf12615f1861c52202472a22ea05901a0e93e5 zR (lP 0x110500a90d21261531821c121e2432a02c43223643aa1991dc2df15a4e5 EO (lP 0x1404d08e0cf11a15b19c1e92162682a52e70550890ca3cb zN (lP 0xf05708d0e810e1531e62052512862e708b2150093e5 Bg (lP 0xa04508f0e005a16a1991e121f0252952db30834334d3e84294674864c1 EP (lP 0xe11041651851c62072632882df30934a38b3e740c46048d4ce50f5665905e862a JT g6)))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma OY:O b6 (N 4095) 14 (N 4095):=x6b 4095 13 14 lG (fun w:Nat=>if w=63 then jS else if w=4032 then ko else if w=kk then kN else if w=jC then 1099528142848 else if w=jo then 2200080220160 else if w=km then 8797183807553 else if w=ju then 17594367615106 else if w=ja then 35188735230212 else if w=jD then 70377470460424 else if w=jH then 0x800410410410 else if w=gg then 281509881841696 else if w=iN then 4465692246016 else w) (v7b (L:=[(367281594957824,351853938212864,7),(334938729766950,282162171494402,7),(326692402102309,45217424343040,7),(326280075696448,281749854634240,7),(309512532537344,9345858011136,7),(304669956505600,22058960945152,6),(303845313874048,285873023221888,6),(299823077138466,282024732524546,6),(299548199094434,281612415664258,6),(0xce0659000000,0xc00251000000,7),(0xc43600000018,0x802200000000,6),(0xa94000540540,43980469568768,7),(0xa86000000555,44392781972736,7),(0xa49500014000,0x840000004000,6),(0x90b000012012,0x808000000002,6),(0x8a6011000451,0x886011000400,7),(0x8a5011000440,9139975619584,6),(0x714000380380,0x600000280180,7),(0x6c234000000d,70515846807552,7),(0x6c234000000d,48525614252032,7),(0x65230030000c,36292475748352,7),(0x62500c000300,72567834542336,6),(97169340105419,70643622084738,7),(93537947877376,17669498077184,6),(89404041855616,343600005248,6),(88716844507146,70918499991554,6),(86046599545408,81648418816000,7),(83916144771648,9149354082304,6),(66115652812807,57313117339650,7),(62259845951495,27075473850370,7),(62259845951495,9483287805954,7),(61984968016327,44392781971842,7),(57868241887238,57174604660738,7),(57868241887238,57312043614210,7),(57868241887238,57724360474626,7),(57799522410496,21990232571904,6),(57387205525510,39582418599938,6),(56624951091200,1649368645632,7),(54082229764102,36283884240898,6),(53738630832518,687194784130,7),(53669911355776,17660905537920,6),(53532472401926,18210661351426,6),(53257594470790,kz,6),(53257594470790,35253091565954,6),(49552112746496,36353677197312,6),(49071075119109,44118977822720,7),(47347804667904,1168315252736,6),(45492294910277,44392782233856,7),(45286136479749,35321811304448,6),(45286136479749,36421322932224,6),(44873818329408,9139690422528,6),(44461501448517,9208409882880,6),(44461501448517,44392781971712,6),(44461501448517,8933531975936,6),(33126059343875,4536609538050,7),(32163937124544,4673998946432,7),(31957778694144,17661980049408,6),(31408022106112,22541062111232,6),(31408022106112,18143015600128,6),(28106266783744,18210662121472,6),(27693949911043,206159216642,6),(27350351753411,27075473834114,7),(27144193323011,26938034880514,6),(kr,8933531975810,6),(kr,9070970929282,6),(kr,9002251452546,6),(kr,9139690406018,6),(440285687450802,422212465067138,7),(335557214863398,316659357712386,7),(335144888199552,299067162771840,7),(0xc33018600018,2336736935936,7),(0xb13000580016,0xa00000480002,7),(0xa17000500514,1236954776832,7),(0x9870000004d3,0x880000000482,7),(0x897000440451,412321317888,7),(0x70b00000e00e,0x700000004002,7),(0x6e134d000000,77044280983552,7),(0x6b100d340000,3367340605440,7),(0x6a900d00d000,79164921102336,7),(0x63500c300300,3298604089600,7),(0x5c32c000000b,26397942743042,7),(0x5c32c000000b,87970593898498,7),(94775063609354,90237296443394,7),(94775063609354,6605693255682,7),(86390196965376,2758459523072,7),(82807122821696,2473920299008,7),(67146446798848,40751724232704,7),(63290639937536,52776558936064,7),(58624157680000,5497558663552,7),(45973331267904,1374389813504,7),(45561014387013,1511828750592,7),(33194778820611,26458122616834,7),(32507534520320,4948876853248,7),(28381144690880,824634507392,7),(0xd7169a680000,19800108040192,8),(0xd6369a00001a,0x920212000002,8),(0xb17000580596,35184376808834,8),(0x70f00000e38e,70368744194434,8),(0x5b500b2c02c0,274931122304,8),(68795829874688,17593377243136,8),(63153200955847,137439740290,8),(62603443335623,8796093038978,8),(347968586648039,347927784456578,9),(0x73700e38038e,2199126540674,9),(65352341651911,1099629855106,9),(0x7b700f3c03cf,120324482,10)]) (by decide +kernel) (lP 0x1c0620af0de1241711991df22c26a2ab pv (lP 0x120450880ce06d14218f0b122e2682a6 pB (lP 0x20130850d50ac14819816e2312692a6 pC (lP 0xc0520b10ec10f16e1cd2042672a8 py (lP 0xd0530ac0ce11416d1921d82312682a9 pA (lP 0x200540ad0e41181711ab1e9225 nQ (lP 0x240600ab0cc12d1671b11c5225 no (lP 0x120450a80e604e1441b11ed225 no (lP 0x270a60cc12d1411b11c5225 np (lP 0x1c0620af0dd1231701991df22c26a2ab pv (lP 0x220630a60c210116b1b01ef225 no (lP 0x290530ac0f011516e1811d7204267287 pv (lP 0x506e0820e600816c184030201267287 pC (lP 0x230610ab0d110f1681b01ee225 no (lP 0x110450a80ce0441661b01ed225 no (lP 0x505d0a70ec0041661821d922a270281 pE (lP 0x2c04b0a70d911d16a1811f0225 nS (lP 0x1506d0ae0d612916f1942022452a7 pv (lP 0x406208711f16c0af1e122e2662ab pw (lP 0x201f0850c80ac16e1a20e122f26b2a6 pC (lP 0x150560870c812216b0a90e122626e2af pw (lP 0x1c05b0aa0ca1251671af1ee205 np (lP 0x80450af0c20e716d00422c2412a6 py (lP 0x140600ad0d612216f1a91eb225 nM (lP 0x2f04a0a70d41161691ad1c1225 nM (lP 0x100450a804e1661af1ed225 no (lP 0x1905c0aa0df12c1671841e222b2452af pE (lP 0x2705f0ac0ca12216f1811eb225 nQ (lP 0x80850e10ad16e19f02022c26b2a6 pD (lP 0x50880cd00e16c18f0ad22e2682a6 pD (lP 0x20050880ce00d16d18f0ac22e2682a6 pB (lP 0x50480820ee02d16c1840872012672a6 pE (lP 0x210450840ab06016618f1ce22826e2ad pB (lP 0x260810e112016b18f1ce22826e2ad pD (lP 0xe0470880e012116b04f0a822626d2ae pD (lP 0x200610ab0ce10f1681ad1ee225 no (lP 0x210450840ab0601661ae1ed225 no (lP 0xe04f0a80d411516919a1db22a26d2ae pv (lP 0x150450840a90541661ae1ed225 np (lP 0x260810cf10e1681a720726e2ad pv (lP 0x2804e0ad0e510f16e1a71c1204 nM (lP 0xe04408504f0a81661ad1ee225 nP (lP 0x2e0440850650a71661ad1c1202 nJ (lP 0x250450820e60ae16d1a71c4201 nM (lP 0x150530a90e111f16b1ae1ec225 nQ (lP 0x660820cd10f16819f1e122b26c2ae pB (lP 0x130550a90d911b16a1ac1ee225 nM (lP 0x40690850130a71661811d520226c2ae pD (lP 0x20260810d51131691ae1ec225 no (lP 0x50530840a90151661ae1ec225 nt (lP 0x2c0650a70cd10f1681811ee202 nQ (lP 0x406508502c0a71661811ee202 nt (lP 0x506e0840a70251661821ec201 nG (lP 0x660820ec1251671841ee205 no (lP 0xa60df12016b1991da22a26c2ad pv (lP 0x130540a70df12016b1811c222926c2ad pv (lP 0x140600ad0d311f16c1a91eb225 nM (lP 0x2005f0ab0ce10d1681ad1ec225 nt (lP 0xe04d0a80e011f16b1ad1ec225 no (lP 0xe0540ad0cd11316c1a81e9225 nQ (lP 0x20a60d41131691ad1ec225 nM (lP 0x20a60ce10d16818822726d2ac pC (lP 0x50ad0cd00e16c1a81e6225 nt (lP 0xa60ec12d1671841c5225 np (lP 0x40450a702c06d1661811c2225 np (lP 0xa60ec12d1671841c5225 nQ (lP 0x40450a702c06d1661811c2225 nQ (lP 0x2d0470a60e70651c32302712812c2 rb (lP 0x180470860e91140850551e623126e2ad2e5 rb (lP 0x280650ad0e710e15218f1c12032712ae2c2 rb (lP 0x1d05c0970c61020f01961ef22a2662a92e5 rb (lP 0x170470860e90940551e623026e2ad2e5 rb (lP 0x170550860f01020a71a91ee2072662832e5 rb (lP 0x60470a60e702d1c323026c2812e5 rb (lP 0x60530970f01020291851ec2272662812e5 rb (lP 0x260810c310f14e1901e822e26d2af2e5 rm (lP 0x1c05909b0ea12215f1a11eb22f26c2ae2e5 rQ (lP 0x130550960e911915b19c1ea22c26e2af2e5 rz (lP 0x1905c09b0ea10d15018f1e822c26f2ae2e5 rb (lP 0x1505b0a90ee11615c1aa1ef2032472a72e5 q5 (lP 0x60450a20c705f0200eb1e622d26c2af2e5 q5 (lP 0x704509f0c60620eb0201e622d26f2ac2e5 q5 (lP 0x1a0430600c711c1620ed1ef22a26b2a62e5 rO (lP 0x2004305a0c712215c0ed1ef22b26a2a62e5 q5 (lP 0x1904d09f0ec11c1501a21ef22a2682ab2e5 rb (lP 0x190560930ec11c1671821ef22a2462a92e5 rb (lP 0x150530940e912115f1a01eb22e26c2ad2e5 rP (lP 0x150540930e910f14e18d1e822e26d2ac2e5 q5 (lP 0x140600ae0ed1151611a91c320726b2a72e5 rb (lP 0x1506908f0ee11314d1861ec2022672a82e5 q5 (lP 0x30530070ec1271551ee2052692a62e5 rm (lP 0x200609f0ec11a0191a01ed22a2662ab2e5 rz (lP 0x1f04d0930ec12014e1941ed22b2682a92e5 rb (lP 0x2c04e0940ed11314d1851c12272682a92e5 rb (lP 0x1a05c09d0ea1141561971e92202622a32eb32d36f3b03e5 yc (lP 0x1a0430600cb10716311d1f021c2620ed2ef32a36b3a63e5 ye (lP 0x2d0470ee10b1540551c52012571c92f03273693a63e5 xY (lP 0x2f04a0860c212e0a51a81c91c50c12a62ed32734b3873c3 xW (lP 0x290560990e71141531821c121a24329c2ea32d36c3af3e5 xY (lP 0x1a0680a00ed11916a19f1ec21b26b2a12ee30634238a3e5 xX (lP 0x20e61271541861c52072532952e932d36c3ae3e5 xX (lP 0x200a0860ec12e0a71811c91c51a82a62ed30334b3873e5 xW (lP 0xc04b08d0e112714e1821c120326b19f1c42241603a63ed42c46e4b14e5 ED (lP 0x1a04408904e12d15b1951c324d29c2d626e0653af3ea4294674a64c2 DU (lP 0xe04408905a12d15518d1c326e2a62d919b0253ac3e942a46748b4c1 DV (lP 0x1271691851c62072482aa2ec32f35a39b3dc4254664894ca50b54c5ad5ee60d Jp g6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:p8 b6 e9 gh ea 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dY:(k8 ea 0 0 14 [] b6 (i4 b6 e9 [] d5)).all (fun s=>fF.any (fun m=>s.ws.map H.tt==N m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:Ac b6 14:=by exact eB fJ Pa dY (J NH (J NI (J NJ (J NK (J NL (J NM (J NN (J NO (J NP (J NQ (J NR (J NS (J NT (J NU (J NV (J NW (J NX (J NY (J NZ (J N1 (J N3 (J N5 (J N6 (J N7 (J N8 (J OA (J OB (J OC (J OD (J OE (J OF (J OG (J OH (J OI (J OJ (J OK (J OL (J OM (J ON (J OO (J OP (J OQ (J OR (J OT (J OU (J OV (J OW (J OX (J OY g6)))))))))))))))))))))))))))))))))))))))))))))))))
lemma Pg:D6≠0/\D6≠b6:=by decide +kernel
lemma dD:u9 (Qi.map (fun p=>(D6:ℕ).testBit (6*p.1.val+p.2.val)))=D6:=by decide +kernel
lemma eQ:j4 Ag b6=b6:=by decide +kernel
lemma dW:j4 Ag D6=e9&&&b6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:(P8 b6).image (j4 Ag)=P8 b6:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Gp g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(10601907586:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
 have moved:=Oa Ag b6 D6 14 1 (P8 b6) hb
 rw [eQ,dW,dV] at moved
 exact eE moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aI (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hs:C.size ≤ 14)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (10601907586:ℕ).testBit (6*u.val+v.val)) C):False:=by
 exact PEqualNP.Outside.L_meta_147756_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn hs hr
end
end PEqualNP.Outside.L_meta_147756_aux
open PEqualNP.Outside.L_meta_147756_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147756 : (
  ¬ ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10601907586 (6 * i.val + j.val)) C))
  ) := by
  rintro ⟨C, hb, hrb, hn, hs, hr⟩
  exact aI C hb hrb hn hs hr
