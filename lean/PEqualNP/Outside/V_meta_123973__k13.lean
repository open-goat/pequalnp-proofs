import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123973__k13_aux
open Nat renaming land → band
open Nat renaming lor → bor
open Nat renaming beq → eqNat
open Nat renaming ble → leNat
open Nat renaming xor → bitXor
open Bool renaming rec → brec
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@Nat.eq_of_beq_eq_true
abbrev A3:=@Nat.testBit_and
abbrev A4:=@Finset.mem_insert
abbrev A5:=@Or.inl
abbrev A6:=@Or.inr
abbrev A7:=@Nat.eq_of_testBit_eq
abbrev A8:=@Bool.cond_true
abbrev A9:=@Bool.and_eq_true
abbrev B1:=@Bool.cond_false
abbrev B2:=@List.mem_cons
abbrev B3:=@Finset.insert_eq_of_mem
abbrev B4:=@Nat.testBit_xor
abbrev B5:=@List.map_cons
abbrev B6:=@Bool.eq_false_iff
abbrev B7:=@List.mem_filter
abbrev B8:=@List.pairwise_cons
abbrev B9:=@List.nodup_cons
abbrev C0:=@List.mem_append
abbrev C1:=@Nat.ble_eq_true_of_le
abbrev C2:=@Finset.card_insert_le
abbrev C3:=@Ne.symm
abbrev C4:=@List.mem_map_of_mem
abbrev C5:=@List.filter_cons
abbrev C6:=@List.all_eq_true
abbrev C7:=@Finset.filter_insert
abbrev C8:=@Nat.le_of_ble_eq_true
abbrev C9:=@Nat.testBit_shiftRight
abbrev D0:=@List.mem_map
abbrev D1:=@Nat.testBit_or
abbrev D2:=@Set.mem_insert_iff
abbrev D3:=@List.pairwise_map
abbrev D4:=@List.flatMap_cons
abbrev D5:=@List.mem_cons_of_mem
abbrev D6:=@Bool.not_eq_false
abbrev D7:=@List.mem_singleton
abbrev D8:=@Nat.exists_testBit_of_ne_zero
abbrev D9:=@Nat.and_assoc
abbrev E0:=@Finset.insert_erase
abbrev E1:=@Bool.not_eq_true'
abbrev E2:=@List.filter_sublist
abbrev E3:=@Bool.or_eq_true
abbrev E4:=@ite_eq_left
abbrev E5:=@Finset.insert_comm
abbrev E6:=@List.mem_of_mem_filter
abbrev E7:=@Bool.false_eq_true
abbrev E8:=@Nat.beq_refl
abbrev E9:=@List.mem_toFinset
abbrev F1:=@Finset.coe_insert
abbrev F2:=@Nat.and_comm
abbrev F3:=@Nat.zero_testBit
abbrev F4:=@ite_eq_right
abbrev F5:=@decide_eq_true_eq
abbrev F6:=@List.length_map
abbrev F7:=@Set.insert_subset_insert
abbrev F8:=@Finset.mem_coe
abbrev F9:=@List.mem_append_left
abbrev G0:=@Finset.card_le_card
abbrev G1:=@Set.subset_union_right
abbrev G2:=@List.length_cons
abbrev G3:=@List.mem_cons_self
abbrev G4:=@Nat.and_self
abbrev G5:=@not_false_eq_true
abbrev G6:=@Bool.and_true
abbrev G7:=@Finset.mem_erase
abbrev G8:=@Nat.beq_eq
abbrev G9:=@Nat.eq_zero_or_pos
abbrev H0:=@Nat.and_right_comm
abbrev H1:=@false_or
abbrev H2:=@Set.mem_singleton_iff
abbrev H3:=@List.mem_append_right
abbrev H4:=@List.append_assoc
abbrev H5:=@Nat.testBit_two_pow_mul_add
abbrev H6:=@Finset.filter_subset_filter
abbrev H7:=@List.mem_range
abbrev H8:=@Finset.subset_insert
abbrev H9:=@Bool.true_and
abbrev J0:=@subset_rfl
abbrev J1:=@Nat.testBit_mod_two_pow
abbrev J2:=@Finset.ext
abbrev J3:=@List.any_eq_true
abbrev J4:=@Bool.not_true
abbrev J5:=@List.map_append
abbrev J6:=@List.toFinset_card_of_nodup
abbrev J7:=@List.ne_nil_of_mem
abbrev J8:=@Set.subset_insert
abbrev J9:=@List.nodup_append
abbrev K0:=@ite_false
abbrev K1:=@Bool.not_eq_true
abbrev K2:=@Nat.testBit_div_two_pow
abbrev K3:=@Nat.testBit_lt_two_pow
abbrev K4:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma g5 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,F2,Nat.or_comm]
lemma b6 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma bd (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[F2]
def Z0 : ℕ->ℕ:=λ_=>0
lemma ld (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (F7 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (F7 hs))
lemma Sol.rel {R':ℕ->ℕ}{m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S)(e:∀ d a b,Al R d a b->Al R' d a b):Sol R' m T q S:=by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (e _ _ _ ha) ih
inductive Steps (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T∈S->Steps m T 0 0 S
 | un {q u S a}:a∈S->Steps m T q u (insert (a^^^m) S)->Steps m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S->b∈S->Steps m T q u (insert (op d a b) S)->Steps m T (q+1) u S
lemma Steps.widen {m T q u S}(h:Steps m T q u S) : ∀ {S'},S⊆S'->Steps m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (F7 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (F7 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (ld _ _ _) ih
def a0 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma a0.mono {m T k t:ℕ}{S S':Set ℕ}(h:a0 m T k t S')(d:S⊆S'):a0 m T k t S :=
 λ q u hu hq hqt st=>h q u hu hq hqt (st.widen d)
inductive Live (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) ->
   Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b->Live R m T k t (insert (op d a b) U) ->
   Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>refine .un (a:=a) (by simp) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ld _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
lemma Live.steps {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):Steps m T k t (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>refine .un (a:=a) (by simp) (ih.widen ?_);intro x hx;simp at hx⊢;grind
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_);intro x hx;simp at hx⊢;grind
lemma Sol.live {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∃ k≤ q,∃ t,∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live R m T k t S0:=by
 induction h with
 | @done q S h=>exact⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[E0 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[bd] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[E0 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma r5 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma b5 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f j
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,E5 _ _ _,by rw[g5],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (H8 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a0 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (b5 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A6 (A5 h')
 · exact A6 (A6 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (b5 _ _ (by simpa using ha)) (b5 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A6 (A5 h')
 · exact A6 (A6 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a0 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a0 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b5 _ _ (by simp[h]));have h1:=C2 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b5 _ _ (by simp[h]));have h1:=C2 a (insert b U);have h2:=C2 b U;rw[A1 hf] at ih;omega
def jr (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma jt {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (jr a n X) (jr a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[jr]<;>grind
lemma js {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(j:b≠n)(k:c≠n)(t:op d b c≠n):Bi R d b c (jr a n X) (jr a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[jr]<;>grind
lemma cn {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (jr a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[E0 h]⟩
lemma mf {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):jr a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[jr,hn.2]
lemma fm {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A6 (hn.resolve_left (C3 d))
lemma eh {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A6 h
lemma ji {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A5 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (b5 _ _ (by simpa using h));have f:=hu.min hl hm;have q6:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q7:2≤ (insert (a^^^m) U).card:=by have h1:=C2 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have j:a^^^m∈S1:=by rw[<-hS1];simp
  have h5:=mf hu hn
  have q2:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have n:=h2.sub.2;rw[q6] at n;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (b5 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=n hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A6 (b5 _ _ (by simp))
     · exact A5 rfl
     · exact A6 (b5 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (b5 _ _ (by rw[e];simpa using j))
  rcases ih k (by omega) t S1 f q7 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A6 (A5 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A6 (A5 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (b5 _ _ (by rw[e];simpa using j));refine A5 ⟨k0+1,d,x,y,jr a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h5];exact js hb hx hy hg
    · exact(cn (eh hb j hx hy)).live hl2
  · have v:=hb.live hl2;obtain⟨n1,n2⟩:=q2 h1 v rfl rfl;have h0:=h1.min v f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A6 (A6 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have z:=fm h1 j n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h0.2 (b5 _ _ (by rw[e];simpa using z));refine A6 (A5 ⟨k0+1,t0+1,c,d,y,jr a (a^^^m) S2,jr a (a^^^m) S3,rfl,rfl,?_,js hb n2 hy hg,?_⟩)
    · rw[<-h5];exact jt h1 n1 n2
    · exact(cn (eh hb z n2 hy)).live hl2
  · have v:=hb.live hl2;have q3:=h2.live v;obtain⟨n1,n2⟩:=q2 h1 q3 rfl rfl;have h0:=h1.min q3 f.2;have z:=fm h1 j n1;have a1:=h2.min v h0.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have n:=h2.sub.2;rw[q6] at n;obtain⟨q8,q1⟩:=h1.sub
     have q4:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q8
      simp at this⊢;exact A6 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (b5 _ _ (by simp)) (.un (a:=c) (A6 (b5 _ _ (by simpa using q4))) (v.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=n hx;simp at this
      rcases this with h|h
      · exact A5 h
      · have:=q1 h;simp at this;exact A6 this
     rcases h3 with rfl|rfl|h3
     · exact A6 (A6 (b5 _ _ (by simp)))
     · exact A5 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A6 (A5 rfl)
       · exact A6 (A6 (b5 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh v h0.2 (b5 _ _ (by rw[e];simpa using z));have q5:=fm h2 z n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 a1.2 (b5 _ _ (by rw[e];simpa using q5))
    refine A6 (A6 ⟨k0+1,t0+1,c,c',d,jr a (a^^^m) S2,jr a (a^^^m) S3,jr a (a^^^m) S4,rfl,rfl,?_,hne,
     jt h2 n3 n4,js hb n2 n4 hg,?_⟩)
    · rw[<-h5];exact jt h1 n1 n2
    · exact(cn (eh hb q5 n2 n4)).live hl2
lemma u8 (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A7;intro i
 cases d<;>simp[b6]<;>grind
lemma t5 {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A7;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev l8 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma l9 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A5 ⟨x,by simpa using h,rfl⟩
lemma jw {n x:ℕ}{S:Set ℕ}(h:l8 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma dz {m n a:ℕ}(hn:n&&&m=n):l8 n (a^^^m) ↔ l8 n a:=by
 unfold l8;rw[t5 hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma jp {n a b:ℕ}(d:J)(e:l8 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[u8]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A7;intro i;simp[op]
 · right;left;apply A7;intro i;simp[op]
lemma kq {n a b:ℕ}(d:J)(e:l8 n a)(hb:l8 n b):l8 n (op d a b):=by
 rcases jp (b:=b) d e with h|h|h
 · exact A5 h
 · exact A6 h
 · unfold l8 at hb⊢;rw[h];exact hb
lemma ck {n a b:ℕ}{S:I ℕ}(d:J)(h:l8 n a∨l8 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases jp (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact l9 hb
 · rw[g5]
   rcases jp (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact l9 f
lemma j9 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (l9 h')
 · exact d (A6 hx)
inductive SolB (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {q u:ℕ} {S:Set ℕ}:T∈S->SolB m T q u S
 | un {q u:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->SolB m T q u (insert (a^^^m) S)->SolB m T (q+1) (u+1) S
 | bi {q u:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S ->
   SolB m T q u (insert (op d a b) S)->SolB m T (q+1) u S
lemma SolB.mono {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∀ {q' u':ℕ} {S':Set ℕ},q≤ q'->u≤ u'->S⊆S'->SolB m T q' u' S':=by
 induction h with
 | done h=>intro q' u' S' _ _ hs;exact .done (hs h)
 | un h _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;obtain⟨v,rfl⟩:∃ v,u'=v+1:=⟨u' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (by omega) (F7 hs))
 | bi h1 h2 _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) (ih (by omega) hu (F7 hs))
lemma Steps.solB {m T q u S}(h:Steps m T q u S):SolB m T q u S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb ih
lemma SolB.live {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∃ k≤ q,∃ t≤ u,∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T k t S0:=by
 induction h with
 | @done q u S h=>exact⟨0,by omega,0,by omega,{T},by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[E0 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[bd] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (ld _ _ _) (by rwa[E0 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (ld _ _ _) ih
lemma Live.t_le {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):t≤ k:=by induction h<;>omega
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (l9 ha) (e.mono le_rfl le_rfl (j9 d ?_ (J8 _ _)));rw[t5 hn];exact A5 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (l9 ha) (l9 hb) (f.mono le_rfl le_rfl (j9 e ?_ (J8 _ _)));rw[u8];exact A5 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:l8 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (j9 h.sub.2 (jw ((dz hn).2 d)) J0)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:l8 n a∨l8 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (j9 h.sub.2.2 (ck d e h.sub.1 h.sub.2.1) J0)
lemma Min.const (j:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (l8 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (l9 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (l8 n)).card≤ ((insert (a^^^m) U).filter (l8 n)).card :=G0 (H6 _ (H8 _ _))
  by_cases hc:l8 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[C7,E4 hc];have:=C2 a (U.filter (l8 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[C7,F4 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b5 _ _ (by simp[h]))
  have h1:(U.filter (l8 n)).card≤ ((insert (op d a b) U).filter (l8 n)).card :=G0 (H6 _ (H8 _ _))
  have ca:=C2 a (U.filter (l8 n));have cb:=C2 b (U.filter (l8 n))
  by_cases f:l8 n a
  · refine⟨q,?_,hu.kill (A5 f) hs⟩;rw[C7,E4 f,C7]
    by_cases e:l8 n b
    · rw[E4 e];rw[C7,E4 (kq d f e),A1 (by simp[hf])] at hq;have:=C2 a (insert b (U.filter (l8 n)));omega
    · rw[F4 e];omega
  · rw[C7,F4 f,C7]
    by_cases e:l8 n b
    · refine⟨q,?_,hu.kill (A6 e) hs⟩;rw[E4 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[F4 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (l9 ha) (e.widen (j9 d ?_ (J8 _ _)));rw[t5 hn];exact A5 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (l9 ha) (l9 hb) (f.widen (j9 e ?_ (J8 _ _)));rw[u8];exact A5 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:l8 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (j9 h.sub.2 (jw ((dz hn).2 d)) J0)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:l8 n a∨l8 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (j9 h.sub.2.2 (ck d e h.sub.1 h.sub.2.1) J0)
lemma Min.projectCount (j:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (l8 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (l9 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b5 _ _ (by simp[h]))
  have h1:(U.filter (l8 n)).card≤ ((insert (a^^^m) U).filter (l8 n)).card :=G0 (H6 _ (H8 _ _))
  by_cases hc:l8 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[C7,E4 ((dz hn).2 hc),A1 (by simp[hf])] at hq;rw[C7,E4 hc];have:=C2 a (U.filter (l8 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[C7,F4 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b5 _ _ (by simp[h]))
  have h1:(U.filter (l8 n)).card≤ ((insert (op d a b) U).filter (l8 n)).card :=G0 (H6 _ (H8 _ _))
  have ca:=C2 a (U.filter (l8 n));have cb:=C2 b (U.filter (l8 n))
  by_cases f:l8 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A5 f) hs⟩;rw[C7,E4 f,C7]
    by_cases e:l8 n b
    · rw[E4 e];rw[C7,E4 (kq d f e),A1 (by simp[hf])] at hq;have:=C2 a (insert b (U.filter (l8 n)));omega
    · rw[F4 e];omega
  · rw[C7,F4 f,C7]
    by_cases e:l8 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A6 e) hs⟩;rw[E4 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[F4 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(j:T≠0)(v:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ l8 m x:=by intro x hx hc;have:0< (S.filter (l8 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A5 (by simp)),λ h1=>d m h1 (A6 (by simp))⟩
def a8 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,a8 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[a8,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:a8 N true w i=true:=by revert hs;cases pos' t<;>simp[a8]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[a8,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:a8 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold a8;simp only[b6]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := a8 N e a i=true∧∀ c∈S,c≠a->a8 N e c i=false
lemma n0 {N w i:ℕ}(e:J)(h:a8 N e w i=true):a8 N true w i=true:=by revert h;cases e<;>simp[a8]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma jy {a b k t c i:ℕ}{d e:J}{U:I ℕ}(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(j:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=z.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:a8 N e w i=true:=by
  rcases v with rfl|rfl
  · exact n0 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E4 f]
   have hU:∀ x∈U,a8 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [n hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F4 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C3 f.1);have h2:=h.2 b (by simp) (C3 f.2);revert h1 h2;unfold a8;simp only[b6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma r3 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(j:a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:a8 N true (a^^^m) i=a8 N true a i:=by simp[a8,f.1,f.2.1]
 by_cases d:c=a
 · rw[E4 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>j (e ▸ hx.resolve_left hne))
 · rw[F4 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C3 d)
   · exact h.2 x (by simp[hx]) hne
lemma c5 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A4] at d⊢;grind
lemma z5 {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A4] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma w8 {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(j:Al R d a b)(v:Live R m T k t (insert (op d a b) U))(z:a0 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(n:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,j⟩;have hf:op d a b∉U:=λ h=>hu.fresh v z (b5 _ _ (by simp[h]));have e:=hu.min v z;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C2 a (insert b U);have h2:=C2 b U;have ha:a∉insert b U:=λ h=>by rw[B3 h] at n;omega
 have hb:b∉U:=λ h=>by rw[B3 h] at n h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma ct {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:a0 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(j:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (b5 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C2 a U;have ha:a∉U:=λ h=>by rw[B3 h] at j;omega
 exact⟨ha,hf,by omega,d⟩
lemma tw {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:a0 m T k 0 (C m (S:Set ℕ)))(n:S.card=k+1){z i2 j1 j2:ℕ}(h1:Lg N m T z)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit z=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a z->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=w8 hxy hal f hm (by simpa using n)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi n h=>jy (A6 (by simp[pos'])) f hx hy hi n h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E4 e.1] at v1 v3;rw[E4 e.2] at v2 v4
    have v:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g5 _ _ _
     · exact absurd rfl hab
    rw[v] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold a8;simp only[b6]
    cases d<;>simp<;>grind
  · refine ih j.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact c5 ha
    · exact c5 hb
    · exact z5 hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma ap {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=ct f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (r3 v hx ha u1) (r3 z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=w8 hxy hal f hm (by omega);have v1:=jy (A5 rfl) f hx hy v ha u1;have v2:=jy (A5 rfl) f hx hy z ha u2;have:=ih e.2 hc' (c5 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C3 hxy,rfl⟩
     · exact⟨x,by simp,hxy,g5 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold a8;simp only[b6]
    cases d<;>simp<;>grind
  · exact this
lemma px {k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(z:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction v with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U v ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',j⟩:=ct v hm (by omega);refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (r3 z hx ha u1) (r3 h2 hx hb u2) (r3 h3 hx ha u3) (r3 h4 hx hb u4)
  · split_ifs with h<;>simp at ha⊢;grind
  · split_ifs with h<;>simp at hb⊢;grind
  · split_ifs with p q q
    · exact absurd (p.trans q.symm) hab
    · intro e;simp at hb;rw[<-e] at hb;rcases hb with h|h
      · exact q (by rw[<-e,h])
      · exact hg h
    · intro e;simp at ha;rw[e] at ha;rcases ha with h|h
      · exact p (by rw[e,h])
      · exact hg h
    · exact hab
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r1 x (by simp),z.1,h2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),h3.2.1,h4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal v ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=w8 hxy hal v hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>jy (A5 rfl) v hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr z ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E4 f.1] at v1 v3;rw[E4 f.2] at v2 v4;have n:=ap v j.2 hc' z h3 (by simp) v1 v3
    have q1:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g5 _ _ _
     · exact absurd rfl hab
    rw[q1] at v1 v2 v3 v4 n;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 n;unfold a8;simp only[b6]
    cases d<;>simp<;>grind
  · refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (tr z ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact c5 ha
    · exact c5 hb
    · exact z5 hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section ga
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma e5 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(j:Lg N m T i)(hc:c∈insert a (insert b U))(n:c=a->a∉U)(v:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:a8 N e w i=true:=by
  rcases he with rfl|rfl
  · exact n0 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E4 f]
   have z:c∉U:=by rcases f with rfl|rfl;exacts [n rfl,v rfl]
   have hU:∀ x∈U,a8 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact z hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F4 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have n:=h.2 a (by simp) (C3 f.1);have v:=h.2 b (by simp) (C3 f.2);revert n v;unfold a8;simp only[b6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma fi {a b i:ℕ}{d e:J}(f:a8 N e a i=true)(hb:a8 N e b i=false)(h:a8 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold a8;simp only[b6]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma i5 {a b c i:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(h:Uq N e (insert a (insert b U)) c i)(k:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[E4 f] at k⊢
   rcases f with rfl|rfl
   · exact fi h.1 (h.2 b (by simp) (C3 j)) k.1
   · rw[g5] at k⊢
     exact fi h.1 (h.2 a (by simp) j) k.1
 · rw[F4 f]
lemma bz {a b k t j n:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h0:j∈insert a (insert b U))(h3:n∈insert a (insert b U))(h1:j=a->a∉U)(v:j=b->b∉U)(h2:n=a->a∉U)(z:n=b->b∉U)(h:Ht N m T e (insert a (insert b U)) j n) : Ht N m T e (insert (op d a b) U) (if j=a∨j=b then op d a b else j) (if n=a∨n=b then op d a b else n):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=e5 he hl l1 h0 h1 v u1;have v2:=e5 he hl l2 h3 h2 z u2;have v3:=e5 he hl l3 h0 h1 v u3;have v4:=e5 he hl l4 h3 h2 z u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b6,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b6,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[i5 f u1 v1,i5 f u3 v3,p1]
 · rw[i5 f u2 v2,i5 f u4 v4,p2]
lemma gl {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(n:e=true∨e=pos' t)(v:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(e5 n v l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(e5 n v l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;have v3:=(e5 n v l3 (by simp) (λ_=>j) (λ_=>hb) u3).1;have v4:=(e5 n v l4 (by simp) (λ_=>j) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have z:=r1 b (by simp);have h0:=r2 b (by simp);have n1:=u1.2 b (by simp) (C3 f);have n3:=u3.2 b (by simp) (C3 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 z h0 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a8;simp only[b6]
 cases e<;>cases d<;>simp<;>grind
lemma i8 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(j:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact r3 e (f d) j h
 · rw[F4 d];have hn:a8 N true (a^^^m) i=a8 N true a i:=by simp[a8,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C3 d)
   · exact h.2 x (by simp[hx]) hne
lemma nt {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(t:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,i8 l1 n f u1,i8 l2 t k u2,i8 l3 n f u3,i8 l4 t k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma ga {e:J}{k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction z with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U z ih =>
  have q6:e=true:=he.resolve_right (by omega);subst q6;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (b5 _ _ (by simp[h]));have h3:=hu.min z hm;obtain⟨x,f,hx,n,hc⟩:=ih h3.2 (A5 rfl);rw[A1 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B3 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
    · intro c hcS;rw[eS] at hcS
      by_cases v:c=a
      · simp[v]
      · simp only[v,if_false];have:=n c (by simp[hcS]);omega
    · intro c1 h1 c2 h2 h12 hh;rw[eS] at h1 h2
      by_cases q1:c1=a
      · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);have:=n c2 (by simp[h2]);simp only[q1,q2,if_true,if_false];omega
      · by_cases q2:c2=a
        · have:=n c1 (by simp[h1]);simp only[q1,q2,if_true,if_false];omega
        · simp only[q1,q2,if_false];refine hc c1 (by simp[h1]) c2 (by simp[h2]) h12 ?_;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr:∀ {c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:=by
           intro c i v hi h;refine⟨h.1,λ y hy hne=>?_⟩;simp at hy
           rcases hy with rfl|hy
           · have hn:a8 N true (a^^^m) i=a8 N true a i:=by simp[a8,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C3 v)
           · exact h.2 y (by simp[hy]) hne
          exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  · rw[A1 ha]
    have mem:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
    refine⟨x,λ c=>f (if c=a then a^^^m else c),by omega,λ c hcS=>n _ (mem hcS),?_⟩;intro c1 h1 c2 h2 h12 hh;refine hc _ (mem h1) _ (mem h2) ?_ ?_
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) h12
      · intro e;simp at h2;rw[<-e] at h2;rcases h2 with h|h
        · exact q (by rw[<-e,h])
        · exact hf h
      · intro e;simp at h1;rw[e] at h1;rcases h1 with h|h
        · exact p (by rw[e,h])
        · exact hf h
      · exact h12
    · obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
      have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
        (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
       intro c i j m1 m2 p
       split_ifs with h
       · subst h;simp[m1,m2,p]
       · exact p
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,r3 l1 ha h1 u1,r3 l2 ha h2 u2,r3 l3 ha h1 u3,r3 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal z ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have q7:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (b5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q7 (by simp[h]);have h3:=hu.min z hm
  have h0:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A5 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h3.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>c5 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B3 hb,B3 ha]
      refine⟨x+2,λ c=>if c=a then x+2 else if c=b then x+1 else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS;rw[eS] at hcS;have:=n c (by simp[hcS]);dsimp only;split_ifs<;>omega
      · intro c1 h1 c2 h2 h12 hh;have k1:=h1;have k2:=h2;rw[eS] at h1 h2;have f1:=n c1 (by simp[h1]);have f2:=n c2 (by simp[h2])
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false];split_ifs<;>omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false];split_ifs<;>omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C3 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C3 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=bz hab h0 z k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B3 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=a
        · simp[v]
        · simp only[v,if_false,H1] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,H1] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,H1] at f1⊢;omega
          · have:=bz hab h0 z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,H1] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=b∨c1∈U:=by simp at h1;grind
            have q5:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ q5.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B3 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=b
        · simp[v]
        · simp only[v,if_false,or_false] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,or_false] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,or_false] at f1⊢;omega
          · have:=bz hab h0 z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,or_false] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=a∨c1∈U:=by simp at h1;grind
            have q5:c2=a∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ q5.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>n _ (mem hcS),?_⟩
      · rw[A1 (by simp[hab,ha]),A1 hb];omega
      · intro c1 h1 c2 h2 h12 hh
        by_cases h4:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
           rcases h4 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact gl hab h0 z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (z5 hf h1 h2 h12 h4)
           (bz hab h0 z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end ga
section v3
variable {N m T:ℕ}
def cu (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma ac {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(j:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[n0 _ hs] at this;simp at this
 subst w;simp[a8,pos'] at hs;exact hs.1
lemma iz {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:cu N m T (insert a (insert b U)) c) : cu N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=e5 (A5 rfl) z li v f n ui;have vj:=e5 (A5 rfl) z lj v f n uj;exact⟨i,j,li,lj,vi,vj,by rw[i5 e ui vi,pi],by rw[i5 e uj vj,pj]⟩
def n6 (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma n6.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:n6 N m T S a b va vb) : n6 N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A5 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A6 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def dy (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := n6 N m T S a b true false∨n6 N m T S a b false true ∨ (n6 N m T S a b true true∧n6 N m T S a b false false)
lemma dy.symm {S:I ℕ}{a b:ℕ}(h:dy N m T S a b):dy N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A6 (A5 h.symm)
 · exact A5 h.symm
 · exact A6 (A6 ⟨h1.symm,h2.symm⟩)
lemma du {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=i5 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold a8;simp only[A8];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma x9 {a b k t f j:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(z:f∈insert a (insert b U))(h0:j∈insert a (insert b U))(h1:f=a->a∉U)(n:f=b->b∉U)(h2:j=a->a∉U)(v:j=b->b∉U)(h:n6 N m T (insert a (insert b U)) f j va vb) : n6 N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if j=a∨j=b then op d a b else j) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=e5 (A5 rfl) hl l1 z h1 n u1;have v2:=e5 (A5 rfl) hl l2 h0 h2 v u2;refine A5 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[i5 e u1 v1,p1],by rw[i5 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=e5 (A5 rfl) hl l1 z h1 n u1;have v2:=e5 (A5 rfl) hl l2 h0 h2 v u2;refine A6 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[du e u1 v1,p1],by rw[du e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma i6 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:n6 N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(e5 (A5 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e5 (A5 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a8;simp only[b6,A8]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(e5 (A5 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e5 (A5 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a8;simp only[b6,A8]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma bu {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:dy N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=i6 e j f hb h;simp at this
 · have:=i6 e j f hb h;simp at this
 · have q1:=i6 e j f hb h1;have q2:=i6 e j f hb h2;simp_all
lemma p9 {t a c:ℕ}{U:I ℕ}(n:Live R m T t 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:cu N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=r3 li haU h ui;rw[if_pos rfl] at vi;have d:=ac n li (by simp) vi;rw[B4,pi,li.1] at d;simp at d
 · exfalso;have vj:=i8 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=ac n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma bg {a d e:ℕ}{U:I ℕ}(f:m.testBit d=true)(h:m.testBit e=true)(r:∀ w∈insert a U,w.testBit d=w.testBit e):∀ w∈insert (a^^^m) U,w.testBit d=w.testBit e:=by
 intro w hw;simp at hw
 rcases hw with rfl|hw
 · simp[r a (by simp),f,h]
 · exact r w (by simp[hw])
lemma ab {a c:ℕ}{U:I ℕ}(h:c∈insert a U):(if c=a then a^^^m else c)∈insert (a^^^m) U:=by split_ifs with e<;>simp at h⊢;grind
lemma rs {a f h:ℕ}{U:I ℕ}(n:a^^^m∉U)(j:f∈insert a U)(k:h∈insert a U)(d:f≠h) : (if f=a then a^^^m else f)≠(if h=a then a^^^m else h):=by
 simp only[A4] at j k
 split_ifs with p q q
 · exact absurd (p.trans q.symm) d
 · intro e;exact n (e ▸ k.resolve_left q)
 · intro e;exact n (e ▸ j.resolve_left p)
 · exact d
lemma z9 {a c i:ℕ}(d:m.testBit i=true):(if c=a then a^^^m else c).testBit i=(c.testBit i ^^ decide (c=a)):=by split_ifs with h<;>simp[h,B4,d]
lemma eg {a c:ℕ}{U:I ℕ}(f:c∈insert a U)(e:c=a->a∉U)(h:cu N m T (insert a U) c) : cu N m T (insert (a^^^m) U) (if c=a then a^^^m else c):=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=i8 li e f ui;have vj:=i8 lj e f uj;have bi:=z9 (c:=c) (a:=a) li.1;have bj:=z9 (c:=c) (a:=a) lj.1;rw[pi] at bi;rw[pj] at bj;generalize (if c=a then a^^^m else c)=c' at vi vj bi bj
 by_cases d:c=a<;>simp[d] at bi bj
 · exact⟨j,i,lj,li,vj,vi,bj,bi⟩
 · exact⟨i,j,li,lj,vi,vj,bi,bj⟩
def Cf (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(p:Bool):Prop := n6 N m T S a b true p∨n6 N m T S a b false (!p)∨(n6 N m T S a b true (!p)∧n6 N m T S a b false p)
lemma rh {a d e:ℕ}{p:J}{U:I ℕ}(f:d∈insert a U)(j:e∈insert a U)(k:d=a->a∉U)(n:e=a->a∉U)(h:Cf N m T (insert a U) d e p) : Cf N m T (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e) (p ^^ (decide (d=a) ^^ decide (e=a))):=by
 have q:∀ {va vb},n6 N m T (insert a U) d e va vb->n6 N m T (insert (a^^^m) U)
   (if d=a then a^^^m else d) (if e=a then a^^^m else e) (va ^^ decide (d=a)) (vb ^^ decide (e=a)):=by
  intro va vb h
  rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
  · exact A5 ⟨i1,i2,l1,l2,bg l1.1 l2.1 r,i8 l1 k f u1,i8 l2 n j u2,by rw[z9 l1.1,p1],by rw[z9 l2.1,p2]⟩
  · exact A6 ⟨j1,j2,l1,l2,bg l1.2.1 l2.2.1 r,i8 l1 k f u1,i8 l2 n j u2,by rw[z9 l1.2.1,p1],by rw[z9 l2.2.1,p2]⟩
 generalize decide (d=a)=e1 at q⊢
 generalize decide (e=a)=e2 at q⊢
 unfold Cf at h⊢
 rcases h with h|h|⟨h,h'⟩
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;have r':=q h';cases e1<;>cases e2<;>cases p<;>simp at r r'⊢<;>grind
lemma tj {a b k t e f:ℕ}{d p:J}{U:I ℕ}(v:a≠b)(hl:Live R m T k t (insert (op d a b) U))(z:e∈insert a (insert b U))(h0:f∈insert a (insert b U))(h1:e=a->a∉U)(j:e=b->b∉U)(h2:f=a->a∉U)(n:f=b->b∉U)(h:Cf N m T (insert a (insert b U)) e f p) : Cf N m T (insert (op d a b) U) (if e=a∨e=b then op d a b else e) (if f=a∨f=b then op d a b else f) p:=by
 have q:=λ{va vb:J} (h:n6 N m T _ e f va vb)=>x9 v hl z h0 h1 j h2 n h
 rcases h with h|h|⟨h,h'⟩
 · exact A5 (q h)
 · exact A6 (A5 (q h))
 · exact A6 (A6 ⟨q h,q h'⟩)
def SG (N m T:ℕ)(S:Finset ℕ)(B:ℕ)(f:ℕ->ℕ)(σ:ℕ->Bool)(q:Bool):Prop := ∀ a∈S,cu N m T S a->f a< B∧∀ b∈S,a≠b->cu N m T S b->f a=f b->∀ p,Cf N m T S a b p->(σ a ^^ σ b)=!p∧(q->p)
lemma SG.mono {S:I ℕ}{B B':ℕ}{f:ℕ->ℕ}{σ:ℕ->J}{q:J}(h:SG N m T S B f σ q)(d:B≤ B'):SG N m T S B' f σ q :=
 λ a ha hb=>⟨by have:=(h a ha hb).1;omega,(h a ha hb).2⟩
lemma ty {k t x y B:ℕ}{d q:J}{U:I ℕ}{f:ℕ->ℕ}{σ:ℕ->J}(h1:x≠y)(hl:Live R m T k t (insert (op d x y) U))(hf:op d x y∉U)(h:SG N m T (insert (op d x y) U) B f σ q) : SG N m T (insert x (insert y U)) (B+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)) (λ c=>if c=x∧x∈U then B+(if y∈U then 1 else 0) else if c=y∧y∈U then B else f (if c=x∨c=y then op d x y else c)) (λ c=>σ (if c=x∨c=y then op d x y else c)) q:=by
 have nk:∀ {c},c∈insert x (insert y U)->¬(c=x∧x∈U)->¬(c=y∧y∈U)->cu N m T (insert x (insert y U)) c ->
   (c=x->x∉U)∧(c=y->y∉U)∧cu N m T (insert (op d x y) U) (if c=x∨c=y then op d x y else c) ∧
   f (if c=x∨c=y then op d x y else c)< B:=by
  intro c hc n1 n2 hb;have q1:c=x->x∉U:=λ e hx=>n1 ⟨e,hx⟩;have q2:c=y->y∉U:=λ e hy=>n2 ⟨e,hy⟩;have z:=iz h1 hl hc q1 q2 hb;exact⟨q1,q2,z,(h _ (c5 hc) z).1⟩
 intro c hc hbc
 have kb:∀ {b},b∈insert x (insert y U)->cu N m T (insert x (insert y U)) b->¬(b=x∧x∈U)->¬(b=y∧y∈U) ->
   (if b=x∧x∈U then B+(if y∈U then 1 else 0) else if b=y∧y∈U then B else f (if b=x∨b=y then op d x y else b))< B:=by
  intro b hb j n1 n2;rw[if_neg n1,if_neg n2];exact(nk hb n1 n2 j).2.2.2
 by_cases kx:c=x∧x∈U
 · refine⟨by dsimp only;rw[if_pos kx,if_pos kx.2];omega,λ b hb hcb j hfe=>?_⟩;dsimp only at hfe;rw[if_pos kx] at hfe;have h2:¬(b=x∧x∈U):=λ e=>hcb (kx.1.trans e.1.symm)
   by_cases v:b=y∧y∈U
   · rw[if_neg h2,if_pos v,if_pos v.2] at hfe;omega
   · have:=kb hb j h2 v;omega
 by_cases ky:c=y∧y∈U
 · refine⟨by dsimp only;rw[if_neg kx,if_pos ky,if_pos ky.2];omega,λ b hb hcb j hfe=>?_⟩;dsimp only at hfe;rw[if_neg kx,if_pos ky] at hfe;have h3:¬(b=y∧y∈U):=λ e=>hcb (ky.1.trans e.1.symm)
   by_cases n:b=x∧x∈U
   · rw[if_pos n,if_pos ky.2] at hfe;omega
   · have:=kb hb j n h3;omega
 obtain⟨q1,q2,z,h4⟩:=nk hc kx ky hbc;refine⟨by dsimp only;rw[if_neg kx,if_neg ky];omega,λ b hb hcb j hfe p hp=>?_⟩;dsimp only at hfe⊢;rw[if_neg kx,if_neg ky] at hfe
 by_cases n:b=x∧x∈U
 · rw[if_pos n] at hfe;omega
 by_cases v:b=y∧y∈U
 · rw[if_neg n,if_pos v] at hfe;omega
 obtain⟨r1,r2,hbb',_⟩:=nk hb n v j;rw[if_neg n,if_neg v] at hfe
 by_cases h0:(c=x∨c=y)∧(b=x∨b=y)
 · rw[if_pos h0.1,if_pos h0.2]
   cases p
   · exfalso
     rcases h0 with ⟨rfl|rfl,rfl|rfl⟩
     · exact hcb rfl
     · exact bu h1 hl (q1 rfl) (r2 rfl) hp
     · exact bu h1 hl (r1 rfl) (q2 rfl) (dy.symm hp)
     · exact hcb rfl
   · simp
 · exact(h _ (c5 hc) z).2 _ (c5 hb) (z5 hf hc hb hcb h0) hbb' hfe p (tj h1 hl hc hb q1 q2 r1 r2 hp)
lemma jc {k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(ht:0< t) : ∃ f σ,SG N m T S (k+1 - t - S.card) f σ (decide (t=1)):=by
 induction z with
 | stop=>omega
 | @un k0 t0 a U z ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (b5 _ _ (by simp[h]));have h1:=(hu.min z hm).size.1;rw[A1 hf] at h1
  rcases G9 t0 with rfl|ht0
  · refine⟨λ_=>0,λ_=>true,λ c hc hbc=>?_⟩;obtain⟨rfl,ha⟩:=p9 z hc hbc;refine⟨by rw[B3 ha];dsimp only;omega,λ b hb hcb hbb=>absurd (p9 z hb hbb).1.symm hcb⟩
  obtain⟨f,σ,h⟩:=ih (hu.min z hm).2 ht0;rw[A1 hf] at h;have hq:∀ {p:J},decide (t0+1=1)=true->p=true:=λ e=>by simp at e;omega
  by_cases ha:a∈U
  · have eS:insert a U=U:=B3 ha
    have tb:∀ {c},c∈U->c≠a->cu N m T U c->cu N m T (insert (a^^^m) U) c∧f c< k0+1 - t0 - (U.card+1):=by intro c hc j hbc;have n:=eg (by simp[hc]:c∈insert a U) (λ e=>absurd e j) (by rwa[eS]);rw[if_neg j] at n;exact⟨n,(h c (by simp[hc]) n).1⟩
    rw[eS];refine⟨λ c=>if c=a then k0 - t0 - U.card else f c,σ,λ c hc hbc=>?_⟩
    by_cases j:c=a
    · subst j;refine⟨by simp;omega,λ b hb hcb hbb hfe=>?_⟩;have:=(tb hb (C3 hcb) hbb).2;simp[C3 hcb] at hfe;omega
    · obtain⟨n,h4⟩:=tb hc j hbc;refine⟨by simp[j];omega,λ b hb hcb hbb hfe p hp=>?_⟩
      by_cases v:b=a
      · subst v;simp[j] at hfe;omega
      · simp only[j,v,if_false] at hfe;have h2:=rh (by simp[hc]:c∈insert a U) (by simp[hb]:b∈insert a U) (λ e=>absurd e j) (λ e=>absurd e v) (by rwa[eS]);simp only[j,v,if_false,decide_false,Bool.xor_false] at h2;exact⟨((h c (by simp[hc]) n).2 b (by simp[hb]) hcb (tb hb v hbb).1 hfe p h2).1,hq⟩
  · refine⟨λ c=>f (if c=a then a^^^m else c),λ c=>σ (if c=a then a^^^m else c) ^^ decide (c=a),λ c hc hbc=>?_⟩;have n:=eg hc (λ_=>ha) hbc;refine⟨by have:=(h _ (ab hc) n).1;rw[A1 ha];dsimp only;omega,λ b hb hcb hbb hfe p hp=>⟨?_,hq⟩⟩;have:=((h _ (ab hc) n).2 _ (ab hb) (rs hf hc hb hcb) (eg hb (λ_=>ha) hbb) hfe _ (rh hc hb (λ_=>ha) (λ_=>ha) hp)).1;dsimp only;generalize σ (if c=a then a^^^m else c)=s1 at this⊢
    generalize σ (if b=a then a^^^m else b)=s2 at this⊢
    generalize decide (c=a)=e1 at this⊢
    generalize decide (b=a)=e2 at this⊢
    revert this;cases s1<;>cases s2<;>cases e1<;>cases e2<;>cases p<;>decide
 | @bi k0 t0 d x y U hxy hal z ih =>
  have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have hf:op d x y∉U:=λ h=>hu.fresh z hm (b5 _ _ (by simp[h]));have h0:=hu.min z hm;have h1:=h0.size.1;obtain⟨f,σ,h⟩:=ih h0.2 ht;rw[A1 hf] at h h1;refine⟨_,_,(ty hxy z hf h).mono ?_⟩
  have h3:(insert x (insert y U)).card+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)=U.card+2:=by by_cases hx:x∈U<;>by_cases hy:y∈U<;>simp[hx,hy,A1,hxy]
  split_ifs at h3⊢<;>omega
lemma ru {k:ℕ}{S:I ℕ}(d:Live R m T k 1 S)(e:a0 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,cu N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->cu N m T S a->cu N m T S b->dy N m T S a b->f a≠f b:=by obtain⟨f,σ,h⟩:=jc (N:=N) d e one_pos;refine⟨k+1 - 1 - S.card,f,by have:=(Min.size ⟨d,e⟩).1;omega,λ a ha hb=>(h a ha hb).1,λ a ha b hb hab hba hbb hc hf=>?_⟩;have:=((h a ha hba).2 b hb hab hbb hf false hc).2 rfl;simp at this
def d5 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def ad (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := d5 N (π a) a i=true∧∀ c∈S,c≠a->d5 N (π c) c i=false
lemma c8 {p:J}{w i:ℕ}(h:d5 N p w i=true):a8 N true w i=true:=by revert h;unfold d5 a8;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma l5 {p:J}{w i:ℕ}(h:d5 N p w i=true):w.testBit i=p:=by revert h;unfold d5;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma z8 {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,d5 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> ad N π S a i1->ad N π S b i2->ad N π S a j1->ad N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> ad N π S a i1->ad N π S b1 i2->ad N π S a j1->ad N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[d5,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h4⟩:=ct hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h5:∀ {i:ℕ},Lg N m T i->d5 N (!π' (a^^^m)) a i=d5 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold d5;simp only[B4,hi.1,hi.2.1]
   cases π' (a^^^m)<;>cases a.testBit i<;>cases a.testBit (N+i)<;>rfl
  have q6:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
  have c4:∀ {c1 c2:ℕ},c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (if c1=a then a^^^m else c1)≠(if c2=a then a^^^m else c2):=by
   intro c1 c2 h1 h2 h12;simp only[A4] at h1 h2
   split_ifs with p q q
   · exact absurd (p.trans q.symm) h12
   · intro e;exact hf (e ▸ h2.resolve_left q)
   · intro e;exact hf (e ▸ h1.resolve_left p)
   · exact h12
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->ad N π (insert a U) c i ->
    ad N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h5 hi],λ x hx hne'=>?_⟩;simp only[A4] at hx;have q3:x∈U:=hx.resolve_left hne';have q4:x≠a:=λ e=>ha (e ▸ q3);have h2:=hu.2 x (by simp[q3]) q4;simpa only [π,if_neg q4] using h2
   · rw[if_neg h3];refine⟨by have h1:=hu.1;simpa only [π,if_neg h3] using h1,λ x hx hne'=>?_⟩;simp only[A4] at hx
     rcases hx with rfl|q3
     · have h2:=hu.2 a (by simp) (C3 h3);simp only[π,if_pos rfl] at h2;rwa[<-h5 hi]
     · have q4:x≠a:=λ e=>ha (e ▸ q3);have h2:=hu.2 x (by simp[q3]) hne';simpa only [π,if_neg q4] using h2
  have v:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    ad N π (insert a U) c1 i1->ad N π (insert a U) c2 i2->ad N π (insert a U) c1 j1->ad N π (insert a U) c2 j2->False:=by
   intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
   refine hrect' l1 l2 l3 l4 (q6 h1) (q6 h2) (c4 h1 h2 h12) ?_ ?_
    (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r1 a (by simp),l1.1,l2.1]
     · exact r1 w (by simp[hw])
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r2 a (by simp),l3.2.1,l4.2.1]
     · exact r2 w (by simp[hw])
  refine⟨π,λ i hi=>?_,v,λ h=>by omega,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hwU
    · exact⟨a,by simp,by simp only[π,if_pos rfl];rw[h5 hi];exact hs⟩
    · have f0:w≠a:=λ e=>ha (e ▸ hwU);exact⟨w,by simp[hwU],by simpa only [π,if_neg f0] using hs⟩
  · intro b0 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4;have a2:t=0:=by omega
    have q5:=ht0' a2
    have g2:b1=a:=by
     by_contra hne';have a3:b1∈U:=by simp at hb1;exact hb1.resolve_left hne'
     have q8:=q5 b1 (by simp[a3]);simp only[π,if_neg hne',q8] at hpb1;simp at hpb1
    have w0:b2=a:=by
     by_contra hne';have a4:b2∈U:=by simp at hb2;exact hb2.resolve_left hne'
     have a1:=q5 b2 (by simp[a4]);simp only[π,if_neg hne',a1] at hpb2;simp at hpb2
    subst b1;subst b2;have h3:c≠a:=λ e=>by rw[e,hpb1] at hpc;simp at hpc
    exact v l1 l2 l3 l4 hcS hb1 h3 r1 r2 u1 u2 u3 u4
 | @bi k t d x y U hxy hal hl ih =>
  obtain⟨hx,hy,hf,hc',h4⟩:=w8 hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have j:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->ad N π (insert x (insert y U)) c i ->
    ad N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h0:c=x∨c=y
   · rw[if_pos h0]
     have hU:∀ w∈U,d5 N (π' w) w i=false:=by
      intro w hw;have q1:w≠x:=λ e=>hx (e ▸ hw);have q2:w≠y:=λ e=>hy (e ▸ hw);have f2:w≠c:=by rintro rfl;rcases h0 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) f2;simpa only [π,q1,q2,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h0];push Not at h0;refine⟨by have h1:=hu.1;simpa only [π,h0.1,h0.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · have b3:=hu.2 x (by simp) (C3 h0.1);have c3:=hu.2 y (by simp) (C3 h0.2);simp only[π,true_or,or_true,if_true] at b3 c3;revert b3 c3;unfold d5;simp only[b6]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have q1:w≠x:=λ e=>hx (e ▸ hw);have q2:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,q1,q2,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hw
    · by_cases c0:d5 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using c0⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs c0;unfold d5;simp only[b6]
        cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
         cases y.testBit i<;>cases y.testBit (N+i)<;>simp
    · have q1:w≠x:=λ e=>hx (e ▸ hw);have q2:w≠y:=λ e=>hy (e ▸ hw);exact⟨w,by simp[hw],by simpa only [π,q1,q2,or_self,if_false] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    by_cases n:(c1=x∨c1=y)∧(c2=x∨c2=y)
    · have v1:=(f l1 h1 u1).1;have v2:=(f l2 h2 u2).1;have v3:=(f l3 h1 u3).1;have v4:=(f l4 h2 u4).1;rw[if_pos n.1] at v1 v3;rw[if_pos n.2] at v2 v4
      have q7:op d x y=op d c1 c2:=by
       rcases n with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl h12
       · rfl
       · exact g5 _ _ _
       · exact absurd rfl h12
      have q8:π c1=π' (op d c1 c2):=by rw[<-q7];simp only[π,n.1,if_true]
      have a1:π c2=π' (op d c1 c2):=by rw[<-q7];simp only[π,n.2,if_true]
      rw[q7] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C3 h12);have n3:=u3.2 c2 h2 (C3 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q8] at s1 s3;rw[a1] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold d5;simp only[b6]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (c5 h1) (c5 h2) (z5 hf h1 h2 h12 n) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[b6,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[b6,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro a2 w hw;rw[j];exact ht0' a2 _ (c5 hw)
  · intro b0 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' b0 l1 l2 l3 l4 (c5 hcS) (c5 hb1) (c5 hb2)
     (by rwa[<-j]) (by rwa[<-j]) (by rwa[<-j]) ?_ ?_
     (f l1 hcS u1) (f l2 hb1 u2) (f l3 hcS u3) (f l4 hb2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma y3 {k0 t:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h5:x≠y)(hal:Al R d x y)(q3:Live R m T k0 t (insert (op d x y) U))(hm:a0 m T (k0+1) t (C m ((insert x (insert y U):I ℕ):Set ℕ)))(c2:x∈U)(a1:y∉U)(hc:(insert x (insert y U)).card+t=k0+1){w0 a b:ℕ}(z0:w0∈insert x (insert y U))(b0:cu N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(a2:a≠b)(c1:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h5,U,rfl,rfl,hal⟩;have hfS:op d x y∉insert x (insert y U):=λ h=>hu.fresh q3 hm (b5 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>hfS (by simp[h]);have eS:insert x (insert y U)=insert y U:=B3 (by simp[c2]);have q6:=hu.min q3 hm
 have h0:(insert (op d x y) U).card+t=k0+1:=by rw[A1 hf];rw[eS,A1 a1] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=iz h5 q3 z0 (λ e=>absurd e hne) (λ_=>a1) b0;have n:=ap q3 q6.2 h0 li lj (c5 z0) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect',-⟩:=z8 q3 q6.2 h0
 have h4:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧d5 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧d5 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · right;have x2:=c8 hs;have w2:=l5 hs;have n:=fi uxi.1 (uxi.2 y (by simp) (C3 h5)) x2;rw[w2] at n;exact⟨n,hs⟩
  · by_cases q8:w=x
    · subst w;left;exact⟨(l5 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q8;rw[c8 hs] at this;simp at this
 have q4:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,c3,uip,g2,pip,c4⟩:=b0;have h1:=h4 lip uip;rw[pip] at h1;have h2:=h4 c3 g2;rw[c4] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h3:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have y2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    ad N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->d5 N (π w) w i=false:=by intro w hw q8;by_contra k;rw[D6] at k;have:=uxi.2 w (by simp[hw]) q8;rw[c8 k] at this;simp at this
   have a3:π x≠x.testBit i->d5 N (π x) x i=false:=by intro f;by_contra k;rw[D6] at k;exact f (l5 k).symm
   have q7:π (op d x y)≠x.testBit i->d5 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[D6] at k;have n:=fi uxi.1 (uxi.2 y (by simp) (C3 h5)) (c8 k);rw[l5 k] at n;exact f n
   rcases h4 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact q7 (by rw[<-q1];exact q4.symm)
     · exact hU w hw f
   · have z1:π x≠x.testBit i:=by rw[<-q1];exact q4
     rw[if_neg z1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact absurd rfl f
     · by_cases q8:w=x
       · subst w;exact a3 z1
       · exact hU w hw q8
  have y1:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    ad N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=e5 (A5 rfl) q3 hi hcS (λ e=>absurd e hxc.symm) (λ_=>a1) uci;simp only[hxc.symm,H1] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[c8 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[D6] at k;have:=v.2 z hz f;rw[c8 k] at this;simp at this
  have z2:=y2 l1 u1;have w1:=y2 l3 u3;rw[<-p1] at w1;have f0:=y1 l2 u2;have f2:=y1 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have hzx:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[c2]
  have hzc:zc∈insert (op d x y) U:=by
   have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
   dsimp only[zc];split_ifs with h;simp;simp[k.resolve_left h]
  by_cases q5:zx=zc
  · have a4:zx=op d x y∧c=y:=by
     dsimp only[zx,zc] at q5;have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
     split_ifs at q5 with q1 q2 q2
     · exfalso;exact hf (q5 ▸ c2)
     · exact absurd q5 hxc
     · exact⟨by dsimp only[zx];rw[if_neg q1],q2⟩
     · exfalso;exact hf (q5.symm ▸ k.resolve_left q2)
    obtain⟨hzx',hcy⟩:=a4;subst c;have b1:ad N π (insert (op d x y) U) zx i1:=z2;have b2:ad N π (insert (op d x y) U) zx j1:=w1;rw[hzx'] at b1 b2;have v1:a8 N true (op d x y) i1=true:=c8 b1.1;have v3:a8 N true (op d x y) j1=true:=c8 b2.1;have v2:a8 N true (op d x y) i2=true:=c8 (by simp only[if_pos rfl] at f0;exact f0.1);have v4:a8 N true (op d x y) j2=true:=c8 (by simp only[if_pos rfl] at f2;exact f2.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have z3:=r1 y (by simp);have e2b:=r2 y (by simp);have n1:=u1.2 y (by simp) (C3 h5);have n3:=u3.2 y (by simp) (C3 h5);have n2:=u2.2 x (by simp) h5;have n4:=u4.2 x (by simp) h5;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 z3 e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a8;simp only[b6,A8]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 hzx hzc q5 ?_ ?_ z2 f0 w1 f2
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases b3:a=x
 · subst a;exact h3 hb a2 c1
 · by_cases c0:b=x
   · subst b;exact h3 ha a2.symm c1.symm
   · have x1:=bz h5 (A5 rfl) q3 ha hb (λ e=>absurd e b3) (λ_=>a1) (λ e=>absurd e c0) (λ_=>a1) c1;simp only[b3,c0,H1] at x1;have ha':a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have hb':b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) a2
      · intro e;exact hf (e ▸ hb'.resolve_left q)
      · intro e;exact hf (e ▸ ha'.resolve_left p)
      · exact a2
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=x1;exact px q3 q6.2 h0 l1 l2 l3 l4 (by simpa[b3] using c5 ha) (by simpa[c0] using c5 hb) f r1 r2 u1 u2 u3 u4
lemma pz {π:ℕ->J}{S:I ℕ}{c i:ℕ}(d:∃ w∈S,d5 N (π w) w i=true)(h:∀ w∈S,w≠c->a8 N true w i=true->d5 N (π w) w i=false):ad N π S c i:=by
 obtain⟨w,hw,hs⟩:=d;refine⟨?_,λ w' hw' hne=>?_⟩
 · by_contra hc;rw[K1] at hc;have:=h w hw (λ e=>by rw[e] at hs;rw[hs] at hc;simp at hc) (c8 hs);rw[hs] at this;simp at this
 · by_contra hc;rw[D6] at hc;have:=h w' hw' hne (c8 hc);rw[hc] at this;simp at this
lemma ra {k0 t0 x:ℕ}{U:I ℕ}(hl:Live R m T k0 t0 (insert (x^^^m) U))(hm:a0 m T (k0+1) (t0+1) (C m ((insert x U:I ℕ):Set ℕ)))(q4:x∈U)(f:(insert x U).card+(t0+1)=k0+1){w0 a b:ℕ}(h0:w0∈insert x U)(n:cu N m T (insert x U) w0)(ha:a∈insert x U)(hb:b∈insert x U)(h4:a≠b)(z:Ht N m T true (insert x U) a b):False:=by
 have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (b5 _ _ (by simp[h]));have k:=hu.min hl hm;have eS:insert x U=U:=B3 q4;have ht:(insert (x^^^m) U).card+t0=k0+1:=by rw[A1 hf];rw[eS] at f;omega
 have tu:∀ {c i},c≠x->Lg N m T i->c∈insert x U->Uq N true (insert x U) c i->Uq N true (insert (x^^^m) U) c i :=λ d hi f h=>by simpa[d] using i8 hi (λ e=>absurd e d) f h
 have mU:∀ {c},c∈insert x U->c∈insert (x^^^m) U:=λ h=>by rw[eS] at h;simp[h]
 have q8:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have t:=ap hl k.2 ht li lj (mU h0) (tu hne li h0 ui) (tu hne lj h0 uj);rw[pi,pj] at t;simp at t
 subst w0;obtain⟨π,hcov',hrect',-⟩:=z8 hl k.2 ht
 have d:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   d5 N (π x) x i=true∨d5 N (π (x^^^m)) (x^^^m) i=true:=by
  intro i hi u;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · exact A6 hs
  · by_cases h3:w=x
    · subst w;exact A5 hs
    · have:=u.2 w (by simp[hw]) h3;rw[c8 hs] at this;simp at this
 have hp:π (x^^^m)=π x:=by
  obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have h1:=d li ui;have h2:=d lj uj;have q1:=ui.1;have q2:=uj.1;revert h1 h2 q1 q2;unfold d5 a8;simp only[B4,li.1,li.2.1,lj.1,lj.2.1,pi,pj]
  cases π x<;>cases π (x^^^m)<;>cases x.testBit (N+i)<;>cases x.testBit (N+j)<;>simp
 have q6:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   ad N π (insert (x^^^m) U) (if x.testBit i=π x then x else x^^^m) i:=by
  intro i hi u;refine pz (hcov' i hi) λ w hw hne hsw=>?_;by_contra f;rw[D6] at f;have h5:=l5 f;simp only[A4] at hw
  rcases hw with rfl|hw
  · rw[hp,B4,hi.1] at h5;rw[if_neg (by cases x.testBit i<;>cases π x<;>simp_all)] at hne;exact hne rfl
  · by_cases h3:w=x
    · subst w;rw[if_pos h5] at hne;exact hne rfl
    · have:=u.2 w (by simp[hw]) h3;rw[hsw] at this;simp at this
 have q5:∀ {c i},c≠x->c∈insert x U->Lg N m T i->Uq N true (insert x U) c i->ad N π (insert (x^^^m) U) c i :=λ{c i} d f hi u=>pz (hcov' i hi) λ w hw hne hsw=>by have:=(tu d hi f u).2 w hw hne;rw[hsw] at this;simp at this
 have q7:∀ {c},c∈insert x U->c≠x->Ht N m T true (insert x U) x c->False:=by
  intro c f d hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hh;have z3:=q6 l3 u3;rw[<-p1] at z3;refine hrect' l1 l2 l3 l4 ?_ (mU f) ?_ (bg l1.1 l2.1 r1) (bg l3.2.1 l4.2.1 r2) (q6 l1 u1) (q5 d f l2 u2) z3 (q5 d f l4 u4)
  · split_ifs<;>simp[q4]
  · rw[eS] at f
    split_ifs<;>intro e
    · exact d e.symm
    · exact hf (e ▸ f)
 by_cases v:a=x
 · subst a;exact q7 hb (C3 h4) z
 · by_cases q3:b=x
   · subst b;exact q7 ha v z.symm
   · have hh:=nt ha hb (λ e=>absurd e v) (λ e=>absurd e q3) z;simp only[v,q3,if_false] at hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=hh;exact px hl k.2 ht l1 l2 l3 l4 (mU ha) (mU hb) h4 r1 r2 u1 u2 u3 u4
lemma dw {k t:ℕ}{S:I ℕ}(j:Live R m T k t S):0< t -> a0 m T k t (C m (S:Set ℕ))->S.card+t=k -> ∀ {w0 a b:ℕ},w0∈S->cu N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 induction j with
 | stop=>intro h;omega
 | @un k0 t0 x U j ih =>
  intro _ hm hc w0 a b hw0 hbad ha hb hab hht
  by_cases e:x∈U
  · exact ra j hm e (by omega) hw0 hbad ha hb hab hht
  rcases G9 t0 with rfl|ht0
  · exact e (p9 j hw0 hbad).2
  have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh j hm (b5 _ _ (by simp[h]))
  exact ih ht0 (hu.min j hm).2 (by rw[A1 hf];rw[A1 e] at hc;omega)
   (ab hw0) (eg hw0 (λ_=>e) hbad) (ab ha) (ab hb) (rs hf ha hb hab)
   (nt ha hb (λ_=>e) (λ_=>e) hht)
 | @bi k0 t0 d x y U hxy hal j ih =>
  intro htp hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have h1:op d x y∉insert x (insert y U):=λ h=>hu.fresh j hm (b5 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>h1 (by simp[h]);have v:=hu.min j hm
  by_cases e:x∈U
  · by_cases f:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B3 f,B3 e]
      have h2:=v.size.1;rw[A1 hf] at h2;rw[eS] at hc;omega
    · exact y3 hxy hal j hm e f hc hw0 hbad ha hb hab hht
  · by_cases f:y∈U
    · have z:insert x (insert y U)=insert y (insert x U):=E5 _ _ _;rw[g5] at j;rw[z] at hm hc hw0 hbad ha hb hht;exact y3 hxy.symm hal.symm j hm f e hc hw0 hbad ha hb hab hht
    · have h0:(insert (op d x y) U).card+t0=k0:=by
       rw[A1 (by simp[hxy,e]),A1 f] at hc;rw[A1 hf];omega
      by_cases n:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases n with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact gl hxy (A5 rfl) j e f this
      · exact ih htp v.2 h0 (c5 hw0) (iz hxy j hw0 (λ_=>e) (λ_=>f) hbad)
         (c5 ha) (c5 hb) (z5 hf ha hb hab n)
         (bz hxy (A5 rfl) j ha hb (λ_=>e) (λ_=>f) (λ_=>e) (λ_=>f) hht)
end v3
structure W where
 s:Nat
 a:Nat
 b:Nat
 c:Nat
 r:Nat
 p:Nat
 q:Nat
 sp0:Nat
 spN:Nat
 sp1:Nat
structure X where
 w:W
 s:Nat
 p:Nat
 q:Nat
 u:Nat
 r0:Bool
 u0:Bool
 t0:Nat
 tN:Nat
structure HF where
 x:Nat
 y:Nat
structure Cm where
 a:List HF
 b:List HF
structure BV where
 g1:Nat
 g0:Nat
structure CmB where
 a:List BV
 b:List BV
def NN : Nat:=0x152
def AA : Nat:=0x1fffeffff7fffbfffdfffeffff7fffbfffdfffeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfe000000
def HX : Nat:=0x10040100401004010040100401004010040100400000000
def HY : Nat:=0x2000100008000400020001000080004000200000000000000000000000000000000000000000000000000
noncomputable section core
def nv (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,bitXor p pq,bitXor q pq,bitXor p q⟩) (band p q)) (band (Nat.shiftRight s NN) l)) (band s l)
def mh (d:Bool)(w:W):Nat:=@brec (λ_=>Nat) w.sp0 w.sp1 d
def sg (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def qj (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>bor (mh d w) ih) v
def el (l:Nat)(v:List W):Nat->Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b c3 k=>@brec (λ_=>Bool) false (k (bitXor l b) (bitXor b c3)) (eqNat a l)) (λ w _ ih a b c3 k=>ih (bor a w.sp1) (bor b (band a w.sp1)) (bor c3 (band b w.sp1)) k) v
def ek (l:Nat)(v:List W):Nat->Nat->(Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Bool)->Bool) (λ a b k=>@brec (λ_=>Bool) false (k (bitXor l b)) (eqNat a l)) (λ w _ ih a b k=>ih (bor a w.sp0) (bor b (band a w.sp0)) k) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @brec (λ_=>Nat) ((λ x=>bitXor x (band x (Nat.shiftRight s NN))) (band s l)) (band (bitXor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>bor (sp d l w.s) ih) v
def i7 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (bor a u) (bor b (band a u))) (sp d l w.s)) v
def dv (d:Bool)(l:Nat)(v:List W):Nat:=i7 d l v 0 0
def w4 (f e:Nat):Bool:=@brec (λ_=>Bool) (@brec (λ_=>Bool) true false (eqNat (band (band f e) HY) 0)) false (eqNat (band (band f HX) e) 0)
def gi (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@brec (λ_=>Bool) (ih) (true) (w4 f e))) (m))
def en (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (band (sp d l w.s) o) AA
def u6 (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@brec (λ_=>Nat) (Nat.add u AA) (@brec (λ_=>Nat) (Nat.add u AA) (en true l o w) (eqNat u 0)) d) (band (sp false l w.s) o)
def e8 (f:Nat):HF:=⟨band f HX,band f HY⟩
def b9 (a b:HF):Bool := @brec (λ_=>Bool) (@brec (λ_=>Bool) true false (eqNat (band a.y b.y) 0)) false (eqNat (band a.x b.x) 0)
def c6 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @brec (λ_=>Bool) (@brec (λ_=>Bool) true ih (eqNat (band f.y e.y) 0)) ih (eqNat (band f.x e.x) 0)) m
def m0 (f:HF)(m:List HF):List HF := @List.rec _ (λ_=>List HF) [] (λ e _ ih => @brec (λ_=>List HF) (@brec (λ_=>List HF) (e :: ih) ih (eqNat (band f.y e.y) 0)) ih (eqNat (band f.x e.x) 0)) m
def fq (x y:List HF):List HF:=@List.rec _ (λ_=>List HF) y (λ e _ ih=>e :: ih) x
def qf (m:List HF):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@brec (λ_=>Bool) ih true (c6 f t)) m
def tk (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (qf (m0 f t))) t1) t) m
def na (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (tk (m0 f t))) t2) t1) t) m
def nc (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (na (m0 f t))) t3) t2) t1) t) m
def qi (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (nc (m0 f t))) t4) t3) t2) t1) t) m
def v7 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def g4 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>v7 t) xs
def t6 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>g4 t) xs
def g6 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) false (ih true) (g4 c.b)) (ih true) (g4 c.a)) false s) (ih s) (v7 c.b)) cs
def v8 (k:List Cm->Nat)(f:HF)(cs:List Cm):List HF->List HF->List Cm->Nat := @List.rec _ (λ_=>List HF->List HF->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@brec (λ_=>Nat) (@brec (λ_=>Nat) (ih S O (c :: R)) (ih (fq c.a S) (fq c.b O) R) (c6 f c.b)) (@brec (λ_=>Nat) (ih (fq c.b S) (fq c.a O) R) 0 (c6 f c.b)) (c6 f c.a)) cs
def dd (m:List HF):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@brec (λ_=>Nat) 2 1 (g6 cs false)) (λ f _ ih cs=>v8 ih f cs [f] [] []) m
def w3 (d:Bool)(o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@brec (λ_=>Bool) ((λ f=>@brec (λ_=>Bool) (ih (f :: m)) true (c6 f m)) (e8 (Nat.add u AA))) (ih m) (eqNat u 0)) (band (mh d w) o)) v
def g8 (d:Bool)(o:Nat)(v:List W):List HF := @List.rec _ (λ_=>List HF) [] (λ w _ ih=>(λ u0 => @brec (λ_=>List HF) (e8 (Nat.add u0 AA) :: ih) (@brec (λ_=>List HF) ih ((λ u1=>@brec (λ_=>List HF) (e8 (Nat.add u1 AA) :: ih) ih (eqNat u1 0)) (band w.spN o)) d) (eqNat u0 0)) (band w.sp0 o)) v
def rk (d:Bool)(o tw2:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>(λ u=>⟨w,w.s,w.p,w.q,u,eqNat w.r 0,eqNat u 0,band w.sp0 tw2,band w.spN tw2⟩ :: ih) (band (mh d w) o)) v
def p7 (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@brec (λ_=>Bool) (ih (λ r=>h (w :: r))) (h t) (eqNat w.s x)) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih (λ r=>h (w :: r))) (p7 x t h) (eqNat w.s y)) (p7 y t h) (eqNat w.s x)) v
def w5 (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@brec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@brec (λ_=>Bool) (h (o :: w :: t)) false (eqNat o.s w.s)) (leNat w.s o.s)) v
def y4 (o:W)(x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih (λ r=>h (w :: r))) (w5 o t h) (eqNat w.s x)) (@brec (λ_=>Bool) (p7 x (w :: t) (λ r=>h (o :: r))) false (eqNat o.s w.s)) (leNat w.s o.s)) v
def y5 (o:W)(x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih (λ r=>h (w :: r))) (y4 o x t h) (eqNat w.s y)) (y4 o y t h) (eqNat w.s x)) (@brec (λ_=>Bool) (rm x y (w :: t) (λ r=>h (o :: r))) false (eqNat o.s w.s)) (leNat w.s o.s)) v
def c7 (f:Nat->Nat->List W->Bool)(g n':Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @brec (λ_=>Bool) false (st z (λ z=>mk (f n' z))) (eqNat (band z g) g)
def lu (f:Nat->Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc ok2:Bool)(r0:List W):Bool := @brec (λ_=>Bool) (@brec (λ_=>Bool) false ((λ za => @brec (λ_=>Bool) (@brec (λ_=>Bool) false (c7 f g (Nat.succ n) (p7 a r0) (Nat.sub z y)) oa) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) false (c7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub za y)) (leNat (Nat.succ (Nat.succ n)) e)) true (@brec (λ_=>Bool) false (c7 f g (Nat.succ n) (p7 a r0) (Nat.sub z y)) oa)) true (@brec (λ_=>Bool) false (p7 c' r0 (f (Nat.succ n) za)) oc)) (eqNat (band za g) g)) (Nat.sub z x)) (leNat (Nat.succ n) e)) true (@brec (λ_=>Bool) false (@brec (λ_=>Bool) false (@brec (λ_=>Bool) false (rm a c' r0 (f n z)) ok2) oc) oa)
def sh (f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @brec (λ_=>Bool) false (@brec (λ_=>Bool) (@brec (λ_=>Bool) ((λ pq=>w5 ⟨s,x,y,w,0,p,q,bitXor p pq,bitXor q pq,bitXor p q⟩ v (lu f g e n z0 a.c c.c a.s c.s oa oc ok2)) (band p q)) false (eqNat s m)) false (eqNat s 0)) (eqNat (band zb g) g)) (@brec (λ_=>Nat) (@brec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@brec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (band a.c c.c)) w)) (bor x y)
def lx (thr:Nat)(f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @brec (λ_=>Bool) (sh f m g e n z v a c oa oc ok2 s p q x y) false (leNat s thr)
def pl (u s':Nat):Bool:=@brec (λ_=>Bool) (eqNat (band u s') u) true (eqNat u 0)
def pm (u q':Nat):Bool:=@brec (λ_=>Bool) (eqNat (band u q') 0) true (eqNat u 0)
def f1 (h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @brec (λ_=>Bool) (@brec (λ_=>Bool) false (h a c false true ok2 s p q x y) oc) (h a c true oc ok2 s p q x y) oa
def ib (d:Bool)(h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := (λ ok2 => @brec (λ_=>Bool) (h a.w c.w (@brec (λ_=>Bool) (eqNat (band a.u c.q) 0) true a.u0) (@brec (λ_=>Bool) (eqNat (band c.u a.q) 0) true c.u0) ok2 (bor a.s c.s) (bor a.p c.p) (bor a.q c.q) (band a.w.a c.w.a) (bor a.w.b c.w.b)) true (h a.w c.w (@brec (λ_=>Bool) (eqNat (band a.u c.p) a.u) true a.u0) (@brec (λ_=>Bool) (eqNat (band c.u a.p) c.u) true c.u0) ok2 (band a.s c.s) (band a.p c.p) (band a.q c.q) (bor a.w.a c.w.a) (band a.w.b c.w.b))) (@brec (λ_=>Bool) true (@brec (λ_=>Bool) false (eqNat (band a.tN c.w.sp0) 0) (eqNat (band a.t0 c.w.spN) 0)) d)
def kt (d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @brec (λ_=>Bool) false ((λ z_ac => (λ go => @brec (λ_=>Bool) (@brec (λ_=>Bool) false (@brec (λ_=>Bool) false (go (bor a.s c.s) (bor a.p c.p) (bor a.q c.q) (band a.w.a c.w.a) (bor a.w.b c.w.b)) (@brec (λ_=>Bool) (eqNat (band c.u a.q) 0) true c.u0)) (@brec (λ_=>Bool) (eqNat (band a.u c.q) 0) true a.u0)) true (@brec (λ_=>Bool) false (@brec (λ_=>Bool) false (go (band a.s c.s) (band a.p c.p) (band a.q c.q) (bor a.w.a c.w.a) (band a.w.b c.w.b)) (@brec (λ_=>Bool) (eqNat (band c.u a.p) c.u) true c.u0)) (@brec (λ_=>Bool) (eqNat (band a.u c.p) a.u) true a.u0))) (λ sn pn qn x y => (λ w=>(λ z0 => @brec (λ_=>Bool) false (@brec (λ_=>Bool) (@brec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>y5 ⟨sn,x,y,bor x y,0,pn,qn,bitXor pn pq,bitXor qn pq,bitXor pn qn⟩ a.s c.s v (f n' z0)) (band pn qn)) false (eqNat sn m)) false (eqNat sn 0)) (eqNat (band z0 g) g)) (Nat.sub z_ac w)) (bor x y))) (Nat.add z (band a.w.c c.w.c))) (@brec (λ_=>Bool) true (@brec (λ_=>Bool) false (eqNat (band a.tN c.w.sp0) 0) (eqNat (band a.t0 c.w.spN) 0)) d)
def ev (thr:Nat)(d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @brec (λ_=>Bool) false ((λ z_ac => (λ go => @brec (λ_=>Bool) (@brec (λ_=>Bool) false (@brec (λ_=>Bool) false (go (bor a.s c.s) (bor a.p c.p) (bor a.q c.q) (band a.w.a c.w.a) (bor a.w.b c.w.b)) (@brec (λ_=>Bool) (eqNat (band c.u a.q) 0) true c.u0)) (@brec (λ_=>Bool) (eqNat (band a.u c.q) 0) true a.u0)) true (@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) false (@brec (λ_=>Bool) false (go (band a.s c.s) (band a.p c.p) (band a.q c.q) (bor a.w.a c.w.a) (band a.w.b c.w.b)) (@brec (λ_=>Bool) (eqNat (band c.u a.p) c.u) true c.u0)) (@brec (λ_=>Bool) (eqNat (band a.u c.p) a.u) true a.u0)) false (leNat c.s thr)) false (leNat a.s thr))) (λ sn pn qn x y => @brec (λ_=>Bool) ((λ w=>(λ z0 => @brec (λ_=>Bool) false (@brec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>y5 ⟨sn,x,y,bor x y,0,pn,qn,bitXor pn pq,bitXor qn pq,bitXor pn qn⟩ a.s c.s v (f n' z0)) (band pn qn)) false (eqNat sn m)) (eqNat (band z0 g) g)) (Nat.sub z_ac w)) (bor x y)) false (leNat sn thr))) (Nat.add z (band a.w.c c.w.c))) (@brec (λ_=>Bool) true (@brec (λ_=>Bool) false (eqNat (band a.tN c.w.sp0) 0) (eqNat (band a.t0 c.w.spN) 0)) d)
def p8 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@brec (λ_=>Bool) (jh) (true) (p c))) (xs))
def ie (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@brec (λ_=>Bool) (ih) (true) (p8 (h a) r))) (xs))
def fd (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@brec (λ_=>Bool) ih (p8 (λ c=>@brec (λ_=>Bool) (h a c) false (eqNat c.s q)) xs) (eqNat a.s q)) xs
def fg (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@brec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@brec (λ_=>Bool) jh (h a c) (eqNat c.s q')) xs) (eqNat a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@brec (λ_=>List X) (a :: ih) ih a.r0) xs
def cm (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@brec (λ_=>Bool) (ih (a :: zs)) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih zs) true (p8 (h a) zs)) true (p8 (h a) r)) a.r0) xs []
def pu (h:X->X->Bool)(xs:List X):Bool:=ie h (fs xs)
def md (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@brec (λ_=>Bool) (ih) (true) ((@brec (λ_=>Bool) ((st (bitXor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>w5 ⟨s,a.b,a.a,a.c,0,bitXor a.p l,bitXor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v=>(@brec (λ_=>Bool) ((@brec (λ_=>Bool) (false) (c7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z a.c)) (leNat (Nat.succ n) e))) (true) ((@brec (λ_=>Bool) (false) (c7 (f s) g n (p7 a.s v) z) (leNat n e)))))))))) (false) (eqNat (Nat.succ a.s) q))))) (r))
def x0 (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (bitXor l b)) (λ w _ ih a b k=>ih (bor a w.sp0) (bor b (band a w.sp0)) k) v
def x8 (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@brec (λ_=>Bool) ih true (@brec (λ_=>Bool) (@brec (λ_=>Bool) false ((λ okRm=>(λ okKp => @brec (λ_=>Bool) false (st (bitXor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => w5 ⟨s,a.b,a.a,a.c,0,bitXor a.p l,bitXor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' => @brec (λ_=>Bool) (@brec (λ_=>Bool) false (c7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@brec (λ_=>Bool) false (c7 (f s) g n (p7 a.s v') z1) okRm))))) (@brec (λ_=>Bool) okKp true okRm)) (leNat (Nat.succ n) e)) (@brec (λ_=>Bool) false (eqNat (band a.sp0 o0) 0) (leNat n e))) (eqNat (band a.spN miss) miss)) false (eqNat (Nat.succ a.s) q))) r
def pg (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := x0 l v 0 0 (λ c0 o0=>x8 f l m g e n z q (bitXor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def d6 (d:Bool)(l:Nat)(v:List W):Nat:=bitXor l (dv d l v)
def t7 (f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @brec (λ_=>Bool) (go (kt d f m g (Nat.pred n) z v) (rk d o tw2 v)) ((λ h=>@brec (λ_=>Bool) (go (ib d (f1 h)) (rk d o tw2 v)) (go (ib d h) (rk d o tw2 v)) (leNat (Nat.succ n) e)) (sh f m g e (Nat.pred n) z v)) (leNat n e)
def gy (thr:Nat)(f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @brec (λ_=>Bool) (go (ev thr d f m g (Nat.pred n) z v) (rk d o tw2 v)) ((λ h=>@brec (λ_=>Bool) (go (ib d (f1 h)) (rk d o tw2 v)) (go (ib d h) (rk d o tw2 v)) (leNat (Nat.succ n) e)) (lx thr f m g e (Nat.pred n) z v)) (leNat n e)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: ih) v
def k5 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@brec (λ_=>Nat) ih (@brec (λ_=>Nat) w.s ih (leNat w.s ih)) (eqNat w.r 0)) v
def sx (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @brec (λ_=>Bool) (@brec (λ_=>Bool) false b (eqNat (qj d v) l)) b d
def f3 (l o:Nat)(w:W):Bool := (λ u=>@brec (λ_=>Bool) (@brec (λ_=>Bool) true false (eqNat (band u w.s) u)) false (eqNat (band u w.s) 0)) (band (sp true l w.s) o)
def i9 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@brec (λ_=>Bool) ih true (f3 l o w)) v
def f4 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@brec (λ_=>Bool) (ih seen) (@brec (λ_=>Bool) (ih true) true seen) (f3 l o w)) v
def f8 (d:Bool)(l e n:Nat)(v:List W):Bool:=@brec (λ_=>Bool) false (eqNat (qj d v) l) (leNat n e)
def a9 (a b:BV):Bool := @brec (λ_=>Bool) true (@brec (λ_=>Bool) true (@brec (λ_=>Bool) (@brec (λ_=>Bool) true false (eqNat (band a.g0 b.g0) 0)) false (eqNat (band a.g1 b.g1) 0)) (eqNat (band a.g0 b.g1) 0)) (eqNat (band a.g1 b.g0) 0)
def e6 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @brec (λ_=>Bool) true (@brec (λ_=>Bool) true (@brec (λ_=>Bool) (@brec (λ_=>Bool) true ih (eqNat (band f.g0 e.g0) 0)) ih (eqNat (band f.g1 e.g1) 0)) (eqNat (band f.g0 e.g1) 0)) (eqNat (band f.g1 e.g0) 0)) m
def t9 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@brec (λ_=>Bool) ih true (e6 f t)) m
def x3 (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih => @brec (λ_=>List BV) (e :: ih) (@brec (λ_=>List BV) (e :: ih) (@brec (λ_=>List BV) (@brec (λ_=>List BV) (e :: ih) ih (eqNat (band f.g0 e.g0) 0)) ih (eqNat (band f.g1 e.g1) 0)) (eqNat (band f.g0 e.g1) 0)) (eqNat (band f.g1 e.g0) 0)) m
def ri (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (t9 (x3 f t))) t1) t) m
def gb (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (ri (x3 f t))) t2) t1) t) m
def j0 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def cf (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih S O (c :: R)) (ih (j0 c.a S) (j0 c.b O) R) (e6 f c.b)) (@brec (λ_=>Bool) (ih (j0 c.b S) (j0 c.a O) R) false (e6 f c.b)) (e6 f c.a)) cs
def ja (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>cf ih f cs [f] [] []) m
def k7 (ρ:BV->BV->Bool)(f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@brec (λ_=>Bool) ih true (ρ f e)) m
def jx (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@brec (λ_=>Bool) ih true (k7 ρ f t)) m
def dg (ρ:BV->BV->Bool)(f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@brec (λ_=>List BV) ih (e :: ih) (ρ f e)) m
def rj (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (jx ρ (dg ρ f t))) t1) t) m
def kd (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@brec (λ_=>Bool) ih true (rj ρ (dg ρ f t))) t2) t1) t) m
def x7 (ρ:BV->BV->Bool)(k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih S O (c :: R)) (ih (j0 c.a S) (j0 c.b O) R) (k7 ρ f c.b)) (@brec (λ_=>Bool) (ih (j0 c.b S) (j0 c.a O) R) false (k7 ρ f c.b)) (k7 ρ f c.a)) cs
def lh (ρ:BV->BV->Bool)(m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>x7 ρ ih f cs [f] [] []) m
def a6 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>eqNat k 0) (λ w _ ih k=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (ih (Nat.pred k)) true (eqNat k 1)) (ih k) (eqNat (band w.spN o) 0)) (ih k) (eqNat (band w.sp0 o) 0)) v
def g3 (o:Nat)(w:W):BV := (λ fp fn=>⟨bor (band fp HX) (band fn HY),bor (band fn HX) (band fp HY)⟩) (Nat.add (band w.sp0 o) AA) (Nat.add (band w.spN o) AA)
def b7 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@brec (λ_=>List BV) ((λ u1=>@brec (λ_=>List BV) ((λ fp fn=>⟨bor (band fp HX) (band fn HY),bor (band fn HX) (band fp HY)⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (eqNat u1 0)) (band w.spN o)) ih (eqNat u0 0)) (band w.sp0 o)) v
def m4 (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @brec (λ_=>Bool) ((λ f0=>@brec (λ_=>Bool) (@brec (λ_=>Bool) ((λ f1=>@brec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (c6 f1 m)) (e8 (Nat.add u1 AA))) (ih (f0 :: m)) (eqNat u1 0)) true (c6 f0 m)) (e8 (Nat.add u0 AA))) (@brec (λ_=>Bool) ((λ f1=>@brec (λ_=>Bool) (ih (f1 :: m)) true (c6 f1 m)) (e8 (Nat.add u1 AA))) (ih m) (eqNat u1 0)) (eqNat u0 0)) (band w.spN o)) (band w.sp0 o)) v
def s0 (b:BV):BV:=⟨b.g0,b.g1⟩
def qg (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>x7 a9 ih f cs [f] [s0 f] []) m
def qh (a b:BV):Bool:=a9 a b&&a9 a (s0 b)
def uc (o:Nat)(v:List W)(b:Bool):Bool:=@brec (λ_=>Bool) false b (qg (b7 o v) [])
def mq (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (bor a x) (bor b (band a x))) xs
def nf (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>bor x ih) xs
def mi (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def uw (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@brec (λ_=>Option (List W)) (@brec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (eqNat (band u w.spN) 0)) (@brec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (eqNat (band u w.spN) 0)) (eqNat (band u w.sp0) 0)) (band w.c o)) ih) v
def ik (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@brec (λ_=>Bool) ((λ f=>@brec (λ_=>Bool) (ih (f :: m)) true (gi f m)) (Nat.add u AA)) (ih m) (eqNat u 0)) (band w.c o)) v
def jl (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@brec (λ_=>Nat) (bor (band w.c o) ih) ih (eqNat (band (band w.c o) w.spN) 0)) v
def si (o:Nat)(v:List W):Bool := (λ u=>@brec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@brec (λ_=>Bool) ih true (!eqNat (band (band w.c o) w.sp0) 0&&w4 (Nat.add u AA) (Nat.add (band w.c o) AA))) v) false (eqNat u 0)) (jl o v)
def ug (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@brec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@brec (λ_=>Bool) (k v') (ik o v []||(eqNat t 1&&si o v)) (last||eqNat (mi v') (mi v))) (uw o v)) (eqNat (nf xs) l)) (bitXor l (mq xs 0 0))) (v.map W.c)
def tq (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>ug l t v true (λ_=>false)) (λ_ ih v=>ug l t v false ih) fuel v
def jj (v:List W):List W:=v.map (λ w=>{w with c:=bor w.sp0 w.spN})
def y0 (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@brec (λ_=>Bool) ((λ r=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (F 1) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (F 0) (F 1) (a6 o v 2)) d) (eqNat r 1)) false (eqNat r 0)) (dd m [])) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (F 0) (F 1) (a6 o v 2)) d) (t6 m)) (g8 d o v)
def j6 (o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@brec (λ_=>Bool) ((λ r=>@brec (λ_=>Bool) (@brec (λ_=>Bool) (F 1) (F 0) (eqNat r 1)) false (eqNat r 0)) (dd m [])) (F 0) (t6 m)) (g8 true o v)
def f5 (o:Nat)(v:List W)(F:Nat->Bool):List W->List BV->Bool := @List.rec _ (λ_=>List BV->Bool) (λ bs=>@List.rec _ (λ_=>Bool) (j6 o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@brec (λ_=>Bool) (F 0) false (m4 o v [])) (λ_ _ _=>@brec (λ_=>Bool) (F 1) false (m4 o v [])) t1) bs) (λ w _ ih bs=>(λ u0=>@brec (λ_=>Bool) ((λ u1=>@brec (λ_=>Bool) ((λ fp fn=>(λ b=>@List.rec _ (λ_=>Bool) (ih [b]) (λ_ _ _=>@brec (λ_=>Bool) (ih (b :: bs)) false (e6 b bs)) bs) ⟨bor (band fp HX) (band fn HY),bor (band fn HX) (band fp HY)⟩) (Nat.add u0 AA) (Nat.add u1 AA)) (ih bs) (eqNat u1 0)) (band w.spN o)) (ih bs) (eqNat u0 0)) (band w.sp0 o))
def ml (t l:Nat)(d:Bool)(e n o:Nat)(v:List W)(F:Nat->Bool):Bool := @brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (F 0) false (qi (g8 d o v))) (leNat 6 n)) (eqNat (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (F 0) false (nc (g8 d o v))) (leNat 5 n)) false (@brec (λ_=>Bool) (@brec (λ_=>Bool) false (kd qh (b7 o v)) (d&&a6 o v 4)) (@brec (λ_=>Bool) false (gb (b7 o v)) (a6 o v 4)) (eqNat t 1))) (leNat 4 n)) (eqNat (Nat.succ (Nat.succ (Nat.succ n))) e)) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (F 0) (@brec (λ_=>Bool) (F 0) false (na (g8 d o v))) (leNat 4 n)) false (@brec (λ_=>Bool) (@brec (λ_=>Bool) false (@brec (λ_=>Bool) true false (lh qh (b7 o v) [])) (d&&a6 o v 3)) (@brec (λ_=>Bool) false (@brec (λ_=>Bool) true false (ja (b7 o v) [])) (a6 o v 3)) (eqNat t 1))) (leNat 3 n)) (eqNat (Nat.succ (Nat.succ n)) e)) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (y0 d o v F) (@brec (λ_=>Bool) (uc o v (y0 d o v F)) false (m4 o v [])) (d&&a6 o v 1)) (f5 o v F v []) (eqNat t 1)) (eqNat (Nat.succ n) e)) (@brec (λ_=>Bool) (@brec (λ_=>Bool) (F 0) false (w3 d o v [])) (@brec (λ_=>Bool) (F 0) false (a6 o v 1||tq l t 4 (jj v))) d) (eqNat n e)
def iw (t l e n:Nat)(v:List W)(F:Nat->Nat->Nat->Bool):Bool := @brec (λ_=>Bool) false ((λ d=>@brec (λ_=>Bool) (ek l v 0 0 (λ o=>ml t l false e n o v (F o 0))) (el l v 0 0 0 (λ o tw2=>ml t l true e n o v (F o tw2))) d) (pos t)) (leNat n e)
def ci (d:Bool)(l:Nat)(f:Nat->Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @brec (λ_=>Bool) (pg f l m g e n z q v) (md (λ q n' z v=>cv true l v (f q n' z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->Nat->List W->Bool)(l m g k t z n o tw2:Nat)(v:List W)(y:Nat):Bool := @brec (λ_=>Bool) (sx t (λ s=>(λ v'=>ci (pos s) l (λ q n1 z v=>iw s l (Nat.sub k s) n1 v (λ o1 tw1 y => @brec (λ_=>Bool) (sx s (λ s=>ci (pos s) l (λ q' n2 z v=>iw s l (Nat.sub (Nat.sub k 1) s) n2 v (λ o2 tw2' y => t7 (F (Nat.sub k 3) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) n2 o2 tw2' z v (fg q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 z (Nat.succ q) v)) true (t7 (F (Nat.sub k 2) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 o1 tw1 z v (fd q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (t7 (F (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v cm)
def gq (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>f8 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@brec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>mv ih l m g k t z n o tw2 v y)) (f8 (pos t) l (Nat.sub (Nat.succ k) t) n v) (leNat n 1)) fuel
def dn (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>f8 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@brec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @brec (λ_=>Bool) (mv (gq l m g K) l m g k t z n o tw2 v y) true (gy (k5 v) (ih (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v pu))) (f8 (pos t) l (Nat.sub (Nat.succ k) t) n v) (leNat n 1)) fuel
end core
lemma bR (c e t:J):(@brec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma u7 (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma kl (v:Y W):sg v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ v ih=>change Nat.succ (sg v)=_;rw[ih];rfl
lemma nl (a b:ℕ):band a b=a&&&b:=rfl
lemma no (a b:ℕ):bor a b=a|||b:=rfl
lemma nx (a b:ℕ):bitXor a b=a^^^b:=rfl
lemma kn (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma b4 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&a8 NN d s i):=by
 cases d<;>simp[sp,a8,nl,nx,kn,C9] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma h9 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(bor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma iu (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(i7 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(i7 d l v (bor a (sp d l w.s)) (bor b (band a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,D1,A3,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,B8.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[B2] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma mn (d:J)(l i:ℕ)(v:Y W)(h:(dv d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (iu d l i v 0 0 h).2.2
def r4 (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma r4.mem {v:Y W}{S:I ℕ}(h:r4 v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma r4.inj {v:Y W}{S:I ℕ}(h:r4 v S){w f:W}(j:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 j d e
lemma r4.card {v:Y W}{S:I ℕ}(h:r4 v S):S.card=v.length:=by rw[<-h.2,J6 h.1,F6]
lemma n5 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:r4 v S){w:W}(j:w∈v)(f:(band (sp d l w.s) (d6 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,d6,nx,A3,B4,A9,b4] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(dv d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=mn d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall j hw' (λ e=>hne (by rw[e]));simp only[b4,hl,hs,H9,true_and] at this;simpa using this
lemma dh {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(k:r4 r S){w:W}(n:w∈r) : ∃ u p,u6 d l (d6 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨band (sp false l w.s) (d6 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=n5 k n (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A3,b4,A9] at hi;have hs:=hi.1.2;revert hs;simp only[a8,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@brec (λ_=>ℕ) (en false l (d6 true l r) w) (en true l (d6 true l r) w)
      (eqNat (band (sp false l w.s) (d6 true l r)) 0):ℕ)=u+AA∧_
   cases h0:eqNat (band (sp false l w.s) (d6 true l r)) 0
   · refine⟨band (sp false l w.s) (d6 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A3,b4,A9] at e
     obtain⟨q1,q2⟩:=n5 k n (d:=true) (by
      simp only[nl,A3,b4,A9]
      exact⟨⟨e.1.1,n0 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[a8,cond_false];cases w.s.testBit i<;>simp
   · refine⟨band (sp true l w.s) (d6 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=n5 k n (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:band (sp false l w.s) (d6 true l r)=0:=A2 h0;by_contra hwt;have j:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A3,b4,A9] at e
     have f:(band (sp false l w.s) (d6 true l r)).testBit i=true:=by simp only[nl,A3,b4,A9];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[a8,cond_true,cond_false,j];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def iq : List (ℕ × ℕ):=[(24,34),(34,44),(44,54),(54,64),(64,74),(74,84),(84,94),(94,104),(104,114),(114,124),(124,134),(134,144),(144,154),(154,164),(164,174),(174,184)]
def ir : List (ℕ × ℕ):=[(184,201),(201,218),(218,235),(235,252),(252,269),(269,286),(286,303),(303,320),(320,337)]
def ku (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j7 : iq.all ku=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j8 : ir.all ku=true:=by decide +kernel
def bp (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc : HX=bp iq:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma re : HY=bp ir:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mr : HX&&&HY=0:=by decide +kernel
lemma n7 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(bp L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[bp] at d
 | cons s L ih =>
  change(2 ^ s.2|||bp L).testBit h=true at d;rw[D1,Nat.testBit_two_pow,E3] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma ti {u A p h:ℕ}(t:p< h)(n:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(j:u.testBit p=false)(k:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A7;intro i;simp only[J1]
  by_cases h1:i< p
  · simp[h1,show i< h by omega]
  · by_cases h2:i< h
    · rcases Nat.lt_or_ge p i with h3|h3
      · simp[h1,hno i h3 h2]
      · obtain rfl:i=p:=by omega
        simp[j]
    · simp[h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p);have l2:=Nat.mod_lt A (Nat.two_pow_pos p);have e:u % 2 ^ h+A % 2 ^ h< 2 ^ h:=by rw[e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
  have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h);rw[Nat.mul_add];omega
  rw[this,H5 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K2];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K2];simp
 rw[e2] at k;simp[Nat.testBit_zero] at k b1 b2;omega
def te (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def bl (l s:ℕ):Prop:=(∀ i j,te iq i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,te ir i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma b8 {L:Y (ℕ × ℕ)}(e:L.all ku=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=C6.1 e s f;simp only[ku,A9,F5,E1] at h;refine ti h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma bv (a b:ℕ):w4 a b=w4 b a:=by
 have h1:band (band a HX) b=band (band b HX) a:=by apply A7;intro i;simp only[nl,A3];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:band a b=band b a:=F2 a b;simp only[w4,h1,h2]
lemma x4 {f e:ℕ}(h:w4 f e=true) : (∃ s∈iq,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈ir,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,eqNat (band (band f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=D8 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:band (band f HX) e=band (band f e) HX:=by apply A7;intro i;simp only[nl,A3];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[w4,k,bR] at h
 cases h1:eqNat (band (band f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,E7] at h
 | false =>
  cases h2:eqNat (band (band f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,E7] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[rc] at a3;rw[re] at b3;obtain⟨s,hs,rfl⟩:=n7 a3;obtain⟨s',hs',rfl⟩:=n7 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma bx {f:ℕ}{m:Y ℕ}(h:∀ e∈m,w4 f e=false):gi f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@brec (λ_=>J) (gi f m) true (w4 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma be (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma rn {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[be,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma ju (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma g9 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma p6 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[ju];exact g9 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma ii {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=rn λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=rn λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[be,be];apply A7;intro i;rw[A3,H5 _ h1,H5 _ h2]
  split_ifs with hi
  · rw[<-A3,ih]
  · rw[<-A3,h3]
def cd (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma rp {n:ℕ}:∀ {x:ℕ},cd n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A7;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:cd n (x % 2 ^ (5*n)):=by intro i hi;simp only[J1,A9,F5] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A7;intro i;rw[K2]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[be,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine g9 λ j hj=>?_;rw[J1];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma ce {n x y:ℕ}(d:cd n x):cd n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma et {n x y:ℕ}(d:cd n x)(e:cd n y):cd n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma k6 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma g7 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma h8 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:cd P.length w.a
 pb:cd P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):cd P.length w.c:=by rw[h.ec];exact et h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : l8 (P.getD j 0) w.s:=by rw[h.ec,D1,E3] at d;exact d.elim (λ h1=>A5 (h.ca j e h1)) (λ h1=>A6 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=band w.s l
 eq:w.q=band (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=bitXor w.q (band w.p w.q)
 es1:w.sp1=bitXor w.p w.q
lemma ly (l s a b c r:ℕ):SpOk l (nv l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl,rfl⟩;apply A7;intro i;simp only[nv,b4,nl,nx,kn,B4,A3,C9]
 cases l.testBit i
 · simp
 · simp only[G6,H9,a8,B1]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cq {l:ℕ}{w:W}(h:SpOk l w)(d:J):mh d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A7;intro i;change w.sp1.testBit i=(sp true l w.s).testBit i;rw[h.es1,h.ep,h.eq];simp only[b4,nl,nx,kn,B4,A3,C9]
   cases l.testBit i
   · simp
   · simp only[G6,H9,a8,A8]
lemma em {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):qj d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>change bor (mh d w) (qj d v)=bor (sp d l w.s) (cov d l v);rw[cq (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
def s8 (v:List W):ℕ->ℕ->ℕ->ℕ := @List.rec _ (λ_=>ℕ->ℕ->ℕ->ℕ) (λ_ b c3=>bitXor b c3) (λ w _ ih a b c3=>ih (bor a w.sp1) (bor b (band a w.sp1)) (bor c3 (band b w.sp1))) v
def f6 (d:Bool)(v:List W):ℕ:=bif d then s8 v 0 0 0 else 0
lemma jd {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,ek l v a b k=@brec (λ_=>J) false (k (bitXor l (i7 false l v a b))) (eqNat (bor a (cov false l v)) l):=by
 induction v with
 | nil=>intro a b k;change @brec (λ_=>J) false (k (bitXor l b)) (eqNat a l)=_;rw[show bor a (cov false l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b k;change ek l v (bor a w.sp0) (bor b (band a w.sp0)) k=_;rw[(d w (by simp)).es0,ih (λ u hu=>d u (by simp[hu]))];change @brec (λ_=>J) false (k (bitXor l (i7 false l (w :: v) a b))) (eqNat (bor (bor a (sp false l w.s)) (cov false l v)) l)=_;rw[show bor (bor a (sp false l w.s)) (cov false l v)=bor a (bor (sp false l w.s) (cov false l v)) from Nat.or_assoc _ _ _];rfl
lemma je {l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b c3 k,el l v a b c3 k=@brec (λ_=>J) false (k (bitXor l (i7 true l v a b)) (s8 v a b c3)) (eqNat (bor a (cov true l v)) l):=by
 induction v with
 | nil=>intro a b c3 k;change @brec (λ_=>J) false (k (bitXor l b) (bitXor b c3)) (eqNat a l)=_;rw[show bor a (cov true l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b c3 k;have hw:w.sp1=sp true l w.s:=cq (d:=true) (e w (by simp));change el l v (bor a w.sp1) (bor b (band a w.sp1)) (bor c3 (band b w.sp1)) k=_;rw[ih (λ u hu=>e u (by simp[hu]))];change @brec (λ_=>J) false (k (bitXor l (i7 true l v (bor a w.sp1) (bor b (band a w.sp1)))) (s8 (w :: v) a b c3)) (eqNat (bor (bor a w.sp1) (cov true l v)) l)=_;rw[hw];change @brec (λ_=>J) false (k (bitXor l (i7 true l (w :: v) a b)) (s8 (w :: v) a b c3)) (eqNat (bor (bor a (sp true l w.s)) (cov true l v)) l)=_;rw[show bor (bor a (sp true l w.s)) (cov true l v)=bor a (bor (sp true l w.s) (cov true l v)) from Nat.or_assoc _ _ _];rfl
def sz (k:ℕ):Bool × Bool × Bool:=match k with|0=>(false,false,false)|1=>(true,false,false)|2=>(true,true,false)|_=>(true,true,true)
lemma mm (i:ℕ)(v:Y W):∀ k a b c3,(a.testBit i,b.testBit i,c3.testBit i)=sz k -> (s8 v a b c3).testBit i=decide (k+(v.filter (λ w=>w.sp1.testBit i)).length=2):=by
 induction v with
 | nil =>intro k a b c3 h;change(bitXor b c3).testBit i=decide (k+0=2);rw[nx,B4];rcases k with _|_|_|k<;>simp_all[sz]
 | cons w v ih =>
  intro k a b c3 h;change(s8 v (bor a w.sp1) (bor b (band a w.sp1)) (bor c3 (band b w.sp1))).testBit i=_;rw[C5]
  cases hw:w.sp1.testBit i with
  | false =>
   have h':((bor a w.sp1).testBit i,(bor b (band a w.sp1)).testBit i,(bor c3 (band b w.sp1)).testBit i)=sz k:=by simp only[no,nl,D1,A3,hw,Bool.and_false,Bool.or_false];exact h
   simpa[hw] using ih k _ _ _ h'
  | true =>
   have h':((bor a w.sp1).testBit i,(bor b (band a w.sp1)).testBit i,(bor c3 (band b w.sp1)).testBit i)=sz (k+1):=by
    simp only[no,nl,D1,A3,hw,G6,Bool.or_true]
    rcases k with _|_|_|k<;>simp_all[sz]
   have:=ih (k+1) _ _ _ h';simp only[hw,ite_true,G2] at this⊢;rwa[show k+((v.filter (λ w=>w.sp1.testBit i)).length+1)=k+1+(v.filter (λ w=>w.sp1.testBit i)).length by omega]
lemma qy {v:Y W}{i:ℕ}(h:(s8 v 0 0 0).testBit i=true):(v.filter (λ w=>w.sp1.testBit i)).length=2:=by have:=mm i v 0 0 0 0 (by simp[sz]);rw[h] at this;simpa using this.symm
lemma py {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,kn,B4,A3,C9,b4]
 cases d:l.testBit i
 · simp
 · obtain⟨f,j⟩:=e i d;simp only[d,H9,G6,a8,B1,B4,f,j]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:r4 v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,bl l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma u9 {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:r4 v S)(f:∀ w∈v,WOk P w)(z:Cl P T k b t S)(hm:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>z j hj q h hs
 have:cnt v j≤ (S.filter (l8 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[g7,ih,C5,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-F6 W.s,<-J6 (d.1.sublist (E2.map _))];apply G0;intro x hx;simp only[E9,D0,B7] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma np {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : eqNat (band z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=u9 X e.rep e.wok hc n h;rw[nl,hz,X.hg,ii];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma f7 {f:ℕ->ℕ->Y W->J}{n z t k e:ℕ}{r:Y W}{S:I ℕ}{j:(Y W->J)->J}(d:∀ h,j h=h r)(hr:StOk P T l k t z r S)(hm:Min R m T e t S)(v:e≤ k)(h:c7 f g n j z=false):f n z r=false:=by simp only[c7,bR,u7,np X hr hm v,cond_true,d] at h;exact h
end sound
lemma z7 (x:ℕ){v:Y W}(j:(v.map W.s).Nodup):∀ h,p7 x v h=h (v.filter (λ w=>!(eqNat w.s x||eqNat w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B5,B9] at j;change(@brec (λ_=>J) (p7 x v (λ r=>h (w :: r))) (h v) (eqNat w.s x):J)=_;rw[bR,C5]
  cases k:eqNat w.s x with
  | false=>simp[ih j.2]
  | true =>
   have d:=A2 k
   have hf:v.filter (λ u=>!eqNat u.s x)=v:=List.filter_eq_self.2 λ u hu=>by
    have f:u.s≠x:=λ e=>j.1 (by rw[d,<-e];exact C4 hu);simp[B6.2 λ h0=>f (A2 h0)]
   simp[hf]
lemma tx (x y:ℕ){v:Y W}(f:(v.map W.s).Nodup):∀ h,rm x y v h=h (v.filter (λ w=>!(eqNat w.s x||eqNat w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B5,B9] at f;change(@brec (λ_=>J) (@brec (λ_=>J) (rm x y v (λ r=>h (w :: r))) (p7 x v h) (eqNat w.s y)) (p7 y v h) (eqNat w.s x):J)=_;rw[bR,bR,C5]
  cases n:eqNat w.s x with
  | true =>have j:=A2 n;simp only[Bool.true_or,J4,A8,z7 y f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠x:=λ e=>f.1 (by rw[j,<-e];exact C4 hu);simp[B6.2 λ h0=>d (A2 h0)]
  | false =>
   cases t:eqNat w.s y with
   | true =>have k:=A2 t;simp only[Bool.false_or,J4,B1,A8,z7 x f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠y:=λ e=>f.1 (by rw[k,<-e];exact C4 hu);simp[B6.2 λ h0=>d (A2 h0)]
   | false=>simp[ih f.2]
lemma m8 (o:W)(x:ℕ)(n:o.s≠x){v:Y W}(f:(v.map W.s).Nodup)(j:∀ w∈v,w.s≠o.s) : ∀ h,y4 o x v h=w5 o v (λ r0=>p7 x r0 h):=by
 have d:eqNat o.s x=false:=B6.2 λ h0=>n (A2 h0)
 induction v with
 | nil=>intro h;change h [o]=@brec (λ_=>J) (h [o]) (h []) (eqNat o.s x);rw[d]
 | cons w t ih =>
  intro h;simp only[B5,B9] at f;have e:∀ u∈t,u.s≠o.s:=λ u hu=>j u (by simp[hu])
  change @brec (λ_=>J)
   (@brec (λ_=>J) (y4 o x t (λ r=>h (w :: r))) (w5 o t h) (eqNat w.s x))
   (@brec (λ_=>J) (p7 x (w :: t) (λ r=>h (o :: r))) false (eqNat o.s w.s)) (leNat w.s o.s) =
   @brec (λ_=>J)
    (w5 o t (λ r=>@brec (λ_=>J) (p7 x r (λ r'=>h (w :: r'))) (h r) (eqNat w.s x)))
    (@brec (λ_=>J) (p7 x (o :: w :: t) h) false (eqNat o.s w.s)) (leNat w.s o.s)
  cases leNat w.s o.s with
  | false =>
   cases k:eqNat w.s x with
   | false=>exact ih f.2 e _
   | true=>rfl
  | true =>
   cases eqNat o.s w.s
   · change p7 x (w :: t) (λ r=>h (o :: r))=@brec (λ_=>J) (p7 x (w :: t) (λ r=>h (o :: r))) (h (w :: t)) (eqNat o.s x);rw[d]
   · rfl
lemma dm (o:W)(x y:ℕ)(k:o.s≠x)(n:o.s≠y){v:Y W}(j:(v.map W.s).Nodup)(z:∀ w∈v,w.s≠o.s) : ∀ h,y5 o x y v h=w5 o v (λ r0=>rm x y r0 h):=by
 have e:eqNat o.s x=false:=B6.2 λ h0=>k (A2 h0);have f:eqNat o.s y=false:=B6.2 λ h0=>n (A2 h0)
 induction v with
 | nil =>intro h;change h [o]=@brec (λ_=>J) (@brec (λ_=>J) (h [o]) (h []) (eqNat o.s y)) (h []) (eqNat o.s x);rw[e,f]
 | cons w t ih =>
  intro h;simp only[B5,B9] at j;have d:∀ u∈t,u.s≠o.s:=λ u hu=>z u (by simp[hu])
  change @brec (λ_=>J)
   (@brec (λ_=>J) (@brec (λ_=>J) (y5 o x y t (λ r=>h (w :: r))) (y4 o x t h) (eqNat w.s y)) (y4 o y t h) (eqNat w.s x))
   (@brec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) false (eqNat o.s w.s)) (leNat w.s o.s) =
   @brec (λ_=>J)
    (w5 o t (λ r=>@brec (λ_=>J) (@brec (λ_=>J) (rm x y r (λ r'=>h (w :: r'))) (p7 x r h) (eqNat w.s y)) (p7 y r h) (eqNat w.s x)))
    (@brec (λ_=>J) (rm x y (o :: w :: t) h) false (eqNat o.s w.s)) (leNat w.s o.s)
  cases leNat w.s o.s with
  | false =>
   cases eqNat w.s x with
   | true=>exact m8 o y n j.2 d _
   | false =>
    cases eqNat w.s y with
    | true=>exact m8 o x k j.2 d _
    | false=>exact ih j.2 d _
  | true =>
   cases eqNat o.s w.s
   · change rm x y (w :: t) (λ r=>h (o :: r))=@brec (λ_=>J) (@brec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) (p7 x (w :: t) h) (eqNat o.s y)) (p7 y (w :: t) h) (eqNat o.s x);rw[e,f]
   · rfl
lemma cc (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,w5 o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,w5 o (w :: v) h=bif leNat w.s o.s then (bif eqNat o.s w.s then false else h (o :: w :: v)) else w5 o v (λ r=>h (w :: r)):=by
   intro h
   change(@brec (λ_=>J) (w5 o v (λ r=>h (w :: r)))
    (@brec (λ_=>J) (h (o :: w :: v)) false (eqNat o.s w.s)) (leNat w.s o.s):J)=_
   rw[bR,bR]
  cases hb:leNat w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:eqNat o.s w.s=false:=B6.2 λ h=>d w (by simp) (A2 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma d9 {v:Y W}(j:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!eqNat w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B5,B9,D0,not_exists,not_and] at j;have f:∀ x y:ℕ,x≠y->eqNat x y=false:=λ x y h=>B6.2 λ h'=>h (A2 h');simp only[B2] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!eqNat w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (j.1 w' hw')];rfl
    rw[C5,this];simp
  · rw[C5,f w.s a.s (λ e=>j.1 a d e.symm)];simp only[Bool.not_false,if_true];exact(List.Perm.swap _ _ _).trans ((ih j.2 d).cons w)
lemma qk {v:Y W}{x y:ℕ}:v.filter (λ w=>!(eqNat w.s x||eqNat w.s y)) = (v.filter (λ w=>!eqNat w.s x)).filter (λ w=>!eqNat w.s y):=by rw[List.filter_filter];congr 1;funext w;cases eqNat w.s x<;>cases eqNat w.s y<;>rfl
lemma ay {v:Y W}{x:ℕ}:v.filter (λ w=>!(eqNat w.s x||eqNat w.s x))=v.filter (λ w=>!eqNat w.s x):=by congr 1;funext w;cases eqNat w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=h8 h j;simp only[g7] at this;simp;omega
 | tf h=>have:=h8 h j;simp only[g7] at this;simp;omega
 | ft h=>have:=h8 h j;simp only[g7] at this;simp;omega
 | tt h=>have:=h8 h j;simp only[g7] at this;simp;omega
lemma Shape.mem {o a c:W}{v r:Y W}{ka e:J}(h:Shape o a c v ka e r){w:W}(d:w∈r):w=o∨w∈v:=by
 have:w∈o :: v:=by
  cases h with
  | ff h=>exact h.subset (by simp[d])
  | tf h=>exact h.subset (by simp[d])
  | ft h=>exact h.subset (by simp[d])
  | tt h=>exact h.subset (by simp[d])
 simpa using this
lemma Shape.len {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r) : r.length+(bif ka then 0 else 1)+(bif d then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this⊢;omega
 | tf h=>have:=h.length_eq;simp at this⊢;omega
 | ft h=>have:=h.length_eq;simp at this⊢;omega
 | tt h=>have:=h.length_eq;simp at this⊢;omega
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:r4 v S)(ha:a∈v)(hc:c∈v)(h0:a.s≠c.s)(ho:o.s∉S)(n:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):r4 r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B5,B9];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B5,B2,f]
 have t:=(f a.s).1 (C4 ha);have z:=(f c.s).1 (C4 hc);have j:a.s≠o.s:=λ e=>ho (e ▸ t);have k:c.s≠o.s:=λ e=>ho (e ▸ z)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B5,B9,B2,not_or] at hn;refine⟨hn.2.2,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B5,B2] at hx;rw[E9,n];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A6 (A6 h1)) with e|e
    · exact A5 e
    · exact A6 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A5 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) j
      · exact absurd (e'.symm.trans e) k
      · exact e'
    · rcases hx.2 (A6 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B5,B9] at hn;refine⟨hn.2,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B5,B2] at hx;rw[E9,n];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A6 h1) with e|e
    · exact A5 e
    · exact A6 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A6 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B5,B9] at hn;refine⟨hn.2,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B5,B2] at hx;rw[E9,n];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A6 h1) with e|e
    · exact A5 e
    · exact A6 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>j (e'.symm.trans e)
    · exact(hx.2 (A6 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[E9,n,hx];simp
lemma mg {o a c:W}{v r:Y W}(z:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(n:a∈v)(t:c∈v)(k:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(eqNat w.s a.s||eqNat w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(eqNat w.s c.s||eqNat w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(eqNat w.s a.s||eqNat w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B5,B9,D0,not_exists,not_and];exact⟨λ w hw=>z w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[n]);have j:c∈r:=e.symm.subset (by simp[t]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[qk];have h1:=d9 d f
   have h2:c∈r.filter (λ w=>!eqNat w.s a.s):=by rw[B7];refine⟨j,?_⟩;rw[B6.2 λ h=>k (A2 h).symm];rfl
   exact((d9 (d.sublist (E2.map _)) h2).cons a).trans (h1.trans e)
 · rw[ay];exact(d9 d j).trans e
 · rw[ay];exact(d9 d f).trans e
lemma kf {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=h8 (d9 e f) j
 have h2:c∈v.filter (λ w=>!eqNat w.s a.s):=by rw[B7];refine⟨k,?_⟩;rw[B6.2 λ h=>d (A2 h).symm];rfl
 have h3:=h8 (d9 (e.sublist (E2.map _)) h2) j;simp only[g7] at h1 h3;omega
lemma ke {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=h8 (d9 e d) j;simp only[g7] at h1;omega
def au (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,bitXor p pq,bitXor q pq,bitXor p q⟩) (band p q)) (bor a.p c.p) (bor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,bitXor p pq,bitXor q pq,bitXor p q⟩) (band p q)) (band a.p c.p) (band a.q c.q)
def a5 (d:Bool)(a c:W):W:=au 0 d a c
lemma cj (e:ℕ)(d:J)(a c:W):(au e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma ia {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (a5 d a c):=by
 have ep:(a5 d a c).p=band (a5 d a c).s l:=by cases d<;>(apply A7;intro i;simp only[a5,au,B1,A8,nl,no,A3,D1,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(a5 d a c).q=band (Nat.shiftRight (a5 d a c).s NN) l:=by cases d<;>(apply A7;intro i;simp only[a5,au,B1,A8,nl,no,kn,A3,D1,C9,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl,by cases d<;>rfl⟩
 have e:(a5 d a c).sp0=bitXor (a5 d a c).p (band (a5 d a c).p (a5 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A7;intro i;simp only[nl,nx,kn,b4,B4,A3,C9]
 cases l.testBit i
 · simp
 · simp only[G6,H9,a8,B1]
   cases (a5 d a c).s.testBit i<;>cases (a5 d a c).s.testBit (NN+i)<;>rfl
lemma q9 (d:J)(a c:W):(a5 d a c).s=op d a.s c.s:=cj 0 d a c
lemma qs {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (au k d a c):=by
 cases d
 · refine⟨et e.pa f.pa,ce e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[D1,E3] at h;rw[cj k,u8]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A3,A9] at h;rw[cj k,u8,e.cb j hj h.1,f.cb j hj h.2,bd]
 · refine⟨ce e.pa,et e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A3,A9] at h;rw[cj k,u8,e.ca j hj h.1,f.ca j hj h.2,bd]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[D1,E3] at h;rw[cj k,u8]
     rcases h with h|h
     · rw[e.cb j hj h];apply A7;intro i;simp[op]
     · rw[f.cb j hj h];apply A7;intro i;simp[op]
lemma sj {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (a5 d a c):=qs 0 d e f
lemma qt {l x y:ℕ}(d:J)(e:bl l x)(f:bl l y):bl l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[b6,b6,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[b6,b6,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma rz {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[rp (ce (y:=c.c) d.pc)];refine g9 λ j _=>?_;rw[A3];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma ak {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=rp d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma fy {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(b3:ka=decide (a.s∈S'))(c0:kc=decide (c.s∈S'))(h3:Shape (a5 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (a5 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> eqNat (band (z+(a.c&&&c.c) - (a5 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,a4,hz⟩:=n.bud;have c1:=u9 X n.rep n.wok a4 hm (by omega);have a3:a.s≠c.s:=hb.1;have c4:=hb.fresh hl hm.2;have b2:(a5 f a c).s∉S:=by rw[q9];exact λ h=>c4 (b5 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=sj f wa wc
 have a1:r4 r S':=by
  refine h3.rep n.rep ha hc a3 b2 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[q9] at b2⊢
  rw[e2,A4];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A6 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[b3,e2];simp[h]
      · rintro rfl;rw[c0,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h|h
      · have:=f1 h;rw[b3,F5,e2,A4] at this;rw[h];exact this
      · have:=f2 h;rw[c0,F5,e2,A4] at this;rw[h];exact this
      · exact A6 h
 have a2:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have b0:∀ w∈r,bl l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[q9];exact qt _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k b' t S':=by
  intro j hj q hq hsol;have g2:=c1 j hj;have h2:=kf ha hc n.rep.1 a3 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine a4 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=k6 a j;have:=k6 c j;omega
  · push Not at d;refine a4 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have c2:=hb.min hl hm.2;have h5:=u9 X a1 a2 h4 c2 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (a5 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=c1 j hj;have q2:=h5 j hj;have q3:=kf ha hc n.rep.1 a3 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=k6 a j;have q7:=k6 c j;have q8:=k6 (a5 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (a5 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (a5 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j):=by rw[hz,rz wa,ak wo,ju,p6];intro j hj;have:=h0 j hj;omega
 have b1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact ia f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨a1,a2,b0,b1,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact ak wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact ak wc
   have c3:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[k6]
   have f0:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[k6]
   rw[ea,ec,p6,p6]
   · exact g9 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=c3 j;have:=f0 j;omega
   · intro j hj;have:=h0 j hj;have:=c3 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact ak wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact ak wc|true=>simp[pk]
   rw[e1,e2,e3,p6,p6,nl,X.hg,ii];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=k6 a j;have q7:=k6 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=k6 a j;have:=k6 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=k6 a j;cases da<;>simp<;>omega
lemma kg {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:r4 v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(z:a∈v)(hk:a.s∉S')(hu:(band (sp (pos' t) l a.s) (d6 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨n,u1,u2⟩:=n5 hr z hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i n;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have j:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A4] at d
 have hg:a8 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have k:=u2 c.s hb.sub.2.1 j;revert hg k u1;unfold a8;simp only[b6]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def w6 (d:Bool)(l o tw2:ℕ)(w:W):X := ⟨w,w.s,w.p,w.q,band (sp d l w.s) o,eqNat w.r 0,eqNat (band (sp d l w.s) o) 0,band w.sp0 tw2,band w.spN tw2⟩
lemma dq {d:J}{l o e:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : rk d o e v=v.map (w6 d l o e):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,band (mh d w) o,eqNat w.r 0,eqNat (band (mh d w) o) 0,band w.sp0 e,band w.spN e⟩ :: rk d o e t=w6 d l o e w :: t.map (w6 d l o e);rw[ih (λ u hu=>f u (by simp[hu])),cq (f w (by simp))];rfl
lemma ls {l o:ℕ}{w:W}(e:SpOk l w)(f:eqNat (band w.sp0 o) 0=true) : Nat.add (band w.spN o) AA=u6 true l o w:=by
 have d:band (sp false l w.s) o=0:=by rw[<-e.es0];exact A2 f
 unfold u6;dsimp only;rw[d,E8];dsimp only;unfold en;congr 1;apply A7;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[e.esN,e.ep,e.eq];simp only[b4,a8,B1,A8,nl,nx,kn,A3,B4,C9,F3] at b0⊢
 cases hl:l.testBit i<;>cases h:w.s.testBit i<;>cases j:w.s.testBit (NN+i)<;>cases ho:o.testBit i<;>simp_all
lemma hitHF_mkHF' (f e:ℕ):b9 (e8 f) (e8 e)=w4 f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-D9,H0 f HX e,D9,G4,H0]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-D9,H0 f HY e,D9,G4]
 unfold b9 e8 w4;simp only[nl];rw[ex,ey]
lemma m3 (a b:HF):b9 a b=b9 b a:=by unfold b9;simp only[bR,nl];rw[F2 a.x b.x,F2 a.y b.y]
lemma bw (f:HF):c6 f []=false:=by cases f;rfl
lemma am (f e:HF)(m:Y HF):c6 f (e :: m)=@brec (λ_=>J) (c6 f m) true (b9 f e):=by
 cases f;cases e;unfold c6 b9;dsimp only
 cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>rfl
lemma jg (f:HF):m0 f []=[]:=by cases f;rfl
lemma gg (f e:HF)(m:Y HF):m0 f (e :: m)=@brec (λ_=>Y HF) (m0 f m) (e :: m0 f m) (b9 f e):=by
 cases f;cases e;unfold m0 b9;dsimp only
 cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>rfl
lemma hitsHF_false' {f:HF}{m:Y HF}(h:∀ e∈m,b9 f e=false):c6 f m=false:=by
 induction m with
 | nil=>exact bw f
 | cons e m ih=>rw[am,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma x6 {f:HF}{m:Y HF}(h:c6 f m=true):∃ e∈m,b9 f e=true:=by
 induction m with
 | nil=>rw[bw] at h;simp at h
 | cons e m ih =>
  rw[am] at h
  cases h1:b9 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma al {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : g8 d o v=(v.filter (λ w=>!eqNat (band w.sp0 o) 0||(d&&!eqNat (band w.spN o) 0))).map (λ w=>e8 (u6 d l o w)):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @brec (λ_=>Y HF) (e8 (Nat.add (band w.sp0 o) AA) :: g8 d o v)
   (@brec (λ_=>Y HF) (g8 d o v)
    (@brec (λ_=>Y HF) (e8 (Nat.add (band w.spN o) AA) :: g8 d o v) (g8 d o v) (eqNat (band w.spN o) 0)) d)
   (eqNat (band w.sp0 o) 0)=_
  rw[e]
  cases h0:eqNat (band w.sp0 o) 0 with
  | false =>simp only[C5,h0,Bool.not_false,Bool.true_or,A8,B5];congr 2;unfold u6;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[C5,h0,J4,Bool.false_and,Bool.or_self,B1];rfl
   | true =>
    cases h1:eqNat (band w.spN o) 0 with
    | true=>simp only[C5,h0,h1,J4,Bool.and_false,Bool.or_self,B1];rfl
    | false =>simp only[C5,h0,h1,J4,Bool.not_false,H9,Bool.false_or,A8,B5];congr 2;exact ls hw h0
lemma fj {d:J}{l o:ℕ}{v:Y W}{m:Y HF}(k:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>w4 (en d l o b) (en d l o a)=false))(j:∀ f∈m,∀ w∈v,b9 f (e8 (en d l o w))=false) : w3 d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[B8] at h;have hw:=k w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>k u (by simp[hu])
  change @brec (λ_=>J)
   (@brec (λ_=>J) (w3 d o v (e8 (Nat.add (band (mh d w) o) AA) :: m)) true (c6 (e8 (Nat.add (band (mh d w) o) AA)) m))
   (w3 d o v m) (eqNat (band (mh d w) o) 0)=false
  cases hu:eqNat (band (mh d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>j f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (band (mh d w) o) AA=en d l o w:=by rw[cq hw];rfl
   rw[ef,hitsHF_false' (λ f hf=>by rw[m3];exact j f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[B2] at hf
    rcases hf with rfl|hf
    · rw[m3,hitHF_mkHF'];exact h.1 u hu'
    · exact j f hf u (by simp[hu']))
lemma es {d:Y HF}(h:v7 d=false):d≠[]:=by cases d<;>simp[v7] at h⊢
lemma q0 {d:Y HF}(h:g4 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[g4,v7] at h⊢
lemma ee (x y:Y HF):fq x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: fq r y=a :: (r++y);rw[ih]
def bk (F0:W->HF)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,b9 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,b9 (F0 u) (F0 v)=true))
def bh (F0:W->HF)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>bk F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma gp {F0:W->HF}{r:Y W}{col:ℕ->ℕ}{w:W}(c4:col w.s≤ 1)(b2:∀ w'∈r,b9 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y HF) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>bk F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>bk F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,b9 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,b9 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',bh F0 (w :: r) col cs'∧∀ k,v8 k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c4,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D4,H4] using hnd
  · intro u hu;simp only[D4,C0] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact D5 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q8,a1,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h3:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D4,hu]);have n:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D4,hu])
   have q7:c6 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,b9 (F0 w) (F0 u0)=true:=by intro h;rw[q8] at h;obtain⟨e,he,q4⟩:=x6 h;obtain⟨u0,f,rfl⟩:=D0.1 he;exact⟨col u0.s,u0,f,q4⟩
   have h0:c6 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,b9 (F0 w) (F0 u0)=true:=by intro h;rw[a1] at h;obtain⟨e,he,q4⟩:=x6 h;obtain⟨u0,f,rfl⟩:=D0.1 he;exact⟨col u0.s,u0,f,q4⟩
   have z:∀ k,v8 k (F0 w) (c :: cs) S O Q =
     @brec (λ_=>Nat)
      (@brec (λ_=>Nat) (v8 k (F0 w) cs S O (c :: Q)) (v8 k (F0 w) cs (fq c.a S) (fq c.b O) Q) (c6 (F0 w) c.b))
      (@brec (λ_=>Nat) (v8 k (F0 w) cs (fq c.b S) (fq c.a O) Q) 0 (c6 (F0 w) c.b)) (c6 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q5:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D4,H4] using hnd
   cases h1:c6 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,j⟩:=q7 h1;have hκne:col w.s≠κ:=by have:=b2 u0 (h3 u0 f) j;rwa[hκa u0 f] at this
    cases h2:c6 (F0 w) c.b with
    | true =>obtain⟨k2,u1,c1,c2⟩:=h0 h2;have:=b2 u1 (n u1 c1) c2;rw[hκb u1 c1] at this;omega
    | false =>
     have a2:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K4];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have t:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=a2.nodup_iff.1 q5;simpa[d,H4] using this
     obtain⟨cs',q6,q3⟩:=ih (fq c.b S) (fq c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[ee,a1,hS,J5]) (by rw[ee,q8,hO,J5])
      (λ u hu=>by simp only[C0] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C0] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F9 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C0] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h5⟩:=(hCab (J7 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[m3]⟩
        · by_cases q1:B0=[]
          · have b1:u=w:=by rw[hB0eq q1] at hu;simpa using hu
            exact⟨u0,by simp[f],b1 ▸ j⟩
          · obtain⟨v,hv,h5⟩:=(hAB q1).1 u hu;exact⟨v,by simp[hv],h5⟩,
       λ v hv=>by
        simp only[C0] at hv
        rcases hv with hv|hv
        · by_cases b3:Cb=[]
          · have b0:=hCb0 b3
            rcases Ca with _|⟨x,_|_⟩
            · simp at b0
            · have c3:v=x:=by simpa using hv
              have c0:u0=x:=by simpa using f
              exact⟨w,by simp[hwA],by rw[c3,<-c0];exact j⟩
            · simp at b0
          · obtain⟨u,hu,h4⟩:=(hCab b3).1 v hv;exact⟨u,by simp[hu],by rwa[m3]⟩
        · obtain⟨u,hu,h4⟩:=(hAB (J7 hv)).2 v hv
          exact⟨u,by simp[hu],h4⟩⟩)
      t
      (λ u hu=>by simp only[C0] at hu;rcases hu with (h|h)|(h|h);exact D5 _ (n u h);exact hABr u (by simp[h]);exact D5 _ (h3 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D4,hu])) hQr
     exact⟨cs',q6,λ k=>by rw[z,h1,h2];exact q3 k⟩
   | false =>
    cases h2:c6 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,j⟩:=h0 h2;have q2:Cb≠[]:=J7 f;have hκeq:col w.s=κ:=by have:=b2 u0 (n u0 f) j;rw[hκb u0 f] at this;omega
     have a3:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K4];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have t:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=a3.nodup_iff.1 q5;simpa[d,H4] using this
     obtain⟨cs',q6,q3⟩:=ih (fq c.a S) (fq c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[ee,q8,hS,J5]) (by rw[ee,a1,hO,J5])
      (λ u hu=>by simp only[C0] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C0] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F9 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C0] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h5⟩:=(hCab q2).1 u hu;exact⟨v,by simp[hv],h5⟩
        · by_cases q1:B0=[]
          · have b1:u=w:=by rw[hB0eq q1] at hu;simpa using hu
            exact⟨u0,by simp[f],b1 ▸ j⟩
          · obtain⟨v,hv,h5⟩:=(hAB q1).1 u hu;exact⟨v,by simp[hv],h5⟩,
       λ v hv=>by
        simp only[C0] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h4⟩:=(hCab q2).2 v hv;exact⟨u,by simp[hu],h4⟩
        · obtain⟨u,hu,h4⟩:=(hAB (J7 hv)).2 v hv;exact⟨u,by simp[hu],h4⟩⟩)
      t
      (λ u hu=>by simp only[C0] at hu;rcases hu with (h|h)|(h|h);exact D5 _ (h3 u h);exact hABr u (by simp[h]);exact D5 _ (n u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D4,hu])) hQr
     exact⟨cs',q6,λ k=>by rw[z,h1,h2];exact q3 k⟩
    | false =>
     have a4:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K4];intro x;simp[d,List.count_append];omega
     have t:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=a4.nodup_iff.1 q5;simpa[D4,H4] using this
     obtain⟨cs',q6,q3⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q8,a1,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB t hABr
      (λ u hu=>hCr u (by simp[D4,hu]))
      (λ u hu=>by simp only[D4,C0] at hu;rcases hu with (h|h)|h;exact h3 u h;exact n u h;exact hQr u h)
     exact⟨cs',q6,λ k=>by rw[z,h1,h2];exact q3 k⟩
lemma jb {F0:W->HF}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->bh F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,b9 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>b9 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',bh F0 (v++r) col cs'∧dd (v.map F0) cs=(bif g6 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,dd];cases g6 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[B8] at h4;obtain⟨ws,q6,z,j⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have k:=B9.1 hnd;exact⟨λ hv=>k.1 (F9 r hv),λ hr=>k.1 (H3 v hr),k.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (j w h)
  have t:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using B9.2 ⟨d,z⟩
  obtain⟨q4,q2,h2⟩:=gp (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q6 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) t (by simp) j (by simp)
  have q1:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q5,q3,h5⟩:=ih (w :: r) q4 (λ x hx=>h1 x (by simp[hx])) q2 q1
   (λ x hx w' hw'=>by
    simp only[B2] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q7,h0,f,n⟩:=q3
  refine⟨q5,⟨q7,h0,f,λ u hu=>by
   have:=n u hu;simp only[C0,B2] at this⊢
   rcases this with h|rfl|h;exact A5 (A6 h);exact A5 (A5 rfl);exact A6 h⟩,?_⟩
  change v8 (dd (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h2,h5]
lemma m6 {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(j:bk F0 col c A B)(t:B≠[])(n:W)(d:n∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧b9 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=j;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B t;obtain⟨x,hx,k⟩:=(hAB t).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),k⟩
lemma ax {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h3:bk F0 col c A B)(t:(A++B).Nodup)(z:2≤ A.length)(f:2≤ B.length)(k:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠k∧q≠k∧b9 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h3;have j:B≠[]:=by intro e;rw[e] at f;simp at f
 have h0:A.Nodup:=(J9.1 t).1;have h1:B.Nodup:=(J9.1 t).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(J9.1 t).2.2 x hx x hB rfl
 by_cases h2:k∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at z
   · simp at z
   · have n:x1≠x2:=λ e=>(B9.1 h0).1 (by simp[e])
     obtain⟨x,hx,h4⟩:∃ x∈x1 :: x2 :: At,x≠k:=by by_cases h:x1=k;exact⟨x2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,v⟩:=(hAB j).1 x hx;exact⟨x,y,F9 _ hx,H3 _ hy,λ e=>d x hx (e ▸ hy),h4,λ e=>d k h2 (e ▸ hy),v⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have n:y1≠y2:=λ e=>(B9.1 h1).1 (by simp[e])
     obtain⟨y,hy,h5⟩:∃ y∈y1 :: y2 :: Bt,y≠k:=by by_cases h:y1=k;exact⟨y2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,v⟩:=(hAB j).2 y hy;exact⟨x,y,F9 _ hx,H3 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h2 (e ▸ hx),h5,v⟩
lemma aw {F0:W->HF}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>bk F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,bk F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> g6 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧b9 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[g6] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D4] at hnd;have d:=J9.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D4];exact F9 _ hu);have h0:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D4];exact H3 _ hu)
   have j:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@brec (λ_=>J)
    (@brec (λ_=>J)
     (@brec (λ_=>J) (@brec (λ_=>J) false (g6 cs true) (g4 c.b)) (g6 cs true) (g4 c.a))
     false s)
    (g6 cs s) (v7 c.b):J)=false at hst
   cases n:v7 c.b with
   | true =>
    rw[n] at hst
    exact ih ws s wa hcsW d.2.1 h0 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D4];exact H3 _ hmem)⟩) hst
   | false =>
    have k:B≠[]:=by intro e;have:=es n;rw[hc0.2.1,e] at this;exact this rfl
    rw[n] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h5:wa∈A0++B0
     · have q3:wa∉A++B:=λ h=>h4 wa h5 (by rw[D4];exact F9 _ h);obtain⟨p,q,hp,hq,t,v,z,hh⟩:=m6 hc0 k wa q3;exact⟨p,q,f p hp,f q hq,t,v,z,hh⟩
     · obtain⟨p,q,hp,hq,t,v,z,hh⟩:=m6 h1 h2 wa h5;exact⟨p,q,h3 p hp,h3 q hq,t,v,z,hh⟩
    | false =>
     dsimp only at hst
     cases q1:g4 c.a with
     | true =>rw[q1] at hst;exact ih ws true wa hcsW d.2.1 h0 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
     | false =>
      rw[q1] at hst;dsimp only at hst
      cases q2:g4 c.b with
      | true =>rw[q2] at hst;exact ih ws true wa hcsW d.2.1 h0 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
      | false =>
       have q4:2≤ A.length:=by have:=q0 q1;rw[hc0.1,F6] at this;exact this
       have q5:2≤ B.length:=by have:=q0 q2;rw[hc0.2.1,F6] at this;exact this
       obtain⟨p,q,hp,hq,t,v,z,hh⟩:=ax hc0 d.1 q4 q5 wa;exact⟨p,q,f p hp,f q hq,t,v,z,hh⟩
lemma y8 (u d:ℕ):pl u d=eqNat (bitXor (band u d) u) 0:=by
 unfold pl;rw[bR]
 cases hu:eqNat u 0 with
 | true=>have e:=A2 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B1]
  cases h:eqNat (band u d) u with
  | true =>have e:u&&&d=u:=A2 h;symm;change eqNat ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply B6.2;intro h0;have e0:(u&&&d)^^^u=0:=A2 h0
   have f:u&&&d=u:=by
    apply A7;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B4,F3] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show band u d=u from f,E8] at h;simp at h
lemma y9 (u d:ℕ):pm u d=eqNat (band u d) 0:=by
 unfold pm;rw[bR]
 cases hu:eqNat u 0 with
 | true=>have e:=A2 hu;subst e;simp[nl]
 | false=>rfl
def cz (d:Bool)(tw2:ℕ)(a c:W):Bool := bif d then (eqNat (band (band a.sp0 tw2) c.spN) 0&&eqNat (band (band a.spN tw2) c.sp0) 0) else true
def v9 (useO:Bool)(thr:ℕ)(d:Bool)(f:ℕ->ℕ->List W->Bool)(m g e n z:ℕ)(v:List W):X->X->Bool := bif leNat n e then (bif leNat (Nat.succ n) e then ib d (bif useO then lx thr f m g e (Nat.pred n) z v else sh f m g e (Nat.pred n) z v) else ib d (f1 (bif useO then lx thr f m g e (Nat.pred n) z v else sh f m g e (Nat.pred n) z v))) else (bif useO then ev thr d f m g (Nat.pred n) z v else kt d f m g (Nat.pred n) z v)
lemma qr (f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o h z:ℕ)(v:Y W)(j:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : t7 f d m g e n o h z v go=go (v9 false 0 d f m g e n z v) (v.map (w6 d l o h)):=by
 rw[<-dq j];unfold t7 v9
 cases leNat n e<;>cases leNat (Nat.succ n) e<;>rfl
lemma pf (h:ℕ)(f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o j z:ℕ)(v:Y W)(k:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : gy h f d m g e n o j z v go=go (v9 true h d f m g e n z v) (v.map (w6 d l o j)):=by
 rw[<-dq k];unfold gy v9
 cases leNat n e<;>cases leNat (Nat.succ n) e<;>rfl
def u5 (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then band (band (sp d l a.s) o) (Nat.shiftRight c.s NN) else bitXor (band (band (sp d l a.s) o) c.s) (band (sp d l a.s) o)
lemma lv {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : band (band (sp d l a.s) o) c.p=band (band (sp d l a.s) o) c.s:=by rw[e.ep];apply A7;intro i;simp only[nl,b4,A3];cases l.testBit i<;>simp
lemma lw {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : band (band (sp d l a.s) o) c.q=band (band (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A7;intro i;simp only[nl,kn,b4,A3];cases l.testBit i<;>simp
lemma dr {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : pl (band (sp d l a.s) o) c.p=pl (band (sp d l a.s) o) c.s:=by unfold pl;rw[lv e]
lemma ds {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : pm (band (sp d l a.s) o) c.q=pm (band (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold pm;rw[lw e]
lemma eu (d:J)(e:ℕ)(a c:W) : (@brec (λ_=>J) true (@brec (λ_=>J) false (eqNat (band (band a.spN e) c.sp0) 0) (eqNat (band (band a.sp0 e) c.spN) 0)) d:J)=cz d e a c:=by cases d<;>simp only[cz,bR]<;>cases eqNat (band (band a.sp0 e) c.spN) 0<;>rfl
lemma cl {h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o e:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(j:ib d h (w6 d l o e a) (w6 d l o e c)=false)(f:J) : h a c (eqNat (u5 d f l o a c) 0) (eqNat (u5 d f l o c a) 0) (cz d e a c) (a5 f a c).s (a5 f a c).p (a5 f a c).q (a5 f a c).a (a5 f a c).b=false:=by
 unfold ib at j;dsimp only[w6] at j;have t:=eu d e a c;rw[t] at j
 have k:(@brec (λ_=>J) (eqNat (band (band (sp d l a.s) o) c.p) (band (sp d l a.s) o)) true (eqNat (band (sp d l a.s) o) 0):J)=eqNat (u5 d false l o a c) 0:=by change pl (band (sp d l a.s) o) c.p=_;rw[dr hc,y8];rfl
 have n:(@brec (λ_=>J) (eqNat (band (band (sp d l c.s) o) a.p) (band (sp d l c.s) o)) true (eqNat (band (sp d l c.s) o) 0):J)=eqNat (u5 d false l o c a) 0:=by change pl (band (sp d l c.s) o) a.p=_;rw[dr ha,y8];rfl
 have v:(@brec (λ_=>J) (eqNat (band (band (sp d l a.s) o) c.q) 0) true (eqNat (band (sp d l a.s) o) 0):J)=eqNat (u5 d true l o a c) 0:=by change pm (band (sp d l a.s) o) c.q=_;rw[ds hc,y9];rfl
 have z:(@brec (λ_=>J) (eqNat (band (band (sp d l c.s) o) a.q) 0) true (eqNat (band (sp d l c.s) o) 0):J)=eqNat (u5 d true l o c a) 0:=by change pm (band (sp d l c.s) o) a.q=_;rw[ds ha,y9];rfl
 rw[k,n,v,z,bR,Bool.cond_eq_ite] at j
 split_ifs at j with h1
 · cases f
   · rw[K1] at h1;exact h1
   · exact j
lemma y6 {f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k j h3:J}{d:J}(h:sh f m g e n z v a c k j h3 (a5 d a c).s (a5 d a c).p (a5 d a c).q (a5 d a c).a (a5 d a c).b=false)(q3:(a5 d a c).s≠0)(q4:(a5 d a c).s≠m)(q2:eqNat (band (z+(a.c&&&c.c) - (a5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true)(h2:∀ h',w5 (a5 d a c) v h'=h' r0) : lu f g e n (z+(a.c&&&c.c) - (a5 d a c).c) a.c c.c a.s c.s k j h3 r0=false:=by
 have h4:eqNat (a5 d a c).s 0=false:=B6.2 λ h0=>q3 (A2 h0);have h5:eqNat (a5 d a c).s m=false:=B6.2 λ h1=>q4 (A2 h1)
 have q1:(⟨(a5 d a c).s,(a5 d a c).a,(a5 d a c).b,(a5 d a c).c,0,(a5 d a c).p,(a5 d a c).q,bitXor (a5 d a c).p (band (a5 d a c).p (a5 d a c).q),bitXor (a5 d a c).q (band (a5 d a c).p (a5 d a c).q),bitXor (a5 d a c).p (a5 d a c).q⟩:W)=a5 d a c:=by cases d<;>rfl
 have q5:bor (a5 d a c).a (a5 d a c).b=(a5 d a c).c:=by cases d<;>rfl
 have q6:(@brec (λ_=>Nat) (@brec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (band a.c c.c)) (a5 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (band a.c c.c)) (a5 d a c).c) a.c) j) (@brec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (band a.c c.c)) (a5 d a c).c) c.c) (Nat.sub (Nat.add z (band a.c c.c)) (a5 d a c).c) j) k) =
   z+(a.c&&&c.c) - (a5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c):=by
  cases k<;>cases j<;>simp
 unfold sh at h;simp only[q5,q6,bR] at h;have t:eqNat (band (z+(a.c&&&c.c) - (a5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true:=q2;rw[t] at h;simp only[A8,h4,h5,B1] at h;rw[q1,h2] at h;exact h
lemma cg {j:ℕ}{f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{da dc t:J}{d:J}(h:lx j f m g e n z v a c da dc t (a5 d a c).s (a5 d a c).p (a5 d a c).q (a5 d a c).a (a5 d a c).b=false)(h5:j< (a5 d a c).s)(h3:(a5 d a c).s≠0)(h4:(a5 d a c).s≠m)(h2:eqNat (band (z+(a.c&&&c.c) - (a5 d a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true)(k:∀ h',w5 (a5 d a c) v h'=h' r0) : lu f g e n (z+(a.c&&&c.c) - (a5 d a c).c) a.c c.c a.s c.s da dc t r0=false:=by
 have h1:leNat (a5 d a c).s j=false:=B6.2 λ h0=>by have:=C8 h0;omega
 unfold lx at h;rw[bR,h1,B1] at h;exact y6 h h3 h4 h2 k
lemma ic {d:J}{f:ℕ->ℕ->Y W->J}{l o t m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a5 e a c).s)(hp:kt d f m g n' z v (w6 d l o t a) (w6 d l o t c)=false)(h2:eqNat (u5 d e l o a c) 0=true)(h3:eqNat (u5 d e l o c a) 0=true)(h5:cz d t a c=true)(q7:(a5 e a c).s≠0)(q8:(a5 e a c).s≠m)(k:(a5 e a c).s≠a.s)(n:(a5 e a c).s≠c.s)(q6:eqNat (band (z+(a.c&&&c.c) - (a5 e a c).c) g) g=true)(h4:∀ h',w5 (a5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (a5 e a c).c))=false:=by
 have q1:eqNat (a5 e a c).s 0=false:=B6.2 λ h0=>q7 (A2 h0);have q2:eqNat (a5 e a c).s m=false:=B6.2 λ h1=>q8 (A2 h1)
 have q3:(⟨(a5 e a c).s,(a5 e a c).a,(a5 e a c).b,(a5 e a c).c,0,(a5 e a c).p,(a5 e a c).q,bitXor (a5 e a c).p (band (a5 e a c).p (a5 e a c).q),bitXor (a5 e a c).q (band (a5 e a c).p (a5 e a c).q),bitXor (a5 e a c).p (a5 e a c).q⟩:W)=a5 e a c:=by cases e<;>rfl
 have a1:bor (a5 e a c).a (a5 e a c).b=(a5 e a c).c:=by cases e<;>rfl
 unfold kt at hp;dsimp only[w6] at hp;rw[eu,h5] at hp;dsimp only at hp
 have q4:(@brec (λ_=>J) (eqNat (band (band (sp d l a.s) o) c.p) (band (sp d l a.s) o)) true (eqNat (band (sp d l a.s) o) 0):J)=eqNat (u5 d false l o a c) 0:=by change pl (band (sp d l a.s) o) c.p=_;rw[dr hc,y8];rfl
 have q5:(@brec (λ_=>J) (eqNat (band (band (sp d l c.s) o) a.p) (band (sp d l c.s) o)) true (eqNat (band (sp d l c.s) o) 0):J)=eqNat (u5 d false l o c a) 0:=by change pl (band (sp d l c.s) o) a.p=_;rw[dr ha,y8];rfl
 have a3:(@brec (λ_=>J) (eqNat (band (band (sp d l a.s) o) c.q) 0) true (eqNat (band (sp d l a.s) o) 0):J)=eqNat (u5 d true l o a c) 0:=by change pm (band (sp d l a.s) o) c.q=_;rw[ds hc,y9];rfl
 have a4:(@brec (λ_=>J) (eqNat (band (band (sp d l c.s) o) a.q) 0) true (eqNat (band (sp d l c.s) o) 0):J)=eqNat (u5 d true l o c a) 0:=by change pm (band (sp d l c.s) o) a.q=_;rw[ds ha,y9];rfl
 rw[q4,q5,a3,a4] at hp;have a2:∀ {x y:J},(@brec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=a2 hp
 have j:(λ sn pn qn x y =>
   @brec (λ_=>J) false
    (@brec (λ_=>J)
     (@brec (λ_=>J)
      (st (Nat.sub (Nat.add z (band a.c c.c)) (bor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>y5 ⟨sn,x,y,bor x y,0,pn,qn,bitXor pn pq,bitXor qn pq,bitXor pn qn⟩ a.s c.s v (f n' z0)) (band pn qn))
      false (eqNat sn m))
     false (eqNat sn 0))
    (eqNat (band (Nat.sub (Nat.add z (band a.c c.c)) (bor x y)) g) g))
   (a5 e a c).s (a5 e a c).p (a5 e a c).q (a5 e a c).a (a5 e a c).b=false:=by
  cases e
  · rw[h2,h3] at hF;exact hF
  · rw[h2,h3] at hT;exact hT
 dsimp only at j;simp only[u7,a1,bR] at j;have b0:Nat.sub (Nat.add z (band a.c c.c)) (a5 e a c).c=z+(a.c&&&c.c) - (a5 e a c).c:=rfl;rw[b0,q6,q1,q2] at j;simp only[A8,B1] at j;rw[q3,dm _ _ _ k n hv ho,h4] at j;exact j
lemma ew {k:ℕ}{d:J}{f:ℕ->ℕ->Y W->J}{l o h5 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a5 e a c).s)(hp:ev k d f m g n' z v (w6 d l o h5 a) (w6 d l o h5 c)=false)(q1:eqNat (u5 d e l o a c) 0=true)(q2:eqNat (u5 d e l o c a) 0=true)(q4:cz d h5 a c=true)(c0:k< (a5 e a c).s)(a3:(a5 e a c).s≠m)(t:(a5 e a c).s≠a.s)(h4:(a5 e a c).s≠c.s)(a2:eqNat (band (z+(a.c&&&c.c) - (a5 e a c).c) g) g=true)(q3:∀ h',w5 (a5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (a5 e a c).c))=false:=by
 have q6:leNat (a5 e a c).s k=false:=B6.2 λ h0=>by have:=C8 h0;omega
 have q5:eqNat (a5 e a c).s m=false:=B6.2 λ h1=>a3 (A2 h1)
 have q7:(⟨(a5 e a c).s,(a5 e a c).a,(a5 e a c).b,(a5 e a c).c,0,(a5 e a c).p,(a5 e a c).q,bitXor (a5 e a c).p (band (a5 e a c).p (a5 e a c).q),bitXor (a5 e a c).q (band (a5 e a c).p (a5 e a c).q),bitXor (a5 e a c).p (a5 e a c).q⟩:W)=a5 e a c:=by cases e<;>rfl
 have a4:bor (a5 e a c).a (a5 e a c).b=(a5 e a c).c:=by cases e<;>rfl
 unfold ev at hp;dsimp only[w6] at hp;rw[eu,q4] at hp;dsimp only at hp
 have q8:(@brec (λ_=>J) (eqNat (band (band (sp d l a.s) o) c.p) (band (sp d l a.s) o)) true (eqNat (band (sp d l a.s) o) 0):J)=eqNat (u5 d false l o a c) 0:=by change pl (band (sp d l a.s) o) c.p=_;rw[dr hc,y8];rfl
 have a1:(@brec (λ_=>J) (eqNat (band (band (sp d l c.s) o) a.p) (band (sp d l c.s) o)) true (eqNat (band (sp d l c.s) o) 0):J)=eqNat (u5 d false l o c a) 0:=by change pl (band (sp d l c.s) o) a.p=_;rw[dr ha,y8];rfl
 have b1:(@brec (λ_=>J) (eqNat (band (band (sp d l a.s) o) c.q) 0) true (eqNat (band (sp d l a.s) o) 0):J)=eqNat (u5 d true l o a c) 0:=by change pm (band (sp d l a.s) o) c.q=_;rw[ds hc,y9];rfl
 have b2:(@brec (λ_=>J) (eqNat (band (band (sp d l c.s) o) a.q) 0) true (eqNat (band (sp d l c.s) o) 0):J)=eqNat (u5 d true l o c a) 0:=by change pm (band (sp d l c.s) o) a.q=_;rw[ds ha,y9];rfl
 rw[q8,a1,b1,b2] at hp;have b0:∀ {x y:J},(@brec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=b0 hp
 have j:(λ sn pn qn x y =>
   @brec (λ_=>J)
    (@brec (λ_=>J) false
     (@brec (λ_=>J)
      (st (Nat.sub (Nat.add z (band a.c c.c)) (bor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>y5 ⟨sn,x,y,bor x y,0,pn,qn,bitXor pn pq,bitXor qn pq,bitXor pn qn⟩ a.s c.s v (f n' z0)) (band pn qn))
      false (eqNat sn m))
     (eqNat (band (Nat.sub (Nat.add z (band a.c c.c)) (bor x y)) g) g))
    false (leNat sn k))
   (a5 e a c).s (a5 e a c).p (a5 e a c).q (a5 e a c).a (a5 e a c).b=false:=by
  cases e
  · have n:leNat a.s k=false:=B6.2 λ h0=>by
     have h1:=C8 h0;have h2:(a5 false a c).s≤ a.s:=Nat.and_le_left;omega
    have h3:leNat c.s k=false:=B6.2 λ h0=>by
     have h1:=C8 h0;have h2:(a5 false a c).s≤ c.s:=Nat.and_le_right;omega
    rw[n,h3,q1,q2] at hF;exact hF
  · rw[q1,q2] at hT;exact hT
 dsimp only at j;simp only[u7,a4,bR] at j;have b3:Nat.sub (Nat.add z (band a.c c.c)) (a5 e a c).c=z+(a.c&&&c.c) - (a5 e a c).c:=rfl;rw[b3,q6,a2,q5] at j;simp only[A8,B1] at j;rw[q7,dm _ _ _ t h4 hv ho,q3] at j;exact j
lemma k8 {t:J}{a3:ℕ}{d:J}{l o q2 n e:ℕ}{f:ℕ->ℕ->Y W->J}{m g z:ℕ}{v r0:Y W}{a c:W}{j:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a5 j a c).s)(hf:v9 t a3 d f m g e n z v (w6 d l o q2 a) (w6 d l o q2 c)=false)(a1:t=true->a3< (a5 j a c).s)(q1:(a5 j a c).s≠0)(h3:(a5 j a c).s≠m)(h4:(a5 j a c).s≠a.s)(h5:(a5 j a c).s≠c.s)(h2:eqNat (band (z+(a.c&&&c.c) - (a5 j a c).c - (bif eqNat (u5 d j l o a c) 0 then 0 else a.c) - (bif eqNat (u5 d j l o c a) 0 then 0 else c.c)) g) g=true)(k:∀ h',w5 (a5 j a c) v h'=h' r0)(h0:¬ n≤ e->eqNat (u5 d j l o a c) 0=true∧eqNat (u5 d j l o c a) 0=true∧cz d q2 a c=true)(h1:¬ n+1≤ e->eqNat (u5 d j l o a c) 0=true∨eqNat (u5 d j l o c a) 0=true) : (¬ n≤ e->rm a.s c.s r0 (f (Nat.pred n) (z+(a.c&&&c.c) - (a5 j a c).c))=false) ∧ (n≤ e->lu f g e (Nat.pred n) (z+(a.c&&&c.c) - (a5 j a c).c) a.c c.c a.s c.s (eqNat (u5 d j l o a c) 0) (eqNat (u5 d j l o c a) 0) (cz d q2 a c) r0=false):=by
 unfold v9 at hf
 cases b1:leNat n e with
 | false =>
  have q5:¬ n≤ e:=λ h=>by rw[C1 h] at b1;simp at b1
  obtain⟨q7,q8,q6⟩:=h0 q5;rw[b1,B1] at hf
  have q3:eqNat (band (z+(a.c&&&c.c) - (a5 j a c).c) g) g=true:=by rw[q7,q8] at h2;simpa using h2
  refine⟨λ_=>?_,λ h=>absurd h q5⟩
  cases t
  · exact ic ha hc hv ho hf q7 q8 q6 q1 h3 h4 h5 q3 k
  · exact ew ha hc hv ho hf q7 q8 q6 (a1 rfl) h3 h4 h5 q3 k
 | true =>
  have b0:n≤ e:=C8 b1;refine⟨λ hn=>absurd b0 hn,λ_=>?_⟩
  cases b2:leNat (Nat.succ n) e with
  | false =>
   have a2:¬ n+1≤ e:=λ h=>by rw[C1 h] at b2;simp at b2
   rw[b1,b2,A8,B1] at hf;have hp:=cl ha hc hf j
   have a4:∀ (h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J) oa oc ok2 s p q x y,
     (oa=true∨oc=true)->f1 h a c oa oc ok2 s p q x y=h a c oa oc ok2 s p q x y:=by
    intro h oa oc ok2 s p q x y hor;cases oa<;>cases oc<;>simp_all[f1]
   have q4:(bif t then lx a3 f m g e (Nat.pred n) z v else sh f m g e (Nat.pred n) z v) a c (eqNat (u5 d j l o a c) 0) (eqNat (u5 d j l o c a) 0) (cz d q2 a c) (a5 j a c).s (a5 j a c).p (a5 j a c).q (a5 j a c).a (a5 j a c).b=false:=by rw[a4 _ _ _ _ _ _ _ _ _ (h1 a2)] at hp;exact hp
   cases t
   · exact y6 q4 q1 h3 h2 k
   · exact cg q4 (a1 rfl) q1 h3 h2 k
  | true =>
   rw[b1,b2,A8,A8] at hf;have hp:=cl ha hc hf j
   cases t
   · exact y6 hp q1 h3 h2 k
   · exact cg hp (a1 rfl) q1 h3 h2 k
lemma p5 {f:ℕ->ℕ->Y W->J}{g e n z x y a c:ℕ}{k t j:J}{r0:Y W}(h:lu f g e n z x y a c k t j r0=false) : (k=true->t=true->j=true->rm a c r0 (f n z)=false) ∧ (t=true->n+1≤ e->eqNat (band (z - x) g) g=true->p7 c r0 (f (n+1) (z - x))=false) ∧ (k=true->n+1≤ e->c7 f g (n+1) (p7 a r0) (z - y)=false) ∧ (n+2≤ e->eqNat (band (z - x) g) g=true->c7 f g (n+2) (λ h=>h r0) (z - x - y)=false):=by
 simp only[lu,bR] at h;have b1:n+1≤ e->leNat (Nat.succ n) e=true:=λ h=>C1 h;have b2:n+2≤ e->leNat (Nat.succ (Nat.succ n)) e=true:=λ h=>C1 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2 h3;subst h1 h2 h3;revert h;simp only[A8];cases rm a c r0 (f n z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:eqNat (band (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[A8]
   cases p7 c r0 (f (Nat.succ n) (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:eqNat (band (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[A8,B1]
   · cases c7 f g (Nat.succ n) (p7 a r0) (Nat.sub z y)<;>simp
   · cases c7 f g (Nat.succ n) (p7 a r0) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:eqNat (band (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[A8]
   cases c7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,j _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma qw {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):w3 (pos' t) (d6 (pos' t) l r) r []=false:=by
 cases f:w3 (pos' t) (d6 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=n.size;have v:=e.rep.card;have h1:0< S.card:=n.1.pos;have d:S.card+t=k'+1:=by omega
   rw[fj e.spok] at f;· simp at f
   · have h0:r.Pairwise (λ a b=>a.s≠b.s):=D3.1 e.rep.1;refine h0.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[D6] at hhit;obtain⟨⟨s,j,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 hhit
     have hu:∀ w,∀ i,(band (sp (pos' t) l w) (d6 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A3,b4,A9] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=b8 j7 (hu b.s) j x1;obtain⟨i1,a1,a2,a3⟩:=b8 j7 (hu a.s) j x2;obtain⟨j2,d1,d2,d3⟩:=b8 j8 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=b8 j8 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=n5 e.rep ha a3;obtain⟨l2,u2⟩:=n5 e.rep hb' b3;obtain⟨l3,u3⟩:=n5 e.rep ha c3;obtain⟨l4,u4⟩:=n5 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases G9 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact tw n.1 n.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact px n.1 n.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma ns {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(n:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:w4 (u6 d l (d6 d l r) a) (u6 d l (d6 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h1,f⟩:=dh n.rep ha;obtain⟨ub,pb,h2,j⟩:=dh n.rep hb;rw[h1,h2] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 h;have v:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have h0:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (j i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=b8 j7 v e x1;obtain⟨i2,b1,b2,b3⟩:=b8 j7 h0 e x2;obtain⟨j1,c1,c2,c3⟩:=b8 j8 v hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b8 j8 h0 hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=j i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=j j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma iy : ∀ {m:Y HF},m.Pairwise (λ p q=>b9 p q=false)->qf m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[B8] at h;change(@brec (λ_=>J) (qf t) true (c6 f t):J)=false;rw[bR,hitsHF_false' h.1,ih h.2];rfl
lemma lr (F:W->HF)(f:HF)(t:Y W):m0 f (t.map F)=(t.filter (λ q=>b9 f (F q))).map F:=by
 induction t with
 | nil=>exact jg f
 | cons x t ih =>
  rw[B5,gg,C5]
  cases b9 f (F x)<;>simp[ih]
lemma mu {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):qf (v.map F)=false:=by
 refine iy ?_;rw[D3];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:b9 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma w9 {d g:Y HF->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@brec (λ_=>J) (d t) true (g (m0 a t)))(hg:∀ {F:W->HF} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->HF}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[B8] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B5,h1,bR,lr]
    have f:g ((t.filter (λ q=>b9 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B7] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E2).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B7] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B1];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma my {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):tk (v.map F)=false :=
 w9 (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>mu h1 h2) d e
lemma gc {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):na (v.map F)=false :=
 w9 (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>my h1 h2) d e
lemma gd {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):nc (v.map F)=false :=
 w9 (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>gc h1 h2) d e
lemma nd {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):qi (v.map F)=false :=
 w9 (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>gd h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma r4.nodup {v:Y W}{S:I ℕ}(h:r4 v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma pd {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A5 h;subst h
  rcases G9 t with h|h;exact A6 h;exact A5 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha j;have z:=hb.1;have h0:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h0 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B3 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=ga (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A6 rfl));rw[A1 hf] at h1;rw[eS,A1 j] at hx;obtain⟨p,q,hp,hq,v,k,n,hh⟩:=av a (by simp);have:=bz z (A6 rfl) hl hp hq (λ e=>absurd e k) (λ_=>j) (λ e=>absurd e n) (λ_=>j) hh;have m1:=c5 (g:=op d a b) hp;have m2:=c5 (g:=op d a b) hq
  have q2:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[k,n,H1];have h5:p=b∨p∈U:=by simp at hp;grind
   have q1:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) v
   · intro e;exact hf (e ▸ q1.resolve_left s)
   · intro e;exact hf (e ▸ h5.resolve_left r)
   · exact v
  have k1:=h3 _ m1 _ m2 q2 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨z,U,e1,e2,q4⟩:=id hb;have h0:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h0 (by rw[e1];simp[h]);have q5:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q3:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases j:b∈U
     · have:S=U:=by rw[e1,B3 j,B3 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha j
   · by_cases j:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E5]) (by rw[e2,g5]) j ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[z,ha]),A1 j]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b5 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B3 ha;obtain⟨x,f,h1,h2,h3⟩:=ga (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A5 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,v,k,n,hh⟩:=av a (by simp);have h4:pos' (t0+1)=true:=by simp[pos']
   rw[h4] at hh;have:=nt hp hq (λ e=>absurd e k) (λ e=>absurd e n) hh;simp only[k,n,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 v this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma e7 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : f8 (pos' t) l (k+1 - t) v.length v=true:=by
 have e:eqNat (cov (pos' t) l v) l=true:=by
  rw[G8];apply A7;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(h9 _ _ _ _).1 hc;rw[b4,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,n⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=j.rep.mem.1 ha;exact(h9 _ _ _ _).2 ⟨w,hw,by rw[b4,d,n];rfl⟩
 have h0:=hm.size;have f:=j.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[f8,bR,em j.spok,C1 h,e,A8]
omit X in
lemma r8 {l o:ℕ}{v:Y W}{S:I ℕ}(t:r4 v S){w:W}(z:w∈v)(ho:o=d6 true l v)(hb:f3 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold f3 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:band (sp true l w.s) (d6 true l v)=u at hb
 cases h0:eqNat (band u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:eqNat (band u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=D8 d;rw[A3,A9] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (A7 hc)
   rw[A3] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=n5 t z hi.1;obtain⟨lj,uj⟩:=n5 t z k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma r6 {l o:ℕ}:∀ {v:Y W},i9 l o v=true->∃ w∈v,f3 l o w=true
 | [],h=>by simp[i9] at h
 | w :: v,h=>by
  change(@brec (λ_=>J) (i9 l o v) true (f3 l o w):J)=true at h;rw[bR] at h
  cases hb:f3 l o w with
  | true=>exact⟨w,G3,hb⟩
  | false =>rw[hb,B1] at h;obtain⟨w',hw',h'⟩:=r6 h;exact⟨w',D5 _ hw',h'⟩
omit X in
lemma h7 {l o:ℕ}:∀ {v:Y W} {seen:J},f4 l o v seen=true -> (seen=true∧∃ w∈v,f3 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧f3 l o w1=true∧f3 l o w2=true)
 | [],_,h=>by simp[f4] at h
 | w :: v,seen,h=>by
  change(@brec (λ_=>J) (f4 l o v seen) (@brec (λ_=>J) (f4 l o v true) true seen) (f3 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:f3 l o w with
  | false =>
   rw[hb,B1] at h
   rcases h7 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A5 ⟨hs,w',D5 _ hw',h'⟩
   · exact A6 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,A8] at h
   cases seen with
   | true=>exact A5 ⟨rfl,w,G3,hb⟩
   | false =>
    rw[B1] at h
    rcases h7 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A6 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A6 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma ed {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):i9 l (d6 (pos' t) l r) r=false:=by
 cases h:i9 l (d6 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=r6 h;obtain⟨i,j,li,lj,ui,uj,v⟩:=r8 hr.rep hw rfl e;have hs:=n.size;have f:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (ap n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma y7 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(a2:pos' t=true)(h2:f4 l (d6 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[a2] at h2
 obtain⟨w1,w2,h5,q8,a1⟩:∃ w1 w2,[w1,w2].Sublist v∧f3 l (d6 true l v) w1=true ∧
   f3 l (d6 true l v) w2=true:=by
  rcases h7 h2 with ⟨hc,_⟩|h
  · simp at hc
  · exact h
 have q6:w1∈v:=h5.subset (by simp);have q7:w2∈v:=h5.subset (by simp)
 have q5:w1.s≠w2.s:=by
  have n:w1≠w2:=by have:=hs.rep.nodup.sublist h5;simpa using this
  exact λ e=>n (hs.rep.inj q6 q7 e)
 have av:∀ a:ℕ,∃ p∈S,p≠a∧∃ i j,Lg NN m T i∧Lg NN m T j∧Uq NN true S p i∧Uq NN true S p j ∧
   p.testBit i≠p.testBit j:=by
  intro a
  by_cases h1:w1.s=a
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=r8 hs.rep q7 rfl a1;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q7,rfl⟩,λ e=>q5 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=r8 hs.rep q6 rfl q8;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q6,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have q2:=hb.1;have q4:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q4 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B3 (by simp[ha]);have h3:=hb.min hl hm.2;have q1:=h3.size.1;rw[A1 hf] at q1;rw[eS,A1 f] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=e5 (A5 rfl) hl li hp (λ e=>absurd e h4) (λ_=>f) ui;have vj:=e5 (A5 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>f) uj;have q3:=ap hl h3.2 h0 li lj (c5 (g:=op d a b) hp) vi vj;rw[i5 q2 ui vi,i5 q2 uj vj] at q3;exact n q3
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨q2,U,e1,e2,_⟩:=id hb;have q4:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q4 (by rw[e1];simp[h]);have a4:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have a3:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B3 f,B3 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E5]) (by rw[e2,g5]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A1 (by simp[q2,ha]),A1 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b5 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B3 ha;have h3:=hu.min hl hm.2;have q1:=h3.size.1;rw[A1 hf] at q1;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=i8 li (λ e=>absurd e h4) hp ui;have vj:=i8 lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (ap hl h3.2 h0 li lj mp vi vj)
omit X in
lemma ai (a b:BV):a9 a b=a9 b a:=by
 unfold a9;simp only[bR,nl];rw[F2 b.g1 a.g0,F2 b.g0 a.g1,F2 b.g1 a.g1,F2 b.g0 a.g0]
 cases eqNat (a.g1&&&b.g0) 0<;>cases eqNat (a.g0&&&b.g1) 0<;>rfl
omit X in
lemma dl (f:BV):e6 f []=false:=by cases f;rfl
omit X in
lemma n9 (f e:BV)(m:Y BV):e6 f (e :: m)=@brec (λ_=>J) (e6 f m) true (a9 f e):=by
 cases f;cases e;unfold e6 a9;dsimp only
 cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>rfl
omit X in
lemma lq (f:BV):x3 f []=[]:=by cases f;rfl
omit X in
lemma jf (f e:BV)(m:Y BV):x3 f (e :: m)=@brec (λ_=>Y BV) (x3 f m) (e :: x3 f m) (a9 f e):=by
 cases f;cases e;unfold x3 a9;dsimp only
 cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>cases eqNat (band _ _) 0<;>rfl
omit X in
lemma gj {f:BV}{m:Y BV}(h:∀ e∈m,a9 f e=false):e6 f m=false:=by
 induction m with
 | nil=>exact dl f
 | cons e m ih=>rw[n9,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma v5 {f:BV}{m:Y BV}(h:e6 f m=true):∃ e∈m,a9 f e=true:=by
 induction m with
 | nil=>rw[dl] at h;simp at h
 | cons e m ih =>
  rw[n9] at h
  cases h1:a9 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma ae : ∀ {m:Y BV},m.Pairwise (λ p q=>a9 p q=false)->t9 m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[B8] at h;change(@brec (λ_=>J) (t9 t) true (e6 f t):J)=false;rw[bR,gj h.1,ae h.2];rfl
omit X in
lemma nh (F:W->BV)(f:BV)(t:Y W) : x3 f (t.map F)=(t.filter (λ q=>a9 f (F q))).map F:=by
 induction t with
 | nil=>exact lq f
 | cons x t ih =>
  rw[B5,jf,C5]
  cases a9 f (F x)<;>simp[ih]
omit X in
lemma db {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>a9 (F a) (F b)=true->col a.s≠col b.s)):t9 (v.map F)=false:=by
 refine ae ?_;rw[D3];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:a9 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma de {d g:Y BV->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@brec (λ_=>J) (d t) true (g (x3 a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>a9 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>a9 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[B8] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B5,h1,bR,nh]
    have f:g ((t.filter (λ q=>a9 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B7] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E2).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B7] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B1];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma lk {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>a9 (F a) (F b)=true->col a.s≠col b.s)):ri (v.map F)=false :=
 de (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>db h1 h2) d e
omit X in
lemma lm {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>a9 (F a) (F b)=true->col a.s≠col b.s)):gb (v.map F)=false :=
 de (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>lk h1 h2) d e
omit X in
lemma k3 {x y:Y BV}{e:BV}:e∈j0 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[j0]
 | cons a x ih=>change e∈a :: j0 x y ↔ _;simp only[B2,ih,or_assoc]
def l7 (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma nu {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(a1:col w.s< 2)(q1:∀ w'∈r,a9 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,l7 F r col c)->(∀ c∈Q,l7 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',l7 F (w :: r) col c)∧∀ k,cf k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[B2] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,z,f⟩:=hcs c (by simp);have j:∀ c'∈cs,l7 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,cf k (F w) (c :: cs) S O Q =
    @brec (λ_=>J)
     (@brec (λ_=>J) (cf k (F w) cs S O (c :: Q)) (cf k (F w) cs (j0 c.a S) (j0 c.b O) Q) (e6 (F w) c.b))
     (@brec (λ_=>J) (cf k (F w) cs (j0 c.b S) (j0 c.a O) Q) false (e6 (F w) c.b))
     (e6 (F w) c.a):=λ_=>rfl
  cases h1:e6 (F w) c.a with
  | true =>
   obtain⟨ea,q5,q7⟩:=v5 h1;obtain⟨ua,q6,rfl,q2⟩:=z ea q5;have q8:col w.s≠κ:=by rw[<-q2];exact q1 ua q6 q7
   cases h2:e6 (F w) c.b with
   | true =>
    obtain⟨eb,h3,h5⟩:=v5 h2;obtain⟨ub,h4,rfl,n⟩:=f eb h3;have q3:col w.s≠1 - κ:=by rw[<-n];exact q1 ub h4 h5
    omega
   | false =>
    obtain⟨cs',v,t⟩:=ih (j0 c.b S) (j0 c.a O) Q j hQ
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=z e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',v,λ k=>by rw[d,h1,h2];exact t k⟩
  | false =>
   cases h2:e6 (F w) c.b with
   | true =>
    obtain⟨eb,h3,h5⟩:=v5 h2;obtain⟨ub,h4,rfl,n⟩:=f eb h3;have q3:col w.s≠1 - κ:=by rw[<-n];exact q1 ub h4 h5
    obtain⟨cs',v,t⟩:=ih (j0 c.a S) (j0 c.b O) Q j hQ
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=z e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',v,λ k=>by rw[d,h1,h2];exact t k⟩
   | false =>
    have q4:l7 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=z e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',v,t⟩:=ih S O (c :: Q) j (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q4;exact hQ c' hc') hS hO
    exact⟨cs',v,λ k=>by rw[d,h1,h2];exact t k⟩
omit X in
lemma ei {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,l7 F r col c) -> (∀ w∈v,∀ w'∈r,a9 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>a9 (F b) (F a)=true->col b.s≠col a.s) -> ja (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[B8] at hpw
  obtain⟨f,e,d⟩:=nu (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change cf (ja (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[B2] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma mw {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>a9 (F a) (F b)=true->col a.s≠col b.s)) : ja (v.map F) []=true :=
 ei v [] [] d (by simp) (by simp) (e.imp λ h hh=>C3 (h (by rwa[ai])))
omit X in
lemma gk {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:∀ e∈m,ρ f e=false):k7 ρ f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@brec (λ_=>J) (k7 ρ f m) true (ρ f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma v6 {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:k7 ρ f m=true):∃ e∈m,ρ f e=true:=by
 induction m with
 | nil=>simp[k7] at h
 | cons e m ih =>
  change(@brec (λ_=>J) (k7 ρ f m) true (ρ f e):J)=true at h
  cases h1:ρ f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma af {ρ:BV->BV->J}:∀ {m:Y BV},m.Pairwise (λ p q=>ρ p q=false)->jx ρ m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[B8] at h;change(@brec (λ_=>J) (jx ρ t) true (k7 ρ f t):J)=false;rw[bR,gk h.1,af h.2];rfl
omit X in
lemma ni {ρ:BV->BV->J}(F:W->BV)(f:BV)(t:Y W) : dg ρ f (t.map F)=(t.filter (λ q=>ρ f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@brec (λ_=>Y BV) (dg ρ f (t.map F)) (F x :: dg ρ f (t.map F)) (ρ f (F x)):Y BV)=_;rw[C5]
  cases ρ f (F x)<;>simp[ih]
omit X in
lemma lf {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):jx ρ (v.map F)=false:=by
 refine af ?_;rw[D3];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:ρ (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma df {ρ:BV->BV->J}{d g:Y BV->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@brec (λ_=>J) (d t) true (g (dg ρ a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[B8] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B5,h1,bR,ni]
    have f:g ((t.filter (λ q=>ρ (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B7] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E2).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B7] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B1];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma ll {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):rj ρ (v.map F)=false :=
 df (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>lf h1 h2) d e
omit X in
lemma ln {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):kd ρ (v.map F)=false :=
 df (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>ll h1 h2) d e
omit X in
lemma gn {ρ:BV->BV->J}{F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(a1:col w.s< 2)(q1:∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,l7 F r col c)->(∀ c∈Q,l7 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',l7 F (w :: r) col c)∧∀ k,x7 ρ k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[B2] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,z,f⟩:=hcs c (by simp);have j:∀ c'∈cs,l7 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,x7 ρ k (F w) (c :: cs) S O Q =
    @brec (λ_=>J)
     (@brec (λ_=>J) (x7 ρ k (F w) cs S O (c :: Q)) (x7 ρ k (F w) cs (j0 c.a S) (j0 c.b O) Q) (k7 ρ (F w) c.b))
     (@brec (λ_=>J) (x7 ρ k (F w) cs (j0 c.b S) (j0 c.a O) Q) false (k7 ρ (F w) c.b))
     (k7 ρ (F w) c.a):=λ_=>rfl
  cases h1:k7 ρ (F w) c.a with
  | true =>
   obtain⟨ea,q5,q7⟩:=v6 h1;obtain⟨ua,q6,rfl,q2⟩:=z ea q5;have q8:col w.s≠κ:=by rw[<-q2];exact q1 ua q6 q7
   cases h2:k7 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h3,h5⟩:=v6 h2;obtain⟨ub,h4,rfl,n⟩:=f eb h3;have q3:col w.s≠1 - κ:=by rw[<-n];exact q1 ub h4 h5
    omega
   | false =>
    obtain⟨cs',v,t⟩:=ih (j0 c.b S) (j0 c.a O) Q j hQ
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=z e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',v,λ k=>by rw[d,h1,h2];exact t k⟩
  | false =>
   cases h2:k7 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h3,h5⟩:=v6 h2;obtain⟨ub,h4,rfl,n⟩:=f eb h3;have q3:col w.s≠1 - κ:=by rw[<-n];exact q1 ub h4 h5
    obtain⟨cs',v,t⟩:=ih (j0 c.a S) (j0 c.b O) Q j hQ
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=z e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k3.1 he with h|h
      · obtain⟨u,hu,rfl,h0⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',v,λ k=>by rw[d,h1,h2];exact t k⟩
   | false =>
    have q4:l7 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=z e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',v,t⟩:=ih S O (c :: Q) j (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q4;exact hQ c' hc') hS hO
    exact⟨cs',v,λ k=>by rw[d,h1,h2];exact t k⟩
omit X in
lemma ej {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,l7 F r col c) -> (∀ w∈v,∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>ρ (F b) (F a)=true->col b.s≠col a.s) -> lh ρ (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[B8] at hpw
  obtain⟨f,e,d⟩:=gn (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change x7 ρ (lh ρ (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[B2] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
def su (G:W->BV)(u:W):BV:=if u.s % 2=0 then G u else s0 (G u)
def rq (σ:ℕ->Bool)(n:ℕ):ℕ:=if σ (n / 2)=decide (n % 2=0) then 1 else 0
omit X in
lemma ix {F:W->BV}{r:Y W}{col:ℕ->ℕ}{c:CmB}{u:W}(h:l7 F r col c):l7 F (u :: r) col c:=by obtain⟨κ,hκ,h1,h2⟩:=h;exact⟨κ,hκ,λ e he=>let ⟨w,hw,hh⟩:=h1 e he;⟨w,by simp[hw],hh⟩,λ e he=>let ⟨w,hw,hh⟩:=h2 e he;⟨w,by simp[hw],hh⟩⟩
omit X in
lemma mx {G:W->BV}{σ:ℕ->J}(j:∀ w n,G {w with s:=n}=G w) :
  ∀ (v r:Y W) (cs:Y CmB),(∀ c∈cs,l7 (su G) r (rq σ) c) ->
  (∀ w∈v,∀ w'∈r,a9 (G w) (su G w')=true->rq σ (2*w.s)≠rq σ w'.s) ->
  v.Pairwise (λ a b=>(a9 (G b) (G a)=true->σ b.s≠σ a.s)∧(a9 (G b) (s0 (G a))=true->σ b.s=σ a.s)) ->
  qg (v.map G) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hcs hvr hpw;rw[B8] at hpw;have e0:su G {w with s:=2*w.s}=G w:=by simp[su,j]
  have e1:su G {w with s:=2*w.s+1}=s0 (G w):=by simp[su,j,Nat.add_mod]
  have c0:∀ s,rq σ (2*s)=if σ s=true then 1 else 0:=by intro s;simp[rq]
  have c1:∀ s,rq σ (2*s+1)=if σ s=false then 1 else 0:=by
   intro s;have:(2*s+1) / 2=s:=by omega
   simp[rq,this,Nat.add_mod]
  obtain⟨h,f,d⟩:=gn (ρ:=a9) (F:=su G) (r:={w with s:=2*w.s+1} :: r) (col:=rq σ) (w:={w with s:=2*w.s})
   (by dsimp only;rw[c0];split_ifs<;>omega)
   (λ w' hw' hc=>by
    simp only[B2] at hw'
    rcases hw' with rfl|hw'
    · dsimp only;rw[c0,c1];cases σ w.s<;>simp
    · rw[e0] at hc;exact hvr w (by simp) w' hw' hc)
   cs [G w] [s0 (G w)] [] (λ c hc=>ix (hcs c hc)) (by simp)
   (by simp only[D7];rintro e rfl;exact⟨_,G3 ..,e0,rfl⟩)
   (by simp only[D7];rintro e rfl;exact⟨_,D5 _ (G3 ..),e1,by dsimp only;rw[c0,c1];cases σ w.s<;>simp⟩)
  rw[e0] at d;change x7 a9 (qg (v.map G)) (G w) cs [G w] [s0 (G w)] []=true;rw[d];refine ih _ h f (λ u hu w' hw' hc=>?_) hpw.2;simp only[B2] at hw'
  rcases hw' with rfl|rfl|hw'
  · rw[e0] at hc;have:=(hpw.1 u hu).1 hc;dsimp only;rw[c0,c0];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · rw[e1] at hc;have:=(hpw.1 u hu).2 hc;dsimp only;rw[c0,c1];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · exact hvr u (by simp[hu]) w' hw' hc
def a7 (o:Nat)(w:W):Bool:=!eqNat (band w.sp0 o) 0&&!eqNat (band w.spN o) 0
omit X in
lemma k4 (o:ℕ)(v:Y W):b7 o v=(v.filter (a7 o)).map (g3 o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @brec (λ_=>Y BV)
   (@brec (λ_=>Y BV) (g3 o w :: b7 o v) (b7 o v) (eqNat (band w.spN o) 0))
   (b7 o v) (eqNat (band w.sp0 o) 0)=_
  rw[ih,C5];unfold a7
  cases h0:eqNat (band w.sp0 o) 0<;>cases h1:eqNat (band w.spN o) 0<;>simp[h0,h1]
omit X in
lemma k9 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,b4];simp only[a8,B1]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma m5 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,kn,B4,A3,C9]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma d7 {l i:ℕ}{v:Y W}{S:I ℕ}(j:r4 v S){w:W}(k:w∈v)(f:SpOk l w)(h:(band w.sp0 (d6 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A3,k9 f,A9,E1] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(band (sp true l w.s) (d6 true l v)).testBit i=true:=by simp only[nl,A3,b4,a8,A8,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=n5 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma d8 {l i:ℕ}{v:Y W}{S:I ℕ}(j:r4 v S){w:W}(k:w∈v)(f:SpOk l w)(h:(band w.spN (d6 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A3,m5 f,A9,E1] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(band (sp true l w.s) (d6 true l v)).testBit i=true:=by simp only[nl,A3,b4,a8,A8,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=n5 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma m9 {l o:ℕ}{w:W}(e:SpOk l w):a7 o w=f3 l o w:=by
 have d:band (band (sp true l w.s) o) w.s=band w.sp0 o:=by
  apply A7;intro i;simp only[nl,A3,b4,k9 e,a8,A8]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have v:eqNat (band (band (sp true l w.s) o) w.s) (band (sp true l w.s) o)=eqNat (band w.spN o) 0:=by
  rw[d];cases h:eqNat (band w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A2 h;rw[G8];apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A3,F3,m5 e] at b;simp only[nl,A3,k9 e,b4,a8,A8]
   cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases t:o.testBit i<;>simp_all
  | false =>
   apply B6.2;intro h1;have h2:=A2 h1
   have h0:w.spN&&&o=0:=by
    apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A3,k9 e,b4,a8,A8] at b;simp only[A3,F3,m5 e]
    cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases t:o.testBit i<;>simp_all
   rw[show band w.spN o=0 from h0,E8] at h;simp at h
 unfold a7 f3;dsimp only;rw[bR,bR,v,d]
 cases eqNat (band w.sp0 o) 0<;>cases eqNat (band w.spN o) 0<;>rfl
omit X in
lemma l0 (o:ℕ)(v:Y W):∀ k,a6 o v k=decide (k≤ (v.filter (a7 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@brec (λ_=>J)
   (@brec (λ_=>J)
    (@brec (λ_=>J) (a6 o v (Nat.pred k)) true (eqNat k 1))
    (a6 o v k) (eqNat (band w.spN o) 0))
   (a6 o v k) (eqNat (band w.sp0 o) 0):J)=_
  rw[C5]
  cases h0:eqNat (band w.sp0 o) 0<;>cases h1:eqNat (band w.spN o) 0
  · have d:a7 o w=true:=by unfold a7;rw[h0,h1];rfl
    simp only[d,ite_true,G2]
    cases k with
    | zero=>change a6 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:eqNat (k''+2) 1=false:=by rfl
      change @brec (λ_=>J) (a6 o v (k''+1)) true (eqNat (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E7,K0];exact ih k
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E7,K0];exact ih k
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E7,K0];exact ih k
omit X in
lemma i0 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:a6 o v 2=true):f4 l o v false=true:=by
 rw[l0,F5] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (a7 o)).length ≥ 1∨(u.filter (a7 o)).length ≥ 2) ->
   f4 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@brec (λ_=>J) (f4 l o u seen) (@brec (λ_=>J) (f4 l o u true) true seen) (f3 l o w):J)=true;rw[bR,bR,<-m9 hw];rw[C5] at hs
   cases hb:a7 o w with
   | false =>
    rw[hb] at hs;simp only[E7,K0,B1] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,A8,G2] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B1];refine ih d (A5 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A6 h)
lemma f9 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:a7 (d6 true l v) w=true):cu NN m T S w.s:=by
 unfold a7 at hb;simp only[A9,E1] at hb;have d:(band w.sp0 (d6 true l v))≠0:=λ e=>by rw[e,E8] at hb;simp at hb
 have f:(band w.spN (d6 true l v))≠0:=λ e=>by rw[e,E8] at hb;simp at hb
 obtain⟨i,hi⟩:=D8 d;obtain⟨j,hj⟩:=D8 f;obtain⟨li,ui,pi,_⟩:=d7 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=d8 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma c9 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then band a.sp0 (d6 true l v) else band a.spN (d6 true l v))+AA&&&HX) &&& ((bif vb then band b.sp0 (d6 true l v) else band b.spN (d6 true l v))+AA&&&HX)≠0) : n6 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=D8 h;simp only[A3,A9] at e;rw[rc] at e;obtain⟨s,j,rfl⟩:=n7 e.1.2
 have n:∀ i,(bif va then band a.sp0 (d6 true l v) else band a.spN (d6 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (d7 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (d8 d.rep f (d.spok a f) hi).1).2
 have h0:∀ i,(bif vb then band b.sp0 (d6 true l v) else band b.spN (d6 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (d7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b8 j7 n j e.1.1;obtain⟨i2,b1,b2,b3⟩:=b8 j7 h0 j e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=d7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=d7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=d8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A5 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
lemma d4 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then band a.spN (d6 true l v) else band a.sp0 (d6 true l v))+AA&&&HY) &&& ((bif vb then band b.spN (d6 true l v) else band b.sp0 (d6 true l v))+AA&&&HY)≠0) : n6 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=D8 h;simp only[A3,A9] at e;rw[re] at e;obtain⟨s,j,rfl⟩:=n7 e.1.2
 have n:∀ i,(bif va then band a.spN (d6 true l v) else band a.sp0 (d6 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (d8 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (d7 d.rep f (d.spok a f) hi).1).2
 have h0:∀ i,(bif vb then band b.spN (d6 true l v) else band b.sp0 (d6 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=b8 j8 n j e.1.1;obtain⟨j2,b1,b2,b3⟩:=b8 j8 h0 j e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=d8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=d7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=d8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=d7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A6 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma e9 {a b c d:ℕ}(h:((a&&&HX)|||(b&&&HY))&&&((c&&&HX)|||(d&&&HY))≠0) : (a&&&HX)&&&(c&&&HX)≠0∨(b&&&HY)&&&(d&&&HY)≠0:=by
 obtain⟨i,hi⟩:=D8 h;have hd:=congrArg (λ n=>n.testBit i) mr;simp only[A3,D1,F3,A9,E3] at hi hd
 rcases hi.1 with hx|hy
 · left;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A3,F3] at h0;rcases hi.2 with hx2|hy2<;>simp_all
 · right;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A3,F3] at h0;rcases hi.2 with hx2|hy2<;>simp_all
omit X in
lemma aj {a b:BV}(d:a9 a b=true) : a.g1&&&b.g0≠0∨a.g0&&&b.g1≠0∨(a.g1&&&b.g1≠0∧a.g0&&&b.g0≠0):=by
 have bn:∀ x:ℕ,eqNat x 0=false->x≠0:=λ x h e=>by rw[e,E8] at h;simp at h
 unfold a9 at d;simp only[bR,nl] at d
 cases h1:eqNat (a.g1&&&b.g0) 0;· exact A5 (bn _ h1)
 cases h2:eqNat (a.g0&&&b.g1) 0;· exact A6 (A5 (bn _ h2))
 rw[h1,h2] at d;simp only[A8] at d
 cases h3:eqNat (a.g1&&&b.g1) 0
 · rw[h3] at d;simp only[B1] at d
   cases h4:eqNat (a.g0&&&b.g0) 0
   · exact A6 (A6 ⟨bn _ h3,bn _ h4⟩)
   · rw[h4] at d;simp at d
 · rw[h3] at d;simp at d
lemma r9 {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:a9 (g3 (d6 true l v) a) (g3 (d6 true l v) b)=true) : dy NN m T S a.s b.s:=by
 rcases aj f with h|h|⟨h1,h2⟩
 · rcases e9 h with h|h
   · exact A5 (c9 X e d hb (va:=true) (vb:=false) h)
   · exact A5 (d4 X e d hb (va:=true) (vb:=false) h)
 · rcases e9 h with h|h
   · exact A6 (A5 (c9 X e d hb (va:=false) (vb:=true) h))
   · exact A6 (A5 (d4 X e d hb (va:=false) (vb:=true) h))
 · rcases e9 h1 with h1|h1<;>rcases e9 h2 with h2|h2
   · exact A6 (A6 ⟨c9 X e d hb (va:=true) (vb:=true) h1,c9 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A6 (A6 ⟨c9 X e d hb (va:=true) (vb:=true) h1,d4 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A6 (A6 ⟨d4 X e d hb (va:=true) (vb:=true) h1,c9 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A6 (A6 ⟨d4 X e d hb (va:=true) (vb:=true) h1,d4 X e d hb (va:=false) (vb:=false) h2⟩)
lemma bq {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:a9 (g3 (d6 true l v) a) (s0 (g3 (d6 true l v) b))=true):Cf NN m T S a.s b.s true:=by
 rcases aj f with h|h|⟨h1,h2⟩
 · rcases e9 h with h|h
   · exact A5 (c9 X e d hb (va:=true) (vb:=true) h)
   · exact A5 (d4 X e d hb (va:=true) (vb:=true) h)
 · rcases e9 h with h|h
   · exact A6 (A5 (c9 X e d hb (va:=false) (vb:=false) h))
   · exact A6 (A5 (d4 X e d hb (va:=false) (vb:=false) h))
 · rcases e9 h1 with h1|h1<;>rcases e9 h2 with h2|h2
   · exact A6 (A6 ⟨c9 X e d hb (va:=true) (vb:=false) h1,c9 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A6 (A6 ⟨c9 X e d hb (va:=true) (vb:=false) h1,d4 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A6 (A6 ⟨d4 X e d hb (va:=true) (vb:=false) h1,c9 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A6 (A6 ⟨d4 X e d hb (va:=true) (vb:=false) h1,d4 X e d hb (va:=false) (vb:=true) h2⟩)
lemma jz {k k' t z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(ht:0< t) : ∃ f:ℕ->ℕ,(∀ w∈v.filter (a7 (d6 true l v)),f w.s< k'+1 - t - S.card) ∧ ∀ a∈v.filter (a7 (d6 true l v)),∀ b∈v.filter (a7 (d6 true l v)),a.s≠b.s -> qh (g3 (d6 true l v) a) (g3 (d6 true l v) b)=true->f a.s≠f b.s:=by
 obtain⟨f,σ,h⟩:=jc (N:=NN) hm.1 hm.2 ht
 have hb:∀ {w},w∈v.filter (a7 (d6 true l v))->w∈v∧w.s∈S∧cu NN m T S w.s:=λ hw =>
  ⟨E6 hw,j.rep.mem.2 ⟨_,E6 hw,rfl⟩,f9 X j (E6 hw) (B7.1 hw).2⟩
 refine⟨f,λ w hw=>(h _ (hb hw).2.1 (hb hw).2.2).1,λ a ha b hb' hab hc hf=>?_⟩;obtain⟨d,n,ba⟩:=hb ha;obtain⟨e,h0,bb⟩:=hb hb';simp only[qh,A9] at hc;have q:=(h _ n ba).2 _ h0 hab bb hf;have h2:=(q true (bq X j d e hc.2)).1;rw[(q false (r9 X j d e hc.1)).1] at h2;simp at h2
lemma dk {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(n:w4 ((bif pa then band a.sp0 (d6 true l v) else band a.spN (d6 true l v))+AA) ((bif pb then band b.sp0 (d6 true l v) else band b.spN (d6 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 n
 have h:∀ i,(bif pa then band a.sp0 (d6 true l v) else band a.spN (d6 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (d7 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (d8 d.rep e (d.spok a e) hi).1).2
 have j:∀ i,(bif pb then band b.sp0 (d6 true l v) else band b.spN (d6 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (d7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b8 j7 h f x1;obtain⟨i2,b1,b2,b3⟩:=b8 j7 j f x2;obtain⟨j1,c1,c2,c3⟩:=b8 j8 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b8 j8 j hs2 y2
 have qa:∀ {i},(bif pa then band a.sp0 (d6 true l v) else band a.spN (d6 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=d7 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then band b.sp0 (d6 true l v) else band b.spN (d6 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=d7 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma x5 {f:ℕ}{m:Y ℕ}(h:∀ e∈m,w4 f e=false) : c6 (e8 f) (m.map e8)=false :=
 hitsHF_false' λ e he=>by obtain⟨e',he',rfl⟩:=D0.1 he;rw[hitHF_mkHF'];exact h e' he'
omit X in
lemma s5 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : a6 o v 1=i9 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:a7 o w=f3 l o w:=m9 hw;rw[l0,C5];change _=(@brec (λ_=>J) (i9 l o v) true (f3 l o w):J);rw[bR,<-hb]
  cases f:a7 o w
  · simp only[B1,E7,K0];rw[<-ih d,l0]
  · simp only[A8,ite_true,G2,F5];omega
omit X in
lemma aq {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,w4 ((bif pa then band a.sp0 o else band a.spN o)+AA) ((bif pb then band b.sp0 o else band b.spN o)+AA)=false))(n:∀ f∈m,∀ w∈v,∀ p:J,w4 ((bif p then band w.sp0 o else band w.spN o)+AA) f=false) : m4 o v (m.map e8)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[B8] at h
  change(@brec (λ_=>J)
   (@brec (λ_=>J)
    (@brec (λ_=>J)
     (@brec (λ_=>J) (m4 o v (e8 (Nat.add (band w.spN o) AA) :: e8 (Nat.add (band w.sp0 o) AA) :: m.map e8)) true (c6 (e8 (Nat.add (band w.spN o) AA)) (m.map e8)))
     (m4 o v (e8 (Nat.add (band w.sp0 o) AA) :: m.map e8)) (eqNat (band w.spN o) 0))
    true (c6 (e8 (Nat.add (band w.sp0 o) AA)) (m.map e8)))
   (@brec (λ_=>J)
    (@brec (λ_=>J) (m4 o v (e8 (Nat.add (band w.spN o) AA) :: m.map e8)) true (c6 (e8 (Nat.add (band w.spN o) AA)) (m.map e8)))
    (m4 o v (m.map e8)) (eqNat (band w.spN o) 0))
   (eqNat (band w.sp0 o) 0):J)=false
  have j:c6 (e8 (Nat.add (band w.sp0 o) AA)) (m.map e8)=false :=x5 λ f hf=>n f hf w (by simp) true
  have k:c6 (e8 (Nat.add (band w.spN o) AA)) (m.map e8)=false :=x5 λ f hf=>n f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,w4 ((bif p then band u.sp0 o else band u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then band w.sp0 o else band w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,w4 ((bif p then band u.sp0 o else band u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[B2] at hf
   rcases hf with rfl|hf
   · rw[bv];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,w4 ((bif p then band u.sp0 o else band u.spN o)+AA) f=false :=λ f hf u hu p=>n f hf u (by simp[hu]) p
  cases h0:eqNat (band w.sp0 o) 0<;>cases h1:eqNat (band w.spN o) 0
  · simp only[j,k];exact ih h.2 (d false _ (d true m e))
  · simp only[j];exact ih h.2 (d true m e)
  · simp only[k];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma fw (o:ℕ)(v:Y W)(F:ℕ->J)(w:W)(u:Y W)(d:Y BV) : f5 o v F (w :: u) d = @brec (λ_=>J) (@brec (λ_=>J) (@List.rec _ (λ_=>J) (f5 o v F u [g3 o w]) (λ_ _ _=>@brec (λ_=>J) (f5 o v F u (g3 o w :: d)) false (e6 (g3 o w) d)) d) (f5 o v F u d) (eqNat (band w.spN o) 0)) (f5 o v F u d) (eqNat (band w.sp0 o) 0):=rfl
omit X in
lemma r7 (o:ℕ)(v:Y W)(F:ℕ->J):∀ (u:Y W) (bs:Y BV), t9 ((u.filter (a7 o)).map (g3 o))=false -> (∀ b∈(u.filter (a7 o)).map (g3 o),e6 b bs=false) -> f5 o v F u bs=@List.rec _ (λ_=>J) (j6 o v F) (λ_ t1 _=>@List.rec _ (λ_=>J) (@brec (λ_=>J) (F 0) false (m4 o v [])) (λ_ _ _=>@brec (λ_=>J) (F 1) false (m4 o v [])) t1) (((u.filter (a7 o)).map (g3 o)).reverse++bs):=by
 have n:∀ (g:Y BV->J) (b:BV) (bs:Y BV),e6 b bs=false ->
   @List.rec _ (λ_=>J) (g [b])
    (λ_ _ _=>@brec (λ_=>J) (g (b :: bs)) false (e6 b bs)) bs=g (b :: bs):=by
  intro g b bs h;cases bs with|nil=>rfl|cons _ _=>dsimp only;rw[h]
 intro u;induction u with
 | nil=>intro bs _ _;rfl
 | cons w u ih =>
  intro bs h1 h2;rw[fw];rw[C5] at h1 h2⊢
  cases t:eqNat (band w.sp0 o) 0 with
  | true =>
   have f:a7 o w=false:=by unfold a7;rw[t];rfl
   simp only[f,E7,K0] at h1 h2⊢
   exact ih bs h1 h2
  | false =>
   cases z:eqNat (band w.spN o) 0 with
   | true =>
    have f:a7 o w=false:=by unfold a7;rw[t,z];rfl
    simp only[f,E7,K0] at h1 h2⊢
    exact ih bs h1 h2
   | false =>
    have f:a7 o w=true:=by unfold a7;rw[t,z];rfl
    simp only[f,ite_true,B5,List.reverse_cons,H4,List.singleton_append] at h1 h2⊢
    change @brec (λ_=>J) (t9 ((u.filter (a7 o)).map (g3 o))) true (e6 (g3 o w) ((u.filter (a7 o)).map (g3 o)))=false at h1;rw[bR] at h1
    have k:e6 (g3 o w) ((u.filter (a7 o)).map (g3 o))=false:=by cases hh:e6 (g3 o w) ((u.filter (a7 o)).map (g3 o))<;>simp_all
    have j:t9 ((u.filter (a7 o)).map (g3 o))=false:=by rw[k] at h1;exact h1
    have h0:e6 (g3 o w) bs=false:=h2 (g3 o w) (by simp)
    have d:∀ b∈(u.filter (a7 o)).map (g3 o),e6 b (g3 o w :: bs)=false:=by
     intro b hb;rw[n9,bR,h2 b (by simp[hb])]
     have h4:a9 b (g3 o w)=false:=by
      by_contra hc;rw[D6] at hc;have h3:a9 (g3 o w) b=true:=by rwa[ai]
      have:e6 (g3 o w) ((u.filter (a7 o)).map (g3 o))=true:=by
       clear k j h0 h1 h2;generalize (u.filter (a7 o)).map (g3 o)=ms at hb⊢
       induction ms with
       | nil=>simp at hb
       | cons e m ihm =>
        rw[n9,bR];simp only[B2] at hb
        rcases hb with rfl|hb
        · rw[h3];rfl
        · rw[ihm hb];cases a9 (g3 o w) e<;>rfl
      rw[this] at k;simp at k
     rw[h4];rfl
    rw[n (f5 o v F u) (g3 o w) bs h0];exact ih (g3 o w :: bs) j d
omit X in
lemma qz {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(mq xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(mq xs (bor a x) (bor b (band a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,D1,A3,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,B8.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[B2] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma ng {i:ℕ}:∀ xs:Y ℕ,(nf xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[nf]
 | cons x xs ih=>change(bor x (nf xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->d5 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[D1,k9 h.1,m5 h.1] at this;revert this;cases l.testBit i<;>simp
lemma uy {π:ℕ->J}{S:I ℕ}{u:Y W}(n:r4 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,d5 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(band w.c (bitXor l (mq (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧ad NN π S w.s i:=by
 simp only[nl,nx,A3,B4,A9] at h;have hl:=(f w hw).lb h.1;have k:(mq (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have j:=D3.1 (qz _ 0 0 k).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>j.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=n.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((f w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=n.mem.1 hc';by_contra h3;rw[D6] at h3;exact d hw'' hne ((f w'' hw'').2.2 i hl h3)
omit X in
lemma z6 {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(band w.c o).testBit i=true->ad NN π S w.s i){b:J}(h:eqNat (band (band w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=D8 (Nat.ne_of_beq_eq_false h);simp only[nl,A3,A9] at hi;have h1:=l5 (q i (by simp[nl,A3,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[A8,B1,k9 d,m5 d,A9] at h2<;>simp_all
lemma sq {π:ℕ->J}{S:I ℕ}{u:Y W}(j:r4 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,d5 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',uw (bitXor l (mq (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=f w hw;have q:=λ i hi=>(uy X j f hcov hw (i:=i) hi).2;simp only[uw] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->d5 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[D1],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[d5,k9 d.1,m5 d.1,hl]
  cases h0:eqNat (band (band w.c (bitXor l (mq (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:eqNat (band (band w.c (bitXor l (mq (u.map W.c) 0 0))) w.spN) 0
  · have:=(z6 d.1 q (b:=true) h0).symm.trans (z6 d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (z6 d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (z6 d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma kj {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){j n:ℕ}(e:∀ i,j.testBit i=true->l.testBit i=true)(f:∀ i,n.testBit i=true->l.testBit i=true)(hh:w4 (j+AA) (n+AA)=true) : ∃ i1 i2 j1 j2,j.testBit i1=true∧n.testBit i2=true∧j.testBit j1=true∧n.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 hh;obtain⟨i1,a1,a2,a3⟩:=b8 j7 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=b8 j7 (hu f) d x2;obtain⟨j1,c1,c2,c3⟩:=b8 j8 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b8 j8 (hu f) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (f _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (f _ d3)
omit X in
lemma il {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>w4 ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,w4 f ((w.c&&&o)+AA)=false):ik o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[B8] at d
  change @brec (λ_=>J) (@brec (λ_=>J) (ik o v (Nat.add (band w.c o) AA :: m)) true
   (gi (Nat.add (band w.c o) AA) m)) (ik o v m) (eqNat (band w.c o) 0)=false
  cases eqNat (band w.c o) 0
  · rw[bx (λ f hf=>by rw[bv];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[B2] at hf
     rcases hf with rfl|hf
     · rw[bv];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma th {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@brec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @brec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact th (λ x hx=>h x (by simp[hx]))
omit X in
lemma ch {o i:ℕ}:∀ {u:Y W},(jl o u).testBit i=true -> ∃ w∈u,eqNat (band (band w.c o) w.spN) 0=false∧(band w.c o).testBit i=true
 | [],h=>by simp[jl] at h
 | w :: u,h=>by
  change(@brec (λ_=>Nat) (bor (band w.c o) (jl o u)) (jl o u)
   (eqNat (band (band w.c o) w.spN) 0)).testBit i=true at h
  cases hb:eqNat (band (band w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,D1,E3] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=ch h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=ch h;exact⟨x,by simp[hx],h'⟩
lemma tv {t k k' z:ℕ}{v:Y W}{S:I ℕ}(f:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(a3:pos' t=true):tq l t 4 (jj v)=false:=by
 have a2:=hm.size;have q1:=f.rep.card;obtain⟨π,d,e,-,q5⟩:=z8 (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,r4 u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',r4 u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->ug l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uy X hr hp d hw (i:=i) hi
  have hc:eqNat (nf (u.map W.c)) l=true:=by
   rw[G8];apply A7;intro i;rw[Bool.eq_iff_iff,ng];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=D0.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,f⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,C4 hw,(hp w hw).2.2 i h f⟩
  obtain⟨u',h1,h2,h3⟩:=sq X hr hp d u (λ_ h=>h);have q3:r4 u' S:=by unfold r4;rw[h2];exact hr
  have q2:=D3.1 hr.1
  have hR:ik (bitXor l (mq (u.map W.c) 0 0)) u []=false:=by
   refine il (q2.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[D6] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=kj X f (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (C3 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:eqNat t 1=true->si (bitXor l (mq (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold si;dsimp only
   cases a1:eqNat (jl (bitXor l (mq (u.map W.c) 0 0)) u) 0
   · refine th (λ w hw=>?_);by_contra hcon;rw[D6,A9,E1] at hcon
     have hb:∀ {i},(jl (bitXor l (mq (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧ad NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=ch h;exact⟨x,hx,z6 (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=kj X f (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q7,p1,l1,u1⟩:=hb e1;obtain⟨x2,q8,p2,l2,u2⟩:=hb e3
     exact q5 (A2 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q7,rfl⟩) (hr.mem.2 ⟨x2,q8,rfl⟩) (z6 (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold ug;dsimp only;rw[hc,h1];dsimp only;rw[hkk u' q3 h3,hR]
  cases h:eqNat t 1
  · cases (last||eqNat (mi u') (mi u))<;>rfl
  · rw[hN h];cases (last||eqNat (mi u') (mi u))<;>rfl
 have h4:∀ w∈jj v,PP (l:=l) π w:=by
  intro w hw;obtain⟨w0,q6,rfl⟩:=D0.1 hw;have h0:=f.spok w0 q6;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=c8 hsp;dsimp only at this⊢
  simp only[a8,A8] at this;rw[no,D1,k9 h0,m5 h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have q4:r4 (jj v) S:=by unfold r4 jj;rw[List.map_map];exact f.rep
 have kG:∀ n u,r4 u S->(∀ w∈u,PP (l:=l) π w)->tq l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ q4 h4
lemma l6 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->ℕ->ℕ->J,iw t l (k+1 - t) v.length v F=F (d6 (pos' t) l v) (f6 (pos' t) v) y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=d6 d l v;let v':=v.filter (λ w=>!eqNat (band w.sp0 o) 0||(d&&!eqNat (band w.spN o) 0));let F0:W->HF:=λ w=>e8 (u6 d l o w);have n:v'.Sublist v:=E2
 have g2:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>b9 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=ga (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases G9 t with h|h;exact A6 h;exact A5 (by simp[d,pos',h]))
  have v2:v.Pairwise (λ a b=>a.s≠b.s):=D3.1 hs.rep.1;refine⟨x,f,q1,q2,(v2.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;rw[hitHF_mkHF'] at hh;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (ns X hs (n.subset ha) (n.subset hb) hh)
 let o1:=d6 true l v;let vb:=v.filter (a7 o1);let FB:W->BV:=g3 o1;have h0:vb.Sublist v:=E2
 have x1:∀ {x:J},(d&&x)=true->0< t∧o=o1:=by
  intro x hx;have q5:d=true:=by simp only[A9] at hx;exact hx.1
  exact⟨by revert q5;dsimp only[d,pos'];simp,by dsimp only[o,o1];rw[q5]⟩
 have c4:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>a9 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=ru (N:=NN) hm.1 hm.2;have v2:v.Pairwise (λ a b=>a.s≠b.s):=D3.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(v2.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=h0.subset hw;have hwb:a7 o1 w=true:=(B7.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (f9 X hs hwv hwb)
  · have a2:=h0.subset ha;have a3:=h0.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,a2,rfl⟩) b.s (hs.rep.mem.2 ⟨b,a3,rfl⟩) hab
     (f9 X hs a2 (B7.1 ha).2) (f9 X hs a3 (B7.1 hb).2)
     (r9 X hs a2 a3 hc)
 have f0:=e7 X hs hm hk;simp only[f8,bR,em hs.spok] at f0;have z3:leNat v.length (k+1 - t)=true:=by cases h:leNat v.length (k+1 - t)<;>simp_all
 have hcov:eqNat (cov (pos' t) l v) l=true:=by rw[z3] at f0;simpa using f0
 have e:∀ F:ℕ->J,ml t l d (k+1 - t) v.length o v F =
   bif eqNat v.length (k+1 - t) then (bif pos' t then (bif (a6 o v 1||tq l t 4 (jj v)) then false else F 0) else (bif w3 (pos' t) o v [] then false else F 0)) else
   (bif eqNat (v.length+1) (k+1 - t) then
    (bif eqNat t 1 then f5 o v F v [] else (bif (d&&a6 o v 1) then (bif m4 o v [] then false else uc o v (y0 d o v F)) else y0 d o v F)) else
   (bif eqNat (v.length+2) (k+1 - t) then
    (bif leNat 3 v.length then
     (bif (bif eqNat t 1 then (bif a6 o v 3 then (bif ja (b7 o v) [] then false else true) else false) else (bif (d&&a6 o v 3) then (bif lh qh (b7 o v) [] then false else true) else false)) then false else
      (bif leNat 4 v.length then (bif na (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif eqNat (v.length+3) (k+1 - t) then
    (bif leNat 4 v.length then
     (bif (bif eqNat t 1 then (bif a6 o v 4 then gb (b7 o v) else false) else (bif (d&&a6 o v 4) then kd qh (b7 o v) else false)) then false else
      (bif leNat 5 v.length then (bif nc (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif eqNat (v.length+4) (k+1 - t) then (bif leNat 6 v.length then (bif qi (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;unfold ml;simp only[al hs.spok,bR];dsimp only[d,v',F0];all_goals (cases pos' t<;>cases a6 o v 1<;>try rfl)
 have etst:∀ F:ℕ->ℕ->ℕ->J,iw t l (k+1 - t) v.length v F=ml t l d (k+1 - t) v.length o v (F o (f6 d v)):=by
  intro F;have hpe:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold iw;dsimp only;rw[bR,z3,A8,hpe]
  cases x2:pos' t
  · dsimp only[d,o,f6];rw[x2];rw[jd hs.spok,show bor 0 (cov false l v)=cov false l v from Nat.zero_or _];have hc':eqNat (cov false l v) l=true:=by rwa[x2] at hcov
    rw[hc'];rfl
  · dsimp only[d,o,f6];rw[x2];rw[je hs.spok,show bor 0 (cov true l v)=cov true l v from Nat.zero_or _];have hc':eqNat (cov true l v) l=true:=by rwa[x2] at hcov
    rw[hc'];rfl
 suffices ∃ y,(∀ F:ℕ->J,ml t l d (k+1 - t) v.length o v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) by
  obtain⟨y,hy,hk'⟩:=this;exact⟨y,λ F=>(etst F).trans (hy (F o (f6 d v))),hk'⟩
 cases h1:eqNat v.length (k+1 - t) with
 | true =>
  have h1':=A2 h1;have hr:=qw X hs hm hk (by omega)
  have hb:pos' t=true->(a6 o v 1||tq l t 4 (jj v))=false:=λ q5=>by
   have q:a6 o v 1=false:=by rw[s5 hs.spok];exact ed X hs hm hk (by omega) q5
   rw[q,tv X hs hm hk (by omega) q5];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases q5:pos' t;rfl;rw[hb q5];rfl,A5 rfl⟩
 | false =>
  cases h2:eqNat (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A2 h2
   have u1:∃ y,(∀ F:ℕ->J,y0 d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have u2:∀ F:ℕ->J,y0 d o v F =
      (bif t6 (v'.map F0) then (bif (pos' t&&a6 o v 2) then F 1 else F 0) else
       (λ r=>bif eqNat r 0 then false else bif eqNat r 1 then (bif (pos' t&&a6 o v 2) then F 1 else F 0) else F 1) (dd (v'.map F0) [])):=by
     intro F;unfold y0;simp only[al hs.spok,bR];dsimp only[d,v',F0];cases pos' t<;>cases a6 o v 2<;>rfl
    cases c1:t6 (v'.map F0) with
    | true =>
     cases hg:(pos' t&&a6 o v 2) with
     | false=>exact⟨0,λ F=>by rw[u2,c1,hg];rfl,A5 rfl⟩
     | true =>
      obtain⟨q5,h2b⟩:pos' t=true∧a6 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[u2,c1,hg];rfl,A6 ⟨rfl,by omega,y7 X hs hm (by omega) q5 (i0 hs.spok h2b)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=g2
     have v3:v'.Pairwise (λ a b=>b9 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C3 (h (by rwa[m3]))
     have hnd':(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,hcsOk,q8⟩:=jb (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) v3
     cases z1:g6 cs false with
     | true =>
      cases hg:(pos' t&&a6 o v 2) with
      | false=>exact⟨0,λ F=>by rw[u2,c1,q8,z1,hg];rfl,A5 rfl⟩
      | true =>
       obtain⟨q5,h2b⟩:pos' t=true∧a6 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[u2,c1,q8,z1,hg];rfl,A6 ⟨rfl,by omega,y7 X hs hm (by omega) q5 (i0 hs.spok h2b)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[u2,c1,q8,z1];rfl,A6 ⟨rfl,by omega,pd hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,hndws,hrws⟩:=hcsOk;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=aw cs ws false wa hcw hndws hrws (by simp) z1;have y2:p∈v:=n.subset (by simpa using hp);have z0:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,y2,rfl⟩,hs.rep.mem.2 ⟨q,z0,rfl⟩,
       λ eq=>hpq (hs.rep.inj y2 z0 eq),λ eq=>hpw (hs.rep.inj y2 hwa eq),
       λ eq=>hqw (hs.rep.inj z0 hwa eq),ns X hs y2 z0 (by rwa[hitHF_mkHF'] at hh)⟩
   cases c0:eqNat t 1 with
   | false =>
    obtain⟨y,u3,hy⟩:=u1
    have h4:(d&&a6 o v 1)=true->m4 o v []=false∧∀ b,uc o v b=b:=by
     intro hb;obtain⟨q5,hb1⟩:d=true∧a6 o v 1=true:=by simpa using hb
     have ht:0< t:=by revert q5;dsimp only[d,pos'];simp
     have q6:o=o1:=by dsimp only[o,o1];rw[q5]
     rw[q6,l0,F5] at hb1;obtain⟨w0,w2⟩:=List.exists_mem_of_length_pos hb1;have a1:w0∈v:=h0.subset w2;have q7:cu NN m T S w0.s:=f9 X hs a1 (B7.1 w2).2
     have f2:S.card+t=k':=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=q7;have c2:=ap hm.1 hm.2 (by omega) li lj (hs.rep.mem.2 ⟨w0,a1,rfl⟩) ui uj;rw[pi,pj] at c2;simp at c2
     have hsig:qg (b7 o1 v) []=true:=by
      obtain⟨f,σ,hsg⟩:=jc (N:=NN) hm.1 hm.2 ht;rw[k4];refine mx (σ:=σ) (λ_ _=>rfl) _ [] [] (by simp) (by simp) (((D3.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>?_);have a2:=h0.subset ha;have a3:=h0.subset hb;have ba:=f9 X hs a2 (B7.1 ha).2;have bb:=f9 X hs a3 (B7.1 hb).2;have hS:∀ {w},w∈v->w.s∈S:=λ hw=>hs.rep.mem.2 ⟨_,hw,rfl⟩;have q:=(hsg b.s (hS a3) bb).2 a.s (hS a2) (C3 hab) ba (by have:=(hsg b.s (hS a3) bb).1;have:=(hsg a.s (hS a2) ba).1;omega);refine⟨λ hc=>?_,λ hc=>?_⟩
      · have:=(q false (r9 X hs a3 a2 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
      · have:=(q true (bq X hs a3 a2 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
     rw[q6];refine⟨aq (m:=[]) ((D3.1 hs.rep.1).imp_of_mem λ{a b} ha hb hab pa pb=>?_) (by simp),λ_=>by unfold uc;rw[hsig]⟩
     by_contra hh;rw[D6] at hh
     exact dw hm.1 ht hm.2 f2 (hs.rep.mem.2 ⟨w0,a1,rfl⟩) q7
      (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (dk X hs ha hb hh)
    refine⟨y,λ F=>?_,hy⟩;rw[e,h1,h2,c0]
    cases hb:(d&&a6 o v 1)
    · exact u3 F
    · rw[(h4 hb).1,(h4 hb).2];exact u3 F
   | true =>
    have q4:t=1:=A2 c0;have hd1:d=true:=by dsimp only[d];rw[q4];rfl
    have q6:o=o1:=by dsimp only[o,o1];rw[hd1]
    cases c3:vb with
    | nil =>
     obtain⟨y,u3,hy⟩:=u1;rw[hd1] at u3;have hhb2:a6 o v 2=false:=by rw[q6,l0];change decide (2≤ vb.length)=false;rw[c3];rfl
     have y1:∀ F:ℕ->J,j6 o v F=y0 true o v F:=λ F=>by
      unfold j6 y0;rw[hhb2]
     have u4:∀ F:ℕ->J,f5 o v F v []=j6 o v F:=λ F=>by
      rw[q6];have:=r7 o1 v F v [] (by change t9 (vb.map FB)=false;rw[c3];rfl) (λ_ _=>rfl);change f5 o1 v F v []=@List.rec _ (λ_=>J) (j6 o1 v F) _ ((vb.map FB).reverse++[]) at this;rw[c3] at this;exact this
     exact⟨y,λ F=>by rw[e,h1,h2,c0];change f5 o v F v []=_;rw[u4 F,y1 F];exact u3 F,hy⟩
    | cons w0 wr =>
     have w2:w0∈vb:=by rw[c3];simp
     have a1:w0∈v:=h0.subset w2;have q7:cu NN m T S w0.s:=f9 X hs a1 (B7.1 w2).2
     have f2:S.card+1=k':=by
      by_contra hne;have z2:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=q7;have c2:=ap hm.1 hm.2 z2 li lj (hs.rep.mem.2 ⟨w0,a1,rfl⟩) ui uj;rw[pi,pj] at c2;simp at c2
     have hv3e:m4 o v []=false:=by
      rw[q6];have v2:v.Pairwise (λ a b=>a.s≠b.s):=D3.1 hs.rep.1;refine aq (m:=[]) ?_ (by simp);refine v2.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[D6] at hh;subst q4
      exact dw hm.1 (by omega) hm.2 f2 (hs.rep.mem.2 ⟨w0,a1,rfl⟩) q7
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (dk X hs ha hb hh)
     cases wr with
     | nil =>
      have u4:∀ F:ℕ->J,f5 o v F v []=@brec (λ_=>J) (F 0) false (m4 o v []):=λ F=>by
       rw[q6];have:=r7 o1 v F v [] (by change t9 (vb.map FB)=false;rw[c3];rfl) (λ_ _=>rfl);change f5 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;rw[c3] at this;exact this
      exact⟨0,λ F=>by rw[e,h1,h2,c0];change f5 o v F v []=_;rw[u4 F,hv3e],A5 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=c4 q4;have hEB:t9 (vb.map FB)=false:=db (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have u4:∀ F:ℕ->J,f5 o v F v []=@brec (λ_=>J) (F 1) false (m4 o v []):=λ F=>by
       rw[q6];have:=r7 o1 v F v [] hEB (λ_ _=>rfl);change f5 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;have a4:2≤ ((vb.map FB).reverse++[]).length:=by simp[c3]
       rcases v4:(vb.map FB).reverse++[] with _|⟨b0,_|⟨b1,br⟩⟩
       · rw[v4] at a4;simp at a4
       · rw[v4] at a4;simp at a4
       · rw[v4] at this;exact this
      have hb2:a6 o v 2=true:=by rw[q6,l0,F5];change 2≤ vb.length;rw[c3];simp
      have h2bp:f4 l (d6 (pos' t) l v) v false=true :=i0 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,c0];change f5 o v F v []=_;rw[u4 F,hv3e],
       A6 ⟨rfl,by omega,y7 X hs hm (by omega) hd1 h2bp⟩⟩
  | false =>
   cases h3:eqNat (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A2 h3;obtain⟨x,f,q1,q2,q3⟩:=g2;have v1:na (v'.map F0)=false:=gc (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have hv3r2:(bif eqNat t 1 then (bif a6 o v 3 then (bif ja (b7 o v) [] then false else true) else false) else (bif (d&&a6 o v 3) then (bif lh qh (b7 o v) [] then false else true) else false))=false:=by
     cases c0:eqNat t 1 with
     | false =>
      cases hb:(d&&a6 o v 3)
      · rfl
      obtain⟨fB,b2,b3⟩:=jz X hs hm (x1 hb).1
      have q8:lh qh (b7 o v) []=true:=by
       rw[(x1 hb).2,k4]
       exact ej _ [] [] (λ w hw=>by have:=b2 w hw;omega) (by simp) (by simp)
        (((D3.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>b3 b hb a ha (C3 hab))
      simp[q8]
     | true =>
      have q4:=A2 c0;have q6:o=o1:=by dsimp only[o,o1,d];rw[q4];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=c4 q4
      have q8:ja (b7 o v) []=true:=by rw[q6,k4];exact mw (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[q8]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,hv3r2];cases leNat 3 v.length<;>cases leNat 4 v.length<;>simp[v1],A5 rfl⟩
   | false =>
    cases h4:eqNat (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A2 h4;obtain⟨x,f,q1,q2,q3⟩:=g2;have v1:nc (v'.map F0)=false:=gd (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have hv3r3:(bif eqNat t 1 then (bif a6 o v 4 then gb (b7 o v) else false) else (bif (d&&a6 o v 4) then kd qh (b7 o v) else false))=false:=by
      cases c0:eqNat t 1 with
      | false =>
       cases hb:(d&&a6 o v 4)
       · rfl
       obtain⟨fB,b2,b3⟩:=jz X hs hm (x1 hb).1;rw[(x1 hb).2,k4]
       exact ln (λ w hw=>by have:=b2 w hw;omega)
        (((D3.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>b3 a ha b hb hab)
      | true =>
       have q4:=A2 c0;have q6:o=o1:=by dsimp only[o,o1,d];rw[q4];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=c4 q4
       have hclB:gb (b7 o v)=false:=by rw[q6,k4];exact lm (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[hclB]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,hv3r3];cases leNat 4 v.length<;>cases leNat 5 v.length<;>simp[v1],A5 rfl⟩
    | false =>
     cases h5:eqNat (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A2 h5;obtain⟨x,f,q1,q2,q3⟩:=g2;have v1:qi (v'.map F0)=false:=nd (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases leNat 6 v.length<;>simp[v1],A5 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A5 rfl⟩
lemma tm {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(j:StOk P T l k t z v S)(n:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:eqNat (cov (pos' t) l v) l=true:=by
  rw[G8];apply A7;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(h9 _ _ _ _).1 (by simpa using hc);rw[b4,d] at hw;simp at hw
  | true =>rw[h9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=n.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=j.rep.mem.1 hw;exact⟨w',hw',by rw[b4,d,f];rfl⟩
 simp only[cv,bR,em j.spok,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma lp {d':J}{k' t:ℕ}{v:Y W}{S S':I ℕ}{a c:W}(h:r4 v S)(f:∀ w∈v,SpOk l w)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q4:a.s∉S')(q5:c.s∉S') : cz (pos' t) (f6 (pos' t) v) a c=true:=by
 cases c4:pos' t with
 | false=>rfl
 | true =>
  unfold cz f6;simp only[A8,A9,G8]
  have q2:∀ {x y:W},x∈v->y∈v->x.s≠y.s->x.s∉S'->y.s∉S' ->
    Bi R d' x.s y.s S S'->band (band x.sp0 (s8 v 0 0 0)) y.spN=0:=by
   intro x y hx hy hxy hnx hny hbi;apply A7;intro i;simp only[F3]
   cases h0:(band (band x.sp0 (s8 v 0 0 0)) y.spN).testBit i
   · rfl
   · exfalso;simp only[nl,A3,A9] at h0;obtain⟨⟨c3,c0⟩,hyN⟩:=h0;have h1:=(k9 (f x hx) i).symm.trans c3;have h4:=(m5 (f y hy) i).symm.trans hyN;simp only[A9,E1] at h1 h4;obtain⟨⟨n,q8⟩,hx2⟩:=h1;obtain⟨⟨_,a2⟩,hy2⟩:=h4;have q3:=qy c0;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i n;obtain⟨z,hz,b3⟩:=hl.cov m1 m2 t1 t2;have k:a8 NN true z i=true:=n0 _ b3;have a3:=hbi.sub.2.2 hz;simp only[A4] at a3
     rcases a3 with rfl|hzS
     · simp only[a8,A8,b6,q8,hx2,a2,hy2] at k
       cases d'<;>simp at k
     · obtain⟨w,q7,q1⟩:=h.mem.1 hzS;have c1:w≠x:=λ e=>hnx (by rw[<-e,q1];exact hz);have c2:w≠y:=λ e=>hny (by rw[<-e,q1];exact hz);have a1:x≠y:=λ e=>hxy (congrArg W.s e)
       have j:∀ u∈v,u.sp1.testBit i=(l.testBit i&&a8 NN true u.s i):=λ u hu=>by
        change(mh true u).testBit i=_;rw[cq (d:=true) (f u hu),b4]
       have b0:x∈v.filter (λ u=>u.sp1.testBit i):=B7.2 ⟨hx,by rw[j x hx,n,a8,A8,q8,hx2];rfl⟩;have b1:y∈v.filter (λ u=>u.sp1.testBit i):=B7.2 ⟨hy,by rw[j y hy,n,a8,A8,a2,hy2];rfl⟩;have a4:w∈v.filter (λ u=>u.sp1.testBit i):=B7.2 ⟨q7,by rw[j w q7,n,q1,k];rfl⟩;have b2:(v.filter (λ u=>u.sp1.testBit i)).Nodup:=h.nodup.sublist E2
       classical
       have q6:({x,y,w}:I W)⊆(v.filter (λ u=>u.sp1.testBit i)).toFinset:=by
        intro u hu;simp only[A4,Finset.mem_singleton,E9] at hu⊢
        rcases hu with rfl|rfl|rfl;exacts [b0,b1,a4]
       have h3:=G0 q6;rw[J6 b2,q3] at h3;rw[A1 (by simp[a1,C3 c1]),A1 (by simp[C3 c2]),Finset.card_singleton] at h3;omega
  refine⟨q2 ha hc hb.1 q4 q5 hb,?_⟩;have h2:=q2 hc ha (C3 hb.1) q5 q4 hb.symm
  have h5:band (band a.spN (s8 v 0 0 0)) c.sp0=band (band c.sp0 (s8 v 0 0 0)) a.spN:=by simp only[nl];rw[F2 a.spN,D9,F2 _ c.sp0,<-D9,F2 c.sp0]
  rw[h5];exact h2
lemma n8 {b3:J}{u3:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(v1:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a3:b3=true->u3< (a5 d' a c).s)(hp:v9 b3 u3 d f m g e n z v (w6 d l (d6 d l v) (f6 d v) a) (w6 d l (d6 d l v) (f6 d v) c)=false) : ∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=a5 d' a c∨w∈v:=by
 subst hd hn;have u1:=hb.min hl hm.2;have u4:=hl.pos;have c0:=hb.fresh hl hm.2
 have j:∀ w∈v,w.s≠(a5 d' a c).s:=λ w hw e=>c0 (by
  rw[<-q9,<-e];exact b5 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have a4:(a5 d' a c).s≠0:=λ e=>c0 (by rw[<-q9,e];simp[C]);have b0:(a5 d' a c).s≠m:=λ e=>c0 (by rw[<-q9,e];simp[C]);obtain⟨r0,u2,a1⟩:=cc (a5 d' a c) v j
 have q5:(r0.map W.s).Nodup:=by refine(u2.map W.s).nodup_iff.2 ?_;simp only[B5,B9,D0,not_exists,not_and];exact⟨λ w hw=>j w hw,hs.rep.1⟩
 obtain⟨s1,s2,s3,s4⟩:=mg j u2 hs.rep.1 ha hc hb.1;generalize hoa:eqNat (u5 (pos' t) d' l (d6 (pos' t) l v) a c) 0=da;generalize hoc:eqNat (u5 (pos' t) d' l (d6 (pos' t) l v) c a) 0=dc
 have b1:∀ {x y:W},(∀ i,(band (sp (pos' t) l x.s) (d6 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   u5 (pos' t) d' l (d6 (pos' t) l v) x y=0:=by
  intro x y hu;unfold u5;generalize band (sp (pos' t) l x.s) (d6 (pos' t) l v)=u at *
  cases d'
  · simp only[B1,nl,nx] at hu⊢
    apply A7;intro i;have:=hu i;rw[B4,A3];cases h1:u.testBit i<;>simp_all
  · simp only[A8,nl,kn] at hu⊢
    apply A7;intro i;have:=hu i;rw[A3,C9];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,b1 λ i hi=>kg X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,b1 λ i hi=>kg X hs.rep hb.symm hl hc h hi];rfl
 have v3:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G0 this;rwa[Finset.card_pair hb.1] at h2
 have v2:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have a2:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (a5 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (a5 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=a5 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(fy X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have f0:∀ {n' z':ℕ} {r:Y W} {mk:(Y W->J)->J},n'=r.length->(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=a5 d' a c∨w∈v) ->
   c7 f g n' mk z'=false->∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=a5 d' a c∨w∈v :=
  λ{n' z' r mk} hn' h1 h2 h3 h4=>⟨z',r,hn' ▸ f7 X h1 h2 u1 hk h4,h2,h3⟩
 have h5:(a5 d' a c).s≠a.s:=(j a ha).symm;have q3:(a5 d' a c).s≠c.s:=(j c hc).symm
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=a2 (by simp[q1]) (by simp[q2]) s4;have h0:=s4.len;simp at h0;have q4:=(fy X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have c2:eqNat (band (z+(a.c&&&c.c) - (a5 d' a c).c - a.c) g) g=true:=by simpa using q4 false true (λ_=>rfl) (λ h=>by simp at h)
   have q6:=(k8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp a3 a4 b0 h5 q3 (by rw[hoa,hoc];exact q4 da dc (λ_=>rfl) (λ_=>rfl)) a1 (λ h=>by omega) (λ h=>by omega)).2 (by omega)
   exact f0 (by omega) (λ_=>rfl) c3 c4 ((p5 q6).2.2.2 (by omega) c2)
 · obtain⟨c1,c3,c4⟩:=a2 (by simp[q1]) (by simp[q2]) s2;have h0:=s2.len;simp only[A8,B1] at h0;have q4:=(fy X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have c2:eqNat (band (z+(a.c&&&c.c) - (a5 d' a c).c - a.c) g) g=true:=by simpa using q4 false true (λ_=>rfl) (λ h=>by simp at h)
   have q6:=(k8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp a3 a4 b0 h5 q3 (by rw[hoa,hoc];exact q4 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) a1 (λ h=>by omega) (λ h=>A6 (by rw[hoc];exact fc q2))).2 (by omega)
   have q7:=(p5 q6).2.1 (by rw[hoc];exact fc q2) (by omega) c2;rw[z7 c.s q5] at q7;have q8:Nat.pred v.length+1=(r0.filter (λ w=>!(eqNat w.s c.s||eqNat w.s c.s))).length:=by omega
   rw[q8] at q7;exact⟨_,_,q7,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=a2 (by simp[q1]) (by simp[q2]) s3;have h0:=s3.len;simp only[A8,B1] at h0;have q4:=(fy X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have q6:=(k8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp a3 a4 b0 h5 q3 (by rw[hoa,hoc];exact q4 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) a1 (λ h=>by omega) (λ h=>A5 (by rw[hoa];exact fa q1))).2 (by omega)
   exact f0 (by omega) (λ h=>z7 a.s q5 h) (by simpa using c3) c4 ((p5 q6).2.2.1 (by rw[hoa];exact fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=a2 (by simp[q1]) (by simp[q2]) s1;have h0:=s1.len;simp only[B1] at h0;have q4:=(fy X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have b2:=lp X hs.rep hs.spok hb hl ha hc q1 q2;have g2:=k8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp a3 a4 b0 h5 q3 (by rw[hoa,hoc];exact q4 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) a1 (λ h=>⟨by rw[hoa];exact fa q1,by rw[hoc];exact fc q2,b2⟩) (λ h=>A5 (by rw[hoa];exact fa q1))
   have q7:rm a.s c.s r0 (f (Nat.pred v.length) (z+(a.c&&&c.c) - (a5 d' a c).c))=false:=by
    by_cases f2:v.length≤ e
    · exact(p5 (g2.2 f2)).1 (by rw[hoa];exact fa q1) (by rw[hoc];exact fc q2) b2
    · exact g2.1 f2
   rw[tx a.s c.s q5] at q7;have q8:Nat.pred v.length=(r0.filter (λ w=>!(eqNat w.s a.s||eqNat w.s c.s))).length:=by omega
   rw[q8] at q7;exact⟨_,_,q7,by simpa using c3,c4⟩
end sound
def h6 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,bitXor a.p l,bitXor a.q l,a.spN,a.sp0,a.sp1⟩
lemma mc {l m:ℕ}{a:W}(f:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(d:SpOk l a) : SpOk l (h6 l m a):=by
 have ep:(h6 l m a).p=band (h6 l m a).s l:=by
  change bitXor a.p l=band (a.s^^^m) l;rw[d.ep];apply A7;intro i;simp only[nl,nx,B4,A3]
  cases e:l.testBit i;· simp
  · simp[(f i e).1]
 have eq:(h6 l m a).q=band (Nat.shiftRight (h6 l m a).s NN) l:=by
  change bitXor a.q l=band (Nat.shiftRight (a.s^^^m) NN) l;rw[d.eq];apply A7;intro i;simp only[nl,nx,kn,B4,A3,C9]
  cases e:l.testBit i;· simp
  · simp[(f i e).2]
 refine⟨ep,eq,py f d,?_,?_⟩;change a.sp0=bitXor (bitXor a.q l) (band (bitXor a.p l) (bitXor a.q l));rw[d.es0,d.ep,d.eq];apply A7;intro i;simp only[nl,nx,kn,b4,B4,A3,C9]
 cases l.testBit i
 · simp
 · simp only[G6,H9,a8,B1]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
 change a.sp1=bitXor (bitXor a.p l) (bitXor a.q l);rw[d.es1];apply A7;intro i;simp only[nx,B4]
 cases a.p.testBit i<;>cases a.q.testBit i<;>cases l.testBit i<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma kw {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(c0:ka=decide (a.s∈S'))(d:bif ka then r.Perm (h6 l m a :: v) else (a :: r).Perm (h6 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,q7,a4,hz⟩:=n.bud;have h5:=u9 X n.rep n.wok a4 hm (by omega);have c4:=hb.fresh hl hm.2;have b3:a.s^^^m∉S:=λ h=>c4 (b5 _ _ (by simpa using h));have wa:=n.wok a ha;have c3:a.s∈S:=hb.sub.1
 have wo:WOk P (h6 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[t5 (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[t5 (X.hP j hj).1,wa.ca j hj h];simp
 have c2:((h6 l m a :: v).map W.s).Nodup:=by simp only[B5,B9];refine⟨λ hm=>b3 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[h6] using hm
 have a1:∀ x,x∈(h6 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[h6]
 have h4:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A4];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A6 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[c0,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h
      · have:=f1 h;rw[c0,F5,e2,A4] at this;rw[h];exact this
      · exact A6 h
 have f0:a.s≠a.s^^^m:=λ e=>b3 (e ▸ c3)
 have a2:r4 r S':=by
  cases h0:ka with
  | true =>rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 c2;refine⟨hn,J2 λ x=>?_⟩;rw[E9,(d.map W.s).mem_iff,a1,h4];simp
  | false =>
   rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 c2;simp only[B5,B9] at hn;refine⟨hn.2,J2 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[a1] at hx;simp only[B5,B2] at hx;rw[E9,h4];constructor
   · intro h1
     rcases hx.1 (A6 h1) with e|e
     · exact A5 e
     · exact A6 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A5 e)).resolve_left λ e'=>f0 (e'.symm.trans e)
     · exact(hx.2 (A6 e)).resolve_left λ e'=>by simpa using f1 e'
 have h3:∀ w∈r,w=h6 l m a∨w∈v:=by
  intro w hw
  have:w∈h6 l m a :: v:=by
   cases h0:ka<;>rw[h0] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have b2:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (h6 l m a) j=fl a j:=rfl
  cases h0:ka<;>rw[h0] at d
  · have:=h8 d j;simp only[g7,ef] at this;simp;omega
  · have:=h8 d j;simp only[g7,ef] at this;simp;omega
 have a3:∀ w∈r,WOk P w:=λ w hw=>(h3 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have b0:∀ w∈r,bl l w.s:=λ w hw=>by
  rcases h3 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B4,B4,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B4,B4,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have q8:Cl P T k b' t S':=by
  intro j hj q hq hsol;have g2:=h5 j hj;have h2:=ke ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine a4 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine a4 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have c1:=u9 X a2 a3 q8 (hb.min hl hm.2) hk
 have b1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3 w hw with rfl|hw;exact mc (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨a2,a3,b0,b1,b',λ j hj=>?_,q8,?_⟩
 · have:=q7 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact ak wa
   have f2:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[k6]
   rw[ea,hz]
   conv_lhs=>rw[ak wa]
   rw[p6,p6]
   · refine g9 λ j hj=>?_;have q1:=h5 j hj;have q2:=c1 j hj;have q3:=ke ha n.rep.1 j;have q4:=q7 j hj;have q5:=b2 j;have q6:=k6 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h5 j hj;have:=f2 j;have:=k6 a j;omega
   · intro j hj;have:=h5 j hj;have:=k6 a j;omega
end sound
lemma jm {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:md f l m g e n z q v r=false){a:W}(d:a∈r)(j:a.s+1≠q):w5 (h6 l m a) v (λ v => (bif (bif leNat n e then c7 (f (a.s^^^m)) g n (p7 a.s v) (z - a.c) else false) then true else (bif leNat (n+1) e then c7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@brec (λ_=>J) (md f l m g e n z q v r) true (@brec (λ_=>J)
   (st (bitXor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>w5 ⟨s,w.b,w.a,w.c,0,bitXor w.p l,bitXor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v =>
    @brec (λ_=>J) (@brec (λ_=>J) false
     (c7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z w.c)) (leNat (Nat.succ n) e)) true
     (@brec (λ_=>J) false (c7 (f s) g n (p7 w.s v) z) (leNat n e)))))) false (eqNat (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[u7,bR] at h;simp only[B2] at d
  rcases d with rfl|d
  · rw[B6.2 λ h=>j (A2 h),B1] at h
    cases hh:w5 (h6 l m a) v (λ v =>
     (bif (bif leNat n e then c7 (f (a.s^^^m)) g n (p7 a.s v) (z - a.c) else false) then true else
     (bif leNat (n+1) e then c7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif w5 (h6 l m a) v (λ v =>
      (bif (bif leNat n e then c7 (f (a.s^^^m)) g n (p7 a.s v) (z - a.c) else false) then true else
      (bif leNat (n+1) e then c7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) then true
      else md f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases md f l m g e n z q v r<;>simp
lemma gf {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,x0 l v a b k=k (bor a (cov false l v)) (bitXor l (i7 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (bitXor l b)=k (bor a 0) (bitXor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change x0 l v (bor a w.sp0) (bor b (band a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change bor (bor a (sp false l w.s)) (cov false l v)=bor a (bor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma cw {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : x0 l v 0 0 k=k (cov false l v) (d6 false l v):=by rw[gf d];simp[no,d6,dv]
lemma cy {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(j:r4 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : eqNat (band a.spN (bitXor l (cov false l v))) (bitXor l (cov false l v))=true:=by
 have t:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[py t z,G8];apply A7;intro i;simp only[nl,nx,A3,B4]
 cases d:l.testBit i
 · have k:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(h9 false l i v).1 hc;rw[b4,d] at hw;simp at hw
   simp[k]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,G6];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change a8 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A4] at e
     rcases e with rfl|hwS
     · rw[b4,d,h];rfl
     · obtain⟨w',e,rfl⟩:=j.mem.1 hwS;have n:(cov false l v).testBit i=true:=(h9 false l i v).2 ⟨w',e,by rw[b4,d,h];rfl⟩;rw[n] at hc;simp at hc
   · simp
lemma gz {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(k:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(h:r4 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(t:a.s∉S') : eqNat (band a.sp0 (d6 false l v)) 0=true:=by
 rw[z.es0,G8];apply A7;intro i;simp only[F3]
 cases hu:(band (sp false l a.s) (d6 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨n,d,h0⟩:=n5 h ha hu;obtain⟨m1,m2,t1,t2⟩:=k i n;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change a8 NN false w i=true at f;have j:=hb.sub.2 hw;simp only[A4] at j
   rcases j with rfl|hwS
   · simp only[a8,B1,B4,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h0 w hwS (λ e=>t (e ▸ hw))];simp)
lemma gm {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->w5 o u P1=true->w5 o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@brec (λ_=>J) (w5 o t (λ r=>P1 (x :: r)))
   (@brec (λ_=>J) (P1 (o :: x :: t)) false (eqNat o.s x.s)) (leNat x.s o.s):J)=true at h
  change(@brec (λ_=>J) (w5 o t (λ r=>P2 (x :: r)))
   (@brec (λ_=>J) (P2 (o :: x :: t)) false (eqNat o.s x.s)) (leNat x.s o.s):J)=true
  cases e:leNat x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:eqNat o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma cx {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q d k:ℕ}{v r:Y W}(h:x8 f l m g e n z q d k v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(t:eqNat (band a.spN d) d=true) : (leNat n e=true->eqNat (band a.sp0 k) 0=true -> w5 (h6 l m a) v (λ v'=>c7 (f (a.s^^^m)) g n (p7 a.s v') (z - a.c))=false) ∧ (leNat (n+1) e=true -> w5 (h6 l m a) v (λ v'=>c7 (f (a.s^^^m)) g (n+1) (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@brec (λ_=>J) (x8 f l m g e n z q d k v r) true
   (@brec (λ_=>J)
    (@brec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @brec (λ_=>J) false
       (st (bitXor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        w5 ⟨s,w.b,w.a,w.c,0,bitXor w.p l,bitXor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v' =>
         @brec (λ_=>J)
          (@brec (λ_=>J) false (c7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@brec (λ_=>J) false (c7 (f s) g n (p7 w.s v') z1) okRm)))))
       (@brec (λ_=>J) okKp true okRm))
      (leNat (Nat.succ n) e))
      (@brec (λ_=>J) false (eqNat (band w.sp0 k) 0) (leNat n e)))
     (eqNat (band w.spN d) d))
    false (eqNat (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[B2] at ha
  rcases ha with rfl|ha
  · have h3:eqNat (Nat.succ a.s) q=false:=B6.2 λ e=>hq (A2 e)
    have h1:(@brec (λ_=>J)
     (@brec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @brec (λ_=>J) false
        (st (bitXor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         w5 ⟨s,a.b,a.a,a.c,0,bitXor a.p l,bitXor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' =>
          @brec (λ_=>J)
           (@brec (λ_=>J) false (c7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@brec (λ_=>J) false (c7 (f s) g n (p7 a.s v') z1) okRm)))))
        (@brec (λ_=>J) okKp true okRm))
       (leNat (Nat.succ n) e))
       (@brec (λ_=>J) false (eqNat (band a.sp0 k) 0) (leNat n e)))
      (eqNat (band a.spN d) d))
     false (eqNat (Nat.succ a.s) q):J)=false:=by revert h;cases x8 f l m g e n z q d k v r<;>simp
    rw[h3] at h1;dsimp only at h1;rw[t] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;simp only[u7] at h1;by_contra hc
      have j:=gm (P2:=λ v'=>@brec (λ_=>J)
       (@brec (λ_=>J) false (c7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) (leNat (Nat.succ n) e))
       true (c7 (f (a.s^^^m)) g n (p7 a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',A8]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
    · intro hkp;have h0:leNat (Nat.succ n) e=true:=hkp;rw[h0] at h1;dsimp only at h1
      have h2:@brec (λ_=>J) true true (@brec (λ_=>J) false (eqNat (band a.sp0 k) 0) (leNat n e))=true:=by cases @brec (λ_=>J) false (eqNat (band a.sp0 k) 0) (leNat n e)<;>rfl
      rw[h2] at h1;simp only[u7] at h1;by_contra hc
      have j:=gm (P2:=λ v'=>@brec (λ_=>J)
       (c7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) true
       (@brec (λ_=>J) false (c7 (f (a.s^^^m)) g n (p7 a.s v') (z - a.c))
        (@brec (λ_=>J) false (eqNat (band a.sp0 k) 0) (leNat n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @brec (λ_=>J) false (c7 (f (a.s^^^m)) g n (p7 a.s v') (z - a.c))
         (@brec (λ_=>J) false (eqNat (band a.sp0 k) 0) (leNat n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
  · refine ih ?_ ha;revert h;cases x8 f l m g e n z q d k v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma jn {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(a1:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(q2:a∈rr)(hp:md f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=h6 l m a∨w∈v:=by
 subst hn;have h2:=hb.min hl hm.2;have q7:=hb.fresh hl hm.2
 have h3:∀ w∈v,w.s≠(h6 l m a).s:=λ w hw e=>q7 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact b5 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,j,q3⟩:=cc (h6 l m a) v h3;have h:=jm hp q2 hq;rw[q3] at h;have q8:r0.length=v.length+1:=by rw[j.length_eq];simp
 have q5:(r0.map W.s).Nodup:=by refine(j.map W.s).nodup_iff.2 ?_;simp only[B5,B9,D0,not_exists,not_and];exact⟨λ w hw=>h3 w hw,hs.rep.1⟩
 have q6:a∈r0:=j.symm.subset (by simp[ha]);have h1:∀ w∈r0,w=h6 l m a∨w∈v:=λ w hw=>by simpa using j.subset hw
 by_cases q1:a.s∈S'
 · have d:=kw X hs hm hk hb hl ha (ka:=true) (by simp[q1]) j;have hc:=d.rep.card;have h4:leNat (v.length+1) e=true:=C1 (by omega);rw[h4] at h
   have h:c7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[A8]
    cases c7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,q8 ▸ f7 X (λ h=>rfl) d h2 hk h,d,h1⟩
 · have h0:(a :: r0.filter (λ w=>!(eqNat w.s a.s||eqNat w.s a.s))).Perm (h6 l m a :: v):=by
    rw[ay];exact(d9 q5 q6).trans j
   have d:=kw X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h0;simp only[B1,Nat.sub_zero] at d;have hc:=d.rep.card;have q4:=h0.length_eq;simp only[G2] at q4;have h4:leNat v.length e=true:=C1 (by omega);rw[h4] at h
   have h:c7 (f (a.s^^^m)) g v.length (p7 a.s r0) (z - a.c)=false:=by
    revert h;simp only[A8]
    cases c7 (f (a.s^^^m)) g v.length (p7 a.s r0) (z - a.c)<;>simp
   have h5:v.length=(r0.filter (λ w=>!(eqNat w.s a.s||eqNat w.s a.s))).length:=by omega
   exact⟨_,_,h5 ▸ f7 X (z7 _ q5) d h2 hk h,d,λ w hw=>h1 w (E6 hw)⟩
lemma s6 {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q7:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:ci (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=h6 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,j⟩:=jn X hs hm hk hn q7 hb hl ha hq ha hp;exact⟨z',r,tm X d hl hf,d,j⟩
 | zero =>
  subst hn;change pg f l m g e v.length z q v=false at hp;unfold pg at hp;rw[cw hs.spok] at hp;have h3:=hb.min hl hm.2;have a1:=hb.fresh hl hm.2
  have h4:∀ w∈v,w.s≠(h6 l m a).s:=λ w hw e=>a1 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact b5 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,h0,h2⟩:=cc (h6 l m a) v h4;have q2:=cy (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨q6,q5⟩:=cx hp ha hq q2;have a2:r0.length=v.length+1:=by rw[h0.length_eq];simp
  have q4:(r0.map W.s).Nodup:=by refine(h0.map W.s).nodup_iff.2 ?_;simp only[B5,B9,D0,not_exists,not_and];exact⟨λ w hw=>h4 w hw,hs.rep.1⟩
  have q8:a∈r0:=h0.symm.subset (by simp[ha]);have j:∀ w∈r0,w=h6 l m a∨w∈v:=λ w hw=>by simpa using h0.subset hw
  by_cases q1:a.s∈S'
  · have d:=kw X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h0;have hc:=d.rep.card;have h:=q5 (C1 (by omega));rw[h2] at h;exact⟨_,_,a2 ▸ f7 X (λ h=>rfl) d h3 hk h,d,j⟩
  · have h1:(a :: r0.filter (λ w=>!(eqNat w.s a.s||eqNat w.s a.s))).Perm (h6 l m a :: v):=by
     rw[ay];exact(d9 q4 q8).trans h0
    have d:=kw X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[B1,Nat.sub_zero] at d;have hc:=d.rep.card;have q3:=h1.length_eq;simp only[G2] at q3;have h:=q6 (C1 (by omega)) (gz (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h2] at h;have h5:v.length=(r0.filter (λ w=>!(eqNat w.s a.s||eqNat w.s a.s))).length:=by omega
    exact⟨_,_,h5 ▸ f7 X (z7 _ q4) d h3 hk h,d,λ w hw=>j w (E6 hw)⟩
end sound
lemma j5 {p:X->J}{d:Y X}(h:p8 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@brec (λ_=>J) (p8 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[B2] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases p8 p r<;>simp
lemma ig {h:X->X->J}{e:Y X}(d:ie h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@brec (λ_=>J) (ie h r) true (p8 (h a) r):J)=false at d;rw[bR] at d;rw[B8];constructor
  · apply j5;revert d;cases p8 (h a) r<;>simp
  · apply ih;revert d;cases ie h r<;>simp
lemma ag {x y:ℕ}(h:x≠y):eqNat x y=false:=B6.2 λ h'=>h (A2 h')
lemma fe {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(k:(d.map X.s).Nodup)(hp:fd q h d=false)(v:a∈d)(t:a.s=q)(z:c∈d)(j:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@brec (λ_=>J) ih (p8 (λ c=>@brec (λ_=>J) (h u c) false (eqNat c.s q)) d) (eqNat u.s q)) ys=false ->
   p8 (λ c=>@brec (λ_=>J) (h a c) false (eqNat c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B5,B9,D0] at hnd';change @brec (λ_=>J) _ _ (eqNat u.s q)=false at hp';simp only[B2] at ha'
   rcases ha' with rfl|ha'
   · rw[t,E8] at hp';exact hp'
   · have n:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',t.trans e.symm⟩;rw[ag n] at hp';exact ih hnd'.2 ha' hp'
 have h2:=j5 (f d k v hp) c z;beta_reduce at h2;rw[bR,ag j,B1] at h2;exact h2
lemma fh {h:X->X->J}{d:Y X}{q j:ℕ}{a c:X}(v:(d.map X.s).Nodup)(hp:fg q j h d=false)(ha:a∈d)(z:a.s=q)(hc:c∈d)(t:c.s=j):h a c=false:=by
 have k:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@brec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@brec (λ_=>J) jh (h u c) (eqNat c.s j)) d) (eqNat u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@brec (λ_=>J) jh (h a c) (eqNat c.s j)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B5,B9,D0] at hnd';change @brec (λ_=>J) _ _ (eqNat u.s q)=false at hp';simp only[B2] at ha'
   rcases ha' with rfl|ha'
   · rw[z,E8] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',z.trans e.symm⟩;rw[ag f] at hp';exact ih hnd'.2 ha' hp'
 have n:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@brec (λ_=>J) jh (h a u) (eqNat u.s j)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B5,B9,D0] at hnd';change @brec (λ_=>J) _ _ (eqNat u.s j)=false at hp';simp only[B2] at hc'
   rcases hc' with rfl|hc'
   · rw[t,E8] at hp';exact hp'
   · have f:u.s≠j:=λ e=>hnd'.1 ⟨c,hc',t.trans e.symm⟩;rw[ag f] at hp';exact ih hnd'.2 hc' hp'
 exact n d v hc (k d v ha hp)
lemma s7 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma er {e:Y X}{a:X}(d:a∈e)(h:a.r0=false):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@brec (λ_=>Y X) (x :: fs e) (fs e) x.r0;simp only[B2] at d
  rcases d with rfl|d
  · rw[h];simp
  · cases x.r0
    · exact D5 _ (ih d)
    · exact ih d
lemma me {h:X->X->J}{f:Y X}(n:ie h f=false){a c:X}(j:a∈f)(k:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=ig n;have:Std.Symm (λ a c:V_meta_123973__k13_aux.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A5 h).forall j k d
lemma jq {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@brec (λ_=>J) (ih (a :: zs)) (@brec (λ_=>J) (@brec (λ_=>J) (ih zs) true (p8 (h a) zs)) true (p8 (h a) r)) a.r0) xs zs=false -> (∀ a∈xs,a.r0=true->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.r0=true∨c.r0=true)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @brec (λ_=>J) _ _ u.r0=false at hp
  cases hu:u.r0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have f:u.r0≠true:=by rw[hu];simp
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[B2] at ha;rcases ha with rfl|ha;exact absurd ha0 f;exact h1 a ha ha0 c (by simp[hc])
   · simp only[B2] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A6 (h1 c hc (hr.resolve_left f) a (by simp))
     · exact A5 (h1 a ha (hr.resolve_right f) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:p8 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases e:p8 (h u) zs with
    | true=>rw[e] at hp;simp at hp
    | false =>
     rw[e] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[B2] at ha;rcases ha with rfl|ha;exact j5 e c hc;exact h1 a ha ha0 c hc
     · simp only[B2] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A5 (j5 d c hc)
       · exact A6 (j5 d a ha)
       · exact h2 a ha c hc hne hr
lemma fb {h:X->X->J}{d:Y X}(k:cm h d=false){a c:X}(f:a∈d)(j:c∈d)(e:a≠c)(n:a.r0=true∨c.r0=true):h a c=false∨h c a=false :=
 (jq d [] k).2 a f c j e n
def rb (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma kp (d:J)(a c:W):(a5 d a c).r=0:=by cases d<;>rfl
lemma dj (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma kh (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (dj v);simpa using this
lemma az {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN,w0.sp1⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN,u.sp1⟩ :: frz v) at d;simp only[B2] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma qm (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma qp {v:Y W}{S:I ℕ}(h:r4 v S):r4 (frz v) S:=by refine⟨?_,?_⟩<;>rw[dj];exact h.1;exact h.2
lemma qq {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=az hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma nm {l:ℕ}{v:Y W}(h:∀ w∈v,bl l w.s):∀ w∈frz v,bl l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=az hw;exact h w0 d
lemma nn {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=az hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN,h0.es1⟩
lemma km {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):k5 v≤ d:=by
 induction v with
 | nil=>simp[k5]
 | cons w v ih =>
  change(@brec (λ_=>ℕ) (k5 v) (@brec (λ_=>ℕ) w.s (k5 v) (leNat w.s (k5 v))) (eqNat w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:eqNat w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A2 hr)
   cases leNat w.s (k5 v)<;>simpa using (by omega:_)
lemma gu {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ k5 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @brec (λ_=>ℕ) (k5 v) (@brec (λ_=>ℕ) u.s (k5 v) (leNat u.s (k5 v))) (eqNat u.r 0);simp only[B2] at d
  rcases d with rfl|d
  · rw[f,E8]
    cases hb:leNat w.s (k5 v)
    · exact le_rfl
    · exact C8 hb
  · have e:=ih d
    cases eqNat u.r 0
    · exact e
    · cases hb:leNat u.s (k5 v)
      · have:k5 v< u.s:=by by_contra hc;rw[C1 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma dp {v:Y W}(h:∀ w∈v,w.r≠0):k5 v=0 :=
 Nat.eq_zero_of_le_zero (km λ w hw hr=>absurd hr (h w hw))
lemma sa {R0 R1:ℕ->ℕ}{m T:ℕ}(h2:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a0 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F1,D2,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have v:a^^^m∉U:=λ h=>j (A5 (A6 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact j (A5 (A5 h))
  have h0:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[F1,D2,F8] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,n⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h1:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[v,C3 nx,C3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
       exact this
    refine A6 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,n⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E5,E0 h1]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h3:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A6 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h3,hl⟩
  have n:Al R1 d0 a b:=h2 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F1,D2,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have v:op d0 a b∉U:=λ h=>j (A5 (A6 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact j (A5 (A5 h))
  have h0:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A6 (by simp))) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[F1,D2,F8] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A5 (.bi hab n h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h1:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[v,C3 nx,C3 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
       exact this
    refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E5,<-ho,E0 h1]
      rw[this];exact hl1
inductive LiveGt (R:ℕ->ℕ) (thr m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:LiveGt R thr m T 0 0 {T}
 | un {k t a:ℕ} {U:Finset ℕ}:LiveGt R thr m T k t (insert (a^^^m) U)->LiveGt R thr m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->((R a=0∨R b=0)∨thr< op d a b) ->
   LiveGt R thr m T k t (insert (op d a b) U)->LiveGt R thr m T (k+1) t (insert a (insert b U))
lemma LiveGt.toZ0 {R:ℕ->ℕ}{d m T k t:ℕ}{S:I ℕ}(h:LiveGt R d m T k t S):Live Z0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (ld _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(j:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A5 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:a0 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A6 (by omega)) (ih (hb.min f h).2)
lemma ql {R:ℕ->ℕ}(hR:RR R)(q2:∀ d a b,(R a=0∨R b=0)->Al R d a b){h4 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h4 m T k t S)(hm:a0 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h4< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[F1,D2,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>j (A5 (A6 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact j (A5 (A5 h))
  have n:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[F1,D2,F8] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h2⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have v:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C3 nx,C3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
       exact this
    refine A6 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h2⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E5,E0 v]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have q1:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,ld _ _ _⟩
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[F1,D2,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>j (A5 (A6 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact j (A5 (A5 h))
  have n:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A6 (by simp))) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[F1,D2,F8] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h1:h4< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A6 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h1,q1,h.toGt hR⟩
    · have h3:op d x y≠op d0 a b:=by
       intro e;have q3:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact q3.fresh hl1.toZ0 (n.mono (r5 G1)) (b5 _ _ (by rw[e];simp))
      rcases lt_or_gt_of_ne h3 with hlt|hgt
      · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
        have v:o∈V:=by
         have:o∈insert x (insert y V):=by rw[<-e1];simp
         simp at this;rcases this with h|h|h
         · exact absurd h.symm nx
         · exact absurd h.symm ny
         · exact h
        have eU:U=insert x (insert y (V.erase o)):=by
         ext z;by_cases hz:z=o
         · subst hz;simp[h0,C3 nx,C3 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
           exact this
        refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A6 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E5,<-ho,E0 v]
          rw[this];exact hl1
      · refine A6 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h1,q1,?_⟩;rw[e1];exact .bi (d:=d) hxy (A6 hgt) (hl1.mono (le_of_lt hgt))
  · have h5:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h2:Al R d0 a b:=q2 _ _ _ h5
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A5 (.bi hab h2 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have v:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h0,C3 nx,C3 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
         exact this
      refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A5 h5) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E5,<-ho,E0 v]
        rw[this];exact hl1
lemma di {R0 R1:ℕ->ℕ}{m T:ℕ}(h0:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h5:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h1,U,rfl,rfl,j⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have v:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F1,D2,F8] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A5 (A6 (by simp[hx]))
 have h2:op f a b∉U:=λ h=>v (A5 (A6 (by simp[h])));have n:R1 (op f a b)=0:=by by_contra h;exact v (A5 (A5 h))
 have h3:a0 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A5 (A6 (by simp))) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A6 (A5 (A5 hx))
  · simp only[F1,D2,F8] at hx
    rcases hx with rfl|hx
    · exact A5 rfl
    · exact A6 (A5 (A6 (by simp[hx])))
  · exact A6 (A6 hx)
 rcases sa h0 hl h3 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A5 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ n);have ny:y≠o:=λ e=>hy (e ▸ n)
   have h4:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h2,C3 nx,C3 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
      exact this
   refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h1 j ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E5,<-ho,E0 h4]
     rw[this];exact hl1
lemma v0 {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨v,V,e1,e2,hal'⟩:=hb;have j:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have n:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[j,C3 nx,C3 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A4,hz,H1,G7,ne_eq,G5,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨v,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A4];grind
 · ext z;simp only[A4];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E5,E0 n]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨qp d.rep,qq d.wok,nm d.good,nn d.spok,b,h1,h2,?_⟩;rw[h3];exact g9 λ j _=>by rw[qm]
lemma nz (F:ℕ->ℕ->ℕ->ℕ->Y W->J)(l m g k t z n o d:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z n o d v y=false) : t7 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v cm=false ∧ ∀ s,t=s+1->ci (pos' s) l (λ q n1 z v=>iw s l (k - s) n1 v (λ o1 tw1 y => bif t7 (F (k - 2) s) (pos' s) m g (k - 1 - s - y) n1 o1 tw1 z v (fd q) then true else sx s (λ s=>ci (pos' s) l (λ q' n2 z v=>iw s l (k - 1 - s) n2 v (λ o2 tw2' y => t7 (F (k - 3) s) (pos' s) m g (k - 2 - s - y) n2 o2 tw2' z v (fg q q'))) m g (k - 1 - s - y) n1 z (q+1) v))) m g (k - s - y) n z 0 (frz v)=false:=by
 change(@brec (λ_=>J) (sx t (λ s=>(λ v'=>ci (pos s) l (λ q n1 z v=>iw s l (k - s) n1 v (λ o1 tw1 y =>
   (@brec (λ_=>J) (sx s (λ s=>ci (pos s) l (λ q' n2 z v=>iw s l (k - 1 - s) n2 v (λ o2 tw2' y =>
    t7 (F (k - 3) s) (pos s) m g (k - 2 - s - y) n2 o2 tw2' z v (fg q q')))
    m g (k - 1 - s - y) n1 z (q+1) v)) true
    (t7 (F (k - 2) s) (pos s) m g (k - 1 - s - y) n1 o1 tw1 z v (fd q)):J))) m g (k - s - y) n z 0 v')
   (frz v))) true
   (t7 (F (k - 1) t) (pos t) m g (k - t - y) n o d z v cm):J)=false at h
 simp only[bR,s7] at h
 cases h1:t7 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v cm with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B1] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[sx] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
lemma NK.sizeB {m T k e t:ℕ}{S S1:I ℕ}{d:J}{a b n y:ℕ}(hn:S.card=n)(h:Min R m T (e+1) t S)(v:e+1≤ k)(hb:Bi R d a b S S1)(f:Live R m T e t S1)(j:y=0∨(y=1∧n+t=k∧NK R m T (e+1) t S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min f h.2).size.1
 rcases j with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 e rfl hb f;omega
lemma NK.sizeU {m T k d t:ℕ}{S S1:I ℕ}{a n y:ℕ}(hn:S.card=n)(f:Min R m T (d+1) (t+1) S)(j:d+1≤ k)(hb:Un m a S S1)(e:Live R m T d t S1)(h:y=0∨(y=1∧n+(t+1)=k∧NK R m T (d+1) (t+1) S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min e f.2).size.1
 rcases h with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 d t rfl rfl hb e;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma pe {h4:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_123973__k13_aux.X->V_meta_123973__k13_aux.X->J)->Y V_meta_123973__k13_aux.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:h4< op d' x y)(h5:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w6 d l (d6 d l v) (f6 d v)) -> h (w6 d l (d6 d l v) (f6 d v) a) (w6 d l (d6 d l v) (f6 d v) c)=false∨h (w6 d l (d6 d l v) (f6 d v) c) (w6 d l (d6 d l v) (f6 d v) a)=false)(hp:gy h4 f d m g e n (d6 d l v) (f6 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[pf _ _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h5 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=n8 X hs hm hk hd hn j hb hl ha hc (λ_=>by rw[q9];exact h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,q9],by rw[e,kp]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=n8 X hs hm hk hd hn j hb.symm hl hc ha (λ_=>by rw[q9,g5];exact h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,q9,g5],by rw[e,kp]⟩) id⟩
lemma bc {f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_123973__k13_aux.X->V_meta_123973__k13_aux.X->J)->Y V_meta_123973__k13_aux.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h4:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w6 d l (d6 d l v) (f6 d v)) -> h (w6 d l (d6 d l v) (f6 d v) a) (w6 d l (d6 d l v) (f6 d v) c)=false∨h (w6 d l (d6 d l v) (f6 d v) c) (w6 d l (d6 d l v) (f6 d v) a)=false)(hp:t7 f d m g e n (d6 d l v) (f6 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[qr _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h4 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=n8 X hs hm hk hd hn j hb hl ha hc (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,q9],by rw[e,kp]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=n8 X hs hm hk hd hn j hb.symm hl hc ha (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,q9,g5],by rw[e,kp]⟩) id⟩
lemma gx {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t v.length z v=false->StOk P T l k t z v S->rb R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(b1:rb R v)(hlen:2≤ v.length)(h:mv F l m g k t z v.length (d6 (pos' t) l v) (f6 (pos' t) v) v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=nz F l m g k t z v.length (d6 (pos' t) l v) (f6 (pos' t) v) v y h;have q5:=hs.rep.card
 have a3:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},rb R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->rb R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A5 h
  · exact hv w h
 have a4:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},rb R' v->(∀ w∈r,w=h6 l m a∨w∈v)->rb R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A5 (by rw[h];rfl)
  · exact hv w h
 have q8:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,c1,h0⟩:=bc X hs hm (by omega) rfl rfl (NK.sizeB q5 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine fb hp (C4 ha) (C4 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_123973__k13_aux.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
   · by_contra hc';push Not at hc';obtain⟨_,U,_,_,b0⟩:=hb;have g1:a.r≠0:=λ e=>hc'.1 (by change eqNat a.r 0=true;rw[e];rfl);have g2:c.r≠0:=λ e=>hc'.2 (by change eqNat c.r 0=true;rw[e];rfl);have h1:a.r=R a.s:=(b1 a ha).resolve_left g1;have h2:c.r=R c.s:=(b1 c hc).resolve_left g2;rw[<-hax,<-hcy] at b0
     exact hR _ _ _ (by rw[<-h1];exact g1) (by rw[<-h2];exact g2) b0) hA
  exact hF hR _ _ _ _ _ hf c1 (a3 b1 h0) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have x1:RR R1:=by
  intro d' x y hx hy b0;have hx':x∈S:=by by_contra h';simp[R1,h'] at hx
  have c2:y∈S:=by by_contra h';simp[R1,h'] at hy
  simp only[Al,R1,if_pos hx',if_pos c2] at b0
  cases d'<;>simp at b0
 have h5:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
 have b2:rb R1 (frz v):=by intro w hw;right;obtain⟨w0,hw0,rfl⟩:=az hw;have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩;simp[R1,hws]
 rcases ji k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q8 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q6:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q6 hm.2 (b5 _ _ (by simpa using h))
   have x2:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (b5 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have q4:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A6 (A5 q4)
    · have a2:=hu.sub.2 hx;simp only[A4] at a2
      rcases a2 with rfl|a2
      · exact A5 rfl
      · exact A6 (A5 a2)
    · exact A6 (A6 hx)
   have v1:R1 (a^^^m)=0∨R1 c=0:=A5 (by simp[R1,h4])
   rcases di h5 v1 hb hl x2 with hl'|⟨k1,d',x,y,S1',hk1,hx,c2,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨u3,U,e1,e2,_⟩:=hb;exact⟨u3,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have c0:=hs.frz;obtain⟨wa,w1,rfl⟩:=c0.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q7⟩:=s6 X (k:=k+1) c0 hm (by omega) (kh v).symm (NK.sizeU q5 hm hk hu q6 hy) hu q6 w1 (by omega) h2;have q1:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q6 hm.2).2⟩;obtain⟨y1,u2,w2⟩:=l6 X n q1 (by omega);have h3:=(u2 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[K1] at hf2
     obtain⟨z',r,hf,c1,h0⟩:=bc X n q1 (by omega) rfl rfl (NK.sizeB n.rep.card q1 (by omega) f hl' w2) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (fe (by rw[List.map_map];simpa[Function.comp_def,w6] using n.rep.1) hp (C4 ha) hax (C4 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF x1 _ _ _ _ _ hf c1 (a3 (a4 b2 q7) h0) k0 (by simpa using hk) (f.min hl' q1.2)
   · have q4:x∈S:=by by_contra h';simp[R1,h'] at hx
     have f0:y∈S:=by by_contra h';simp[R1,h'] at c2
     obtain⟨S',u4,v2⟩:=v0 hu h4 (λ e=>h4 (e ▸ q4)) (λ e=>h4 (e ▸ f0)) f hl1';exact q8 (by omega) u4 v2
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q6:=hb.live hl;have b3:=hu'.live q6;have h4:a^^^m∉S:=λ h=>hu.fresh b3 hm.2 (b5 _ _ (by simpa using h));have u1:a'^^^m∉S1:=λ h=>hu'.fresh q6 (hu.min b3 hm.2).2 (b5 _ _ (by simpa using h))
   have f2:a'^^^m∉S:=by
    intro h0
    have v4:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,z3⟩:=hu;rw[eS,A4] at h0
    rcases h0 with h1|h1
    · exact v4 h1
    · exact u1 (by rw[z3];simp[h1])
   have z0:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (b5 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A4] at h1
       rcases h1 with rfl|h1
       · exact A5 rfl
       · exact A6 (b5 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have q4:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A6 (A6 (A5 q4))
    · have q3:=hu'.sub.2 hx;simp only[A4] at q3
      rcases q3 with rfl|q3
      · exact A5 rfl
      · have q2:=hu.sub.2 q3;simp only[A4] at q2
        rcases q2 with rfl|q2
        · exact A6 (A5 rfl)
        · exact A6 (A6 (A5 q2))
    · exact A6 (A6 (A6 hx))
   have v1:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A5 (by simp[R1,h4])
   rcases di h5 v1 hb hl z0 with hl'|⟨k1,d',x,y,S2',hk1,hx,c2,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨u3,U,e1,e2,_⟩:=hb;exact⟨u3,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have c0:=hs.frz;obtain⟨wa,w1,rfl⟩:=c0.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q7⟩:=s6 X (k:=k+2) c0 hm (by omega) (kh v).symm (NK.sizeU q5 hm hk hu b3 hy) hu b3 w1 (by omega) h2;have q1:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min b3 hm.2).2⟩;obtain⟨y1,u2,w2⟩:=l6 X n q1 (by omega);have h3:=(u2 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,c3,a1,v3⟩:=s6 X (k:=k+1) n q1 (by omega) rfl (NK.sizeU n.rep.card q1 (by omega) hu' (f.live hl') w2) hu' (f.live hl') hwa' (by omega) h3;have c4:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') q1.2).2⟩;obtain⟨y2,hF3,hy2⟩:=l6 X a1 c4 (by omega);have c3:=(hF3 _).symm.trans c3;beta_reduce at c3
     obtain⟨z',r,hf,c1,h0⟩:=bc X a1 c4 (by omega) rfl rfl (NK.sizeB a1.rep.card c4 (by omega) f hl' hy2) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (fh (by rw[List.map_map];simpa[Function.comp_def,w6] using a1.rep.1) hp (C4 ha) hax (C4 hc) hcy)) c3
     exact hF x1 _ _ _ _ _ hf c1 (a3 (a4 (a4 b2 q7) v3) h0) k0 (by simpa using hk) (f.min hl' c4.2)
   · have q4:x∈S:=by by_contra h';simp[R1,h'] at hx
     have f0:y∈S:=by by_contra h';simp[R1,h'] at c2
     obtain⟨S1',hb1',hl1'⟩:=v0 hu' u1 (λ e=>f2 (e ▸ q4)) (λ e=>f2 (e ▸ f0)) hb2 hl2';obtain⟨S',u4,v2⟩:=v0 hu h4 (λ e=>h4 (e ▸ q4)) (λ e=>h4 (e ▸ f0)) hb1' hl1';exact q8 (by omega) u4 v2
theorem jk : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),gq l m g fuel k t v.length z v=false->StOk P T l k t z v S->rb R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change f8 (pos t) l (k+1 - t) v.length v=false at h;rw[s7,e7 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@brec (λ_=>J) (iw t l (k+1 - t) v.length v (λ o tw2 y=>mv (gq l m g fuel) l m g k t z v.length o tw2 v y)) (f8 (pos t) l (k+1 - t) v.length v) (leNat v.length 1):J)=false at h;rw[bR,s7] at h
  cases h0:leNat v.length 1 with
  | true=>rw[h0,A8,e7 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[C1 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=l6 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact gx X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma Live.W {m T k t:ℕ}{S:I ℕ}{Q:Set ℕ}(e:Live R m T k t S)(d:(S:Set ℕ)⊆Q):Sol Z0 m T k Q:=e.sol.mono le_rfl d
lemma Min.Z {m T k t:ℕ}{S:I ℕ}(h:Min R m T k t S):Min Z0 m T k t S:=⟨h.1.rel λ d a b _=>ld d a b,h.2⟩
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>ld d a b) (hl.rel λ d a b _=>ld d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>ld d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma dt {R:ℕ->ℕ}(hR:RR R)(q6:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (k5 v) m T n t S->a0 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(q4:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (k5 v) m T n t S)(h0:a0 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (gq l m g K) l m g k t z v.length (d6 (pos' t) l v) (f6 (pos' t) v) v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->k5 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t r.length z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have q5:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (r5 G1)⟩
 rcases ql hR q6 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact gx X hR (λ hR'=>jk X K hR') hs (λ w hw=>A6 (h3 w hw)) q4 h2 n hk ⟨hlR,q5.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q8,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have q7:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A4] at e
    rcases e with rfl|e
    · exact A5 (A5 hne)
    · exact A5 (A6 e)
   have h5:k5 r≤ op d a b:=km λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have a1:w.s≤ k5 v:=gu hwv hr0;omega
   refine hF _ _ _ _ _ hf q8 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,q7]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A5 (A6 hb.sub.1)) (A5 (A6 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A6 (A5 (A5 hx))
     · have e:=hb.sub.2.2 hx;simp only[A4] at e
       rcases e with rfl|e
       · exact A5 rfl
       · exact A6 (A5 (A6 e))
     · exact A6 (A6 hx)
lemma or_false' {a b:J}(h:(@brec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem gr {R:ℕ->ℕ}(hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), dn l m g K fuel k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (k5 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change f8 (pos t) l (k+1 - t) v.length v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (r5 G1)⟩;rw[s7,e7 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@brec (λ_=>J) (iw t l (k+1 - t) v.length v (λ o tw2 y=>@brec (λ_=>J) (mv (gq l m g K) l m g k t z v.length o tw2 v y) true
    (gy (k5 v) (dn l m g K fuel (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v pu))) (f8 (pos t) l (k+1 - t) v.length v) (leNat v.length 1):J)=false at h
  rw[bR,s7] at h
  cases h0:leNat v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (r5 G1)⟩;rw[h0,A8,e7 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h1:2≤ v.length:=by by_contra hc;rw[C1 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (r5 G1)⟩;obtain⟨y,h3,h2⟩:=l6 X hs f hk;have hy:=(h3 _).symm.trans h;beta_reduce at hy;obtain⟨q2,q3⟩:=or_false' X hy;refine dt X hR h4 ih hs hcod h1 hk hl hmW h2 q3 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact pe X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h2) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h5:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have q1:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact me hp (er (C4 hwa) (ag h5)) (er (C4 hwc) (ag q1)) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_123973__k13_aux.X.s e))) q2
end sound
def rawP : List ℕ:=[0xffff7fff80601806018060180601806018060180601806018000000000e000700038001c000e000700038001c000e000000000000000000000000000000003feffbfe00001f,0x3fffdfffe000000000180601806018060180601806018060180601806000000000700038001c000e000700038001c000e000700000000000000000000000000ffbfeff800000000003e0,0x7fff8000000000000000002008020080200802008020080200802008020080000000078003c001e000f00078003c001e000f000780000000000000000ffbfeffbfe000000000000000007c00,0x1fffeffff0000000000000000000000c0300c0300c0300c0300c0300c0300c0300c030000000038001c000e000700038001c000e0007000380000000003feffbfe00000000000000000000000000f8000,0x7fffbfffc00000000000000000000000000000300c0300c0300c0300c0300c0300c0300c0300c00000001c000e000700038001c000e000700038001c000ffbfeff800000000000000000000000000000001f00000,0x1fffe00000000008020080200802008020080200802008020080200000004882244112208910448822441122089104488200000ff800003fe00000003fe0000000000003fe108421,0x3fffc00000000000000000000000000000100401004010040100401004010040100401004000000001114088a0445022281114088a04450222811140000000000ff80000000ff80000000ff800ff800210842,0xffff000000000000000007fff8421084210842108421084210842108421084210800000082204110208810440822041102088104408220003fe0000000000003fe00000003fe0000000000421084,0x7fff80001fffe0000000000000000000000000280a0280a0280a0280a0280a0280a0280a0280a0000000004480224011200890044802240112008900448000000000000000ff80000000ff800003fe00000842108,0x7fffbfffc0000ffff00000340d0340d0340d0340d0340d0340d0340d0340d000000120009000480024001200090004800240012000ff800003fe000000000000000000000000000001084210]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def t8 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def ss : List (ℕ × ℕ):=[]
def qv : List ℕ:=t8 ss
def vc : ℕ:=2 ^ 25 - 1
def tc : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x1fffeffff7fffbfffdfffeffff7fffbfffdfffeffbfeffbfeffbfeffbfeffbfeffbfeffbfeffbff59bdcb
def KL : List ℕ:=[0xe000700038001c000e00070003bfffdfffe01806018060180601806018060180601bfeffbfe00001f,0x700038001c000e00070ffff7fff800e000700601806018060180601806018ffbfeff818060180003e0,0x78003c001e000f01fffe03c001e000f000780080200802008020ffbfeffbfe080200802008020007c00,0x38001c007fffbfffc38001c000e00070003800300c0303feffbfe300c0300c0300c0300c0300c00f8000,0x1fffeffff700038001c000e000700038001c000ffbfeffb00c0300c0300c0300c0300c0300c0301f00000,0x48822441122089104488224417fff89104488202008ff808023fe02008023fe0200802008023fe108421,0x1114ffff0445022281114088a04450222811144010040100ff90040100ff90040100ff900ff900210842,0x8220411020883fffc82204110208810441fffe10bfe108421084210bfe1084210bfe1084210842421084,0x1fffe02247fff80890044802240112008900448a0280a0280a0280ffa80a0280ffa80a03fea0280842108,0x120009000480024001fffeffff48003fffd2000ff8340d3fe0d0340d0340d0340d0340d0340d035084210]
def um : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>bor (@brec (λ_=>ℕ) 0 k (eqNat (band Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=um KL Z
def lz (Z:ℕ):ℕ:=band AA (bitXor (kz Z) tc)
def fz (Z:ℕ):ℕ:=band vc (bitXor (kz Z) tc)
def mz (Z:ℕ):ℕ:=bor (bor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=band TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ta : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tg : TG< 2 ^ NN:=by decide +kernel
lemma an (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A3,A9] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) ta;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,D1,Nat.shiftLeft_eq,E3];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A3,hT,m1];rfl
 · simp only[tz,nl,A3];rw[K3 (lt_of_lt_of_le tg (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def bf (w o:ℕ)(s:ℕ × ℕ):Bool := eqNat ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||eqNat ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pv : qv.all (λ w=>iq.all (bf w 0)&&ir.all (bf w NN))=true:=by decide +kernel
lemma cp {w o:ℕ}{s:ℕ × ℕ}(h:bf w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[J1,C9,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[bf,E3,G8] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma dx {w:ℕ}(d:w∈qv)(Z:ℕ):bl (lz Z) (w&&&mz Z):=by
 have h:=C6.1 pv w d;simp only[A9,C6] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=cp (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A3,A3,this,(an Z i h1).1.1,(an Z j h2).1.1]
 · have:=cp (h.2 s hs) a1 a2 a3 a4;rw[A3,A3,this,(an Z i h1).1.2.1,(an Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma kr (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma pt (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[kr,ih,pk,pk,G2,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma ps {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[kr,H5 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases G9 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K3 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G2,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma ks {L:Y ℕ}(h:∀ d∈L,d≤ 1):cd L.length (pL L):=λ i hi=>by
 have:=(ps h i).1 hi;exact⟨this.1,this.2.1⟩
def ah (b:Bool):ℕ:=bif b then 1 else 0
def qd (l:ℕ)(P:List ℕ)(s:ℕ):W:=nv l s (pL (P.map λ n=>ah (eqNat (band s n) 0))) (pL (P.map λ n=>ah (eqNat (band s n) n))) (bor (pL (P.map λ n=>ah (eqNat (band s n) 0))) (pL (P.map λ n=>ah (eqNat (band s n) n)))) 3
lemma gw (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (qd l P s):=ly l _ _ _ _ _
lemma nw (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (qd l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>ah (f n)),d≤ 1:=by intro f d hd;simp only[D0] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[ah]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>ah (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((ps (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[ah,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=ks (e λ n=>eqNat (band s n) 0);rwa[F6] at this
 · have:=ks (e λ n=>eqNat (band s n) n);rwa[F6] at this
 · exact A2 (bt (λ n=>eqNat (band s n) 0) j hj h)
 · exact A2 (bt (λ n=>eqNat (band s n) n) j hj h)
noncomputable section
def ar (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@brec (λ_=>List W) (w :: ih) (@brec (λ_=>List W) (o :: w :: t) (w :: t) (eqNat o.s w.s)) (leNat w.s o.s)) v
def fu (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@brec (λ_=>List W) (@brec (λ_=>List W) (ar (qd l P (band w m)) ih) ih (eqNat (band w m) m)) ih (eqNat (band w m) 0)) L
def ul (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r)) v
def bm (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@brec (λ_=>Bool) false (h []) (eqNat c l)) (λ w t ih c h=>@brec (λ_=>Bool) (@brec (λ_=>Bool) false (ih c h) (eqNat (bor c (cov d l t)) l)) true (st (bor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def it (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=592
def hb (H x:ℕ):Bool:=eqNat (band (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def z4 (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@brec (λ_=>Bool) ih true (p8 (λ x=>@brec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def mj (l m g K H ph k t n z:ℕ)(v:List W):Bool := @brec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @brec (λ_=>Bool) (@brec (λ_=>Bool) false (mv (gq l m g K) l m g k t z n o tw2 v y) (eqNat ph 1)) true (t7 (dn l m g K K (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>z4 H h (fs xs))))) true (leNat n 1)
def nq (p:ℕ)(v:List W):Bool:=@brec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@brec (λ_=>Bool) ih true (eqNat w.s p)) v) true (eqNat p 0)
def jv (l m g B K t p H ph:ℕ)(v:List W):Bool := @brec (λ_=>Bool) false ((λ n=>@brec (λ_=>Bool) false (c7 (λ n z r=>mj l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (it v))) (leNat n (Nat.sub (Nat.succ K) t))) (sg v)) (nq p v)
end
lemma nj (v:Y W):∀ h,ul v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ul v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r))=_;simp only[u7];rw[ih]
lemma w7 {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->bm d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have n:=List.sublist_nil.1 hr;subst n
  have j:eqNat c l=true:=by
   rw[G8];apply A7;intro i
   cases e:l.testBit i with
   | false =>
    cases k:c.testBit i with
    | false=>rfl
    | true=>rw[hcl i k] at e;simp at e
   | true =>
    rcases hcov i e with h1|h1
    · exact h1
    · simp[cov] at h1
  change(@brec (λ_=>J) false (h []) (eqNat c l):J)=false at hh;rw[j] at hh;exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change(@brec (λ_=>J) (@brec (λ_=>J) false (bm d l v c h) (eqNat (bor c (cov d l v)) l)) true
   (st (bor c (sp d l w.s)) λ c=>bm d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,u7] at hh
  cases h1:bm d l v (bor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B1] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(h9 _ _ _ _).1 hi;rw[b4,A9] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:eqNat (bor c (cov d l v)) l=true:=by
     rw[G8];apply A7;intro i;rw[no,D1]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[D6,E3] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(h9 _ _ _ _).1 h;rw[(h9 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,A8] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=bor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,D1,E3] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[b4,A9] at h;exact h.1
    · intro i hi;rw[no,D1,E3]
      rcases hcov i hi with h|h
      · exact A5 (A5 h)
      · change(bor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,D1,E3] at h
        rcases h with h|h
        · exact A5 (A6 h)
        · exact A6 h
lemma la (o w:W)(t:Y W):ar o (w :: t)=bif leNat w.s o.s then (bif eqNat o.s w.s then w :: t else o :: w :: t) else w :: ar o t:=by
 change @brec (λ_=>Y W) (w :: ar o t) (@brec (λ_=>Y W) (o :: w :: t) (w :: t) (eqNat o.s w.s)) (leNat w.s o.s)=_
 cases leNat w.s o.s<;>cases eqNat o.s w.s<;>rfl
def uk (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma lc {o:W}{v:Y W}(f:uk v):uk (ar o v)∧(∀ w∈ar o v,w=o∨w∈v) ∧ (∃ w∈ar o v,w.s=o.s)∧∀ w∈v,w∈ar o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[ar],⟨o,by simp[ar],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=B8.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[la]
  cases h1:leNat x.s o.s with
  | true =>
   have j:=C8 h1
   cases h2:eqNat o.s x.s with
   | true=>exact⟨f,λ w hw=>A6 hw,⟨x,by simp,(A2 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have k:o.s≠x.s:=λ e=>by rw[e,E8] at h2;simp at h2
    refine⟨B8.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[B2] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[C1 (by omega)] at h1;simp at h1
   refine⟨B8.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B1,B2] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B1,B2] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A6 (i4 w hw)
lemma fv (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):uk (fu l P m L)∧(∀ w∈fu l P m L,∃ x∈L,w=qd l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈fu l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[fu],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:fu l P m (y :: L)=bif eqNat (band y m) 0 then fu l P m L else bif eqNat (band y m) m then fu l P m L else ar (qd l P (band y m)) (fu l P m L):=by
   change @brec (λ_=>Y W) (@brec (λ_=>Y W) (ar (qd l P (band y m)) (fu l P m L)) (fu l P m L) (eqNat (band y m) m)) (fu l P m L) (eqNat (band y m) 0)=_
   cases eqNat (band y m) 0<;>cases eqNat (band y m) m<;>rfl
  have d:∀ w∈fu l P m L,∃ x∈y :: L,w=qd l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:eqNat (band y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[B2] at hx
   rcases hx with rfl|hx
   · exact absurd (A2 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:eqNat (band y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[B2] at hx
    rcases hx with rfl|hx
    · exact absurd (A2 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=lc (o:=qd l P (band y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[B2] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma ez {H:ℕ}{h:X->X->J}{e:Y X}(d:z4 H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@brec (λ_=>J) (z4 H h r) true
   (p8 (λ x=>@brec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[B8];constructor
  · intro b hbm hi
    have h1:p8 (λ x=>@brec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases p8 (λ x=>@brec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=j5 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,A8] at h2
  · apply ih;revert d;cases z4 H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>eqNat p.2 1)
lemma sd (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change eqNat ((H >>> (x % MM))&&&1) 1=eqNat ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma cr (hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,mj l m g K p.1 p.2 k t v.length z v=false)(hs:StOk P T l k t z v S)(h1:∀ w∈v,w.r=R w.s)(h3:k5 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(q1:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,A9,C6,H7,J3] at hM;obtain⟨q7,p0,q2,a2⟩:=hM
 have un:∀ p∈M,2≤ v.length∧iw t l (k+1 - t) v.length v (λ o tw2 y =>
   @brec (λ_=>J) (@brec (λ_=>J) false (mv (gq l m g K) l m g k t z v.length o tw2 v y) (eqNat p.2 1)) true
   (t7 (dn l m g K K (k - 1) t) (pos' t) m g (k - t - y) v.length o tw2 z v (λ h xs=>z4 p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@brec (λ_=>J) (iw t l (k+1 - t) v.length v (λ o tw2 y =>
   @brec (λ_=>J) (@brec (λ_=>J) false (mv (gq l m g K) l m g k t z v.length o tw2 v y) (eqNat p.2 1)) true
   (t7 (dn l m g K K (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v (λ h xs=>z4 p.1 h (fs xs))))) true (leNat v.length 1):J)=false at h
  rw[bR,s7] at h
  cases h0:leNat v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[C1 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,q1.mono (r5 G1)⟩;obtain⟨y,q6,q4⟩:=l6 X hs n hk;have q5:=λ p hp=>(q6 _).symm.trans (un p hp).2;have h5:LiveGt R (k5 v) m T k' t S:=by rw[h3];exact hl.toGt0 n.2
 refine dt X hR h4 (K:=K) (f:=dn l m g K K) (gr X hR h4 (K:=K) K) hs h1 (un p0 q2).1 hk h5 q1 q4 ?_ ?_
 · have:=(or_false' X (q5 p0 q2)).2;rw[bR,a2,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h2:=hs.rep.card;obtain⟨p,a3,q3⟩:=q7 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-sd] at q3
   exact bc X hs n (by omega) rfl rfl (NK.sizeB h2 n hk hbi hl1 q4) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q8:wa.r≠0:=by rw[h1 wa hwa,hax];exact ha
    have a1:wc.r≠0:=by rw[h1 wc hwc,hcy];exact hb'
    have a4:=ez hp
    have:Std.Symm (λ u w:V_meta_123973__k13_aux.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(a4.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A5 (h e)).forall
     (er (C4 hwa) (ag q8)) (er (C4 hwc) (ag a1))
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_123973__k13_aux.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact q3)) (or_false' X (q5 p a3)).1
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈t8 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d J0)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!eqNat (tz Z) 0&&!eqNat (tz Z) (mz Z)&&Q.all (λ e=>eqNat (band (mz e.1) (mz Z)) (mz e.1) && !eqNat (tz e.1) 0&&!eqNat (tz e.1) (mz e.1))
def qu (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>band (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ul (fu l P m (t8 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => bm (pos t) l v 0 (λ r=>jv l m g B K t p H ph r))) (qu E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma s9 {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,D9];rw[F2 (mz Z),h]
lemma rf {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[D9];rw[F2 (mz Z),h]⟩
lemma kv {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):it v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[it,pk,cnt]
 | cons w v ih =>change w.c+it v=_;rw[ih λ x hx=>d x (by simp[hx]),ak (d w (by simp)),ju];exact g9 λ j _=>by rw[g7]
lemma tp (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[pt,PZ,F6,F6];refine g9 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma mt (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma td (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma rg (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma ki {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):nq p v=true:=by
 unfold nq;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@brec (λ_=>J) ih true (eqNat w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@brec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@brec (λ_=>J) ih true (eqNat w'.s w.s)) v:J) true (eqNat x.s w.s):J)=true;rw[bR];simp only[B2] at hw
     rcases hw with rfl|hw
     · rw[E8];rfl
     · rw[ih hw];cases eqNat x.s w.s<;>rfl
   rw[this];cases eqNat w.s 0<;>rfl
lemma ij {E:Y (ℕ × ℕ)}(f:∀ e∈E,e∈ss){w:ℕ}(d:w∈t8 E):w∈qv:=by
 simp only[qv,t8,C0,D0] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A5 h
 · exact A6 ⟨e,f e he,rfl⟩
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈ss,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,ImpB E t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(c2:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,A9,E1,C6] at hp;obtain⟨⟨u3,u4⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},eqNat x y=false->x≠y:=λ h e=>by rw[e,E8] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,D9,G4]
 have f0:∀ e∈E,e∈ss:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[D7] at he';rw[he'];exact he
 classical
 have c4:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A6 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,c2.mono c4⟩
 have g2:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[D9,G4]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb u3) (nb u4) g2
 have q4:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h5:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A2 a,nb b,nb c⟩
 have c1:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[s9 h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (r5 (rf h3 q4)))
 have v4:=hm.size.2
 rcases hb with ⟨e,he,c0⟩|hb
 · have h3:=h5 e he;obtain⟨q',v2,hs'⟩:=hm.const h3.1 (by rw[s9 h3.1];exact h3.2.1) (by rw[s9 h3.1];exact h3.2.2);exact c1 e he q' (by omega) hs'
 have v1:qu E Z=0∨qu E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A5 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=q4 hx;simp only[t8,C0,B5,List.map_nil,D7] at hw
    rcases hw with hw|rfl
    · exact A5 ⟨w,by simp[t8,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show qu [e] Z∈S from hx) hc.2
 obtain⟨M,f2,a4⟩:=hb;obtain⟨a1,a2,a3⟩:=fv (lz Z) (PZ Q) (mz Z) (t8 E);set v:=(fu (lz Z) (PZ Q) (mz Z) (t8 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (fu (lz Z) (PZ Q) (mz Z) (t8 E)):=E2
 have u2:(v.map W.s).Nodup:=by rw[List.Nodup,D3];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:r4 v S:=by
  refine⟨u2,J2 λ x=>?_⟩;rw[E9,D0];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,B7] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=q4 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,B7];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have q3:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact nw _ _ _
 have b1:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q5:∀ w∈v,bl (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact dx (ij f0 hx) Z
 have q2:(PZ Q).length=Q.length:=by simp[PZ]
 have q1:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[q2] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>an Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=q1 j hj;have h3:=h5 _ e2;rw[e1,s9 h3.1];exact h3
  · rw[pt,F6,q2];refine g9 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have b0:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=q1 j hj;have v2:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact c1 _ e2 q (by omega)
 have c0:=u9 X h4 q3 b0 hm (by omega)
 have c3:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - it v) v S:=by
  have q7:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact gw _ _ _
  refine⟨h4,q3,q5,q7,_,λ j _=>by omega,b0,?_⟩
  rw[kv q3,tp,p6];intro j hj;have:=c0 j hj;omega
 have b2:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[h9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=an Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[b4,hli,s7,hs];rfl⟩
 have v3:=hm.size.1;have u1:=h4.card
 have q8:leNat v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=C1 (by
  change v.length≤ L - 1+1 - t;omega)
 have b3:nq (qu E Z) v=true:=ki (v1.imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,mj (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t v.length (pL (Q.map λ e=>16+(L - 1 - e.2)) - it v) v=false:=by intro p hpM;have h2:=a4 p hpM;simp only[chk,nj,u7] at h2;have h3:=w7 (by simp) h2 v d b2;simp only[jv,bR,kl,b3,q8,A8] at h3;exact f7 X (f:=λ n z r=>mj (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t n z r) (λ h=>rfl) c3 hm (by omega) h3
 have q6:k5 v=0:=dp λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[qd,nv]
 refine cr X (td E Z) (rg E Z) f2 all c3 b1 q6 (by omega) hl ?_;intro q u hu hq hqt hs;rw[mt] at hs;refine c2 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A5 hx
 · exact A5 (q4 hx)
 · exact A6 hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
theorem impB_run {Q:Y (ℕ × ℕ)}{Z u L:ℕ}(v:pOk Z Q=true)(j:L≤ 15)(h:∀ e∈Q,ImpB [] u e.1 e.2)(hb:∀ t≤ u,t< L->(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q Z (L - 1) t p.1 p.2=false) : ImpB [] u Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz Z) (tz Z) q u (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have n:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J0)
 have z:t≤ k:=hl.t_le;exact imp_of_live (A5 rfl) v j (λ e he=>(h e he).mono ht) (by omega) hS hl f (hb t ht (by omega))
noncomputable def okEB (u:ℕ)(Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&leNat e.2 15 && (Q.any (λ x=>leNat e.2 x.2)||(List.range (min (u+1) e.2)).all (λ t=>!chk [] Q e.1 (e.2 - 1) t FF 1))
lemma impB_okE {Q:Y (ℕ × ℕ)}{u:ℕ}{e:ℕ × ℕ}(h:okEB u Q e=true)(d:∀ e'∈Q,ImpB [] u e'.1 e'.2) : ImpB [] u e.1 e.2:=by
 simp only[okEB,A9,E3,J3,C6,H7,E1] at h;refine impB_run h.1.1 (C8 h.1.2) d (λ t ht htL=>?_)
 rcases h.2 with ⟨x,hx,hx2⟩|h2
 · exact A5 ⟨x,hx,C8 hx2⟩
 · refine A6 ⟨[(FF,1)],ffull,λ p hp=>?_⟩;simp only[D7] at hp;subst hp;exact h2 t (by omega)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m:ℕ)
def gv (w:List ℕ)(g:Gate):ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0&&&w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0|||w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0^^^m
 | _,_=>0
def ex (gs:List Gate)(w:List ℕ):List ℕ:=gs.foldl (λ w g=>w++[gv m w g]) w
lemma m7 {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma sc {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>m7 (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[D9,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[t5 (G4 m),rd]
 · simp
lemma ry {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C0,D7] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact sc m hw g
lemma gh (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma sb {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[gh];simp only[D2,H2] at e;simp only at d
 rcases e with rfl|rfl|rfl
 · match l,d with
   | [],_=>simp[gv,e1,hb]
   | [i],_=>simp[gv,e1]
   | [i,j],_=>simp[gv,e1]
 · match l,d with
   | [],_=>simp[gv,e2]
   | [i],_=>simp[gv,e2]
   | [i,j],_=>simp[gv,e2]
 · match l,d with
   | [],_=>simp[gv,e3,hb]
   | [i],_=>simp[gv,e3,hb]
   | [i,j],_=>simp[gv,e3,hb]
lemma rx {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-sb m hb w g (hg g G3)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (D5 _ hx));rw[J5] at this;exact this
def uf : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>uf g.op).length
lemma rl (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (m7 hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (D5 _ hx);have rd:=λ i=>m7 hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>uf g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[C0,D7] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl J0
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[C0,D7] at hx
    rcases hx with hx|rfl
    · exact A6 (hw x hx)
    · exact A5 rfl) (A6 h0) (A6 hm) n hu2 hT
  obtain⟨t,z⟩:=hg g G3;obtain⟨o,l⟩:=g;simp only[D2,H2] at t
  rcases t with rfl|rfl|rfl
  · match l with
    | []=>exact e hm
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (go u k)
  · match l with
    | []=>exact e h0
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (go u k)
  · match l with
    | []=>exact e hm
    | i :: _ =>
     have h1:nN f+1≤ u:=by simpa[nN,C5,uf] using hu
     obtain⟨v,rfl⟩:∃ v,u=v+1:=⟨u - 1,by omega⟩;exact .un (rd i) (go v (by omega))
end circuit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tn : mz 0< 2 ^ (2*NN):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qx : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.finRange 5).any λ i=>(List.finRange 5).any λ j => (rawP.map (λ x=>x.testBit k) == PEqualNP.Represents.oneEach i j) && (TG.testBit k == Nat.testBit 22658507 (5*i.val+j.val)))=true:=by decide +kernel
theorem sk (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ i j:Fin 5,Circuit.eval ⟨gates,o⟩ (PEqualNP.Represents.oneEach i j)=Nat.testBit 22658507 (5*i.val+j.val)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D0] at hx;obtain⟨w,_,rfl⟩:=hx;rw[D9,G4]
 have t:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=ry (mz 0) d;have h:=m7 (S:={x|x&&&mz 0=x}) t (by simp) o;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A3] at e1;rw[<-e1];have v:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A3]
 rw[v]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[G6]
  have f:k< 2*NN:=by
   by_contra hge
   have z:(mz 0).testBit k=false :=K3 (lt_of_lt_of_le tn (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[z] at hk;exact Bool.noConfusion hk
  have hm:=C6.1 qx k (H7.2 f);simp only[hk,J4,Bool.false_or,J3,A9,beq_iff_eq] at hm;obtain⟨i,_,j,_,n,h0⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=PEqualNP.Represents.oneEach i j:=by rw[<-n];simp only[List.map_map,Function.comp_def,A3,hk,G6]
  rw[<-gh,rx (mz 0) hk gates _ hD,e,h0];exact hf i j
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ i j:Fin 5,D.eval (PEqualNP.Represents.oneEach i j)=Nat.testBit 22658507 (5*i.val+j.val)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D0] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A5 ⟨w,by simp[t8,hw],rfl⟩)
  (A6 (Set.mem_insert _ _)) (A6 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from rl ⟨gates,o⟩];exact f) ⟨o,sk gates o d e⟩
theorem ncount_le (D:Circuit):PEqualNP.NotBracket.notCount D≤ D.size :=
 List.length_filter_le _ _

structure gridCut where
  mask : Nat
  minimum : Nat
  bound : ImpB [] 12 mask minimum

def asCut {z k : Nat} (h : ImpB [] 12 z k) : gridCut := ⟨z,k,h⟩
def cutPairs (xs : List gridCut) : List (Nat × Nat) := xs.map fun c => (c.mask,c.minimum)
theorem allCutBounds (xs : List gridCut) : ∀ e ∈ cutPairs xs, ImpB [] 12 e.1 e.2 := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  exact c.bound

def buildCut (z k : Nat) (xs : List gridCut) (ok : okEB 12 (cutPairs xs) (z,k) = true) : gridCut :=
  ⟨z,k,impB_okE (e := (z,k)) (Q := cutPairs xs) ok (allCutBounds xs)⟩
def gateMask0 : Nat := 0xfdeffffffefffffefffd7faefffefffa7ffffeffff7ffffffffbffffffef7fdffffeffedfffffffeeffffffafef5ffffffeafff7fffefaff7ffffffffffffff8fffd7ffefffdfffffeff
def gateMask1 : Nat := (2^80+2^81+2^82+2^143+2^152)
def gateMask2 : Nat := (2^154+2^160+2^179+2^192+2^194)
def gateMask3 : Nat := (2^196+2^225+2^227+2^232+2^240)
def gateMask4 : Nat := (2^242+2^268+2^272+2^305+2^308)
def gateMask5 : Nat := (2^320+2^341+2^351+2^356+2^386)
def gateMask6 : Nat := (2^423+2^440+2^463+2^464+2^466)
def gateMask7 : Nat := (2^480+2^496+2^500+2^502+2^511)
def gateMask8 : Nat := (2^513+2^528+2^552+2^580+2^585)
def gateMask9 : Nat := 0x7efdfffefffffbeffffbfffffffeefff7fedffffffffffbffffffffeffff7ffdfffffeffff7efdff7ffdfffafffdfff7fffffeeffff6ffdffffffffbfffffffffeffffeefffffffffffb
def gateMask10 : Nat := 0xfefefffffffffdfcffffffeefffddfffffddfffffffffffffffffffefffffeffdffdfffffefebfffeeeeffffffffffeeffffffedfffffffffefeffffffdfdffeffffffeedffffffddfff
theorem subtableBound {z k : Nat} {Q : List (Nat × Nat)}
    (bounds : ∀ e ∈ Q, ImpB [] 12 e.1 e.2) (checked : okEB 12 Q (z,k) = true) :
    ImpB [] 12 z k := impB_okE checked bounds
def checkedGates (f : Nat → Nat → Bool) (pairs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ pairs, f p.1 p.2 = false
theorem gatesNil (f : Nat → Nat → Bool) : checkedGates f [] := by simp [checkedGates]
theorem gatesAdd {f : Nat → Nat → Bool} {h p : Nat} {xs : List (Nat × Nat)}
    (one : f h p = false) (rest : checkedGates f xs) : checkedGates f ((h,p)::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact one
  · exact rest x hx
theorem certNil : ∀ e ∈ ([] : List (Nat × Nat)), ImpB [] 12 e.1 e.2 := by simp
theorem certCons {z k : Nat} {Q : List (Nat × Nat)} (hz : ImpB [] 12 z k)
    (hq : ∀ e ∈ Q, ImpB [] 12 e.1 e.2) :
    ∀ e ∈ (z,k)::Q, ImpB [] 12 e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hz
  · exact hq e he

def gridN0Cuts : List (Nat × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gridN0CutsValid : ∀ e ∈ gridN0Cuts, ImpB [] 12 e.1 e.2 := certNil

theorem gridN0U : chk [] gridN0Cuts 0 12 0 gateMask0 1 = false := by decide +kernel

theorem gridN0R8x33x48x63x65 : chk [] gridN0Cuts 0 12 0 0x28001000200000100 0 = false := by decide +kernel

theorem gridN0R80x81x82x143x152 : chk [] gridN0Cuts 0 12 0 gateMask1 0 = false := by decide +kernel

theorem gridN0R154x160x179x192x194 : chk [] gridN0Cuts 0 12 0 gateMask2 0 = false := by decide +kernel

theorem gridN0R196x225x227x232x240 : chk [] gridN0Cuts 0 12 0 gateMask3 0 = false := by decide +kernel

theorem gridN0R242x268x272x305x308 : chk [] gridN0Cuts 0 12 0 gateMask4 0 = false := by decide +kernel

theorem gridN0R320x341x351x356x386 : chk [] gridN0Cuts 0 12 0 gateMask5 0 = false := by decide +kernel

theorem gridN0R423x440x463x464x466 : chk [] gridN0Cuts 0 12 0 gateMask6 0 = false := by decide +kernel

theorem gridN0R480x496x500x502x511 : chk [] gridN0Cuts 0 12 0 gateMask7 0 = false := by decide +kernel

theorem gridN0R513x528x552x580x585 : chk [] gridN0Cuts 0 12 0 gateMask8 0 = false := by decide +kernel

def gridN0Cover : List (Nat × Nat) := [(gateMask0,1),(0x28001000200000100,0),(gateMask1,0),(gateMask2,0),(gateMask3,0),(gateMask4,0),(gateMask5,0),(gateMask6,0),(gateMask7,0),(gateMask8,0)]
theorem gridN0CoverComplete : mFull gridN0Cover = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gridN0All : ∀ x ∈ gridN0Cover, chk [] gridN0Cuts 0 12 0 x.1 x.2 = false :=
  (show checkedGates (chk [] gridN0Cuts 0 12 0) gridN0Cover from (gatesAdd gridN0U (gatesAdd gridN0R8x33x48x63x65 (gatesAdd gridN0R80x81x82x143x152 (gatesAdd gridN0R154x160x179x192x194 (gatesAdd gridN0R196x225x227x232x240 (gatesAdd gridN0R242x268x272x305x308 (gatesAdd gridN0R320x341x351x356x386 (gatesAdd gridN0R423x440x463x464x466 (gatesAdd gridN0R480x496x500x502x511 (gatesAdd gridN0R513x528x552x580x585 (gatesNil (chk [] gridN0Cuts 0 12 0)))))))))))))

def cut35 := buildCut 35 7 [] (by decide +kernel)
def cut37 := buildCut 37 7 [] (by decide +kernel)
def cut38 := buildCut 38 8 [] (by decide +kernel)
def cut42 := buildCut 42 7 [] (by decide +kernel)
def cut44 := buildCut 44 7 [] (by decide +kernel)
def cut50 := buildCut 50 7 [] (by decide +kernel)
def cut52 := buildCut 52 7 [] (by decide +kernel)

def cut67 := buildCut 67 7 [] (by decide +kernel)
def cut69 := buildCut 69 7 [] (by decide +kernel)
def cut70 := buildCut 70 7 [] (by decide +kernel)
def cut73 := buildCut 73 7 [] (by decide +kernel)
def cut74 := buildCut 74 7 [] (by decide +kernel)
def cut76 := buildCut 76 7 [] (by decide +kernel)
def cut81 := buildCut 81 7 [] (by decide +kernel)

def cut82 := buildCut 82 7 [] (by decide +kernel)
def cut84 := buildCut 84 8 [] (by decide +kernel)
def cut97 := buildCut 97 7 [] (by decide +kernel)
def cut98 := buildCut 98 8 [] (by decide +kernel)
def cut100 := buildCut 100 8 [] (by decide +kernel)
def cut131 := buildCut 131 7 [] (by decide +kernel)
def cut133 := buildCut 133 7 [] (by decide +kernel)

def cut385 := buildCut 385 7 [] (by decide +kernel)
def cut388 := buildCut 388 7 [] (by decide +kernel)
def cut517 := buildCut 517 7 [] (by decide +kernel)
def cut518 := buildCut 518 7 [] (by decide +kernel)
def cut532 := buildCut 532 7 [] (by decide +kernel)
def cut546 := buildCut 546 7 [] (by decide +kernel)
def cut548 := buildCut 548 7 [] (by decide +kernel)

def cut134 := buildCut 134 7 [] (by decide +kernel)
def cut137 := buildCut 137 7 [] (by decide +kernel)
def cut140 := buildCut 140 7 [] (by decide +kernel)
def cut145 := buildCut 145 7 [] (by decide +kernel)
def cut148 := buildCut 148 7 [] (by decide +kernel)
def cut161 := buildCut 161 7 [] (by decide +kernel)
def cut162 := buildCut 162 7 [] (by decide +kernel)

def cut164 := buildCut 164 7 [] (by decide +kernel)
def cut193 := buildCut 193 7 [] (by decide +kernel)
def cut196 := buildCut 196 7 [] (by decide +kernel)
def cut262 := buildCut 262 7 [] (by decide +kernel)
def cut265 := buildCut 265 7 [] (by decide +kernel)
def cut266 := buildCut 266 7 [] (by decide +kernel)
def cut268 := buildCut 268 7 [] (by decide +kernel)

def cut3 := buildCut 3 8 [cut35,cut67,cut131] (by decide +kernel)
def cut5 := buildCut 5 8 [cut37,cut69,cut133,cut517] (by decide +kernel)
def cut6 := buildCut 6 9 [cut38,cut70,cut134,cut262,cut518] (by decide +kernel)

def cut273 := buildCut 273 7 [] (by decide +kernel)
def cut276 := buildCut 276 7 [] (by decide +kernel)
def cut290 := buildCut 290 7 [] (by decide +kernel)
def cut292 := buildCut 292 7 [] (by decide +kernel)
def cut321 := buildCut 321 7 [] (by decide +kernel)
def cut324 := buildCut 324 7 [] (by decide +kernel)
def cut336 := buildCut 336 7 [] (by decide +kernel)

def cut17 := buildCut 17 8 [cut81,cut145,cut273] (by decide +kernel)
def cut20 := buildCut 20 9 [cut84,cut52,cut148,cut276,cut532] (by decide +kernel)
def cut33 := buildCut 33 8 [cut35,cut37,cut97,cut161] (by decide +kernel)

def cut577 := buildCut 577 7 [] (by decide +kernel)
def cut580 := buildCut 580 7 [] (by decide +kernel)
def cut592 := buildCut 592 7 [] (by decide +kernel)
def cut641 := buildCut 641 7 [] (by decide +kernel)
def cut644 := buildCut 644 7 [] (by decide +kernel)

def cut34 := buildCut 34 9 [cut38,cut98,cut35,cut42,cut50,cut162,cut290,cut546] (by decide +kernel)
def cut36 := buildCut 36 9 [cut38,cut100,cut37,cut44,cut52,cut164,cut292,cut548] (by decide +kernel)
def cut65 := buildCut 65 9 [cut67,cut69,cut73,cut81,cut97,cut193,cut321,cut577] (by decide +kernel)

def cut66 := buildCut 66 9 [cut98,cut67,cut70,cut74,cut82] (by decide +kernel)
def cut68 := buildCut 68 9 [cut84,cut100,cut69,cut70,cut76,cut196,cut324,cut580] (by decide +kernel)
def cut72 := buildCut 72 9 [cut73,cut74,cut76] (by decide +kernel)

def cut132 := buildCut 132 9 [cut133,cut134,cut140,cut148,cut164,cut196,cut388,cut644] (by decide +kernel)
def cut257 := buildCut 257 8 [cut265,cut273,cut321,cut385] (by decide +kernel)
def cut258 := buildCut 258 8 [cut262,cut266,cut290] (by decide +kernel)

def cut9 := buildCut 9 8 [cut73,cut137,cut265] (by decide +kernel)
def cut10 := buildCut 10 8 [cut42,cut74,cut266] (by decide +kernel)
def cut12 := buildCut 12 8 [cut44,cut76,cut140,cut268] (by decide +kernel)

def cut260 := buildCut 260 8 [cut262,cut268,cut276,cut292,cut324,cut388] (by decide +kernel)
def cut264 := buildCut 264 9 [cut265,cut266,cut268] (by decide +kernel)
def cut272 := buildCut 272 8 [cut273,cut276,cut336] (by decide +kernel)

def cut516 := buildCut 516 8 [cut517,cut518,cut532,cut548,cut580,cut644] (by decide +kernel)
def cut576 := buildCut 576 8 [cut577,cut580,cut592] (by decide +kernel)

def cut4 := buildCut 4 10 [cut6,cut20,cut36,cut68,cut132,cut5,cut12,cut260,cut516] (by decide +kernel)

def cut80 := buildCut 80 9 [cut84,cut81,cut82,cut336,cut592] (by decide +kernel)
def cut129 := buildCut 129 9 [cut131,cut133,cut137,cut145,cut161,cut193,cut385,cut641] (by decide +kernel)
def cut130 := buildCut 130 8 [cut131,cut134,cut162] (by decide +kernel)

def cut320 := buildCut 320 8 [cut321,cut324,cut336] (by decide +kernel)
def cut513 := buildCut 513 8 [cut517,cut577,cut641] (by decide +kernel)
def cut514 := buildCut 514 8 [cut518,cut546] (by decide +kernel)

def cut64 := buildCut 64 10 [cut65,cut66,cut68,cut72,cut80,cut320,cut576] (by decide +kernel)

def cut1 := buildCut 1 10 [cut65,cut129,cut3,cut5,cut9,cut17,cut33,cut257,cut513] (by decide +kernel)

def cut2 := buildCut 2 10 [cut6,cut34,cut66,cut3,cut10,cut130,cut258,cut514] (by decide +kernel)

def cut16 := buildCut 16 10 [cut20,cut80,cut17,cut272,cut50] (by decide +kernel)

def cut256 := buildCut 256 10 [cut264,cut257,cut258,cut260,cut272,cut320] (by decide +kernel)

def cut512 := buildCut 512 9 [cut513,cut514,cut516,cut576] (by decide +kernel)

def row3n1Cuts : List (Nat × Nat) := [(6,9),(20,9),(36,9),(68,9),(132,9),(38,8),(84,8),(100,8),(5,8),(12,8),(260,8),(516,8),(37,7),(44,7),(52,7),(69,7),(70,7),(76,7),(133,7),(134,7),(140,7),(148,7),(164,7),(196,7),(262,7),(268,7),(276,7),(292,7),(324,7),(388,7),(517,7),(518,7),(532,7),(548,7),(580,7),(644,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem row3n1CutsValid : ∀ e ∈ row3n1Cuts, ImpB [] 12 e.1 e.2 := (allCutBounds [cut6,cut20,cut36,cut68,cut132,cut38,cut84,cut100,cut5,cut12,cut260,cut516,cut37,cut44,cut52,cut69,cut70,cut76,cut133,cut134,cut140,cut148,cut164,cut196,cut262,cut268,cut276,cut292,cut324,cut388,cut517,cut518,cut532,cut548,cut580,cut644])

theorem row3n0Easy : chk [] row3n1Cuts 4 10 0 FF 1 = false := by decide +kernel

theorem row3n1U : chk [] row3n1Cuts 4 10 1 gateMask9 1 = false := by decide +kernel

theorem row3n1R2 : chk [] row3n1Cuts 4 10 1 0x4 0 = false := by decide +kernel

theorem row3n1R48 : chk [] row3n1Cuts 4 10 1 (2^48) 0 = false := by decide +kernel

theorem row3n1R52 : chk [] row3n1Cuts 4 10 1 (2^52) 0 = false := by decide +kernel

theorem row3n1R72 : chk [] row3n1Cuts 4 10 1 (2^72) 0 = false := by decide +kernel

theorem row3n1R114 : chk [] row3n1Cuts 4 10 1 (2^114) 0 = false := by decide +kernel

theorem row3n1R149 : chk [] row3n1Cuts 4 10 1 (2^149) 0 = false := by decide +kernel

theorem row3n1R160 : chk [] row3n1Cuts 4 10 1 (2^160) 0 = false := by decide +kernel

theorem row3n1R163 : chk [] row3n1Cuts 4 10 1 (2^163) 0 = false := by decide +kernel

theorem row3n1R180 : chk [] row3n1Cuts 4 10 1 (2^180) 0 = false := by decide +kernel

theorem row3n1R184 : chk [] row3n1Cuts 4 10 1 (2^184) 0 = false := by decide +kernel

theorem row3n1R211 : chk [] row3n1Cuts 4 10 1 (2^211) 0 = false := by decide +kernel

theorem row3n1R225 : chk [] row3n1Cuts 4 10 1 (2^225) 0 = false := by decide +kernel

theorem row3n1R240 : chk [] row3n1Cuts 4 10 1 (2^240) 0 = false := by decide +kernel

theorem row3n1R242 : chk [] row3n1Cuts 4 10 1 (2^242) 0 = false := by decide +kernel

theorem row3n1R257 : chk [] row3n1Cuts 4 10 1 (2^257) 0 = false := by decide +kernel

theorem row3n1R271 : chk [] row3n1Cuts 4 10 1 (2^271) 0 = false := by decide +kernel

theorem row3n1R281 : chk [] row3n1Cuts 4 10 1 (2^281) 0 = false := by decide +kernel

theorem row3n1R288 : chk [] row3n1Cuts 4 10 1 (2^288) 0 = false := by decide +kernel

theorem row3n1R295 : chk [] row3n1Cuts 4 10 1 (2^295) 0 = false := by decide +kernel

theorem row3n1R312 : chk [] row3n1Cuts 4 10 1 (2^312) 0 = false := by decide +kernel

theorem row3n1R337 : chk [] row3n1Cuts 4 10 1 (2^337) 0 = false := by decide +kernel

theorem row3n1R351 : chk [] row3n1Cuts 4 10 1 (2^351) 0 = false := by decide +kernel

theorem row3n1R368 : chk [] row3n1Cuts 4 10 1 (2^368) 0 = false := by decide +kernel

theorem row3n1R406 : chk [] row3n1Cuts 4 10 1 (2^406) 0 = false := by decide +kernel

theorem row3n1R449 : chk [] row3n1Cuts 4 10 1 (2^449) 0 = false := by decide +kernel

theorem row3n1R452 : chk [] row3n1Cuts 4 10 1 (2^452) 0 = false := by decide +kernel

theorem row3n1R463 : chk [] row3n1Cuts 4 10 1 (2^463) 0 = false := by decide +kernel

theorem row3n1R476 : chk [] row3n1Cuts 4 10 1 (2^476) 0 = false := by decide +kernel

theorem row3n1R480 : chk [] row3n1Cuts 4 10 1 (2^480) 0 = false := by decide +kernel

theorem row3n1R514 : chk [] row3n1Cuts 4 10 1 (2^514) 0 = false := by decide +kernel

theorem row3n1R532 : chk [] row3n1Cuts 4 10 1 (2^532) 0 = false := by decide +kernel

theorem row3n1R538 : chk [] row3n1Cuts 4 10 1 (2^538) 0 = false := by decide +kernel

theorem row3n1R560 : chk [] row3n1Cuts 4 10 1 (2^560) 0 = false := by decide +kernel

theorem row3n1R577 : chk [] row3n1Cuts 4 10 1 (2^577) 0 = false := by decide +kernel

theorem row3n1R584 : chk [] row3n1Cuts 4 10 1 (2^584) 0 = false := by decide +kernel

theorem row3n1R591 : chk [] row3n1Cuts 4 10 1 (2^591) 0 = false := by decide +kernel

def row3n1Cover : List (Nat × Nat) := [(gateMask9,1),(0x4,0),((2^48),0),((2^52),0),((2^72),0),((2^114),0),((2^149),0),((2^160),0),((2^163),0),((2^180),0),((2^184),0),((2^211),0),((2^225),0),((2^240),0),((2^242),0),((2^257),0),((2^271),0),((2^281),0),((2^288),0),((2^295),0),((2^312),0),((2^337),0),((2^351),0),((2^368),0),((2^406),0),((2^449),0),((2^452),0),((2^463),0),((2^476),0),((2^480),0),((2^514),0),((2^532),0),((2^538),0),((2^560),0),((2^577),0),((2^584),0),((2^591),0)]
theorem row3n1CoverComplete : mFull row3n1Cover = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem row3n1All : ∀ x ∈ row3n1Cover, chk [] row3n1Cuts 4 10 1 x.1 x.2 = false :=
  (show checkedGates (chk [] row3n1Cuts 4 10 1) row3n1Cover from (gatesAdd row3n1U (gatesAdd row3n1R2 (gatesAdd row3n1R48 (gatesAdd row3n1R52 (gatesAdd row3n1R72 (gatesAdd row3n1R114 (gatesAdd row3n1R149 (gatesAdd row3n1R160 (gatesAdd row3n1R163 (gatesAdd row3n1R180 (gatesAdd row3n1R184 (gatesAdd row3n1R211 (gatesAdd row3n1R225 (gatesAdd row3n1R240 (gatesAdd row3n1R242 (gatesAdd row3n1R257 (gatesAdd row3n1R271 (gatesAdd row3n1R281 (gatesAdd row3n1R288 (gatesAdd row3n1R295 (gatesAdd row3n1R312 (gatesAdd row3n1R337 (gatesAdd row3n1R351 (gatesAdd row3n1R368 (gatesAdd row3n1R406 (gatesAdd row3n1R449 (gatesAdd row3n1R452 (gatesAdd row3n1R463 (gatesAdd row3n1R476 (gatesAdd row3n1R480 (gatesAdd row3n1R514 (gatesAdd row3n1R532 (gatesAdd row3n1R538 (gatesAdd row3n1R560 (gatesAdd row3n1R577 (gatesAdd row3n1R584 (gatesAdd row3n1R591 (gatesNil (chk [] row3n1Cuts 4 10 1))))))))))))))))))))))))))))))))))))))))

def row3n2Cuts : List (Nat × Nat) := [(6,9),(20,9),(36,9),(68,9),(132,9),(38,8),(84,8),(100,8),(5,8),(12,8),(260,8),(516,8),(37,7),(44,7),(52,7),(69,7),(70,7),(76,7),(133,7),(134,7),(140,7),(148,7),(164,7),(196,7),(262,7),(268,7),(276,7),(292,7),(324,7),(388,7),(517,7),(518,7),(532,7),(548,7),(580,7),(644,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem row3n2CutsValid : ∀ e ∈ row3n2Cuts, ImpB [] 12 e.1 e.2 := (allCutBounds [cut6,cut20,cut36,cut68,cut132,cut38,cut84,cut100,cut5,cut12,cut260,cut516,cut37,cut44,cut52,cut69,cut70,cut76,cut133,cut134,cut140,cut148,cut164,cut196,cut262,cut268,cut276,cut292,cut324,cut388,cut517,cut518,cut532,cut548,cut580,cut644])

theorem row3n2U : chk [] row3n2Cuts 4 10 2 gateMask9 1 = false := by decide +kernel

theorem row3n2R2x48 : chk [] row3n2Cuts 4 10 2 (2^2+2^48) 0 = false := by decide +kernel

theorem row3n2R52x72 : chk [] row3n2Cuts 4 10 2 (2^52+2^72) 0 = false := by decide +kernel

theorem row3n2R114x149 : chk [] row3n2Cuts 4 10 2 (2^114+2^149) 0 = false := by decide +kernel

theorem row3n2R160x163 : chk [] row3n2Cuts 4 10 2 (2^160+2^163) 0 = false := by decide +kernel

theorem row3n2R180x184 : chk [] row3n2Cuts 4 10 2 (2^180+2^184) 0 = false := by decide +kernel

theorem row3n2R211x225 : chk [] row3n2Cuts 4 10 2 (2^211+2^225) 0 = false := by decide +kernel

theorem row3n2R240x242 : chk [] row3n2Cuts 4 10 2 (2^240+2^242) 0 = false := by decide +kernel

theorem row3n2R257x271 : chk [] row3n2Cuts 4 10 2 (2^257+2^271) 0 = false := by decide +kernel

theorem row3n2R281x288 : chk [] row3n2Cuts 4 10 2 (2^281+2^288) 0 = false := by decide +kernel

theorem row3n2R295x312 : chk [] row3n2Cuts 4 10 2 (2^295+2^312) 0 = false := by decide +kernel

theorem row3n2R337x351 : chk [] row3n2Cuts 4 10 2 (2^337+2^351) 0 = false := by decide +kernel

theorem row3n2R368x406 : chk [] row3n2Cuts 4 10 2 (2^368+2^406) 0 = false := by decide +kernel

theorem row3n2R449x452 : chk [] row3n2Cuts 4 10 2 (2^449+2^452) 0 = false := by decide +kernel

theorem row3n2R463x476 : chk [] row3n2Cuts 4 10 2 (2^463+2^476) 0 = false := by decide +kernel

theorem row3n2R480x514 : chk [] row3n2Cuts 4 10 2 (2^480+2^514) 0 = false := by decide +kernel

theorem row3n2R532x538 : chk [] row3n2Cuts 4 10 2 (2^532+2^538) 0 = false := by decide +kernel

theorem row3n2R560x577 : chk [] row3n2Cuts 4 10 2 (2^560+2^577) 0 = false := by decide +kernel

theorem row3n2R584x591 : chk [] row3n2Cuts 4 10 2 (2^584+2^591) 0 = false := by decide +kernel

def row3n2Cover : List (Nat × Nat) := [(gateMask9,1),((2^2+2^48),0),((2^52+2^72),0),((2^114+2^149),0),((2^160+2^163),0),((2^180+2^184),0),((2^211+2^225),0),((2^240+2^242),0),((2^257+2^271),0),((2^281+2^288),0),((2^295+2^312),0),((2^337+2^351),0),((2^368+2^406),0),((2^449+2^452),0),((2^463+2^476),0),((2^480+2^514),0),((2^532+2^538),0),((2^560+2^577),0),((2^584+2^591),0)]
theorem row3n2CoverComplete : mFull row3n2Cover = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem row3n2All : ∀ x ∈ row3n2Cover, chk [] row3n2Cuts 4 10 2 x.1 x.2 = false :=
  (show checkedGates (chk [] row3n2Cuts 4 10 2) row3n2Cover from (gatesAdd row3n2U (gatesAdd row3n2R2x48 (gatesAdd row3n2R52x72 (gatesAdd row3n2R114x149 (gatesAdd row3n2R160x163 (gatesAdd row3n2R180x184 (gatesAdd row3n2R211x225 (gatesAdd row3n2R240x242 (gatesAdd row3n2R257x271 (gatesAdd row3n2R281x288 (gatesAdd row3n2R295x312 (gatesAdd row3n2R337x351 (gatesAdd row3n2R368x406 (gatesAdd row3n2R449x452 (gatesAdd row3n2R463x476 (gatesAdd row3n2R480x514 (gatesAdd row3n2R532x538 (gatesAdd row3n2R560x577 (gatesAdd row3n2R584x591 (gatesNil (chk [] row3n2Cuts 4 10 2))))))))))))))))))))))

theorem row3n3Easy : chk [] row3n1Cuts 4 10 3 FF 1 = false := by decide +kernel

theorem row3n4Easy : chk [] row3n1Cuts 4 10 4 FF 1 = false := by decide +kernel

theorem row3n5Easy : chk [] row3n1Cuts 4 10 5 FF 1 = false := by decide +kernel

theorem row3n6Easy : chk [] row3n1Cuts 4 10 6 FF 1 = false := by decide +kernel

theorem row3n7Easy : chk [] row3n1Cuts 4 10 7 FF 1 = false := by decide +kernel

theorem row3n8Easy : chk [] row3n1Cuts 4 10 8 FF 1 = false := by decide +kernel

theorem row3n9Easy : chk [] row3n1Cuts 4 10 9 FF 1 = false := by decide +kernel

theorem row3n10Easy : chk [] row3n1Cuts 4 10 10 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem strongCut4 : ImpB [] 12 4 11 := by
  apply impB_run (Q := row3n1Cuts) (by decide +kernel) (by decide) row3n1CutsValid
  intro t ht htL
  interval_cases t
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n0Easy
  · exact Or.inr ⟨row3n1Cover, row3n1CoverComplete, row3n1All⟩
  · exact Or.inr ⟨row3n2Cover, row3n2CoverComplete, row3n2All⟩
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n3Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n4Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n5Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n6Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n7Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n8Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n9Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact row3n10Easy

def col2n1Cuts : List (Nat × Nat) := [(65,9),(66,9),(68,9),(72,9),(80,9),(84,8),(98,8),(100,8),(320,8),(576,8),(67,7),(69,7),(70,7),(73,7),(74,7),(76,7),(81,7),(82,7),(97,7),(193,7),(196,7),(321,7),(324,7),(336,7),(577,7),(580,7),(592,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem col2n1CutsValid : ∀ e ∈ col2n1Cuts, ImpB [] 12 e.1 e.2 := (allCutBounds [cut65,cut66,cut68,cut72,cut80,cut84,cut98,cut100,cut320,cut576,cut67,cut69,cut70,cut73,cut74,cut76,cut81,cut82,cut97,cut193,cut196,cut321,cut324,cut336,cut577,cut580,cut592])

theorem col2n0Easy : chk [] col2n1Cuts 64 10 0 FF 1 = false := by decide +kernel

theorem col2n1U : chk [] col2n1Cuts 64 10 1 gateMask10 1 = false := by decide +kernel

theorem col2n1R13 : chk [] col2n1Cuts 64 10 1 0x2000 0 = false := by decide +kernel

theorem col2n1R17 : chk [] col2n1Cuts 64 10 1 (2^17) 0 = false := by decide +kernel

theorem col2n1R45 : chk [] col2n1Cuts 64 10 1 (2^45) 0 = false := by decide +kernel

theorem col2n1R48 : chk [] col2n1Cuts 64 10 1 (2^48) 0 = false := by decide +kernel

theorem col2n1R52 : chk [] col2n1Cuts 64 10 1 (2^52) 0 = false := by decide +kernel

theorem col2n1R80 : chk [] col2n1Cuts 64 10 1 (2^80) 0 = false := by decide +kernel

theorem col2n1R93 : chk [] col2n1Cuts 64 10 1 (2^93) 0 = false := by decide +kernel

theorem col2n1R101 : chk [] col2n1Cuts 64 10 1 (2^101) 0 = false := by decide +kernel

theorem col2n1R128 : chk [] col2n1Cuts 64 10 1 (2^128) 0 = false := by decide +kernel

theorem col2n1R136 : chk [] col2n1Cuts 64 10 1 (2^136) 0 = false := by decide +kernel

theorem col2n1R177 : chk [] col2n1Cuts 64 10 1 (2^177) 0 = false := by decide +kernel

theorem col2n1R180 : chk [] col2n1Cuts 64 10 1 (2^180) 0 = false := by decide +kernel

theorem col2n1R208 : chk [] col2n1Cuts 64 10 1 (2^208) 0 = false := by decide +kernel

theorem col2n1R212 : chk [] col2n1Cuts 64 10 1 (2^212) 0 = false := by decide +kernel

theorem col2n1R256 : chk [] col2n1Cuts 64 10 1 (2^256) 0 = false := by decide +kernel

theorem col2n1R260 : chk [] col2n1Cuts 64 10 1 (2^260) 0 = false := by decide +kernel

theorem col2n1R264 : chk [] col2n1Cuts 64 10 1 (2^264) 0 = false := by decide +kernel

theorem col2n1R268 : chk [] col2n1Cuts 64 10 1 (2^268) 0 = false := by decide +kernel

theorem col2n1R286 : chk [] col2n1Cuts 64 10 1 (2^286) 0 = false := by decide +kernel

theorem col2n1R288 : chk [] col2n1Cuts 64 10 1 (2^288) 0 = false := by decide +kernel

theorem col2n1R296 : chk [] col2n1Cuts 64 10 1 (2^296) 0 = false := by decide +kernel

theorem col2n1R321 : chk [] col2n1Cuts 64 10 1 (2^321) 0 = false := by decide +kernel

theorem col2n1R333 : chk [] col2n1Cuts 64 10 1 (2^333) 0 = false := by decide +kernel

theorem col2n1R344 : chk [] col2n1Cuts 64 10 1 (2^344) 0 = false := by decide +kernel

theorem col2n1R368 : chk [] col2n1Cuts 64 10 1 (2^368) 0 = false := by decide +kernel

theorem col2n1R449 : chk [] col2n1Cuts 64 10 1 (2^449) 0 = false := by decide +kernel

theorem col2n1R453 : chk [] col2n1Cuts 64 10 1 (2^453) 0 = false := by decide +kernel

theorem col2n1R477 : chk [] col2n1Cuts 64 10 1 (2^477) 0 = false := by decide +kernel

theorem col2n1R481 : chk [] col2n1Cuts 64 10 1 (2^481) 0 = false := by decide +kernel

theorem col2n1R496 : chk [] col2n1Cuts 64 10 1 (2^496) 0 = false := by decide +kernel

theorem col2n1R500 : chk [] col2n1Cuts 64 10 1 (2^500) 0 = false := by decide +kernel

theorem col2n1R528 : chk [] col2n1Cuts 64 10 1 (2^528) 0 = false := by decide +kernel

theorem col2n1R529 : chk [] col2n1Cuts 64 10 1 (2^529) 0 = false := by decide +kernel

theorem col2n1R537 : chk [] col2n1Cuts 64 10 1 (2^537) 0 = false := by decide +kernel

theorem col2n1R576 : chk [] col2n1Cuts 64 10 1 (2^576) 0 = false := by decide +kernel

theorem col2n1R584 : chk [] col2n1Cuts 64 10 1 (2^584) 0 = false := by decide +kernel

def col2n1Cover : List (Nat × Nat) := [(gateMask10,1),(0x2000,0),((2^17),0),((2^45),0),((2^48),0),((2^52),0),((2^80),0),((2^93),0),((2^101),0),((2^128),0),((2^136),0),((2^177),0),((2^180),0),((2^208),0),((2^212),0),((2^256),0),((2^260),0),((2^264),0),((2^268),0),((2^286),0),((2^288),0),((2^296),0),((2^321),0),((2^333),0),((2^344),0),((2^368),0),((2^449),0),((2^453),0),((2^477),0),((2^481),0),((2^496),0),((2^500),0),((2^528),0),((2^529),0),((2^537),0),((2^576),0),((2^584),0)]
theorem col2n1CoverComplete : mFull col2n1Cover = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem col2n1All : ∀ x ∈ col2n1Cover, chk [] col2n1Cuts 64 10 1 x.1 x.2 = false :=
  (show checkedGates (chk [] col2n1Cuts 64 10 1) col2n1Cover from (gatesAdd col2n1U (gatesAdd col2n1R13 (gatesAdd col2n1R17 (gatesAdd col2n1R45 (gatesAdd col2n1R48 (gatesAdd col2n1R52 (gatesAdd col2n1R80 (gatesAdd col2n1R93 (gatesAdd col2n1R101 (gatesAdd col2n1R128 (gatesAdd col2n1R136 (gatesAdd col2n1R177 (gatesAdd col2n1R180 (gatesAdd col2n1R208 (gatesAdd col2n1R212 (gatesAdd col2n1R256 (gatesAdd col2n1R260 (gatesAdd col2n1R264 (gatesAdd col2n1R268 (gatesAdd col2n1R286 (gatesAdd col2n1R288 (gatesAdd col2n1R296 (gatesAdd col2n1R321 (gatesAdd col2n1R333 (gatesAdd col2n1R344 (gatesAdd col2n1R368 (gatesAdd col2n1R449 (gatesAdd col2n1R453 (gatesAdd col2n1R477 (gatesAdd col2n1R481 (gatesAdd col2n1R496 (gatesAdd col2n1R500 (gatesAdd col2n1R528 (gatesAdd col2n1R529 (gatesAdd col2n1R537 (gatesAdd col2n1R576 (gatesAdd col2n1R584 (gatesNil (chk [] col2n1Cuts 64 10 1))))))))))))))))))))))))))))))))))))))))

def col2n2Cuts : List (Nat × Nat) := [(65,9),(66,9),(68,9),(72,9),(80,9),(84,8),(98,8),(100,8),(320,8),(576,8),(67,7),(69,7),(70,7),(73,7),(74,7),(76,7),(81,7),(82,7),(97,7),(193,7),(196,7),(321,7),(324,7),(336,7),(577,7),(580,7),(592,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem col2n2CutsValid : ∀ e ∈ col2n2Cuts, ImpB [] 12 e.1 e.2 := (allCutBounds [cut65,cut66,cut68,cut72,cut80,cut84,cut98,cut100,cut320,cut576,cut67,cut69,cut70,cut73,cut74,cut76,cut81,cut82,cut97,cut193,cut196,cut321,cut324,cut336,cut577,cut580,cut592])

theorem col2n2U : chk [] col2n2Cuts 64 10 2 gateMask10 1 = false := by decide +kernel

theorem col2n2R13x17 : chk [] col2n2Cuts 64 10 2 0x22000 0 = false := by decide +kernel

theorem col2n2R45x48 : chk [] col2n2Cuts 64 10 2 (2^45+2^48) 0 = false := by decide +kernel

theorem col2n2R52x80 : chk [] col2n2Cuts 64 10 2 (2^52+2^80) 0 = false := by decide +kernel

theorem col2n2R93x101 : chk [] col2n2Cuts 64 10 2 (2^93+2^101) 0 = false := by decide +kernel

theorem col2n2R128x136 : chk [] col2n2Cuts 64 10 2 (2^128+2^136) 0 = false := by decide +kernel

theorem col2n2R177x180 : chk [] col2n2Cuts 64 10 2 (2^177+2^180) 0 = false := by decide +kernel

theorem col2n2R208x212 : chk [] col2n2Cuts 64 10 2 (2^208+2^212) 0 = false := by decide +kernel

theorem col2n2R256x260 : chk [] col2n2Cuts 64 10 2 (2^256+2^260) 0 = false := by decide +kernel

theorem col2n2R264x268 : chk [] col2n2Cuts 64 10 2 (2^264+2^268) 0 = false := by decide +kernel

theorem col2n2R286x288 : chk [] col2n2Cuts 64 10 2 (2^286+2^288) 0 = false := by decide +kernel

theorem col2n2R296x321 : chk [] col2n2Cuts 64 10 2 (2^296+2^321) 0 = false := by decide +kernel

theorem col2n2R333x344 : chk [] col2n2Cuts 64 10 2 (2^333+2^344) 0 = false := by decide +kernel

theorem col2n2R368x449 : chk [] col2n2Cuts 64 10 2 (2^368+2^449) 0 = false := by decide +kernel

theorem col2n2R453x477 : chk [] col2n2Cuts 64 10 2 (2^453+2^477) 0 = false := by decide +kernel

theorem col2n2R481x496 : chk [] col2n2Cuts 64 10 2 (2^481+2^496) 0 = false := by decide +kernel

theorem col2n2R500x528 : chk [] col2n2Cuts 64 10 2 (2^500+2^528) 0 = false := by decide +kernel

theorem col2n2R529x537 : chk [] col2n2Cuts 64 10 2 (2^529+2^537) 0 = false := by decide +kernel

theorem col2n2R576x584 : chk [] col2n2Cuts 64 10 2 (2^576+2^584) 0 = false := by decide +kernel

def col2n2Cover : List (Nat × Nat) := [(gateMask10,1),(0x22000,0),((2^45+2^48),0),((2^52+2^80),0),((2^93+2^101),0),((2^128+2^136),0),((2^177+2^180),0),((2^208+2^212),0),((2^256+2^260),0),((2^264+2^268),0),((2^286+2^288),0),((2^296+2^321),0),((2^333+2^344),0),((2^368+2^449),0),((2^453+2^477),0),((2^481+2^496),0),((2^500+2^528),0),((2^529+2^537),0),((2^576+2^584),0)]
theorem col2n2CoverComplete : mFull col2n2Cover = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem col2n2All : ∀ x ∈ col2n2Cover, chk [] col2n2Cuts 64 10 2 x.1 x.2 = false :=
  (show checkedGates (chk [] col2n2Cuts 64 10 2) col2n2Cover from (gatesAdd col2n2U (gatesAdd col2n2R13x17 (gatesAdd col2n2R45x48 (gatesAdd col2n2R52x80 (gatesAdd col2n2R93x101 (gatesAdd col2n2R128x136 (gatesAdd col2n2R177x180 (gatesAdd col2n2R208x212 (gatesAdd col2n2R256x260 (gatesAdd col2n2R264x268 (gatesAdd col2n2R286x288 (gatesAdd col2n2R296x321 (gatesAdd col2n2R333x344 (gatesAdd col2n2R368x449 (gatesAdd col2n2R453x477 (gatesAdd col2n2R481x496 (gatesAdd col2n2R500x528 (gatesAdd col2n2R529x537 (gatesAdd col2n2R576x584 (gatesNil (chk [] col2n2Cuts 64 10 2))))))))))))))))))))))

theorem col2n3Easy : chk [] col2n1Cuts 64 10 3 FF 1 = false := by decide +kernel

theorem col2n4Easy : chk [] col2n1Cuts 64 10 4 FF 1 = false := by decide +kernel

theorem col2n5Easy : chk [] col2n1Cuts 64 10 5 FF 1 = false := by decide +kernel

theorem col2n6Easy : chk [] col2n1Cuts 64 10 6 FF 1 = false := by decide +kernel

theorem col2n7Easy : chk [] col2n1Cuts 64 10 7 FF 1 = false := by decide +kernel

theorem col2n8Easy : chk [] col2n1Cuts 64 10 8 FF 1 = false := by decide +kernel

theorem col2n9Easy : chk [] col2n1Cuts 64 10 9 FF 1 = false := by decide +kernel

theorem col2n10Easy : chk [] col2n1Cuts 64 10 10 FF 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem strongCut64 : ImpB [] 12 64 11 := by
  apply impB_run (Q := col2n1Cuts) (by decide +kernel) (by decide) col2n1CutsValid
  intro t ht htL
  interval_cases t
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n0Easy
  · exact Or.inr ⟨col2n1Cover, col2n1CoverComplete, col2n1All⟩
  · exact Or.inr ⟨col2n2Cover, col2n2CoverComplete, col2n2All⟩
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n3Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n4Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n5Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n6Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n7Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n8Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n9Easy
  · refine Or.inr ⟨[(FF,1)], ffull, ?_⟩
    intro p hp
    have eq : p = (FF,1) := List.mem_singleton.mp hp
    subst p
    exact col2n10Easy

def gridCuts : List (Nat × Nat) := [(4,11),(64,11),(1,10),(2,10),(16,10),(256,10),(6,9),(20,9),(34,9),(36,9),(65,9),(66,9),(68,9),(72,9),(80,9),(129,9),(132,9),(264,9),(38,8),(84,8),(98,8),(100,8),(512,9),(3,8),(5,8),(9,8),(10,8),(12,8),(17,8),(33,8),(130,8),(257,8),(258,8),(260,8),(272,8),(320,8),(513,8),(514,8),(516,8),(576,8),(35,7),(37,7),(42,7),(44,7),(50,7),(52,7),(67,7),(69,7),(70,7),(73,7),(74,7),(76,7),(81,7),(82,7),(97,7),(131,7),(133,7),(134,7),(137,7),(140,7),(145,7),(148,7),(161,7),(162,7),(164,7),(193,7),(196,7),(262,7),(265,7),(266,7),(268,7),(273,7),(276,7),(290,7),(292,7),(321,7),(324,7),(336,7),(385,7),(388,7),(517,7),(518,7),(532,7),(546,7),(548,7),(577,7),(580,7),(592,7),(641,7),(644,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gridCutsValid : ∀ e ∈ gridCuts, ImpB [] 12 e.1 e.2 := (allCutBounds [asCut strongCut4,asCut strongCut64,cut1,cut2,cut16,cut256,cut6,cut20,cut34,cut36,cut65,cut66,cut68,cut72,cut80,cut129,cut132,cut264,cut38,cut84,cut98,cut100,cut512,cut3,cut5,cut9,cut10,cut12,cut17,cut33,cut130,cut257,cut258,cut260,cut272,cut320,cut513,cut514,cut516,cut576,cut35,cut37,cut42,cut44,cut50,cut52,cut67,cut69,cut70,cut73,cut74,cut76,cut81,cut82,cut97,cut131,cut133,cut134,cut137,cut140,cut145,cut148,cut161,cut162,cut164,cut193,cut196,cut262,cut265,cut266,cut268,cut273,cut276,cut290,cut292,cut321,cut324,cut336,cut385,cut388,cut517,cut518,cut532,cut546,cut548,cut577,cut580,cut592,cut641,cut644])

theorem exact3Binary585 : chk [] gridCuts 0 12 3 (2^585) 0 = false := by decide +kernel

theorem exact3Binary143x152x154x160 : chk [] gridCuts 0 12 3 (2^143+2^152+2^154+2^160) 0 = false := by decide +kernel

theorem exact3Binary308x320x341x351 : chk [] gridCuts 0 12 3 (2^308+2^320+2^341+2^351) 0 = false := by decide +kernel

theorem gate3H423 : chk [] gridCuts 0 12 3 (2^423) 0 = false := by decide +kernel

theorem gate3H194 : chk [] gridCuts 0 12 3 (2^194) 0 = false := by decide +kernel

theorem gate3H48 : chk [] gridCuts 0 12 3 (2^48) 0 = false := by decide +kernel

theorem gate3H440 : chk [] gridCuts 0 12 3 (2^440) 0 = false := by decide +kernel

theorem gate3H480 : chk [] gridCuts 0 12 3 (2^480) 0 = false := by decide +kernel

theorem gate3H552 : chk [] gridCuts 0 12 3 (2^552) 0 = false := by decide +kernel

theorem gate3H305 : chk [] gridCuts 0 12 3 (2^305) 0 = false := by decide +kernel

theorem gate3H179 : chk [] gridCuts 0 12 3 (2^179) 0 = false := by decide +kernel

theorem gate3H502 : chk [] gridCuts 0 12 3 (2^502) 0 = false := by decide +kernel

theorem gate3H386 : chk [] gridCuts 0 12 3 (2^386) 0 = false := by decide +kernel

theorem gate3H242 : chk [] gridCuts 0 12 3 (2^242) 0 = false := by decide +kernel

theorem gate3H356 : chk [] gridCuts 0 12 3 (2^356) 0 = false := by decide +kernel

theorem gate3H196 : chk [] gridCuts 0 12 3 (2^196) 0 = false := by decide +kernel

theorem gate3H496 : chk [] gridCuts 0 12 3 (2^496) 0 = false := by decide +kernel

theorem gate3H227 : chk [] gridCuts 0 12 3 (2^227) 0 = false := by decide +kernel

theorem gate3H225 : chk [] gridCuts 0 12 3 (2^225) 0 = false := by decide +kernel

theorem gate3H500 : chk [] gridCuts 0 12 3 (2^500) 0 = false := by decide +kernel

theorem gate3H63 : chk [] gridCuts 0 12 3 (2^63) 0 = false := by decide +kernel

theorem gate3H268 : chk [] gridCuts 0 12 3 (2^268) 0 = false := by decide +kernel

theorem gate3H240 : chk [] gridCuts 0 12 3 (2^240) 0 = false := by decide +kernel

theorem gate3H466 : chk [] gridCuts 0 12 3 (2^466) 0 = false := by decide +kernel

theorem gate3H272 : chk [] gridCuts 0 12 3 (2^272) 0 = false := by decide +kernel

theorem gate3H511 : chk [] gridCuts 0 12 3 (2^511) 0 = false := by decide +kernel

theorem gate3H580 : chk [] gridCuts 0 12 3 (2^580) 0 = false := by decide +kernel

theorem gate3H464 : chk [] gridCuts 0 12 3 (2^464) 0 = false := by decide +kernel

theorem gate3H33 : chk [] gridCuts 0 12 3 (2^33) 0 = false := by decide +kernel

theorem gate3H513 : chk [] gridCuts 0 12 3 (2^513) 0 = false := by decide +kernel

theorem gate3H463 : chk [] gridCuts 0 12 3 (2^463) 0 = false := by decide +kernel

theorem gate3H8 : chk [] gridCuts 0 12 3 0x100 0 = false := by decide +kernel

theorem gate3H80 : chk [] gridCuts 0 12 3 (2^80) 0 = false := by decide +kernel

theorem gate3H65 : chk [] gridCuts 0 12 3 (2^65) 0 = false := by decide +kernel

theorem gate3H528 : chk [] gridCuts 0 12 3 (2^528) 0 = false := by decide +kernel

theorem gate3H232 : chk [] gridCuts 0 12 3 (2^232) 0 = false := by decide +kernel

theorem gate3H192 : chk [] gridCuts 0 12 3 (2^192) 0 = false := by decide +kernel

theorem gate3H81 : chk [] gridCuts 0 12 3 (2^81) 0 = false := by decide +kernel

theorem gate3H82 : chk [] gridCuts 0 12 3 (2^82) 0 = false := by decide +kernel

theorem gate3FirstNot : chk [] gridCuts 0 12 3 gateMask0 1 = false := by decide +kernel

def gateCover3Parts : List (Nat × Nat) := [((2^585),0),((2^143+2^152+2^154+2^160),0),((2^308+2^320+2^341+2^351),0),((2^423),0),((2^194),0),((2^48),0),((2^440),0),((2^480),0),((2^552),0),((2^305),0),((2^179),0),((2^502),0),((2^386),0),((2^242),0),((2^356),0),((2^196),0),((2^496),0),((2^227),0),((2^225),0),((2^500),0),((2^63),0),((2^268),0),((2^240),0),((2^466),0),((2^272),0),((2^511),0),((2^580),0),((2^464),0),((2^33),0),((2^513),0),((2^463),0),(0x100,0),((2^80),0),((2^65),0),((2^528),0),((2^232),0),((2^192),0),((2^81),0),((2^82),0),(gateMask0,1)]
theorem gateCover3PartsComplete : mFull gateCover3Parts = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gateCover3 : ∀ p ∈ gateCover3Parts, chk [] gridCuts 0 12 3 p.1 p.2 = false :=
  (show checkedGates (chk [] gridCuts 0 12 3) gateCover3Parts from (gatesAdd exact3Binary585 (gatesAdd exact3Binary143x152x154x160 (gatesAdd exact3Binary308x320x341x351 (gatesAdd gate3H423 (gatesAdd gate3H194 (gatesAdd gate3H48 (gatesAdd gate3H440 (gatesAdd gate3H480 (gatesAdd gate3H552 (gatesAdd gate3H305 (gatesAdd gate3H179 (gatesAdd gate3H502 (gatesAdd gate3H386 (gatesAdd gate3H242 (gatesAdd gate3H356 (gatesAdd gate3H196 (gatesAdd gate3H496 (gatesAdd gate3H227 (gatesAdd gate3H225 (gatesAdd gate3H500 (gatesAdd gate3H63 (gatesAdd gate3H268 (gatesAdd gate3H240 (gatesAdd gate3H466 (gatesAdd gate3H272 (gatesAdd gate3H511 (gatesAdd gate3H580 (gatesAdd gate3H464 (gatesAdd gate3H33 (gatesAdd gate3H513 (gatesAdd gate3H463 (gatesAdd gate3H8 (gatesAdd gate3H80 (gatesAdd gate3H65 (gatesAdd gate3H528 (gatesAdd gate3H232 (gatesAdd gate3H192 (gatesAdd gate3H81 (gatesAdd gate3H82 (gatesAdd gate3FirstNot (gatesNil (chk [] gridCuts 0 12 3)))))))))))))))))))))))))))))))))))))))))))

theorem gridN4U : chk [] gridCuts 0 12 4 gateMask0 1 = false := by decide +kernel

theorem gridN4R8x33x48x63x65 : chk [] gridCuts 0 12 4 0x28001000200000100 0 = false := by decide +kernel

theorem gridN4R80x81x82x143x152 : chk [] gridCuts 0 12 4 gateMask1 0 = false := by decide +kernel

theorem gridN4R154x160x179x192x194 : chk [] gridCuts 0 12 4 gateMask2 0 = false := by decide +kernel

theorem gridN4R196x225x227x232x240 : chk [] gridCuts 0 12 4 gateMask3 0 = false := by decide +kernel

theorem gridN4R242x268x272x305x308 : chk [] gridCuts 0 12 4 gateMask4 0 = false := by decide +kernel

theorem gridN4R320x341x351x356x386 : chk [] gridCuts 0 12 4 gateMask5 0 = false := by decide +kernel

theorem gridN4R423x440x463x464x466 : chk [] gridCuts 0 12 4 gateMask6 0 = false := by decide +kernel

theorem gridN4R480x496x500x502x511 : chk [] gridCuts 0 12 4 gateMask7 0 = false := by decide +kernel

theorem gridN4R513x528x552x580x585 : chk [] gridCuts 0 12 4 gateMask8 0 = false := by decide +kernel

def gridN4Cover : List (Nat × Nat) := [(gateMask0,1),(0x28001000200000100,0),(gateMask1,0),(gateMask2,0),(gateMask3,0),(gateMask4,0),(gateMask5,0),(gateMask6,0),(gateMask7,0),(gateMask8,0)]
theorem gridN4CoverComplete : mFull gridN4Cover = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gridN4All : ∀ x ∈ gridN4Cover, chk [] gridCuts 0 12 4 x.1 x.2 = false :=
  (show checkedGates (chk [] gridCuts 0 12 4) gridN4Cover from (gatesAdd gridN4U (gatesAdd gridN4R8x33x48x63x65 (gatesAdd gridN4R80x81x82x143x152 (gatesAdd gridN4R154x160x179x192x194 (gatesAdd gridN4R196x225x227x232x240 (gatesAdd gridN4R242x268x272x305x308 (gatesAdd gridN4R320x341x351x356x386 (gatesAdd gridN4R423x440x463x464x466 (gatesAdd gridN4R480x496x500x502x511 (gatesAdd gridN4R513x528x552x580x585 (gatesNil (chk [] gridCuts 0 12 4)))))))))))))

theorem gridN5Easy : chk [] gridCuts 0 12 5 FF 1 = false := by decide +kernel

theorem gridN6Easy : chk [] gridCuts 0 12 6 FF 1 = false := by decide +kernel

theorem gridN7Easy : chk [] gridCuts 0 12 7 FF 1 = false := by decide +kernel

theorem gridN8Easy : chk [] gridCuts 0 12 8 FF 1 = false := by decide +kernel

theorem gridN9Easy : chk [] gridCuts 0 12 9 FF 1 = false := by decide +kernel

theorem gridN10Easy : chk [] gridCuts 0 12 10 FF 1 = false := by decide +kernel

theorem gridN11Easy : chk [] gridCuts 0 12 11 FF 1 = false := by decide +kernel

theorem gridN12Easy : chk [] gridCuts 0 12 12 FF 1 = false := by decide +kernel

def laneExcluded (Q : List (Nat × Nat)) (t : Nat) : Prop :=
  ∃ M : List (Nat × Nat), mFull M = true ∧ ∀ p ∈ M, chk [] Q 0 12 t p.1 p.2 = false

theorem wholeLaneExcluded (Q : List (Nat × Nat)) (t : Nat) (h : chk [] Q 0 12 t FF 1 = false) :
    laneExcluded Q t := by
  refine ⟨[(FF,1)], ffull, ?_⟩
  intro p hp
  have eq : p = (FF,1) := List.mem_singleton.mp hp
  subst p
  exact h
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem onlyTwoLanes (first : laneExcluded gridCuts 1) (second : laneExcluded gridCuts 2) :
    ∀ q < 13, ¬ SolB (mz 0) (tz 0) q 12 (C (mz 0) (WZ [] 0)) := by
  intro q hq hsol
  classical
  have d : ∃ q, SolB (mz 0) (tz 0) q 12 (C (mz 0) (WZ [] 0)) := ⟨q,hsol⟩
  have n : Nat.find d ≤ q := Nat.find_min' d hsol
  obtain ⟨k,hk,t,ht,S,hS,hl⟩ := (Nat.find_spec d).live
  have f : a0 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)) := by
    intro q' u' hu' hq' _ hst
    exact Nat.find_min d (show q' < Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J0)
  by_cases hz : t = 0
  · subst t
    exact imp_of_live (E := []) (Q := []) (A5 rfl) (by decide +kernel) (by decide : 13 ≤ 15)
      (by simp) (by omega) hS hl f (Or.inr ⟨gridN0Cover,gridN0CoverComplete,gridN0All⟩)
  have h : laneExcluded gridCuts t := by
    interval_cases t
    · omega
    · exact first
    · exact second
    · exact ⟨gateCover3Parts,gateCover3PartsComplete,gateCover3⟩
    · exact ⟨gridN4Cover,gridN4CoverComplete,gridN4All⟩
    · exact wholeLaneExcluded _ _ gridN5Easy
    · exact wholeLaneExcluded _ _ gridN6Easy
    · exact wholeLaneExcluded _ _ gridN7Easy
    · exact wholeLaneExcluded _ _ gridN8Easy
    · exact wholeLaneExcluded _ _ gridN9Easy
    · exact wholeLaneExcluded _ _ gridN10Easy
    · exact wholeLaneExcluded _ _ gridN11Easy
    · exact wholeLaneExcluded _ _ gridN12Easy
  exact imp_of_live (E := []) (Q := gridCuts) (A5 rfl) (by decide +kernel) (by decide : 13 ≤ 15)
    (fun e he => (gridCutsValid e he).mono ht) (by omega) hS hl f (Or.inr h)

theorem gate2H48 : chk [] gridCuts 0 12 2 (2^48) 0 = false := by decide +kernel

theorem gate2H80 : chk [] gridCuts 0 12 2 (2^80) 0 = false := by decide +kernel

theorem gate2H143 : chk [] gridCuts 0 12 2 (2^143) 0 = false := by decide +kernel

theorem gate2H308 : chk [] gridCuts 0 12 2 (2^308) 0 = false := by decide +kernel

theorem gate2H179 : chk [] gridCuts 0 12 2 (2^179) 0 = false := by decide +kernel

theorem gate2H63 : chk [] gridCuts 0 12 2 (2^63) 0 = false := by decide +kernel

theorem gate2H423 : chk [] gridCuts 0 12 2 (2^423) 0 = false := by decide +kernel

theorem gate2H500 : chk [] gridCuts 0 12 2 (2^500) 0 = false := by decide +kernel

theorem gate2H552 : chk [] gridCuts 0 12 2 (2^552) 0 = false := by decide +kernel

theorem gate2H81 : chk [] gridCuts 0 12 2 (2^81) 0 = false := by decide +kernel

theorem gate2H8 : chk [] gridCuts 0 12 2 0x100 0 = false := by decide +kernel

theorem gate2H463 : chk [] gridCuts 0 12 2 (2^463) 0 = false := by decide +kernel

theorem gate2H82 : chk [] gridCuts 0 12 2 (2^82) 0 = false := by decide +kernel

theorem gate2H227 : chk [] gridCuts 0 12 2 (2^227) 0 = false := by decide +kernel

theorem gate2H386 : chk [] gridCuts 0 12 2 (2^386) 0 = false := by decide +kernel

theorem gate2H440 : chk [] gridCuts 0 12 2 (2^440) 0 = false := by decide +kernel

theorem gate2H225 : chk [] gridCuts 0 12 2 (2^225) 0 = false := by decide +kernel

theorem gate2H154 : chk [] gridCuts 0 12 2 (2^154) 0 = false := by decide +kernel

theorem gate2H464 : chk [] gridCuts 0 12 2 (2^464) 0 = false := by decide +kernel

theorem gate2H585 : chk [] gridCuts 0 12 2 (2^585) 0 = false := by decide +kernel

theorem gate2H480 : chk [] gridCuts 0 12 2 (2^480) 0 = false := by decide +kernel

theorem gate2H502 : chk [] gridCuts 0 12 2 (2^502) 0 = false := by decide +kernel

theorem gate2H511 : chk [] gridCuts 0 12 2 (2^511) 0 = false := by decide +kernel

theorem gate2H196 : chk [] gridCuts 0 12 2 (2^196) 0 = false := by decide +kernel

theorem gate2H272 : chk [] gridCuts 0 12 2 (2^272) 0 = false := by decide +kernel

theorem gate2H580 : chk [] gridCuts 0 12 2 (2^580) 0 = false := by decide +kernel

theorem gate2H232 : chk [] gridCuts 0 12 2 (2^232) 0 = false := by decide +kernel

theorem gate2H320 : chk [] gridCuts 0 12 2 (2^320) 0 = false := by decide +kernel

theorem gate2H341 : chk [] gridCuts 0 12 2 (2^341) 0 = false := by decide +kernel

theorem gate2H65 : chk [] gridCuts 0 12 2 (2^65) 0 = false := by decide +kernel

theorem gate2H192 : chk [] gridCuts 0 12 2 (2^192) 0 = false := by decide +kernel

theorem gate2H160 : chk [] gridCuts 0 12 2 (2^160) 0 = false := by decide +kernel

theorem gate2H152 : chk [] gridCuts 0 12 2 (2^152) 0 = false := by decide +kernel

theorem gate2H268 : chk [] gridCuts 0 12 2 (2^268) 0 = false := by decide +kernel

theorem gate2H240 : chk [] gridCuts 0 12 2 (2^240) 0 = false := by decide +kernel

theorem gate2H194 : chk [] gridCuts 0 12 2 (2^194) 0 = false := by decide +kernel

theorem gate2FirstNot : chk [] gridCuts 0 12 2 gateMask0 1 = false := by decide +kernel

theorem bmSplitNil (d : Bool) (l c : Nat) (f : List W → Bool) :
    bm d l [] c f = (Nat.beq c l && f []) := by
  simp only [bm]
  cases Nat.beq c l <;> rfl

theorem bmSplitCons (d : Bool) (l c : Nat) (v : List W) (w : W) (f : List W → Bool) :
    bm d l (w :: v) c f =
      (bm d l v (c ||| sp d l w.s) (fun r => f (w :: r)) ||
      (Nat.beq (c ||| cov d l v) l && bm d l v c f)) := by
  change (@Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool) false (bm d l v c f) (Nat.beq (c ||| cov d l v) l))
    true (st (c ||| sp d l w.s) (fun k => bm d l v k (fun r => f (w :: r))))) = _
  rw [u7]
  cases h : bm d l v (c ||| sp d l w.s) (fun r => f (w :: r)) <;>
    cases e : Nat.beq (c ||| cov d l v) l <;> rfl

theorem bmSplitOr (d : Bool) (l : Nat) (v : List W) (c : Nat)
    (f g : List W → Bool) :
    bm d l v c (fun r => f r || g r) = (bm d l v c f || bm d l v c g) := by
  induction v generalizing c f g with
  | nil =>
    simp only [bmSplitNil]
    cases Nat.beq c l <;> rfl
  | cons w v ih =>
    simp only [bmSplitCons]
    rw [ih c f g, ih (c ||| sp d l w.s) (fun r => f (w :: r)) (fun r => g (w :: r))]
    generalize bm d l v c f = a
    generalize bm d l v c g = b
    generalize bm d l v (c ||| sp d l w.s) (fun r => f (w :: r)) = e
    generalize bm d l v (c ||| sp d l w.s) (fun r => g (w :: r)) = k
    cases a <;> cases b <;> cases e <;> cases k <;> cases Nat.beq (c ||| cov d l v) l <;> rfl

def supportResidue (r : List W) : Nat := (r.map W.s).sum % 2039

def inSupportInterval (lo hi : Nat) (r : List W) : Bool :=
    decide (lo ≤ supportResidue r ∧ supportResidue r < hi)

theorem supportIntervalSplit (lo mid hi : Nat) (hl : lo ≤ mid) (hm : mid ≤ hi)
    (r : List W) (x : Bool) :
    (inSupportInterval lo hi r && x) =
      ((inSupportInterval lo mid r && x) || (inSupportInterval mid hi r && x)) := by
  by_cases hy : supportResidue r < mid
  · have h : ¬ mid ≤ supportResidue r := by omega
    have h' : supportResidue r < hi := by omega
    simp [inSupportInterval,hy,h,h']
  · have h : mid ≤ supportResidue r := by omega
    have h' : lo ≤ supportResidue r := by omega
    simp [inSupportInterval,hy,h,h']

noncomputable def chkSupport (E Q : List (Nat × Nat)) (Z K t H ph lo hi : Nat) : Bool :=
  let l := lz Z
  let m := mz Z
  let P := PZ Q
  let g := pL (Q.map fun _ => 16)
  let B := pL (Q.map fun e => 16 + (K - e.2))
  let p := qu E Z
  ul (fu l P m (t8 E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
    bm (pos t) l v 0 (fun r => inSupportInterval lo hi r && jv l m g B K t p H ph r))

theorem chkSupportJoin (E Q : List (Nat × Nat)) (Z K t H ph lo mid hi : Nat)
    (hl : lo ≤ mid) (hm : mid ≤ hi)
    (ha : chkSupport E Q Z K t H ph lo mid = false)
    (hb : chkSupport E Q Z K t H ph mid hi = false) :
    chkSupport E Q Z K t H ph lo hi = false := by
  simp only [chkSupport,nj,u7] at ha hb ⊢
  simp_rw [supportIntervalSplit lo mid hi hl hm]
  rw [bmSplitOr, ha, hb]
  rfl

theorem chkSupportAll (E Q : List (Nat × Nat)) (Z K t H ph : Nat)
    (h : chkSupport E Q Z K t H ph 0 2039 = false) : chk E Q Z K t H ph = false := by
  have all (r : List W) : inSupportInterval 0 2039 r = true := by
    simp [inSupportInterval, supportResidue, Nat.mod_lt _ (by decide : 0 < 2039)]
  simp only [chkSupport, nj, u7, all, Bool.true_and] at h
  simpa only [chk,nj,u7] using h

abbrev checkedInterval (t H ph lo hi : Nat) : Prop :=
  lo ≤ hi ∧ chkSupport [] gridCuts 0 12 t H ph lo hi = false

theorem intervalsMeet {t H ph lo mid hi : Nat}
    (a : checkedInterval t H ph lo mid) (b : checkedInterval t H ph mid hi) :
    checkedInterval t H ph lo hi :=
  ⟨Nat.le_trans a.1 b.1, chkSupportJoin [] gridCuts 0 12 t H ph lo mid hi a.1 b.1 a.2 b.2⟩

theorem intervalsComplete {t H ph : Nat} (h : checkedInterval t H ph 0 2039) :
    chk [] gridCuts 0 12 t H ph = false :=
  chkSupportAll [] gridCuts 0 12 t H ph h.2

theorem intervalOr (E Q : List (Nat × Nat)) (Z K t H ph lo mid hi : Nat)
    (hl : lo≤mid) (hm : mid≤hi) :
    chkSupport E Q Z K t H ph lo hi =
      (chkSupport E Q Z K t H ph lo mid || chkSupport E Q Z K t H ph mid hi) := by
  simp only [chkSupport,nj,u7]
  simp_rw [supportIntervalSplit lo mid hi hl hm]
  rw [bmSplitOr]

theorem intervalInside {t H ph lo a b hi : Nat}
    (hl : lo≤a) (hab : a≤b) (hh : b≤hi)
    (outer : chkSupport [] gridCuts 0 12 t H ph lo hi = false) :
    checkedInterval t H ph a b := by
  refine ⟨hab, ?_⟩
  rw [intervalOr _ _ _ _ _ _ _ lo a hi hl (Nat.le_trans hab hh),
      intervalOr _ _ _ _ _ _ _ a b hi hab hh] at outer
  cases hit : chkSupport [] gridCuts 0 12 t H ph a b with
  | false => rfl
  | true => simp [hit] at outer

theorem splitAt {t H ph a b : Nat} (mid : Nat)
    (left : checkedInterval t H ph a mid) (right : checkedInterval t H ph mid b) :
    checkedInterval t H ph a b := intervalsMeet left right

theorem fourSlices {t H ph a e : Nat} (b c d : Nat)
    (ab : checkedInterval t H ph a b) (bc : checkedInterval t H ph b c)
    (cd : checkedInterval t H ph c d) (de : checkedInterval t H ph d e) :
    checkedInterval t H ph a e := intervalsMeet (intervalsMeet ab bc) (intervalsMeet cd de)

def run1Mask : Nat := (2^242)
set_option maxHeartbeats 0 in
theorem run1Part0 : checkedInterval 2 run1Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run1Part1 : checkedInterval 2 run1Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split2H242 : chk [] gridCuts 0 12 2 (2^242) 0 = false := intervalsComplete (splitAt 908 run1Part0 run1Part1)

def run2Mask : Nat := (2^305)
set_option maxHeartbeats 0 in
theorem run2Part0 : checkedInterval 2 run2Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run2Part1 : checkedInterval 2 run2Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split2H305 : chk [] gridCuts 0 12 2 (2^305) 0 = false := intervalsComplete (splitAt 908 run2Part0 run2Part1)

def run3Mask : Nat := (2^33+2^351+2^466)
set_option maxHeartbeats 0 in
theorem run3Part0 : checkedInterval 2 run3Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run3Part1 : checkedInterval 2 run3Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run3Part2 : checkedInterval 2 run3Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split2H33x351x466 : chk [] gridCuts 0 12 2 (2^33+2^351+2^466) 0 = false := intervalsComplete (splitAt 509 run3Part0 (splitAt 1267 run3Part1 run3Part2))

def run4Mask : Nat := (2^356)
set_option maxHeartbeats 0 in
theorem run4Part0 : checkedInterval 2 run4Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run4Part1 : checkedInterval 2 run4Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split2H356 : chk [] gridCuts 0 12 2 (2^356) 0 = false := intervalsComplete (splitAt 908 run4Part0 run4Part1)

def run5Mask : Nat := (2^496)
set_option maxHeartbeats 0 in
theorem run5Part0 : checkedInterval 2 run5Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run5Part1 : checkedInterval 2 run5Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split2H496 : chk [] gridCuts 0 12 2 (2^496) 0 = false := intervalsComplete (splitAt 908 run5Part0 run5Part1)

def run6Mask : Nat := (2^513)
set_option maxHeartbeats 0 in
theorem run6Part0 : checkedInterval 2 run6Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run6Part1 : checkedInterval 2 run6Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split2H513 : chk [] gridCuts 0 12 2 (2^513) 0 = false := intervalsComplete (splitAt 908 run6Part0 run6Part1)

def run7Mask : Nat := (2^528)
set_option maxHeartbeats 0 in
theorem run7Part0 : checkedInterval 2 run7Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run7Part1 : checkedInterval 2 run7Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split2H528 : chk [] gridCuts 0 12 2 (2^528) 0 = false := intervalsComplete (splitAt 908 run7Part0 run7Part1)

def gateCover2Parts : List (Nat × Nat) := [((2^48),0),((2^80),0),((2^143),0),((2^308),0),((2^179),0),((2^63),0),((2^423),0),((2^500),0),((2^552),0),((2^81),0),(0x100,0),((2^463),0),((2^82),0),((2^227),0),((2^386),0),((2^440),0),((2^225),0),((2^154),0),((2^464),0),((2^585),0),((2^480),0),((2^502),0),((2^511),0),((2^196),0),((2^272),0),((2^580),0),((2^232),0),((2^320),0),((2^341),0),((2^65),0),((2^192),0),((2^160),0),((2^152),0),((2^268),0),((2^240),0),((2^194),0),(gateMask0,1),((2^242),0),((2^305),0),((2^33+2^351+2^466),0),((2^356),0),((2^496),0),((2^513),0),((2^528),0)]
theorem gateCover2PartsComplete : mFull gateCover2Parts = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gateCover2 : ∀ p ∈ gateCover2Parts, chk [] gridCuts 0 12 2 p.1 p.2 = false :=
  (show checkedGates (chk [] gridCuts 0 12 2) gateCover2Parts from (gatesAdd gate2H48 (gatesAdd gate2H80 (gatesAdd gate2H143 (gatesAdd gate2H308 (gatesAdd gate2H179 (gatesAdd gate2H63 (gatesAdd gate2H423 (gatesAdd gate2H500 (gatesAdd gate2H552 (gatesAdd gate2H81 (gatesAdd gate2H8 (gatesAdd gate2H463 (gatesAdd gate2H82 (gatesAdd gate2H227 (gatesAdd gate2H386 (gatesAdd gate2H440 (gatesAdd gate2H225 (gatesAdd gate2H154 (gatesAdd gate2H464 (gatesAdd gate2H585 (gatesAdd gate2H480 (gatesAdd gate2H502 (gatesAdd gate2H511 (gatesAdd gate2H196 (gatesAdd gate2H272 (gatesAdd gate2H580 (gatesAdd gate2H232 (gatesAdd gate2H320 (gatesAdd gate2H341 (gatesAdd gate2H65 (gatesAdd gate2H192 (gatesAdd gate2H160 (gatesAdd gate2H152 (gatesAdd gate2H268 (gatesAdd gate2H240 (gatesAdd gate2H194 (gatesAdd gate2FirstNot (gatesAdd split2H242 (gatesAdd split2H305 (gatesAdd split2H33x351x466 (gatesAdd split2H356 (gatesAdd split2H496 (gatesAdd split2H513 (gatesAdd split2H528 (gatesNil (chk [] gridCuts 0 12 2)))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem onlyOneLane (h : laneExcluded gridCuts 1) :
    ∀ q < 13, ¬ SolB (mz 0) (tz 0) q 12 (C (mz 0) (WZ [] 0)) :=
  onlyTwoLanes h ⟨gateCover2Parts, gateCover2PartsComplete, gateCover2⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def tableCircuit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.not, [21]⟩], 22⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper13 : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧ PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 22658507 (5*i.val+j.val)) C := by
  refine ⟨tableCircuit, ?_, by decide +kernel, by decide, ?_⟩
  · intro g hg
    simp only [tableCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem tableResultIfOneNeg (first : laneExcluded gridCuts 1) : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨upper13, ?_⟩
  intro D fan reads represents
  by_contra tooSmall
  have bounded := (bridgeB D fan D.size (ncount_le D) represents).mono le_rfl
    (show D.size ≤ 12 by omega) subset_rfl
  exact onlyOneLane first D.size (by omega) bounded

theorem exact1FirstNot : chk [] gridCuts 0 12 1 gateMask0 1 = false := by decide +kernel

theorem gate1H152 : chk [] gridCuts 0 12 1 (2^152) 0 = false := by decide +kernel

theorem gate1H552 : chk [] gridCuts 0 12 1 (2^552) 0 = false := by decide +kernel

theorem gate1H585 : chk [] gridCuts 0 12 1 (2^585) 0 = false := by decide +kernel

theorem gate1H502 : chk [] gridCuts 0 12 1 (2^502) 0 = false := by decide +kernel

theorem gate1H240 : chk [] gridCuts 0 12 1 (2^240) 0 = false := by decide +kernel

theorem gate1H82 : chk [] gridCuts 0 12 1 (2^82) 0 = false := by decide +kernel

theorem gate1H154 : chk [] gridCuts 0 12 1 (2^154) 0 = false := by decide +kernel

theorem gate1H192 : chk [] gridCuts 0 12 1 (2^192) 0 = false := by decide +kernel

theorem gate1H227 : chk [] gridCuts 0 12 1 (2^227) 0 = false := by decide +kernel

theorem gate1H272 : chk [] gridCuts 0 12 1 (2^272) 0 = false := by decide +kernel

theorem gate1H464 : chk [] gridCuts 0 12 1 (2^464) 0 = false := by decide +kernel

theorem gate1H268 : chk [] gridCuts 0 12 1 (2^268) 0 = false := by decide +kernel

theorem gate1H386 : chk [] gridCuts 0 12 1 (2^386) 0 = false := by decide +kernel

theorem gate1H80 : chk [] gridCuts 0 12 1 (2^80) 0 = false := by decide +kernel

theorem gate1H440 : chk [] gridCuts 0 12 1 (2^440) 0 = false := by decide +kernel

theorem gate1H63 : chk [] gridCuts 0 12 1 (2^63) 0 = false := by decide +kernel

def run8Mask : Nat := (2^143)
set_option maxHeartbeats 0 in
theorem run8Part0 : checkedInterval 1 run8Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run8Part1 : checkedInterval 1 run8Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run8Part2 : checkedInterval 1 run8Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split1H143 : chk [] gridCuts 0 12 1 (2^143) 0 = false := intervalsComplete (splitAt 509 run8Part0 (splitAt 1267 run8Part1 run8Part2))

def run9Mask : Nat := (2^160)
set_option maxHeartbeats 0 in
theorem run9Part0 : checkedInterval 1 run9Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run9Part1 : checkedInterval 1 run9Mask 0 509 1018 := by apply fourSlices 786 908 970 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run9Part2 : checkedInterval 1 run9Mask 0 1018 1543 := by apply fourSlices 1061 1267 1329 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run9Part3 : checkedInterval 1 run9Mask 0 1543 2039 := (splitAt 1628 (by decide +kernel) (by decide +kernel))
theorem split1H160 : chk [] gridCuts 0 12 1 (2^160) 0 = false := intervalsComplete (splitAt 1018 (splitAt 509 run9Part0 run9Part1) (splitAt 1543 run9Part2 run9Part3))

def run10Mask : Nat := (2^179)
set_option maxHeartbeats 0 in
theorem run10Part0 : checkedInterval 1 run10Mask 0 0 140 := by apply fourSlices 77 105 133 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run10Part1 : checkedInterval 1 run10Mask 0 140 509 := by apply fourSlices 188 389 475 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run10Part2 : checkedInterval 1 run10Mask 0 509 1061 := by apply fourSlices 786 908 970 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run10Part3 : checkedInterval 1 run10Mask 0 1061 1543 := by apply fourSlices 1267 1329 1352 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run10Part4 : checkedInterval 1 run10Mask 0 1543 2039 := (splitAt 1628 (by decide +kernel) (by decide +kernel))
theorem split1H179 : chk [] gridCuts 0 12 1 (2^179) 0 = false := intervalsComplete (splitAt 509 (splitAt 140 run10Part0 run10Part1) (splitAt 1061 run10Part2 (splitAt 1543 run10Part3 run10Part4)))

def run11Mask : Nat := (2^196)
set_option maxHeartbeats 0 in
theorem run11Part0 : checkedInterval 1 run11Mask 0 0 908 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run11Part1 : checkedInterval 1 run11Mask 0 908 2039 := by apply fourSlices 1061 1329 1543 <;> decide +kernel
theorem split1H196 : chk [] gridCuts 0 12 1 (2^196) 0 = false := intervalsComplete (splitAt 908 run11Part0 run11Part1)

def run12Mask : Nat := (2^232)
set_option maxHeartbeats 0 in
theorem run12Part0 : checkedInterval 1 run12Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run12Part1 : checkedInterval 1 run12Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run12Part2 : checkedInterval 1 run12Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split1H232 : chk [] gridCuts 0 12 1 (2^232) 0 = false := intervalsComplete (splitAt 509 run12Part0 (splitAt 1267 run12Part1 run12Part2))

def run13Mask : Nat := (2^308)
set_option maxHeartbeats 0 in
theorem run13Part0 : checkedInterval 1 run13Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run13Part1 : checkedInterval 1 run13Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run13Part2 : checkedInterval 1 run13Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split1H308 : chk [] gridCuts 0 12 1 (2^308) 0 = false := intervalsComplete (splitAt 509 run13Part0 (splitAt 1267 run13Part1 run13Part2))

def run14Mask : Nat := (2^320)
set_option maxHeartbeats 0 in
theorem run14Part0 : checkedInterval 1 run14Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run14Part1 : checkedInterval 1 run14Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run14Part2 : checkedInterval 1 run14Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split1H320 : chk [] gridCuts 0 12 1 (2^320) 0 = false := intervalsComplete (splitAt 509 run14Part0 (splitAt 1267 run14Part1 run14Part2))

def run15Mask : Nat := (2^423)
set_option maxHeartbeats 0 in
theorem run15Part0 : checkedInterval 1 run15Mask 0 0 389 := by apply fourSlices 77 140 188 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run15Part1 : checkedInterval 1 run15Mask 0 389 908 := by apply fourSlices 475 509 786 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run15Part2 : checkedInterval 1 run15Mask 0 908 1329 := by apply fourSlices 970 1061 1267 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run15Part3 : checkedInterval 1 run15Mask 0 1329 2039 := by apply fourSlices 1352 1543 1628 <;> decide +kernel
theorem split1H423 : chk [] gridCuts 0 12 1 (2^423) 0 = false := intervalsComplete (splitAt 908 (splitAt 389 run15Part0 run15Part1) (splitAt 1329 run15Part2 run15Part3))

def run16Mask : Nat := (2^466)
set_option maxHeartbeats 0 in
theorem run16Part0 : checkedInterval 1 run16Mask 0 0 786 := by apply fourSlices 140 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run16Part1 : checkedInterval 1 run16Mask 0 786 1061 := by apply fourSlices 860 870 908 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run16Part2 : checkedInterval 1 run16Mask 0 1061 2039 := (splitAt 1329 (by decide +kernel) (splitAt 1543 (by decide +kernel) (by decide +kernel)))
theorem split1H466 : chk [] gridCuts 0 12 1 (2^466) 0 = false := intervalsComplete (splitAt 786 run16Part0 (splitAt 1061 run16Part1 run16Part2))

def run17Mask : Nat := (2^48)
set_option maxHeartbeats 0 in
theorem run17Part0 : checkedInterval 1 run17Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run17Part1 : checkedInterval 1 run17Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run17Part2 : checkedInterval 1 run17Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split1H48 : chk [] gridCuts 0 12 1 (2^48) 0 = false := intervalsComplete (splitAt 509 run17Part0 (splitAt 1267 run17Part1 run17Part2))

def run18Mask : Nat := (2^65)
set_option maxHeartbeats 0 in
theorem run18Part0 : checkedInterval 1 run18Mask 0 0 389 := by apply fourSlices 77 140 188 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run18Part1 : checkedInterval 1 run18Mask 0 389 908 := by apply fourSlices 475 509 786 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run18Part2 : checkedInterval 1 run18Mask 0 908 1329 := by apply fourSlices 970 1061 1267 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run18Part3 : checkedInterval 1 run18Mask 0 1329 2039 := by apply fourSlices 1352 1543 1628 <;> decide +kernel
theorem split1H65 : chk [] gridCuts 0 12 1 (2^65) 0 = false := intervalsComplete (splitAt 908 (splitAt 389 run18Part0 run18Part1) (splitAt 1329 run18Part2 run18Part3))

def run19Mask : Nat := (2^8)
set_option maxHeartbeats 0 in
theorem run19Part0 : checkedInterval 1 run19Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run19Part1 : checkedInterval 1 run19Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run19Part2 : checkedInterval 1 run19Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem split1H8 : chk [] gridCuts 0 12 1 (2^8) 0 = false := intervalsComplete (splitAt 509 run19Part0 (splitAt 1267 run19Part1 run19Part2))

def run20Mask : Nat := (2^194)
set_option maxHeartbeats 0 in
theorem run20Part0 : checkedInterval 1 run20Mask 0 0 389 := by apply fourSlices 77 140 188 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run20Part1 : checkedInterval 1 run20Mask 0 389 1061 := by apply fourSlices 509 786 908 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run20Part2 : checkedInterval 1 run20Mask 0 1061 1628 := by apply fourSlices 1267 1329 1543 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run20Part3 : checkedInterval 1 run20Mask 0 1628 2039 := (by decide +kernel)
theorem resolvedH194 : chk [] gridCuts 0 12 1 (2^194) 0 = false := intervalsComplete (splitAt 1061 (splitAt 389 run20Part0 run20Part1) (splitAt 1628 run20Part2 run20Part3))

def run21Mask : Nat := (2^225)
set_option maxHeartbeats 0 in
theorem run21Part0 : checkedInterval 1 run21Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run21Part1 : checkedInterval 1 run21Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run21Part2 : checkedInterval 1 run21Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem resolvedH225 : chk [] gridCuts 0 12 1 (2^225) 0 = false := intervalsComplete (splitAt 509 run21Part0 (splitAt 1267 run21Part1 run21Part2))

def run22Mask : Nat := (2^242)
set_option maxHeartbeats 0 in
theorem run22Part0 : checkedInterval 1 run22Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run22Part1 : checkedInterval 1 run22Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run22Part2 : checkedInterval 1 run22Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem resolvedH242 : chk [] gridCuts 0 12 1 (2^242) 0 = false := intervalsComplete (splitAt 509 run22Part0 (splitAt 1267 run22Part1 run22Part2))

def firstMove (f : Nat → Nat → List W → Bool) (l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (gq l m g K) l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (t7 f (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>z4 H h (fs xs))))) true (Nat.ble n 1)
def firstStart (f : Nat → Nat → List W → Bool) (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (c7 (λ n z r=>firstMove f l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (it v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (sg v)) (nq p v)
noncomputable def firstCheck (f : Nat → Nat → List W → Bool) (E Q : List (Nat × Nat)) (Z K t H ph lo hi : Nat) : Bool :=
  let l := lz Z
  let m := mz Z
  let P := PZ Q
  let g := pL (Q.map fun _ => 16)
  let B := pL (Q.map fun e => 16 + (K - e.2))
  let p := qu E Z
  ul (fu l P m (t8 E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
    bm (pos t) l v 0 (fun r => inSupportInterval lo hi r && firstStart f l m g B K t p H ph r))

def firstSearch (Q : List (Nat × Nat)) : Nat → Nat → List W → Bool :=
  dn (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 12 12 11 1

theorem firstCheckEq (Q : List (Nat × Nat)) (H ph lo hi : Nat) :
   chkSupport [] Q 0 12 1 H ph lo hi = firstCheck (firstSearch Q) [] Q 0 12 1 H ph lo hi := by
  simp only [chkSupport, firstCheck, nj, u7]
  rfl

def wireFields (u : W) : List Nat := [u.s,u.a,u.b,u.c,u.r,u.p,u.q,u.sp0,u.spN,u.sp1]

theorem wireFieldsInjective : Function.Injective wireFields := by
  intro x y e
  cases x
  cases y
  simp only [wireFields, List.cons.injEq, and_true] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
  rfl

def childKey (n z : Nat) (v : List W) : Nat × Nat × List (List Nat) :=
  (n,z,v.map wireFields)

theorem childKeyEq {n z n' z' : Nat} {v v' : List W} (e : childKey n z v = childKey n' z' v') :
    n=n' ∧ z=z' ∧ v=v' := by
  simp only [childKey, Prod.mk.injEq] at e
  exact ⟨e.1,e.2.1,List.map_injective_iff.mpr wireFieldsInjective e.2.2⟩

def skipChild (f : Nat → Nat → List W → Bool) (a b : Nat) (xs : List W)
    (n z : Nat) (v : List W) : Bool :=
  if childKey n z v = childKey a b xs then false else f n z v

theorem skipChildEq (f : Nat → Nat → List W → Bool) (a b : Nat) (xs : List W)
    (closed : f a b xs = false) : skipChild f a b xs = f := by
  funext n z v
  unfold skipChild
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := childKeyEq h
    exact closed.symm
  next => rfl

def startPin (Q : List (Nat × Nat)) (i : Nat) : W :=
  qd (lz 0) (PZ Q) (rawP.getD i 0 &&& mz 0)

def inputWire (i : Nat) : W := startPin gridCuts i
theorem inputWireDef (i : Nat) : inputWire i = startPin gridCuts i := rfl

def firstPins (mask : Nat) : List W :=
  (([4,8,6,3,7,9,2,1,5,0] : List Nat).filter fun i => mask.testBit i).map inputWire

def afterFirstGate (keep i j : Nat) (disj : Bool) : Nat × List W :=
  let a := inputWire i
  let b := inputWire j
  let fresh := a5 disj a b
  let parent := firstPins (keep ||| (2^i) ||| (2^j))
  let initial := pL (gridCuts.map fun e => 16 + (12 - e.2)) - it parent
  let price := initial + (a.c &&& b.c) - fresh.c
    - (if keep.testBit i then a.c else 0) - (if keep.testBit j then b.c else 0)
  (price, ar fresh (firstPins keep))

abbrev firstRunner := Nat → Nat → List W → Bool
structure rejectedStart (f : firstRunner) where
  count : Nat
  budget : Nat
  wires : List W
  checked : f count budget wires = false

def closedStart {f : firstRunner} {n z : Nat} {ws : List W} (h : f n z ws = false) : rejectedStart f :=
  ⟨n,z,ws,h⟩

def omitStarts (f : firstRunner) : List (rejectedStart f) → firstRunner
  | [] => f
  | h :: hs => skipChild (omitStarts f hs) h.count h.budget h.wires

set_option maxHeartbeats 0 in
theorem omitStartsEq (f : firstRunner) (hs : List (rejectedStart f)) : omitStarts f hs = f := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [omitStarts, ih]
    exact skipChildEq _ _ _ _ h.checked

def child1 := afterFirstGate 987 2 5 true
abbrev wires1 := child1.2
abbrev budget1 := child1.1
def child2 := afterFirstGate 1019 2 5 true
abbrev wires2 := child2.2
abbrev budget2 := child2.1

def plainStep (f : Nat → Nat → Nat → Nat → List W → Bool) (l m g k t n z : Nat) (v : List W) : Bool := @Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>mv f l m g k t z n o tw2 v y)) (f8 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)
def orderedStep (f : Nat → Nat → Nat → Nat → List W → Bool) (plain : Nat → Nat → Nat → Nat → List W → Bool) (l m g k t n z : Nat) (v : List W) : Bool := @Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (mv plain l m g k t z n o tw2 v y) true (gy (k5 v) (f (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v pu))) (f8 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)

theorem orderedStepEq (l m g K fuel k t n z : Nat) (v : List W) :
    dn l m g K (fuel+1) k t n z v =
    orderedStep (dn l m g K fuel) (gq l m g K) l m g k t n z v := rfl
theorem plainStepEq (l m g fuel k t n z : Nat) (v : List W) :
    gq l m g (fuel+1) k t n z v =
    plainStep (gq l m g fuel) l m g k t n z v := rfl

def skipState (f : Nat → Nat → Nat → Nat → List W → Bool) (a b c d : Nat) (xs : List W)
    (k t n z : Nat) (v : List W) : Bool :=
  if k=a ∧ t=b ∧ childKey n z v = childKey c d xs then false else f k t n z v
theorem skipStateEq (f : Nat → Nat → Nat → Nat → List W → Bool) (a b c d : Nat) (xs : List W)
    (closed : f a b c d xs = false) : skipState f a b c d xs = f := by
  funext k t n z v
  unfold skipState
  split
  next h =>
    obtain ⟨rfl,rfl,key⟩ := h
    obtain ⟨rfl,rfl,rfl⟩ := childKeyEq key
    exact closed.symm
  next => rfl

def branchG : Nat := pL (gridCuts.map fun _ => 16)
def runOrdered (fuel : Nat) := dn (lz 0) (mz 0) branchG 12 fuel
def runPlain (fuel : Nat) := gq (lz 0) (mz 0) branchG fuel
def atPin (v : List W) (i : Nat) : W := v.getD i (inputWire 0)
def rankWire (x : W) (rank : Nat) : W := { x with r := rank }
def invertWire (x : W) (rank : Nat) : W := nv (lz 0) (x.s ^^^ mz 0) x.b x.a x.c rank

def insertMoveWire (fresh : W) : List W → List W
  | [] => [fresh]
  | w :: ws => if Nat.ble w.s fresh.s then fresh :: w :: ws else w :: insertMoveWire fresh ws

def moveResult (z : Nat) (v : List W) (tag : Nat) : Nat × List W :=
  let a := atPin v (tag % 16)
  let b := atPin v ((tag / 16) % 16)
  let fresh := au ((tag / 2048) % 8) (tag.testBit 8) a b
  let keepA := tag.testBit 9
  let keepB := tag.testBit 10
  let q := z + (a.c &&& b.c) - fresh.c - (if keepA then a.c else 0) - (if keepB then b.c else 0)
  let rest := v.filter fun w => (w.s != a.s || keepA) && (w.s != b.s || keepB)
  (q, insertMoveWire fresh rest)

abbrev searchContinuation := Nat → Nat → Nat → Nat → List W → Bool
def movesRejected (f : searchContinuation) (k t z : Nat) (v : List W) (tags : List Nat) : Bool :=
  tags.all fun tag =>
    let p := moveResult z v tag
    !(f k t p.2.length p.1 p.2)

def skipMoves (f : searchContinuation) (k t z : Nat) (v : List W) : List Nat → searchContinuation
  | [] => f
  | tag :: tags =>
    let p := moveResult z v tag
    skipState (skipMoves f k t z v tags) k t p.2.length p.1 p.2

theorem skipMovesEq (f : searchContinuation) (k t z : Nat) (v : List W) (tags : List Nat)
    (h : movesRejected f k t z v tags = true) : skipMoves f k t z v tags = f := by
  induction tags with
  | nil => rfl
  | cons tag tags ih =>
    simp only [movesRejected, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [skipMoves, ih h.2]
    exact skipStateEq _ _ _ _ _ _ h.1

theorem moveBatchJoin (f : searchContinuation) (k t z : Nat) (v : List W) (a b : List Nat)
    (x : movesRejected f k t z v a = true) (y : movesRejected f k t z v b = true) :
    movesRejected f k t z v (a ++ b) = true := by
  simpa only [movesRejected,List.all_append,Bool.and_eq_true] using And.intro x y

set_option maxHeartbeats 0 in
theorem movesMeet {f : searchContinuation} {k t z : Nat} {v : List W} {a b : List Nat}
    (left : movesRejected f k t z v a = true) (right : movesRejected f k t z v b = true) :
    movesRejected f k t z v (a ++ b) = true := moveBatchJoin _ _ _ _ _ _ _ left right

theorem move1b0p0 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [16,49,67,272] = true := by decide +kernel
theorem move1b0p1 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [288,305,306,320,323] = true := by decide +kernel
theorem move1b0p2 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [373,385,386,388,784] = true := by decide +kernel
theorem move1b0p3 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [800,801,816,817,832] = true := by decide +kernel
theorem move1b0p4 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [833,835,848,849,851] = true := by decide +kernel
theorem move1b0p5 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [852,880,881,883,884] = true := by decide +kernel
theorem move1b0p6 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [885,896,897,899,900] = true := by decide +kernel
theorem move1b0p7 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [901,1296,1328,1329,1330] = true := by decide +kernel
theorem move1b0p8 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1344,1345,1346,1347] = true := by decide +kernel
theorem move1b0p9 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1360,1361,1362,1363,1364] = true := by decide +kernel
theorem move1b0p10 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1392,1393,1394,1395,1396] = true := by decide +kernel
theorem move1b0p11 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1397,1408,1409,1410,1411] = true := by decide +kernel
theorem move1b0p12 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1412,1413,1808,1840,1856] = true := by decide +kernel
theorem move1b0p13 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1857,1859,1872,1873,1875] = true := by decide +kernel
theorem move1b0p14 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1876,1904,1905,1907,1908] = true := by decide +kernel
theorem move1b0p15 : movesRejected (runOrdered 11) 10 1 budget1 wires1 [1909,1920,1921,1923,1925] = true := by decide +kernel
theorem move1b1p0 : movesRejected (runPlain 12) 10 1 budget1 wires1 [118,613,864,865,867] = true := by decide +kernel
theorem move1b1p1 : movesRejected (runPlain 12) 10 1 budget1 wires1 [868,869,902,1376,1377] = true := by decide +kernel
theorem move1b1p2 : movesRejected (runPlain 12) 10 1 budget1 wires1 [1378,1379,1380,1398,1414] = true := by decide +kernel
theorem move1b1p3 : movesRejected (runPlain 12) 10 1 budget1 wires1 [1888,1889,1891,1892,1893,1926] = true := by decide +kernel
noncomputable def skip1 := skipMoves (runOrdered 11) 10 1 budget1 wires1 [16,49,67,272,288,305,306,320,323,373,385,386,388,784,800,801,816,817,832,833,835,848,849,851,852,880,881,883,884,885,896,897,899,900,901,1296,1328,1329,1330,1344,1345,1346,1347,1360,1361,1362,1363,1364,1392,1393,1394,1395,1396,1397,1408,1409,1410,1411,1412,1413,1808,1840,1856,1857,1859,1872,1873,1875,1876,1904,1905,1907,1908,1909,1920,1921,1923,1925]
set_option maxHeartbeats 0 in
theorem child3 : skip1 = runOrdered 11 := by
  unfold skip1
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet (movesMeet move1b0p0 move1b0p1) (movesMeet move1b0p2 move1b0p3)) (movesMeet (movesMeet move1b0p4 move1b0p5) (movesMeet move1b0p6 move1b0p7))) (movesMeet (movesMeet (movesMeet move1b0p8 move1b0p9) (movesMeet move1b0p10 move1b0p11)) (movesMeet (movesMeet move1b0p12 move1b0p13) (movesMeet move1b0p14 move1b0p15))))
noncomputable def skip2 := skipMoves (runPlain 12) 10 1 budget1 wires1 [118,613,864,865,867,868,869,902,1376,1377,1378,1379,1380,1398,1414,1888,1889,1891,1892,1893,1926]
set_option maxHeartbeats 0 in
theorem child4 : skip2 = runPlain 12 := by
  unfold skip2
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move1b1p0 move1b1p1) (movesMeet move1b1p2 move1b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child5 : firstSearch gridCuts 9 budget1 wires1 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 9 budget1 wires1 = false
  rw [← child3, ← child4]
  decide +kernel

theorem child6 : firstSearch gridCuts 9 budget1 wires1 = false := child5

theorem child7 : firstSearch gridCuts 10 budget2 wires2 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child8 : chkSupport [] gridCuts 0 12 1 (2^305) 0 1690 2039 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child6,closedStart child7]]
  decide +kernel

def run23Mask : Nat := (2^305)
set_option maxHeartbeats 0 in
theorem run23Part0 : checkedInterval 1 run23Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run23Part1 : checkedInterval 1 run23Mask 0 509 1061 := by apply fourSlices 786 908 970 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run23Part2 : checkedInterval 1 run23Mask 0 1061 1543 := by apply fourSlices 1147 1267 1329 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run23Part3 : checkedInterval 1 run23Mask 0 1543 2039 := (splitAt 1629 (splitAt 1628 (by decide +kernel) (by decide +kernel)) (splitAt 1690 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child8⟩)))
theorem resolvedH305 : chk [] gridCuts 0 12 1 (2^305) 0 = false := intervalsComplete (splitAt 1061 (splitAt 509 run23Part0 run23Part1) (splitAt 1543 run23Part2 run23Part3))

def child9 := afterFirstGate 979 3 5 true
abbrev wires3 := child9.2
abbrev budget3 := child9.1
def child10 := afterFirstGate 987 3 5 true
abbrev wires4 := child10.2
abbrev budget4 := child10.1
def child11 := afterFirstGate 1011 3 5 true
abbrev wires5 := child11.2
abbrev budget5 := child11.1
def child12 := afterFirstGate 1019 3 5 true
abbrev wires6 := child12.2
abbrev budget6 := child12.1

theorem move2b0p0 : movesRejected (runOrdered 11) 10 1 budget3 wires3 [353,370,784,800,801,832,833,848] = true := by decide +kernel
theorem move2b0p1 : movesRejected (runOrdered 11) 10 1 budget3 wires3 [849,864,865,880,881,1344,1345,1346] = true := by decide +kernel
theorem move2b0p2 : movesRejected (runOrdered 11) 10 1 budget3 wires3 [1361,1362,1376,1377,1378,1392,1393,1394] = true := by decide +kernel
theorem move2b0p3 : movesRejected (runOrdered 11) 10 1 budget3 wires3 [1808,1856,1857,1872] = true := by decide +kernel
theorem move2b0p4 : movesRejected (runOrdered 11) 10 1 budget3 wires3 [1873,1888,1889,1904,1905] = true := by decide +kernel
theorem move2b1p0 : movesRejected (runPlain 12) 10 1 budget3 wires3 [579,595,611,816] = true := by decide +kernel
theorem move2b1p1 : movesRejected (runPlain 12) 10 1 budget3 wires3 [851,883,1073,1328,1330] = true := by decide +kernel
theorem move2b1p2 : movesRejected (runPlain 12) 10 1 budget3 wires3 [1379,1395,1619,1840] = true := by decide +kernel
theorem move2b1p3 : movesRejected (runPlain 12) 10 1 budget3 wires3 [1841,1859,1875,1891,1907] = true := by decide +kernel
noncomputable def skip3 := skipMoves (runOrdered 11) 10 1 budget3 wires3 [353,370,784,800,801,832,833,848,849,864,865,880,881,1344,1345,1346,1361,1362,1376,1377,1378,1392,1393,1394,1808,1856,1857,1872,1873,1888,1889,1904,1905]
set_option maxHeartbeats 0 in
theorem child13 : skip3 = runOrdered 11 := by
  unfold skip3
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move2b0p0 move2b0p1) (movesMeet move2b0p2 (movesMeet move2b0p3 move2b0p4)))
noncomputable def skip4 := skipMoves (runPlain 12) 10 1 budget3 wires3 [579,595,611,816,851,883,1073,1328,1330,1379,1395,1619,1840,1841,1859,1875,1891,1907]
set_option maxHeartbeats 0 in
theorem child14 : skip4 = runPlain 12 := by
  unfold skip4
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move2b1p0 move2b1p1) (movesMeet move2b1p2 move2b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child15 : firstSearch gridCuts 8 budget3 wires3 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 8 budget3 wires3 = false
  rw [← child13, ← child14]
  decide +kernel

theorem child16 : firstSearch gridCuts 8 budget3 wires3 = false := child15

theorem child17 : firstSearch gridCuts 9 budget4 wires4 = false := by decide +kernel

theorem child18 : firstSearch gridCuts 9 budget5 wires5 = false := by decide +kernel

theorem child19 : firstSearch gridCuts 10 budget6 wires6 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child20 : chkSupport [] gridCuts 0 12 1 (2^33) 0 77 133 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child16,closedStart child17,closedStart child18,closedStart child19]]
  decide +kernel

def child21 := afterFirstGate 982 3 5 true
abbrev wires7 := child21.2
abbrev budget7 := child21.1
def child22 := afterFirstGate 990 3 5 true
abbrev wires8 := child22.2
abbrev budget8 := child22.1
def child23 := afterFirstGate 1014 3 5 true
abbrev wires9 := child23.2
abbrev budget9 := child23.1
def child24 := afterFirstGate 1022 3 5 true
abbrev wires10 := child24.2
abbrev budget10 := child24.1

theorem child25 : firstSearch gridCuts 8 budget7 wires7 = false := by decide +kernel

theorem child26 : firstSearch gridCuts 9 budget8 wires8 = false := by decide +kernel

theorem child27 : firstSearch gridCuts 9 budget9 wires9 = false := by decide +kernel

theorem child28 : firstSearch gridCuts 10 budget10 wires10 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child29 : chkSupport [] gridCuts 0 12 1 (2^33) 0 1018 1061 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child25,closedStart child26,closedStart child27,closedStart child28]]
  decide +kernel

def child30 := afterFirstGate 983 3 5 false
abbrev wires11 := child30.2
abbrev budget11 := child30.1
def child31 := afterFirstGate 983 3 5 true
abbrev wires12 := child31.2
abbrev budget12 := child31.1
def child32 := afterFirstGate 991 3 5 true
abbrev wires13 := child32.2
abbrev budget13 := child32.1
def child33 := afterFirstGate 1015 3 5 true
abbrev wires14 := child33.2
abbrev budget14 := child33.1
def child34 := afterFirstGate 1023 3 5 true
abbrev wires15 := child34.2
abbrev budget15 := child34.1

theorem child35 : firstSearch gridCuts 9 budget11 wires11 = false := by decide +kernel

theorem move3b0p0 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [288,336,354,369,386] = true := by decide +kernel
theorem move3b0p1 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [784,800,801,832,833] = true := by decide +kernel
theorem move3b0p2 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [848,849,864,865,880] = true := by decide +kernel
theorem move3b0p3 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [881,896,897,1296,1344] = true := by decide +kernel
theorem move3b0p4 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [1345,1346,1360,1361,1362] = true := by decide +kernel
theorem move3b0p5 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [1392,1393,1394,1408,1409] = true := by decide +kernel
theorem move3b0p6 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [1410,1808,1856,1857,1872] = true := by decide +kernel
theorem move3b0p7 : movesRejected (runOrdered 11) 10 1 budget12 wires12 [1873,1904,1905,1920,1921] = true := by decide +kernel
theorem move3b1p0 : movesRejected (runPlain 12) 10 1 budget12 wires12 [579,595,627,643,816,817] = true := by decide +kernel
theorem move3b1p1 : movesRejected (runPlain 12) 10 1 budget12 wires12 [851,867,899,1072,1073,1107] = true := by decide +kernel
theorem move3b1p2 : movesRejected (runPlain 12) 10 1 budget12 wires12 [1328,1330,1347,1363,1395,1411] = true := by decide +kernel
theorem move3b1p3 : movesRejected (runPlain 12) 10 1 budget12 wires12 [1619,1840,1841,1859,1875,1907,1923] = true := by decide +kernel
noncomputable def skip5 := skipMoves (runOrdered 11) 10 1 budget12 wires12 [288,336,354,369,386,784,800,801,832,833,848,849,864,865,880,881,896,897,1296,1344,1345,1346,1360,1361,1362,1392,1393,1394,1408,1409,1410,1808,1856,1857,1872,1873,1904,1905,1920,1921]
set_option maxHeartbeats 0 in
theorem child36 : skip5 = runOrdered 11 := by
  unfold skip5
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet move3b0p0 move3b0p1) (movesMeet move3b0p2 move3b0p3)) (movesMeet (movesMeet move3b0p4 move3b0p5) (movesMeet move3b0p6 move3b0p7)))
noncomputable def skip6 := skipMoves (runPlain 12) 10 1 budget12 wires12 [579,595,627,643,816,817,851,867,899,1072,1073,1107,1328,1330,1347,1363,1395,1411,1619,1840,1841,1859,1875,1907,1923]
set_option maxHeartbeats 0 in
theorem child37 : skip6 = runPlain 12 := by
  unfold skip6
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move3b1p0 move3b1p1) (movesMeet move3b1p2 move3b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child38 : firstSearch gridCuts 9 budget12 wires12 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 9 budget12 wires12 = false
  rw [← child36, ← child37]
  decide +kernel

theorem child39 : firstSearch gridCuts 9 budget12 wires12 = false := child38

theorem child40 : firstSearch gridCuts 10 budget13 wires13 = false := by decide +kernel

theorem child41 : firstSearch gridCuts 10 budget14 wires14 = false := by decide +kernel

theorem child42 : firstSearch gridCuts 11 budget15 wires15 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child43 : chkSupport [] gridCuts 0 12 1 (2^33) 0 1690 2039 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child35,closedStart child39,closedStart child40,closedStart child41,closedStart child42]]
  decide +kernel

def run24Mask : Nat := (2^33)
set_option maxHeartbeats 0 in
theorem run24Part0 : checkedInterval 1 run24Mask 0 0 188 := (splitAt 133 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child20⟩)) (splitAt 140 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run24Part1 : checkedInterval 1 run24Mask 0 188 956 := by apply fourSlices 427 700 860 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run24Part2 : checkedInterval 1 run24Mask 0 956 1329 := (splitAt 1061 (splitAt 1018 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child29⟩)) (splitAt 1147 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run24Part3 : checkedInterval 1 run24Mask 0 1329 1690 := by apply fourSlices 1543 1628 1629 <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem run24Part4 : checkedInterval 1 run24Mask 0 1690 2039 := (show checkedInterval _ _ _ _ _ from ⟨by decide,child43⟩)
theorem resolvedH33 : chk [] gridCuts 0 12 1 (2^33) 0 = false := intervalsComplete (splitAt 956 (splitAt 188 run24Part0 run24Part1) (splitAt 1329 run24Part2 (splitAt 1690 run24Part3 run24Part4)))

def run25Mask : Nat := (2^341)
set_option maxHeartbeats 0 in
theorem run25Part0 : checkedInterval 1 run25Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run25Part1 : checkedInterval 1 run25Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run25Part2 : checkedInterval 1 run25Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem resolvedH341 : chk [] gridCuts 0 12 1 (2^341) 0 = false := intervalsComplete (splitAt 509 run25Part0 (splitAt 1267 run25Part1 run25Part2))

def child44 := afterFirstGate 506 0 9 true
abbrev wires16 := child44.2
abbrev budget16 := child44.1
def child45 := afterFirstGate 1018 0 9 true
abbrev wires17 := child45.2
abbrev budget17 := child45.1
def child46 := afterFirstGate 507 0 9 true
abbrev wires18 := child46.2
abbrev budget18 := child46.1
def child47 := afterFirstGate 1019 0 9 true
abbrev wires19 := child47.2
abbrev budget19 := child47.1

theorem child48 : firstSearch gridCuts 8 budget16 wires16 = false := by decide +kernel

theorem child49 : firstSearch gridCuts 9 budget17 wires17 = false := by decide +kernel

theorem child50 : firstSearch gridCuts 9 budget18 wires18 = false := by decide +kernel

theorem child51 : firstSearch gridCuts 10 budget19 wires19 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child52 : chkSupport [] gridCuts 0 12 1 (2^351) 0 77 78 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child48,closedStart child49,closedStart child50,closedStart child51]]
  decide +kernel

def run26Mask : Nat := (2^351)
set_option maxHeartbeats 0 in
theorem run26Part0 : checkedInterval 1 run26Mask 0 0 84 := (splitAt 78 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child52⟩)) (splitAt 80 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run26Part1 : checkedInterval 1 run26Mask 0 84 140 := by apply fourSlices 91 105 133 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run26Part2 : checkedInterval 1 run26Mask 0 140 786 := by apply fourSlices 188 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run26Part3 : checkedInterval 1 run26Mask 0 786 1329 := by apply fourSlices 908 1061 1267 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run26Part4 : checkedInterval 1 run26Mask 0 1329 2039 := (splitAt 1543 (by decide +kernel) (splitAt 1628 (by decide +kernel) (by decide +kernel)))
theorem resolvedH351 : chk [] gridCuts 0 12 1 (2^351) 0 = false := intervalsComplete (splitAt 140 (splitAt 84 run26Part0 run26Part1) (splitAt 786 run26Part2 (splitAt 1329 run26Part3 run26Part4)))

def child53 := afterFirstGate 889 1 7 true
abbrev wires20 := child53.2
abbrev budget20 := child53.1
def child54 := afterFirstGate 1017 1 7 true
abbrev wires21 := child54.2
abbrev budget21 := child54.1
def child55 := afterFirstGate 891 1 7 true
abbrev wires22 := child55.2
abbrev budget22 := child55.1
def child56 := afterFirstGate 1019 1 7 true
abbrev wires23 := child56.2
abbrev budget23 := child56.1

theorem move4b0p0 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [355,784] = true := by decide +kernel
theorem move4b0p1 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [800,801] = true := by decide +kernel
theorem move4b0p2 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [816,848,849,851,864] = true := by decide +kernel
theorem move4b0p3 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [865,867,880,881,883] = true := by decide +kernel
theorem move4b0p4 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [1328,1329,1330,1361,1362] = true := by decide +kernel
theorem move4b0p5 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [1376,1377,1378,1379] = true := by decide +kernel
theorem move4b0p6 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [1392,1393,1394,1395,1808] = true := by decide +kernel
theorem move4b0p7 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [1840,1872,1873,1875,1888] = true := by decide +kernel
theorem move4b0p8 : movesRejected (runOrdered 11) 10 1 budget20 wires20 [1889,1891,1904,1905,1907] = true := by decide +kernel
theorem move4b1p0 : movesRejected (runPlain 12) 10 1 budget20 wires20 [596,612,628,832] = true := by decide +kernel
theorem move4b1p1 : movesRejected (runPlain 12) 10 1 budget20 wires20 [833,835,1089,1344,1345] = true := by decide +kernel
theorem move4b1p2 : movesRejected (runPlain 12) 10 1 budget20 wires20 [1346,1364,1396,1620,1856] = true := by decide +kernel
theorem move4b1p3 : movesRejected (runPlain 12) 10 1 budget20 wires20 [1857,1859,1876,1892,1908] = true := by decide +kernel
noncomputable def skip7 := skipMoves (runOrdered 11) 10 1 budget20 wires20 [355,784,800,801,816,848,849,851,864,865,867,880,881,883,1328,1329,1330,1361,1362,1376,1377,1378,1379,1392,1393,1394,1395,1808,1840,1872,1873,1875,1888,1889,1891,1904,1905,1907]
set_option maxHeartbeats 0 in
theorem child57 : skip7 = runOrdered 11 := by
  unfold skip7
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet move4b0p0 move4b0p1) (movesMeet move4b0p2 move4b0p3)) (movesMeet (movesMeet move4b0p4 move4b0p5) (movesMeet move4b0p6 (movesMeet move4b0p7 move4b0p8))))
noncomputable def skip8 := skipMoves (runPlain 12) 10 1 budget20 wires20 [596,612,628,832,833,835,1089,1344,1345,1346,1364,1396,1620,1856,1857,1859,1876,1892,1908]
set_option maxHeartbeats 0 in
theorem child58 : skip8 = runPlain 12 := by
  unfold skip8
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move4b1p0 move4b1p1) (movesMeet move4b1p2 move4b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child59 : firstSearch gridCuts 8 budget20 wires20 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 8 budget20 wires20 = false
  rw [← child57, ← child58]
  decide +kernel

theorem child60 : firstSearch gridCuts 8 budget20 wires20 = false := child59

theorem child61 : firstSearch gridCuts 9 budget21 wires21 = false := by decide +kernel

theorem child62 : firstSearch gridCuts 9 budget22 wires22 = false := by decide +kernel

theorem child63 : firstSearch gridCuts 10 budget23 wires23 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child64 : chkSupport [] gridCuts 0 12 1 (2^356) 0 77 133 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child60,closedStart child61,closedStart child62,closedStart child63]]
  decide +kernel

def child65 := afterFirstGate 829 1 7 true
abbrev wires24 := child65.2
abbrev budget24 := child65.1
def child66 := afterFirstGate 957 1 7 true
abbrev wires25 := child66.2
abbrev budget25 := child66.1
def child67 := afterFirstGate 831 1 7 true
abbrev wires26 := child67.2
abbrev budget26 := child67.1
def child68 := afterFirstGate 959 1 7 true
abbrev wires27 := child68.2
abbrev budget27 := child68.1

theorem child69 : firstSearch gridCuts 8 budget24 wires24 = false := by decide +kernel

theorem child70 : firstSearch gridCuts 9 budget25 wires25 = false := by decide +kernel

theorem child71 : firstSearch gridCuts 9 budget26 wires26 = false := by decide +kernel

theorem child72 : firstSearch gridCuts 10 budget27 wires27 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child73 : chkSupport [] gridCuts 0 12 1 (2^356) 0 1061 1147 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child69,closedStart child70,closedStart child71,closedStart child72]]
  decide +kernel

def child74 := afterFirstGate 813 1 7 true
abbrev wires28 := child74.2
abbrev budget28 := child74.1
def child75 := afterFirstGate 941 1 7 true
abbrev wires29 := child75.2
abbrev budget29 := child75.1
def child76 := afterFirstGate 815 1 7 true
abbrev wires30 := child76.2
abbrev budget30 := child76.1
def child77 := afterFirstGate 943 1 7 true
abbrev wires31 := child77.2
abbrev budget31 := child77.1

theorem child78 : firstSearch gridCuts 7 budget28 wires28 = false := by decide +kernel

theorem child79 : firstSearch gridCuts 8 budget29 wires29 = false := by decide +kernel

theorem child80 : firstSearch gridCuts 8 budget30 wires30 = false := by decide +kernel

theorem child81 : firstSearch gridCuts 9 budget31 wires31 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child82 : chkSupport [] gridCuts 0 12 1 (2^356) 0 1543 1573 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child78,closedStart child79,closedStart child80,closedStart child81]]
  decide +kernel

def child83 := afterFirstGate 893 1 7 false
abbrev wires32 := child83.2
abbrev budget32 := child83.1
def child84 := afterFirstGate 893 1 7 true
abbrev wires33 := child84.2
abbrev budget33 := child84.1
def child85 := afterFirstGate 1021 1 7 true
abbrev wires34 := child85.2
abbrev budget34 := child85.1
def child86 := afterFirstGate 895 1 7 true
abbrev wires35 := child86.2
abbrev budget35 := child86.1
def child87 := afterFirstGate 1023 1 7 true
abbrev wires36 := child87.2
abbrev budget36 := child87.1

theorem child88 : firstSearch gridCuts 9 budget32 wires32 = false := by decide +kernel

theorem child89 : firstSearch gridCuts 9 budget33 wires33 = false := by decide +kernel

theorem child90 : firstSearch gridCuts 10 budget34 wires34 = false := by decide +kernel

theorem child91 : firstSearch gridCuts 10 budget35 wires35 = false := by decide +kernel

theorem child92 : firstSearch gridCuts 11 budget36 wires36 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child93 : chkSupport [] gridCuts 0 12 1 (2^356) 0 1690 2039 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child88,closedStart child89,closedStart child90,closedStart child91,closedStart child92]]
  decide +kernel

def run27Mask : Nat := (2^356)
set_option maxHeartbeats 0 in
theorem run27Part0 : checkedInterval 1 run27Mask 0 0 188 := (splitAt 133 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child64⟩)) (splitAt 140 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run27Part1 : checkedInterval 1 run27Mask 0 188 956 := by apply fourSlices 427 700 860 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run27Part2 : checkedInterval 1 run27Mask 0 956 1329 := (splitAt 1061 (splitAt 1018 (by decide +kernel) (by decide +kernel)) (splitAt 1147 (show checkedInterval _ _ _ _ _ from ⟨by decide,child73⟩) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run27Part3 : checkedInterval 1 run27Mask 0 1329 1629 := (splitAt 1573 (splitAt 1543 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child82⟩)) (splitAt 1628 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run27Part4 : checkedInterval 1 run27Mask 0 1629 2039 := (splitAt 1690 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child93⟩))
theorem resolvedH356 : chk [] gridCuts 0 12 1 (2^356) 0 = false := intervalsComplete (splitAt 956 (splitAt 188 run27Part0 run27Part1) (splitAt 1329 run27Part2 (splitAt 1629 run27Part3 run27Part4)))

def run28Mask : Nat := (2^463)
set_option maxHeartbeats 0 in
theorem run28Part0 : checkedInterval 1 run28Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run28Part1 : checkedInterval 1 run28Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run28Part2 : checkedInterval 1 run28Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem resolvedH463 : chk [] gridCuts 0 12 1 (2^463) 0 = false := intervalsComplete (splitAt 509 run28Part0 (splitAt 1267 run28Part1 run28Part2))

def child94 := afterFirstGate 503 3 9 false
abbrev wires37 := child94.2
abbrev budget37 := child94.1
def child95 := afterFirstGate 1015 3 9 false
abbrev wires38 := child95.2
abbrev budget38 := child95.1
def child96 := afterFirstGate 503 3 9 true
abbrev wires39 := child96.2
abbrev budget39 := child96.1
def child97 := afterFirstGate 511 3 9 true
abbrev wires40 := child97.2
abbrev budget40 := child97.1
def child98 := afterFirstGate 1015 3 9 true
abbrev wires41 := child98.2
abbrev budget41 := child98.1
def child99 := afterFirstGate 1023 3 9 true
abbrev wires42 := child99.2
abbrev budget42 := child99.1

theorem child100 : firstSearch gridCuts 9 budget37 wires37 = false := by decide +kernel

theorem child101 : firstSearch gridCuts 10 budget38 wires38 = false := by decide +kernel

theorem child102 : firstSearch gridCuts 9 budget39 wires39 = false := by decide +kernel

theorem child103 : firstSearch gridCuts 10 budget40 wires40 = false := by decide +kernel

theorem child104 : firstSearch gridCuts 10 budget41 wires41 = false := by decide +kernel

theorem child105 : firstSearch gridCuts 11 budget42 wires42 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child106 : chkSupport [] gridCuts 0 12 1 (2^480) 0 1690 1691 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child100,closedStart child101,closedStart child102,closedStart child103,closedStart child104,closedStart child105]]
  decide +kernel

def run29Mask : Nat := (2^480)
set_option maxHeartbeats 0 in
theorem run29Part0 : checkedInterval 1 run29Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run29Part1 : checkedInterval 1 run29Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run29Part2 : checkedInterval 1 run29Mask 0 1267 1629 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run29Part3 : checkedInterval 1 run29Mask 0 1629 1695 := (splitAt 1691 (splitAt 1690 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child106⟩)) (splitAt 1692 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run29Part4 : checkedInterval 1 run29Mask 0 1695 1777 := by apply fourSlices 1700 1711 1733 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run29Part5 : checkedInterval 1 run29Mask 0 1777 2039 := (splitAt 1864 (by decide +kernel) (by decide +kernel))
theorem resolvedH480 : chk [] gridCuts 0 12 1 (2^480) 0 = false := intervalsComplete (splitAt 1629 (splitAt 509 run29Part0 (splitAt 1267 run29Part1 run29Part2)) (splitAt 1695 run29Part3 (splitAt 1777 run29Part4 run29Part5)))

def child107 := afterFirstGate 986 0 5 true
abbrev wires43 := child107.2
abbrev budget43 := child107.1
def child108 := afterFirstGate 1018 0 5 true
abbrev wires44 := child108.2
abbrev budget44 := child108.1
def child109 := afterFirstGate 987 0 5 true
abbrev wires45 := child109.2
abbrev budget45 := child109.1
def child110 := afterFirstGate 1019 0 5 true
abbrev wires46 := child110.2
abbrev budget46 := child110.1

theorem move5b0p0 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [306,356,357,784,800,801] = true := by decide +kernel
theorem move5b0p1 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [816,832,833,835,848,849] = true := by decide +kernel
theorem move5b0p2 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [851,852,864,865,867,868] = true := by decide +kernel
theorem move5b0p3 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [869,1328,1329,1330,1344,1345] = true := by decide +kernel
theorem move5b0p4 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [1346,1361,1362,1364,1376,1377] = true := by decide +kernel
theorem move5b0p5 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [1378,1379,1380,1381,1808,1840] = true := by decide +kernel
theorem move5b0p6 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [1856,1857,1859,1872,1873,1875] = true := by decide +kernel
theorem move5b0p7 : movesRejected (runOrdered 11) 10 1 budget43 wires43 [1876,1888,1889,1891,1892,1893] = true := by decide +kernel
theorem move5b1p0 : movesRejected (runPlain 12) 10 1 budget43 wires43 [880,881,883,885,886] = true := by decide +kernel
theorem move5b1p1 : movesRejected (runPlain 12) 10 1 budget43 wires43 [1137,1140,1141,1142,1392] = true := by decide +kernel
theorem move5b1p2 : movesRejected (runPlain 12) 10 1 budget43 wires43 [1393,1394,1395,1653,1904] = true := by decide +kernel
theorem move5b1p3 : movesRejected (runPlain 12) 10 1 budget43 wires43 [1905,1907,1908,1909,1910] = true := by decide +kernel
noncomputable def skip9 := skipMoves (runOrdered 11) 10 1 budget43 wires43 [306,356,357,784,800,801,816,832,833,835,848,849,851,852,864,865,867,868,869,1328,1329,1330,1344,1345,1346,1361,1362,1364,1376,1377,1378,1379,1380,1381,1808,1840,1856,1857,1859,1872,1873,1875,1876,1888,1889,1891,1892,1893]
set_option maxHeartbeats 0 in
theorem child111 : skip9 = runOrdered 11 := by
  unfold skip9
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet move5b0p0 move5b0p1) (movesMeet move5b0p2 move5b0p3)) (movesMeet (movesMeet move5b0p4 move5b0p5) (movesMeet move5b0p6 move5b0p7)))
noncomputable def skip10 := skipMoves (runPlain 12) 10 1 budget43 wires43 [880,881,883,885,886,1137,1140,1141,1142,1392,1393,1394,1395,1653,1904,1905,1907,1908,1909,1910]
set_option maxHeartbeats 0 in
theorem child112 : skip10 = runPlain 12 := by
  unfold skip10
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move5b1p0 move5b1p1) (movesMeet move5b1p2 move5b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child113 : firstSearch gridCuts 8 budget43 wires43 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 8 budget43 wires43 = false
  rw [← child111, ← child112]
  decide +kernel

theorem child114 : firstSearch gridCuts 8 budget43 wires43 = false := child113

theorem child115 : firstSearch gridCuts 9 budget44 wires44 = false := by decide +kernel

theorem child116 : firstSearch gridCuts 9 budget45 wires45 = false := by decide +kernel

theorem child117 : firstSearch gridCuts 10 budget46 wires46 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child118 : chkSupport [] gridCuts 0 12 1 (2^496) 0 77 133 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child114,closedStart child115,closedStart child116,closedStart child117]]
  decide +kernel

def child119 := afterFirstGate 926 0 5 true
abbrev wires47 := child119.2
abbrev budget47 := child119.1
def child120 := afterFirstGate 958 0 5 true
abbrev wires48 := child120.2
abbrev budget48 := child120.1
def child121 := afterFirstGate 927 0 5 true
abbrev wires49 := child121.2
abbrev budget49 := child121.1
def child122 := afterFirstGate 959 0 5 true
abbrev wires50 := child122.2
abbrev budget50 := child122.1

theorem move6b0p0 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [33,272,337,355,784,800] = true := by decide +kernel
theorem move6b0p1 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [801,817,833,834,835,848] = true := by decide +kernel
theorem move6b0p2 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [849,850,851,852,864,865] = true := by decide +kernel
theorem move6b0p3 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [866,867,868,1057,1296,1312,1328] = true := by decide +kernel
theorem move6b0p4 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [1329,1330,1344,1345,1346,1347] = true := by decide +kernel
theorem move6b0p5 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [1376,1377,1378,1379,1381,1808] = true := by decide +kernel
theorem move6b0p6 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [1824,1840,1841,1842,1856,1857] = true := by decide +kernel
theorem move6b0p7 : movesRejected (runOrdered 11) 10 1 budget47 wires47 [1858,1859,1888,1889,1890,1891,1892] = true := by decide +kernel
theorem move6b1p0 : movesRejected (runPlain 12) 10 1 budget47 wires47 [881,882,883,884] = true := by decide +kernel
theorem move6b1p1 : movesRejected (runPlain 12) 10 1 budget47 wires47 [1136,1138,1142,1392,1393] = true := by decide +kernel
theorem move6b1p2 : movesRejected (runPlain 12) 10 1 budget47 wires47 [1394,1397,1652,1904] = true := by decide +kernel
theorem move6b1p3 : movesRejected (runPlain 12) 10 1 budget47 wires47 [1905,1906,1907,1908,1910] = true := by decide +kernel
noncomputable def skip11 := skipMoves (runOrdered 11) 10 1 budget47 wires47 [33,272,337,355,784,800,801,817,833,834,835,848,849,850,851,852,864,865,866,867,868,1057,1296,1312,1328,1329,1330,1344,1345,1346,1347,1376,1377,1378,1379,1381,1808,1824,1840,1841,1842,1856,1857,1858,1859,1888,1889,1890,1891,1892]
set_option maxHeartbeats 0 in
theorem child123 : skip11 = runOrdered 11 := by
  unfold skip11
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet move6b0p0 move6b0p1) (movesMeet move6b0p2 move6b0p3)) (movesMeet (movesMeet move6b0p4 move6b0p5) (movesMeet move6b0p6 move6b0p7)))
noncomputable def skip12 := skipMoves (runPlain 12) 10 1 budget47 wires47 [881,882,883,884,1136,1138,1142,1392,1393,1394,1397,1652,1904,1905,1906,1907,1908,1910]
set_option maxHeartbeats 0 in
theorem child124 : skip12 = runPlain 12 := by
  unfold skip12
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move6b1p0 move6b1p1) (movesMeet move6b1p2 move6b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child125 : firstSearch gridCuts 8 budget47 wires47 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 8 budget47 wires47 = false
  rw [← child123, ← child124]
  decide +kernel

theorem child126 : firstSearch gridCuts 8 budget47 wires47 = false := child125

theorem child127 : firstSearch gridCuts 9 budget48 wires48 = false := by decide +kernel

theorem child128 : firstSearch gridCuts 9 budget49 wires49 = false := by decide +kernel

theorem child129 : firstSearch gridCuts 10 budget50 wires50 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child130 : chkSupport [] gridCuts 0 12 1 (2^496) 0 1061 1147 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child126,closedStart child127,closedStart child128,closedStart child129]]
  decide +kernel

def child131 := afterFirstGate 734 0 5 true
abbrev wires51 := child131.2
abbrev budget51 := child131.1
def child132 := afterFirstGate 766 0 5 true
abbrev wires52 := child132.2
abbrev budget52 := child132.1
def child133 := afterFirstGate 735 0 5 true
abbrev wires53 := child133.2
abbrev budget53 := child133.1
def child134 := afterFirstGate 767 0 5 true
abbrev wires54 := child134.2
abbrev budget54 := child134.1

theorem child135 : firstSearch gridCuts 8 budget51 wires51 = false := by decide +kernel

theorem child136 : firstSearch gridCuts 9 budget52 wires52 = false := by decide +kernel

theorem child137 : firstSearch gridCuts 9 budget53 wires53 = false := by decide +kernel

theorem child138 : firstSearch gridCuts 10 budget54 wires54 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child139 : chkSupport [] gridCuts 0 12 1 (2^496) 0 1147 1267 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child135,closedStart child136,closedStart child137,closedStart child138]]
  decide +kernel

def child140 := afterFirstGate 922 0 5 true
abbrev wires55 := child140.2
abbrev budget55 := child140.1
def child141 := afterFirstGate 954 0 5 true
abbrev wires56 := child141.2
abbrev budget56 := child141.1
def child142 := afterFirstGate 923 0 5 true
abbrev wires57 := child142.2
abbrev budget57 := child142.1
def child143 := afterFirstGate 955 0 5 true
abbrev wires58 := child143.2
abbrev budget58 := child143.1

theorem child144 : firstSearch gridCuts 7 budget55 wires55 = false := by decide +kernel

theorem child145 : firstSearch gridCuts 8 budget56 wires56 = false := by decide +kernel

theorem child146 : firstSearch gridCuts 8 budget57 wires57 = false := by decide +kernel

theorem child147 : firstSearch gridCuts 9 budget58 wires58 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child148 : chkSupport [] gridCuts 0 12 1 (2^496) 0 1487 1543 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child144,closedStart child145,closedStart child146,closedStart child147]]
  decide +kernel

def child149 := afterFirstGate 910 0 5 true
abbrev wires59 := child149.2
abbrev budget59 := child149.1
def child150 := afterFirstGate 942 0 5 true
abbrev wires60 := child150.2
abbrev budget60 := child150.1
def child151 := afterFirstGate 911 0 5 true
abbrev wires61 := child151.2
abbrev budget61 := child151.1
def child152 := afterFirstGate 943 0 5 true
abbrev wires62 := child152.2
abbrev budget62 := child152.1

theorem child153 : firstSearch gridCuts 7 budget59 wires59 = false := by decide +kernel

theorem child154 : firstSearch gridCuts 8 budget60 wires60 = false := by decide +kernel

theorem child155 : firstSearch gridCuts 8 budget61 wires61 = false := by decide +kernel

theorem child156 : firstSearch gridCuts 9 budget62 wires62 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child157 : chkSupport [] gridCuts 0 12 1 (2^496) 0 1543 1573 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child153,closedStart child154,closedStart child155,closedStart child156]]
  decide +kernel

def child158 := afterFirstGate 990 0 5 false
abbrev wires63 := child158.2
abbrev budget63 := child158.1
def child159 := afterFirstGate 990 0 5 true
abbrev wires64 := child159.2
abbrev budget64 := child159.1
def child160 := afterFirstGate 1022 0 5 true
abbrev wires65 := child160.2
abbrev budget65 := child160.1
def child161 := afterFirstGate 991 0 5 true
abbrev wires66 := child161.2
abbrev budget66 := child161.1
def child162 := afterFirstGate 1023 0 5 true
abbrev wires67 := child162.2
abbrev budget67 := child162.1

theorem child163 : firstSearch gridCuts 9 budget63 wires63 = false := by decide +kernel

theorem move7b0p0 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [16,49,272,288,305,306,353,354] = true := by decide +kernel
theorem move7b0p1 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [372,373,784,800,801,816,817,832] = true := by decide +kernel
theorem move7b0p2 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [833,835,848,849,851,852,864,865] = true := by decide +kernel
theorem move7b0p3 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [867,868,869,880] = true := by decide +kernel
theorem move7b0p4 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [881,883,884,885,1296] = true := by decide +kernel
theorem move7b0p5 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [1328,1329,1330,1344,1345,1346,1347,1360] = true := by decide +kernel
theorem move7b0p6 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [1361,1362,1363,1364,1392,1393,1394,1395] = true := by decide +kernel
theorem move7b0p7 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [1396,1397,1398,1808,1840,1856,1857,1859] = true := by decide +kernel
theorem move7b0p8 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [1872,1873,1875,1876] = true := by decide +kernel
theorem move7b0p9 : movesRejected (runOrdered 11) 10 1 budget64 wires64 [1904,1905,1907,1908,1909] = true := by decide +kernel
theorem move7b1p0 : movesRejected (runPlain 12) 10 1 budget64 wires64 [645,896,897,899,900,901] = true := by decide +kernel
theorem move7b1p1 : movesRejected (runPlain 12) 10 1 budget64 wires64 [903,1152,1153,1155,1156,1157] = true := by decide +kernel
theorem move7b1p2 : movesRejected (runPlain 12) 10 1 budget64 wires64 [1159,1408,1409,1410,1411,1414] = true := by decide +kernel
theorem move7b1p3 : movesRejected (runPlain 12) 10 1 budget64 wires64 [1669,1920,1921,1923,1924,1925,1927] = true := by decide +kernel
noncomputable def skip13 := skipMoves (runOrdered 11) 10 1 budget64 wires64 [16,49,272,288,305,306,353,354,372,373,784,800,801,816,817,832,833,835,848,849,851,852,864,865,867,868,869,880,881,883,884,885,1296,1328,1329,1330,1344,1345,1346,1347,1360,1361,1362,1363,1364,1392,1393,1394,1395,1396,1397,1398,1808,1840,1856,1857,1859,1872,1873,1875,1876,1904,1905,1907,1908,1909]
set_option maxHeartbeats 0 in
theorem child164 : skip13 = runOrdered 11 := by
  unfold skip13
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet move7b0p0 move7b0p1) (movesMeet move7b0p2 (movesMeet move7b0p3 move7b0p4))) (movesMeet (movesMeet move7b0p5 move7b0p6) (movesMeet move7b0p7 (movesMeet move7b0p8 move7b0p9))))
noncomputable def skip14 := skipMoves (runPlain 12) 10 1 budget64 wires64 [645,896,897,899,900,901,903,1152,1153,1155,1156,1157,1159,1408,1409,1410,1411,1414,1669,1920,1921,1923,1924,1925,1927]
set_option maxHeartbeats 0 in
theorem child165 : skip14 = runPlain 12 := by
  unfold skip14
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet move7b1p0 move7b1p1) (movesMeet move7b1p2 move7b1p3))
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child166 : firstSearch gridCuts 9 budget64 wires64 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 9 budget64 wires64 = false
  rw [← child164, ← child165]
  decide +kernel

theorem child167 : firstSearch gridCuts 9 budget64 wires64 = false := child166

theorem child168 : firstSearch gridCuts 10 budget65 wires65 = false := by decide +kernel

theorem child169 : firstSearch gridCuts 10 budget66 wires66 = false := by decide +kernel

theorem child170 : firstSearch gridCuts 11 budget67 wires67 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child171 : chkSupport [] gridCuts 0 12 1 (2^496) 0 1690 2039 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child163,closedStart child167,closedStart child168,closedStart child169,closedStart child170]]
  decide +kernel

def run30Mask : Nat := (2^496)
set_option maxHeartbeats 0 in
theorem run30Part0 : checkedInterval 1 run30Mask 0 0 188 := (splitAt 133 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child118⟩)) (splitAt 140 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run30Part1 : checkedInterval 1 run30Mask 0 188 908 := by apply fourSlices 389 509 786 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run30Part2 : checkedInterval 1 run30Mask 0 908 1329 := (splitAt 1147 (splitAt 1061 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child130⟩)) (splitAt 1267 (show checkedInterval _ _ _ _ _ from ⟨by decide,child139⟩) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run30Part3 : checkedInterval 1 run30Mask 0 1329 1573 := (splitAt 1487 (splitAt 1352 (by decide +kernel) (by decide +kernel)) (splitAt 1543 (show checkedInterval _ _ _ _ _ from ⟨by decide,child148⟩) (show checkedInterval _ _ _ _ _ from ⟨by decide,child157⟩)))
set_option maxHeartbeats 0 in
theorem run30Part4 : checkedInterval 1 run30Mask 0 1573 2039 := (splitAt 1629 (splitAt 1628 (by decide +kernel) (by decide +kernel)) (splitAt 1690 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child171⟩)))
theorem resolvedH496 : chk [] gridCuts 0 12 1 (2^496) 0 = false := intervalsComplete (splitAt 908 (splitAt 188 run30Part0 run30Part1) (splitAt 1329 run30Part2 (splitAt 1573 run30Part3 run30Part4)))

def run31Mask : Nat := (2^500)
set_option maxHeartbeats 0 in
theorem run31Part0 : checkedInterval 1 run31Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run31Part1 : checkedInterval 1 run31Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run31Part2 : checkedInterval 1 run31Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem resolvedH500 : chk [] gridCuts 0 12 1 (2^500) 0 = false := intervalsComplete (splitAt 509 run31Part0 (splitAt 1267 run31Part1 run31Part2))

def run32Mask : Nat := (2^511)
set_option maxHeartbeats 0 in
theorem run32Part0 : checkedInterval 1 run32Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run32Part1 : checkedInterval 1 run32Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run32Part2 : checkedInterval 1 run32Mask 0 1267 2039 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
theorem resolvedH511 : chk [] gridCuts 0 12 1 (2^511) 0 = false := intervalsComplete (splitAt 509 run32Part0 (splitAt 1267 run32Part1 run32Part2))

def child172 := afterFirstGate 987 5 9 true
abbrev wires68 := child172.2
abbrev budget68 := child172.1
def child173 := afterFirstGate 507 5 9 true
abbrev wires69 := child173.2
abbrev budget69 := child173.1
def child174 := afterFirstGate 1019 5 9 true
abbrev wires70 := child174.2
abbrev budget70 := child174.1

theorem child175 : firstSearch gridCuts 9 budget68 wires68 = false := by decide +kernel

theorem child176 : firstSearch gridCuts 9 budget69 wires69 = false := by decide +kernel

theorem child177 : firstSearch gridCuts 10 budget70 wires70 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child178 : chkSupport [] gridCuts 0 12 1 (2^513) 0 77 133 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child175,closedStart child176,closedStart child177]]
  decide +kernel

def child179 := afterFirstGate 991 5 9 true
abbrev wires71 := child179.2
abbrev budget71 := child179.1
def child180 := afterFirstGate 511 5 9 true
abbrev wires72 := child180.2
abbrev budget72 := child180.1
def child181 := afterFirstGate 1023 5 9 true
abbrev wires73 := child181.2
abbrev budget73 := child181.1

theorem child182 : firstSearch gridCuts 10 budget71 wires71 = false := by decide +kernel

theorem child183 : firstSearch gridCuts 10 budget72 wires72 = false := by decide +kernel

theorem child184 : firstSearch gridCuts 11 budget73 wires73 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child185 : chkSupport [] gridCuts 0 12 1 (2^513) 0 1690 2039 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child182,closedStart child183,closedStart child184]]
  decide +kernel

def run33Mask : Nat := (2^513)
set_option maxHeartbeats 0 in
theorem run33Part0 : checkedInterval 1 run33Mask 0 0 188 := (splitAt 133 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child178⟩)) (splitAt 140 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run33Part1 : checkedInterval 1 run33Mask 0 188 908 := by apply fourSlices 389 509 786 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run33Part2 : checkedInterval 1 run33Mask 0 908 1329 := by apply fourSlices 1061 1147 1267 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run33Part3 : checkedInterval 1 run33Mask 0 1329 1628 := by apply fourSlices 1352 1543 1573 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run33Part4 : checkedInterval 1 run33Mask 0 1628 2039 := (splitAt 1629 (by decide +kernel) (splitAt 1690 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child185⟩)))
theorem resolvedH513 : chk [] gridCuts 0 12 1 (2^513) 0 = false := intervalsComplete (splitAt 908 (splitAt 188 run33Part0 run33Part1) (splitAt 1329 run33Part2 (splitAt 1628 run33Part3 run33Part4)))

def child186 := afterFirstGate 505 1 9 true
abbrev wires74 := child186.2
abbrev budget74 := child186.1
def child187 := afterFirstGate 1017 1 9 true
abbrev wires75 := child187.2
abbrev budget75 := child187.1
def child188 := afterFirstGate 507 1 9 true
abbrev wires76 := child188.2
abbrev budget76 := child188.1
def child189 := afterFirstGate 1019 1 9 true
abbrev wires77 := child189.2
abbrev budget77 := child189.1

theorem child190 : firstSearch gridCuts 8 budget74 wires74 = false := by decide +kernel

theorem child191 : firstSearch gridCuts 9 budget75 wires75 = false := by decide +kernel

theorem child192 : firstSearch gridCuts 9 budget76 wires76 = false := by decide +kernel

theorem child193 : firstSearch gridCuts 10 budget77 wires77 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child194 : chkSupport [] gridCuts 0 12 1 (2^528) 0 77 133 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child190,closedStart child191,closedStart child192,closedStart child193]]
  decide +kernel

def child195 := afterFirstGate 473 1 9 true
abbrev wires78 := child195.2
abbrev budget78 := child195.1
def child196 := afterFirstGate 985 1 9 true
abbrev wires79 := child196.2
abbrev budget79 := child196.1
def child197 := afterFirstGate 475 1 9 true
abbrev wires80 := child197.2
abbrev budget80 := child197.1
def child198 := afterFirstGate 987 1 9 true
abbrev wires81 := child198.2
abbrev budget81 := child198.1

theorem child199 : firstSearch gridCuts 7 budget78 wires78 = false := by decide +kernel

theorem child200 : firstSearch gridCuts 8 budget79 wires79 = false := by decide +kernel

theorem child201 : firstSearch gridCuts 8 budget80 wires80 = false := by decide +kernel

theorem child202 : firstSearch gridCuts 9 budget81 wires81 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child203 : chkSupport [] gridCuts 0 12 1 (2^528) 0 1286 1296 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child199,closedStart child200,closedStart child201,closedStart child202]]
  decide +kernel

def run34Mask : Nat := (2^528)
set_option maxHeartbeats 0 in
theorem run34Part0 : checkedInterval 1 run34Mask 0 0 188 := (splitAt 133 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child194⟩)) (splitAt 140 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run34Part1 : checkedInterval 1 run34Mask 0 188 786 := by apply fourSlices 389 475 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run34Part2 : checkedInterval 1 run34Mask 0 786 1267 := by apply fourSlices 908 970 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run34Part3 : checkedInterval 1 run34Mask 0 1267 1352 := (splitAt 1296 (splitAt 1286 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child203⟩)) (splitAt 1329 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run34Part4 : checkedInterval 1 run34Mask 0 1352 2039 := (splitAt 1543 (by decide +kernel) (splitAt 1628 (by decide +kernel) (by decide +kernel)))
theorem resolvedH528 : chk [] gridCuts 0 12 1 (2^528) 0 = false := intervalsComplete (splitAt 786 (splitAt 188 run34Part0 run34Part1) (splitAt 1267 run34Part2 (splitAt 1352 run34Part3 run34Part4)))

def child204 := afterFirstGate 891 2 7 true
abbrev wires82 := child204.2
abbrev budget82 := child204.1
def child205 := afterFirstGate 1019 2 7 true
abbrev wires83 := child205.2
abbrev budget83 := child205.1

theorem child206 : firstSearch gridCuts 9 budget82 wires82 = false := by decide +kernel

theorem child207 : firstSearch gridCuts 10 budget83 wires83 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child208 : chkSupport [] gridCuts 0 12 1 (2^580) 0 1690 2039 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child206,closedStart child207]]
  decide +kernel

def run35Mask : Nat := (2^580)
set_option maxHeartbeats 0 in
theorem run35Part0 : checkedInterval 1 run35Mask 0 0 509 := by apply fourSlices 140 188 389 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run35Part1 : checkedInterval 1 run35Mask 0 509 1267 := by apply fourSlices 786 908 1061 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run35Part2 : checkedInterval 1 run35Mask 0 1267 1629 := by apply fourSlices 1329 1543 1628 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run35Part3 : checkedInterval 1 run35Mask 0 1629 2039 := (splitAt 1690 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child208⟩))
theorem resolvedH580 : chk [] gridCuts 0 12 1 (2^580) 0 = false := intervalsComplete (splitAt 1267 (splitAt 509 run35Part0 run35Part1) (splitAt 1629 run35Part2 run35Part3))

def child209 := afterFirstGate 985 1 5 false
abbrev wires84 := child209.2
abbrev budget84 := child209.1
def child210 := afterFirstGate 1017 1 5 false
abbrev wires85 := child210.2
abbrev budget85 := child210.1
def child211 := afterFirstGate 987 1 5 true
abbrev wires86 := child211.2
abbrev budget86 := child211.1

theorem move8b0p0 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [306,320,369,370,801] = true := by decide +kernel
theorem move8b0p1 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [816,832,833,848,849] = true := by decide +kernel
theorem move8b0p2 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [851,852,880,881,883] = true := by decide +kernel
theorem move8b0p3 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [885,1328,1330,1344,1345] = true := by decide +kernel
theorem move8b0p4 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [1346,1361,1362,1364,1392] = true := by decide +kernel
theorem move8b0p5 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [1393,1394,1395,1808,1840] = true := by decide +kernel
theorem move8b0p6 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [1856,1857,1859,1872,1873] = true := by decide +kernel
theorem move8b0p7 : movesRejected (runOrdered 11) 10 1 budget84 wires84 [1875,1876,1904,1905,1907,1909] = true := by decide +kernel
theorem move8b1p0 : movesRejected (runPlain 12) 10 1 budget84 wires84 [357,864,865,867,868,869,1398] = true := by decide +kernel
noncomputable def skip15 := skipMoves (runOrdered 11) 10 1 budget84 wires84 [306,320,369,370,801,816,832,833,848,849,851,852,880,881,883,885,1328,1330,1344,1345,1346,1361,1362,1364,1392,1393,1394,1395,1808,1840,1856,1857,1859,1872,1873,1875,1876,1904,1905,1907,1909]
set_option maxHeartbeats 0 in
theorem child212 : skip15 = runOrdered 11 := by
  unfold skip15
  exact skipMovesEq _ _ _ _ _ _ (movesMeet (movesMeet (movesMeet move8b0p0 move8b0p1) (movesMeet move8b0p2 move8b0p3)) (movesMeet (movesMeet move8b0p4 move8b0p5) (movesMeet move8b0p6 move8b0p7)))
noncomputable def skip16 := skipMoves (runPlain 12) 10 1 budget84 wires84 [357,864,865,867,868,869,1398]
theorem child213 : skip16 = runPlain 12 := by
  unfold skip16
  exact skipMovesEq _ _ _ _ _ _ move8b1p0
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child214 : firstSearch gridCuts 8 budget84 wires84 = false := by
  change orderedStep (runOrdered 11) (runPlain 12) (lz 0) (mz 0) branchG 11 1 8 budget84 wires84 = false
  rw [← child212, ← child213]
  decide +kernel

theorem child215 : firstSearch gridCuts 8 budget84 wires84 = false := child214

theorem child216 : firstSearch gridCuts 9 budget85 wires85 = false := by decide +kernel

theorem child217 : firstSearch gridCuts 9 budget86 wires86 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child218 : chkSupport [] gridCuts 0 12 1 (2^81) 0 77 78 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child215,closedStart child216,closedStart child217]]
  decide +kernel

def child219 := afterFirstGate 989 1 5 false
abbrev wires87 := child219.2
abbrev budget87 := child219.1
def child220 := afterFirstGate 989 1 5 true
abbrev wires88 := child220.2
abbrev budget88 := child220.1
def child221 := afterFirstGate 991 1 5 true
abbrev wires89 := child221.2
abbrev budget89 := child221.1
def child222 := afterFirstGate 1021 1 5 true
abbrev wires90 := child222.2
abbrev budget90 := child222.1

theorem child223 : firstSearch gridCuts 9 budget87 wires87 = false := by decide +kernel

theorem child224 : firstSearch gridCuts 9 budget88 wires88 = false := by decide +kernel

theorem child225 : firstSearch gridCuts 10 budget89 wires89 = false := by decide +kernel

theorem child226 : firstSearch gridCuts 10 budget90 wires90 = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem child227 : chkSupport [] gridCuts 0 12 1 (2^81) 0 1690 1691 = false := by
  rw [firstCheckEq, ← omitStartsEq (firstSearch gridCuts) [closedStart child223,closedStart child224,closedStart child225,closedStart child226]]
  decide +kernel

def run36Mask : Nat := (2^81)
set_option maxHeartbeats 0 in
theorem run36Part0 : checkedInterval 1 run36Mask 0 0 84 := (splitAt 78 (splitAt 77 (by decide +kernel) (show checkedInterval _ _ _ _ _ from ⟨by decide,child218⟩)) (splitAt 80 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run36Part1 : checkedInterval 1 run36Mask 0 84 140 := by apply fourSlices 91 105 133 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run36Part2 : checkedInterval 1 run36Mask 0 140 786 := by apply fourSlices 188 389 509 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run36Part3 : checkedInterval 1 run36Mask 0 786 1329 := by apply fourSlices 908 1061 1267 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run36Part4 : checkedInterval 1 run36Mask 0 1329 1690 := by apply fourSlices 1543 1628 1629 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run36Part5 : checkedInterval 1 run36Mask 0 1690 1700 := (splitAt 1692 (splitAt 1691 (show checkedInterval _ _ _ _ _ from ⟨by decide,child227⟩) (by decide +kernel)) (splitAt 1695 (by decide +kernel) (by decide +kernel)))
set_option maxHeartbeats 0 in
theorem run36Part6 : checkedInterval 1 run36Mask 0 1700 1864 := by apply fourSlices 1711 1733 1777 <;> decide +kernel
set_option maxHeartbeats 0 in
theorem run36Part7 : checkedInterval 1 run36Mask 0 1864 2039 := (by decide +kernel)
theorem resolvedH81 : chk [] gridCuts 0 12 1 (2^81) 0 = false := intervalsComplete (splitAt 1329 (splitAt 140 (splitAt 84 run36Part0 run36Part1) (splitAt 786 run36Part2 run36Part3)) (splitAt 1700 (splitAt 1690 run36Part4 run36Part5) (splitAt 1864 run36Part6 run36Part7)))

def gateCover1Parts : List (Nat × Nat) := [(gateMask0,1),((2^152),0),((2^552),0),((2^585),0),((2^502),0),((2^240),0),((2^82),0),((2^154),0),((2^192),0),((2^227),0),((2^272),0),((2^464),0),((2^268),0),((2^386),0),((2^80),0),((2^440),0),((2^63),0),((2^143),0),((2^160),0),((2^179),0),((2^196),0),((2^232),0),((2^308),0),((2^320),0),((2^423),0),((2^466),0),((2^48),0),((2^65),0),(0x100,0),((2^194),0),((2^225),0),((2^242),0),((2^305),0),((2^33),0),((2^341),0),((2^351),0),((2^356),0),((2^463),0),((2^480),0),((2^496),0),((2^500),0),((2^511),0),((2^513),0),((2^528),0),((2^580),0),((2^81),0)]
theorem gateCover1PartsComplete : mFull gateCover1Parts = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem gateCover1 : ∀ p ∈ gateCover1Parts, chk [] gridCuts 0 12 1 p.1 p.2 = false :=
  (show checkedGates (chk [] gridCuts 0 12 1) gateCover1Parts from (gatesAdd exact1FirstNot (gatesAdd gate1H152 (gatesAdd gate1H552 (gatesAdd gate1H585 (gatesAdd gate1H502 (gatesAdd gate1H240 (gatesAdd gate1H82 (gatesAdd gate1H154 (gatesAdd gate1H192 (gatesAdd gate1H227 (gatesAdd gate1H272 (gatesAdd gate1H464 (gatesAdd gate1H268 (gatesAdd gate1H386 (gatesAdd gate1H80 (gatesAdd gate1H440 (gatesAdd gate1H63 (gatesAdd split1H143 (gatesAdd split1H160 (gatesAdd split1H179 (gatesAdd split1H196 (gatesAdd split1H232 (gatesAdd split1H308 (gatesAdd split1H320 (gatesAdd split1H423 (gatesAdd split1H466 (gatesAdd split1H48 (gatesAdd split1H65 (gatesAdd split1H8 (gatesAdd resolvedH194 (gatesAdd resolvedH225 (gatesAdd resolvedH242 (gatesAdd resolvedH305 (gatesAdd resolvedH33 (gatesAdd resolvedH341 (gatesAdd resolvedH351 (gatesAdd resolvedH356 (gatesAdd resolvedH463 (gatesAdd resolvedH480 (gatesAdd resolvedH496 (gatesAdd resolvedH500 (gatesAdd resolvedH511 (gatesAdd resolvedH513 (gatesAdd resolvedH528 (gatesAdd resolvedH580 (gatesAdd resolvedH81 (gatesNil (chk [] gridCuts 0 12 1)))))))))))))))))))))))))))))))))))))))))))))))))

theorem exactMinimum : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C →
  13 ≤ C.size)) := tableResultIfOneNeg ⟨gateCover1Parts,gateCover1PartsComplete,gateCover1⟩

end PEqualNP.Outside.V_meta_123973__k13_aux

open PEqualNP.Outside.V_meta_123973__k13_aux in
theorem PEqualNP.Outside.V_meta_123973__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658507 (5 * i.val + j.val)) C →
  13 ≤ C.size)) := exactMinimum
