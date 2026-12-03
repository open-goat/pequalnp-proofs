import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124935__k14
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Nat.testBit_and
abbrev A2:=@Finset.card_insert_of_notMem
abbrev A3:=@Bool.and_eq_true
abbrev A4:=@Finset.mem_insert
abbrev A5:=@Or.inl
abbrev A6:=@Nat.eq_of_beq_eq_true
abbrev A7:=@Or.inr
abbrev A8:=@Nat.eq_of_testBit_eq
abbrev A9:=@Bool.cond_true
abbrev B1:=@Finset.insert_eq_of_mem
abbrev B2:=@List.mem_cons
abbrev B3:=@Bool.cond_false
abbrev B4:=@Nat.testBit_xor
abbrev B5:=@Bool.not_eq_true'
abbrev B6:=@Bool.eq_false_iff
abbrev B7:=@List.mem_filter
abbrev B8:=@List.map_cons
abbrev B9:=@Nat.testBit_or
abbrev C0:=@Nat.exists_testBit_of_ne_zero
abbrev C1:=@List.mem_singleton
abbrev C2:=@List.nodup_cons
abbrev C3:=@Ne.symm
abbrev C4:=@Nat.ble_eq_true_of_le
abbrev C5:=@Finset.card_insert_le
abbrev C6:=@Bool.or_eq_true
abbrev C7:=@Bool.not_eq_false
abbrev C8:=@List.mem_map_of_mem
abbrev C9:=@List.mem_cons_of_mem
abbrev D0:=@Finset.filter_insert
abbrev D1:=@List.pairwise_cons
abbrev D2:=@Nat.testBit_shiftRight
abbrev D3:=@List.filter_cons
abbrev D4:=@List.mem_append
abbrev D5:=@List.flatMap_cons
abbrev D6:=@List.mem_map
abbrev D7:=@Finset.insert_erase
abbrev D8:=@Set.mem_insert_iff
abbrev D9:=@Finset.insert_comm
abbrev E0:=@Nat.le_of_ble_eq_true
abbrev E1:=@ite_eq_left
abbrev E2:=@Bool.false_eq_true
abbrev E3:=@List.all_eq_true
abbrev E4:=@List.filter_sublist
abbrev E5:=@List.pairwise_map
abbrev E6:=@Finset.coe_insert
abbrev E7:=@Nat.and_comm
abbrev E8:=@or_false
abbrev E9:=@false_or
abbrev F1:=@Nat.zero_testBit
abbrev F2:=@List.not_mem_nil
abbrev F3:=@Nat.and_assoc
abbrev F4:=@Bool.and_true
abbrev F5:=@ite_eq_right
abbrev F6:=@Nat.beq_refl
abbrev F7:=@List.mem_toFinset
abbrev F8:=@List.length_cons
abbrev F9:=@Set.insert_subset_insert
abbrev G0:=@Finset.mem_coe
abbrev G1:=@List.mem_append_left
abbrev G2:=@decide_eq_true_eq
abbrev G3:=@List.length_map
abbrev G4:=@Finset.card_le_card
abbrev G5:=@Set.subset_union_right
abbrev G6:=@not_false_eq_true
abbrev G7:=@Nat.beq_eq
abbrev G8:=@Finset.mem_erase
abbrev G9:=@List.mem_of_mem_filter
abbrev H0:=@List.mem_append_right
abbrev H1:=@List.append_assoc
abbrev H2:=@Nat.testBit_two_pow_mul_add
abbrev H3:=@Finset.filter_subset_filter
abbrev H4:=@Finset.subset_insert
abbrev H5:=@Bool.true_and
abbrev H6:=@Nat.testBit_mod_two_pow
abbrev H7:=@Bool.and_eq_false_iff
abbrev H8:=@subset_rfl
abbrev H9:=@Bool.not_true
abbrev J0:=@Bool.or_eq_false_iff
abbrev J1:=@List.map_append
abbrev J2:=@Nat.and_self
abbrev J3:=@List.toFinset_card_of_nodup
abbrev J4:=@Finset.ext
abbrev J5:=@Bool.not_false
abbrev J6:=@Nat.eq_zero_or_pos
abbrev J7:=@List.ne_nil_of_mem
abbrev J8:=@List.mem_cons_self
abbrev J9:=@Set.subset_insert
abbrev K0:=@List.nodup_append
abbrev K1:=@ite_false
abbrev K2:=@List.any_eq_true
abbrev K3:=@Nat.testBit_div_two_pow
abbrev K4:=@Nat.testBit_lt_two_pow
abbrev K5:=@List.mem_range
abbrev K6:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma f6 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,E7,Nat.or_comm]
lemma a7 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma ci (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[E7]
def Z0 : ℕ->ℕ:=λ_=>0
lemma vg (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (F9 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (F9 hs))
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
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (F9 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (F9 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (vg _ _ _) ih
def a8 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma a8.mono {m T k t:ℕ}{S S':Set ℕ}(h:a8 m T k t S')(d:S⊆S'):a8 m T k t S :=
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (vg _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[ci] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma x5 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma c5 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(n:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f n
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,D9 _ _ _,by rw[f6],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (H4 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a8 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (c5 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A7 (A5 h')
 · exact A7 (A7 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (c5 _ _ (by simpa using ha)) (c5 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A7 (A5 h')
 · exact A7 (A7 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a8 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a8 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a8 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a8 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]));have h1:=C5 a U;rw[A2 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]));have h1:=C5 a (insert b U);have h2:=C5 b U;rw[A2 hf] at ih;omega
def lh (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma ll {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (lh a n X) (lh a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[lh]<;>grind
lemma lk {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(k:b≠n)(t:c≠n)(v:op d b c≠n):Bi R d b c (lh a n X) (lh a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[lh]<;>grind
lemma dm {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (lh a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[D7 h]⟩
lemma qq {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):lh a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[lh,hn.2]
lemma ic {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A7 (hn.resolve_left (C3 d))
lemma ga {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A7 h
lemma kr {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A5 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (c5 _ _ (by simpa using h));have f:=hu.min hl hm;have q2:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q3:2≤ (insert (a^^^m) U).card:=by have h1:=C5 a U;rw[A2 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have n:a^^^m∈S1:=by rw[<-hS1];simp
  have h6:=qq hu hn
  have h8:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have v:=h2.sub.2;rw[q2] at v;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (c5 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=v hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A7 (c5 _ _ (by simp))
     · exact A5 rfl
     · exact A7 (c5 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (c5 _ _ (by rw[e];simpa using n))
  rcases ih k (by omega) t S1 f q3 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A7 (A5 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A7 (A5 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (c5 _ _ (by rw[e];simpa using n));refine A5 ⟨k0+1,d,x,y,lh a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h6];exact lk hb hx hy hg
    · exact(dm (ga hb n hx hy)).live hl2
  · have z:=hb.live hl2;obtain⟨n1,n2⟩:=h8 h1 z rfl rfl;have h5:=h1.min z f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A7 (A7 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have h0:=ic h1 n n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h5.2 (c5 _ _ (by rw[e];simpa using h0));refine A7 (A5 ⟨k0+1,t0+1,c,d,y,lh a (a^^^m) S2,lh a (a^^^m) S3,rfl,rfl,?_,lk hb n2 hy hg,?_⟩)
    · rw[<-h6];exact ll h1 n1 n2
    · exact(dm (ga hb h0 n2 hy)).live hl2
  · have z:=hb.live hl2;have h9:=h2.live z;obtain⟨n1,n2⟩:=h8 h1 h9 rfl rfl;have h5:=h1.min h9 f.2;have h0:=ic h1 n n1;have q5:=h2.min z h5.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have v:=h2.sub.2;rw[q2] at v;obtain⟨q4,h7⟩:=h1.sub
     have q0:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q4
      simp at this⊢;exact A7 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (c5 _ _ (by simp)) (.un (a:=c) (A7 (c5 _ _ (by simpa using q0))) (z.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=v hx;simp at this
      rcases this with h|h
      · exact A5 h
      · have:=h7 h;simp at this;exact A7 this
     rcases h3 with rfl|rfl|h3
     · exact A7 (A7 (c5 _ _ (by simp)))
     · exact A5 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A7 (A5 rfl)
       · exact A7 (A7 (c5 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh z h5.2 (c5 _ _ (by rw[e];simpa using h0));have q1:=ic h2 h0 n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q5.2 (c5 _ _ (by rw[e];simpa using q1))
    refine A7 (A7 ⟨k0+1,t0+1,c,c',d,lh a (a^^^m) S2,lh a (a^^^m) S3,lh a (a^^^m) S4,rfl,rfl,?_,hne,
     ll h2 n3 n4,lk hb n2 n4 hg,?_⟩)
    · rw[<-h6];exact ll h1 n1 n2
    · exact(dm (ga hb q1 n2 n4)).live hl2
lemma x6 (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A8;intro i
 cases d<;>simp[a7]<;>grind
lemma w7 {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A8;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev n5 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma n6 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A5 ⟨x,by simpa using h,rfl⟩
lemma lv {n x:ℕ}{S:Set ℕ}(h:n5 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma fq {m n a:ℕ}(hn:n&&&m=n):n5 n (a^^^m) ↔ n5 n a:=by
 unfold n5;rw[w7 hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma lc {n a b:ℕ}(d:J)(e:n5 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[x6]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A8;intro i;simp[op]
 · right;left;apply A8;intro i;simp[op]
lemma nh {n a b:ℕ}(d:J)(e:n5 n a)(hb:n5 n b):n5 n (op d a b):=by
 rcases lc (b:=b) d e with h|h|h
 · exact A5 h
 · exact A7 h
 · unfold n5 at hb⊢;rw[h];exact hb
lemma dj {n a b:ℕ}{S:I ℕ}(d:J)(h:n5 n a∨n5 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases lc (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact n6 hb
 · rw[f6]
   rcases lc (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact n6 f
lemma m4 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (n6 h')
 · exact d (A7 hx)
inductive SolB (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {q u:ℕ} {S:Set ℕ}:T∈S->SolB m T q u S
 | un {q u:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->SolB m T q u (insert (a^^^m) S)->SolB m T (q+1) (u+1) S
 | bi {q u:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S ->
   SolB m T q u (insert (op d a b) S)->SolB m T (q+1) u S
lemma SolB.mono {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∀ {q' u':ℕ} {S':Set ℕ},q≤ q'->u≤ u'->S⊆S'->SolB m T q' u' S':=by
 induction h with
 | done h=>intro q' u' S' _ _ hs;exact .done (hs h)
 | un h _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;obtain⟨v,rfl⟩:∃ v,u'=v+1:=⟨u' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (by omega) (F9 hs))
 | bi h1 h2 _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) (ih (by omega) hu (F9 hs))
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
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[ci] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (vg _ _ _) (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (vg _ _ _) ih
lemma Live.t_le {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):t≤ k:=by induction h<;>omega
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (n6 ha) (e.mono le_rfl le_rfl (m4 d ?_ (J9 _ _)));rw[w7 hn];exact A5 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (n6 ha) (n6 hb) (f.mono le_rfl le_rfl (m4 e ?_ (J9 _ _)));rw[x6];exact A5 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:n5 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (m4 h.sub.2 (lv ((fq hn).2 d)) H8)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:n5 n a∨n5 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (m4 h.sub.2.2 (dj d e h.sub.1 h.sub.2.1) H8)
lemma Min.const (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (n5 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (n6 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (n5 n)).card≤ ((insert (a^^^m) U).filter (n5 n)).card :=G4 (H3 _ (H4 _ _))
  by_cases hc:n5 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[D0,E1 hc];have:=C5 a (U.filter (n5 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[D0,F5 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]))
  have h1:(U.filter (n5 n)).card≤ ((insert (op d a b) U).filter (n5 n)).card :=G4 (H3 _ (H4 _ _))
  have ca:=C5 a (U.filter (n5 n));have cb:=C5 b (U.filter (n5 n))
  by_cases f:n5 n a
  · refine⟨q,?_,hu.kill (A5 f) hs⟩;rw[D0,E1 f,D0]
    by_cases e:n5 n b
    · rw[E1 e];rw[D0,E1 (nh d f e),A2 (by simp[hf])] at hq;have:=C5 a (insert b (U.filter (n5 n)));omega
    · rw[F5 e];omega
  · rw[D0,F5 f,D0]
    by_cases e:n5 n b
    · refine⟨q,?_,hu.kill (A7 e) hs⟩;rw[E1 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[F5 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (n6 ha) (e.widen (m4 d ?_ (J9 _ _)));rw[w7 hn];exact A5 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (n6 ha) (n6 hb) (f.widen (m4 e ?_ (J9 _ _)));rw[x6];exact A5 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:n5 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (m4 h.sub.2 (lv ((fq hn).2 d)) H8)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:n5 n a∨n5 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (m4 h.sub.2.2 (dj d e h.sub.1 h.sub.2.1) H8)
lemma Min.projectCount (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (n5 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (n6 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]))
  have h1:(U.filter (n5 n)).card≤ ((insert (a^^^m) U).filter (n5 n)).card :=G4 (H3 _ (H4 _ _))
  by_cases hc:n5 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[D0,E1 ((fq hn).2 hc),A2 (by simp[hf])] at hq;rw[D0,E1 hc];have:=C5 a (U.filter (n5 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[D0,F5 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]))
  have h1:(U.filter (n5 n)).card≤ ((insert (op d a b) U).filter (n5 n)).card :=G4 (H3 _ (H4 _ _))
  have ca:=C5 a (U.filter (n5 n));have cb:=C5 b (U.filter (n5 n))
  by_cases f:n5 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A5 f) hs⟩;rw[D0,E1 f,D0]
    by_cases e:n5 n b
    · rw[E1 e];rw[D0,E1 (nh d f e),A2 (by simp[hf])] at hq;have:=C5 a (insert b (U.filter (n5 n)));omega
    · rw[F5 e];omega
  · rw[D0,F5 f,D0]
    by_cases e:n5 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A7 e) hs⟩;rw[E1 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[F5 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(v:T≠0)(z:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ n5 m x:=by intro x hx hc;have:0< (S.filter (n5 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A5 (by simp)),λ h1=>d m h1 (A7 (by simp))⟩
def a5 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,a5 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[a5,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:a5 N true w i=true:=by revert hs;cases pos' t<;>simp[a5]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[a5,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:a5 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold a5;simp only[a7]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := a5 N e a i=true∧∀ c∈S,c≠a->a5 N e c i=false
lemma m9 {N w i:ℕ}(e:J)(h:a5 N e w i=true):a5 N true w i=true:=by revert h;cases e<;>simp[a5]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma me {a b k t c i:ℕ}{d e:J}{U:I ℕ}(z:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(v:a∉U)(hb:b∉U)(n:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:a5 N e w i=true:=by
  rcases z with rfl|rfl
  · exact m9 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E1 f]
   have hU:∀ x∈U,a5 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [v hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F5 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C3 f.1);have h2:=h.2 b (by simp) (C3 f.2);revert h1 h2;unfold a5;simp only[a7]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma t6 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(k:a∉U)(n:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:a5 N true (a^^^m) i=a5 N true a i:=by simp[a5,f.1,f.2.1]
 by_cases d:c=a
 · rw[E1 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>k (e ▸ hx.resolve_left hne))
 · rw[F5 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C3 d)
   · exact h.2 x (by simp[hx]) hne
lemma b8 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A4] at d⊢;grind
lemma v8 {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A4] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma z8 {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(n:Al R d a b)(z:Live R m T k t (insert (op d a b) U))(hm:a8 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(v:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,n⟩;have hf:op d a b∉U:=λ h=>hu.fresh z hm (c5 _ _ (by simp[h]));have e:=hu.min z hm;have hs:=e.size.1;rw[A2 hf] at hs⊢
 have h1:=C5 a (insert b U);have h2:=C5 b U;have ha:a∉insert b U:=λ h=>by rw[B1 h] at v;omega
 have hb:b∉U:=λ h=>by rw[B1 h] at v h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma dy {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:a8 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(n:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (c5 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A2 hf] at hs⊢
 have h1:=C5 a U;have ha:a∉U:=λ h=>by rw[B1 h] at n;omega
 exact⟨ha,hf,by omega,d⟩
lemma jt {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:a8 m T k 0 (C m (S:Set ℕ)))(v:S.card=k+1){i1 i2 j1 j2:ℕ}(h1:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=z8 hxy hal f hm (by simpa using v)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi v h=>me (A7 (by simp[pos'])) f hx hy hi v h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E1 e.1] at v1 v3;rw[E1 e.2] at v2 v4
    have z:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f6 _ _ _
     · exact absurd rfl hab
    rw[z] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold a5;simp only[a7]
    cases d<;>simp<;>grind
  · refine ih n.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact b8 ha
    · exact b8 hb
    · exact v8 hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma dn {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:a8 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=dy f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (t6 v hx ha u1) (t6 z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=z8 hxy hal f hm (by omega);have v1:=me (A5 rfl) f hx hy v ha u1;have v2:=me (A5 rfl) f hx hy z ha u2;have:=ih e.2 hc' (b8 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C3 hxy,rfl⟩
     · exact⟨x,by simp,hxy,f6 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold a5;simp only[a7]
    cases d<;>simp<;>grind
  · exact this
lemma yi {k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a8 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(h1:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction z with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U z ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',n⟩:=dy z hm (by omega);refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (t6 h1 hx ha u1) (t6 h2 hx hb u2) (t6 h3 hx ha u3) (t6 h4 hx hb u4)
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
    · simp[r1 x (by simp),h1.1,h2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),h3.2.1,h4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal z ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=z8 hxy hal z hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>me (A5 rfl) z hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E1 f.1] at v1 v3;rw[E1 f.2] at v2 v4;have v:=dn z n.2 hc' h1 h3 (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f6 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 v;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 v;unfold a5;simp only[a7]
    cases d<;>simp<;>grind
  · refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact b8 ha
    · exact b8 hb
    · exact v8 hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section il
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma f4 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(n:Lg N m T i)(hc:c∈insert a (insert b U))(v:c=a->a∉U)(z:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:a5 N e w i=true:=by
  rcases he with rfl|rfl
  · exact m9 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E1 f]
   have h0:c∉U:=by rcases f with rfl|rfl;exacts [v rfl,z rfl]
   have hU:∀ x∈U,a5 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact h0 hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F5 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have v:=h.2 a (by simp) (C3 f.1);have z:=h.2 b (by simp) (C3 f.2);revert v z;unfold a5;simp only[a7]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma gx {a b i:ℕ}{d e:J}(f:a5 N e a i=true)(hb:a5 N e b i=false)(h:a5 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold a5;simp only[a7]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma k9 {a b c i:ℕ}{d e:J}{U:I ℕ}(k:a≠b)(h:Uq N e (insert a (insert b U)) c i)(n:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[E1 f] at n⊢
   rcases f with rfl|rfl
   · exact gx h.1 (h.2 b (by simp) (C3 k)) n.1
   · rw[f6] at n⊢
     exact gx h.1 (h.2 a (by simp) k) n.1
 · rw[F5 f]
lemma cw {a b k t n v:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h3:n∈insert a (insert b U))(h4:v∈insert a (insert b U))(h1:n=a->a∉U)(z:n=b->b∉U)(h2:v=a->a∉U)(h0:v=b->b∉U)(h:Ht N m T e (insert a (insert b U)) n v) : Ht N m T e (insert (op d a b) U) (if n=a∨n=b then op d a b else n) (if v=a∨v=b then op d a b else v):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=f4 he hl l1 h3 h1 z u1;have v2:=f4 he hl l2 h4 h2 h0 u2;have v3:=f4 he hl l3 h3 h1 z u3;have v4:=f4 he hl l4 h4 h2 h0 u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a7,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a7,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[k9 f u1 v1,k9 f u3 v3,p1]
 · rw[k9 f u2 v2,k9 f u4 v4,p2]
lemma jb {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(f4 v z l1 (by simp) (λ_=>n) (λ_=>hb) u1).1;have v2:=(f4 v z l2 (by simp) (λ_=>n) (λ_=>hb) u2).1;have v3:=(f4 v z l3 (by simp) (λ_=>n) (λ_=>hb) u3).1;have v4:=(f4 v z l4 (by simp) (λ_=>n) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have h0:=r1 b (by simp);have h1:=r2 b (by simp);have n1:=u1.2 b (by simp) (C3 f);have n3:=u3.2 b (by simp) (C3 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 h0 h1 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a5;simp only[a7]
 cases e<;>cases d<;>simp<;>grind
lemma w6 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact t6 e (f d) k h
 · rw[F5 d];have hn:a5 N true (a^^^m) i=a5 N true a i:=by simp[a5,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C3 d)
   · exact h.2 x (by simp[hx]) hne
lemma af5 {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(t:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,w6 l1 n f u1,w6 l2 t k u2,w6 l3 n f u3,w6 l4 t k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma il {e:J}{k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a8 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction z with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U z ih =>
  have h7:e=true:=he.resolve_right (by omega);subst h7;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (c5 _ _ (by simp[h]));have h3:=hu.min z hm;obtain⟨x,f,hx,n,hc⟩:=ih h3.2 (A5 rfl);rw[A2 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B1 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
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
           · have hn:a5 N true (a^^^m) i=a5 N true a i:=by simp[a5,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C3 v)
           · exact h.2 y (by simp[hy]) hne
          exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  · rw[A2 ha]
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,t6 l1 ha h1 u1,t6 l2 ha h2 u2,t6 l3 ha h1 u3,t6 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal z ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h8:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (c5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by simp[h]);have h3:=hu.min z hm
  have h0:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A5 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h3.2 he;rw[A2 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>b8 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B1 hb,B1 ha]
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
              · simp only[q1,q2,q3,q4,if_false];have:=cw hab h0 z k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B1 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A2 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=a
        · simp[v]
        · simp only[v,if_false,E9] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,E9] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,E9] at f1⊢;omega
          · have:=cw hab h0 z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,E9] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=b∨c1∈U:=by simp at h1;grind
            have h6:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B1 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A2 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=b
        · simp[v]
        · simp only[v,if_false,E8] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,E8] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,E8] at f1⊢;omega
          · have:=cw hab h0 z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,E8] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=a∨c1∈U:=by simp at h1;grind
            have h6:c2=a∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>n _ (mem hcS),?_⟩
      · rw[A2 (by simp[hab,ha]),A2 hb];omega
      · intro c1 h1 c2 h2 h12 hh
        by_cases h4:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
           rcases h4 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact jb hab h0 z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (v8 hf h1 h2 h12 h4)
           (cw hab h0 z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end il
section v3
variable {N m T:ℕ}
def nv (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma bd {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(n:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[m9 _ hs] at this;simp at this
 subst w;simp[a5,pos'] at hs;exact hs.1
lemma kd {k:ℕ}{S:I ℕ}(h:Live R m T k 0 S){i a:ℕ}(f:Lg N m T i)(e:a∈S)(d:Uq N true S a i):Uq N false S a i:=by
 have hp:=bd h f e d;refine⟨?_,λ c hc hne=>?_⟩
 · have h1:=d.1;revert h1;simp[a5,hp]
 · have h2:=d.2 c hc hne;revert h2;simp[a5]
   cases c.testBit i<;>cases c.testBit (N+i)<;>simp
lemma d9 {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:nv N m T (insert a (insert b U)) c) : nv N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=f4 (A5 rfl) z li v f n ui;have vj:=f4 (A5 rfl) z lj v f n uj;exact⟨i,j,li,lj,vi,vj,by rw[k9 e ui vi,pi],by rw[k9 e uj vj,pj]⟩
def bx (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma bx.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:bx N m T S a b va vb) : bx N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A5 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A7 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def fm (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := bx N m T S a b true false∨bx N m T S a b false true ∨ (bx N m T S a b true true∧bx N m T S a b false false)
lemma fm.symm {S:I ℕ}{a b:ℕ}(h:fm N m T S a b):fm N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A7 (A5 h.symm)
 · exact A5 h.symm
 · exact A7 (A7 ⟨h1.symm,h2.symm⟩)
lemma fk {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=k9 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold a5;simp only[A9];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma cl {a b k t f n:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(h0:f∈insert a (insert b U))(h3:n∈insert a (insert b U))(h1:f=a->a∉U)(v:f=b->b∉U)(h2:n=a->a∉U)(z:n=b->b∉U)(h:bx N m T (insert a (insert b U)) f n va vb) : bx N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if n=a∨n=b then op d a b else n) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=f4 (A5 rfl) hl l1 h0 h1 v u1;have v2:=f4 (A5 rfl) hl l2 h3 h2 z u2;refine A5 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[k9 e u1 v1,p1],by rw[k9 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a7,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=f4 (A5 rfl) hl l1 h0 h1 v u1;have v2:=f4 (A5 rfl) hl l2 h3 h2 z u2;refine A7 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[fk e u1 v1,p1],by rw[fk e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a7,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma ce {a b k t c1 c2:ℕ}{d:J}{U:I ℕ}(n:a≠b)(hl:Live R m T k t (insert (op d a b) U))(v:c1∈insert a (insert b U))(z:c2∈insert a (insert b U))(h1:c1=a->a∉U)(e:c1=b->b∉U)(h2:c2=a->a∉U)(f:c2=b->b∉U)(h:fm N m T (insert a (insert b U)) c1 c2) : fm N m T (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):=by
 rcases h with h|h|⟨ha1,hb1⟩
 · exact A5 (cl n hl v z h1 e h2 f h)
 · exact A7 (A5 (cl n hl v z h1 e h2 f h))
 · exact A7 (A7 ⟨cl n hl v z h1 e h2 f ha1,cl n hl v z h1 e h2 f hb1⟩)
lemma l5 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:bx N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(f4 (A5 rfl) n l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(f4 (A5 rfl) n l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a5;simp only[a7,A9]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(f4 (A5 rfl) n l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(f4 (A5 rfl) n l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a5;simp only[a7,A9]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma ki {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:fm N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=l5 e n f hb h;simp at this
 · have:=l5 e n f hb h;simp at this
 · have q1:=l5 e n f hb h1;have q2:=l5 e n f hb h2;simp_all
lemma j0 {t a c:ℕ}{U:I ℕ}(n:Live R m T t 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:nv N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=t6 li haU h ui;rw[if_pos rfl] at vi;have d:=bd n li (by simp) vi;rw[B4,pi,li.1] at d;simp at d
 · exfalso;have vj:=w6 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=bd n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma yl {k:ℕ}{S:I ℕ}(z:Live R m T k 1 S)(hm:a8 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,nv N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->nv N m T S a->nv N m T S b->fm N m T S a b->f a≠f b:=by
 generalize ht:1=t at z hm
 induction z with
 | stop=>omega
 | @un k0 t0 a U z _ =>
  obtain rfl:t0=0:=by omega
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (c5 _ _ (by simp[h]));have q7:=(hu.min z hm).size.1;rw[A2 hf] at q7
  by_cases ha:a∈U
  · have eS:insert a U=U:=B1 ha;refine⟨k0+1 - U.card,λ_=>0,by rw[eS];omega,λ c _ _=>by dsimp only;omega,?_⟩
    intro c1 h1 c2 h2 h12 hb1 hb2 _;have q1:=(j0 z h1 hb1).1;have q2:=(j0 z h2 hb2).1;exact absurd (q1.trans q2.symm) h12
  · refine⟨k0+1 - (U.card+1),λ_=>0,by rw[A2 ha];omega,?_,?_⟩
    · intro c hc hb;exact absurd (j0 z hc hb).2 ha
    · intro c1 h1 _ _ _ hb1 _ _;exact absurd (j0 z h1 hb1).2 ha
 | @bi k0 t0 d a b U hab hal z ih =>
  subst ht;have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have q6:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (c5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q6 (by simp[h]);have q5:=hu.min z hm;obtain⟨x,f,hx,h0,hc⟩:=ih rfl q5.2;rw[A2 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>b8 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B1 hb,B1 ha]
      refine⟨x+2,λ c=>if c=a then x+1 else if c=b then x else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS hbc;dsimp only
        by_cases q1:c=a
        · simp[q1]
        · by_cases q2:c=b
          · simp[q1,q2,C3 hab]
          · simp only[q1,q2,if_false];have h4:=d9 hab z hcS (λ e=>absurd e q1) (λ e=>absurd e q2) hbc;simp only[q1,q2,or_self,if_false] at h4;have:=h0 c (by rw[eS] at hcS;simp[hcS]) h4;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false]
          by_cases q4:c2=b
          · simp[q4]
          · simp only[q4,if_false];have v:=d9 hab z h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at v;have:=h0 c2 (by rw[eS] at h2;simp[h2]) v;omega
        · by_cases q2:c2=a
          · dsimp only;simp only[q1,q2,if_true,if_false]
            by_cases q3:c1=b
            · simp[q3]
            · simp only[q3,if_false];have n:=d9 hab z h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at n;have:=h0 c1 (by rw[eS] at h1;simp[h1]) n;omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have v:=d9 hab z h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at v;have:=h0 c2 (by rw[eS] at h2;simp[h2]) v;simp only[C3 hab,if_false];omega
            · by_cases q4:c2=b
              · dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have n:=d9 hab z h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at n;have:=h0 c1 (by rw[eS] at h1;simp[h1]) n;simp only[C3 hab,if_false];omega
              · dsimp only;simp only[q1,q2,q3,q4,if_false];have n:=d9 hab z h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;have v:=d9 hab z h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;have h3:=ce hab z h1 h2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at n v h3;exact hc c1 (by rw[eS] at h1;simp[h1]) c2 (by rw[eS] at h2;simp[h2]) h12 n v h3
    · have eS:insert a (insert b U)=insert b U:=B1 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A2 hb];omega
      · intro c hcS hbc;dsimp only;by_cases h6:c=a
        · simp[h6]
        · simp only[h6,if_false,E9];have h4:=d9 hab z hcS (λ e=>absurd e h6) (λ_=>hb) hbc;have:=h0 _ (mem hcS) h4;simp only[h6,E9] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,E9];have v:=d9 hab z h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have:=h0 _ (mem h2) v;simp only[q2,E9] at this;omega
        · by_cases q2:c2=a
          · dsimp only;simp only[q1,q2,if_true,if_false,E9];have n:=d9 hab z h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have:=h0 _ (mem h1) n;simp only[q1,E9] at this;omega
          · dsimp only;simp only[q1,q2,if_false,E9];have n:=d9 hab z h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have v:=d9 hab z h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have h3:=ce hab z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,E9] at n v h3;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ n v h3;have h8:c1=b∨c1∈U:=by rw[eS] at h1;simpa using h1
            have h9:c2=b∨c2∈U:=by rw[eS] at h2;simpa using h2
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h9.resolve_left q)
            · intro e;exact hf (e ▸ h8.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B1 hb]
      refine⟨x+1,λ c=>if c=b then x else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A2 ha];omega
      · intro c hcS hcb;dsimp only;by_cases h5:c=b
        · simp[h5]
        · simp only[h5,if_false,E8];have q0:=d9 hab z hcS (λ_=>ha) (λ e=>absurd e h5) hcb;have:=h0 _ (mem hcS) q0;simp only[h5,E8] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,E8];have v:=d9 hab z h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have:=h0 _ (mem h2) v;simp only[q2,E8] at this;omega
        · by_cases q2:c2=b
          · dsimp only;simp only[q1,q2,if_true,if_false,E8];have n:=d9 hab z h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have:=h0 _ (mem h1) n;simp only[q1,E8] at this;omega
          · dsimp only;simp only[q1,q2,if_false,E8];have n:=d9 hab z h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have v:=d9 hab z h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have h3:=ce hab z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,E8] at n v h3;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ n v h3;have h8:c1=a∨c1∈U:=by rw[eS] at h1;simpa using h1
            have h9:c2=a∨c2∈U:=by rw[eS] at h2;simpa using h2
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h9.resolve_left q)
            · intro e;exact hf (e ▸ h8.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[A2 (by simp[hab,ha]),A2 hb];omega
      · intro c hcS hbc;exact h0 _ (mem hcS) (d9 hab z hcS (λ_=>ha) (λ_=>hb) hbc)
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases h7:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:fm N m T (insert a (insert b U)) a b:=by
           rcases h7 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact ki hab z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (v8 hf h1 h2 h12 h7)
           (d9 hab z h1 (λ_=>ha) (λ_=>hb) hb1)
           (d9 hab z h2 (λ_=>ha) (λ_=>hb) hb2)
           (ce hab z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
def b9 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def bg (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := b9 N (π a) a i=true∧∀ c∈S,c≠a->b9 N (π c) c i=false
lemma d4 {p:J}{w i:ℕ}(h:b9 N p w i=true):a5 N true w i=true:=by revert h;unfold b9 a5;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma k5 {p:J}{w i:ℕ}(h:b9 N p w i=true):w.testBit i=p:=by revert h;unfold b9;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma bc {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a8 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,b9 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> bg N π S a i1->bg N π S b i2->bg N π S a j1->bg N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> bg N π S a i1->bg N π S b1 i2->bg N π S a j1->bg N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[b9,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h5⟩:=dy hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h5.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h6:∀ {i:ℕ},Lg N m T i->b9 N (!π' (a^^^m)) a i=b9 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold b9;simp only[B4,hi.1,hi.2.1]
   cases π' (a^^^m)<;>cases a.testBit i<;>cases a.testBit (N+i)<;>rfl
  have q2:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
  have a4:∀ {c1 c2:ℕ},c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (if c1=a then a^^^m else c1)≠(if c2=a then a^^^m else c2):=by
   intro c1 c2 h1 h2 h12;simp only[A4] at h1 h2
   split_ifs with p q q
   · exact absurd (p.trans q.symm) h12
   · intro e;exact hf (e ▸ h2.resolve_left q)
   · intro e;exact hf (e ▸ h1.resolve_left p)
   · exact h12
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->bg N π (insert a U) c i ->
    bg N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h4:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h6 hi],λ x hx hne'=>?_⟩;simp only[A4] at hx;have h9:x∈U:=hx.resolve_left hne';have q0:x≠a:=λ e=>ha (e ▸ h9);have h2:=hu.2 x (by simp[h9]) q0;simpa only [π,if_neg q0] using h2
   · rw[if_neg h4];refine⟨by have h1:=hu.1;simpa only [π,if_neg h4] using h1,λ x hx hne'=>?_⟩;simp only[A4] at hx
     rcases hx with rfl|h9
     · have h2:=hu.2 a (by simp) (C3 h4);simp only[π,if_pos rfl] at h2;rwa[<-h6 hi]
     · have q0:x≠a:=λ e=>ha (e ▸ h9);have h2:=hu.2 x (by simp[h9]) hne';simpa only [π,if_neg q0] using h2
  have h0:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    bg N π (insert a U) c1 i1->bg N π (insert a U) c2 i2->bg N π (insert a U) c1 j1->bg N π (insert a U) c2 j2->False:=by
   intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
   refine hrect' l1 l2 l3 l4 (q2 h1) (q2 h2) (a4 h1 h2 h12) ?_ ?_
    (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r1 a (by simp),l1.1,l2.1]
     · exact r1 w (by simp[hw])
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r2 a (by simp),l3.2.1,l4.2.1]
     · exact r2 w (by simp[hw])
  refine⟨π,λ i hi=>?_,h0,λ h=>by omega,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hwU
    · exact⟨a,by simp,by simp only[π,if_pos rfl];rw[h6 hi];exact hs⟩
    · have b0:w≠a:=λ e=>ha (e ▸ hwU);exact⟨w,by simp[hwU],by simpa only [π,if_neg b0] using hs⟩
  · intro a0 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4;have q6:t=0:=by omega
    have q1:=ht0' q6
    have c0:b1=a:=by
     by_contra hne';have q7:b1∈U:=by simp at hb1;exact hb1.resolve_left hne'
     have q4:=q1 b1 (by simp[q7]);simp only[π,if_neg hne',q4] at hpb1;simp at hpb1
    have c3:b2=a:=by
     by_contra hne';have q8:b2∈U:=by simp at hb2;exact hb2.resolve_left hne'
     have q5:=q1 b2 (by simp[q8]);simp only[π,if_neg hne',q5] at hpb2;simp at hpb2
    subst b1;subst b2;have h4:c≠a:=λ e=>by rw[e,hpb1] at hpc;simp at hpc
    exact h0 l1 l2 l3 l4 hcS hb1 h4 r1 r2 u1 u2 u3 u4
 | @bi k t d x y U hxy hal hl ih =>
  obtain⟨hx,hy,hf,hc',h5⟩:=z8 hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h5.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have n:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->bg N π (insert x (insert y U)) c i ->
    bg N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=x∨c=y
   · rw[if_pos h3]
     have hU:∀ w∈U,b9 N (π' w) w i=false:=by
      intro w hw;have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);have b3:w≠c:=by rintro rfl;rcases h3 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) b3;simpa only [π,h7,h8,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h3];push Not at h3;refine⟨by have h1:=hu.1;simpa only [π,h3.1,h3.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · have a1:=hu.2 x (by simp) (C3 h3.1);have a3:=hu.2 y (by simp) (C3 h3.2);simp only[π,true_or,or_true,if_true] at a1 a3;revert a1 a3;unfold b9;simp only[a7]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h7,h8,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hw
    · by_cases a2:b9 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using a2⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs a2;unfold b9;simp only[a7]
        cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
         cases y.testBit i<;>cases y.testBit (N+i)<;>simp
    · have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);exact⟨w,by simp[hw],by simpa only [π,h7,h8,or_self,if_false] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    by_cases v:(c1=x∨c1=y)∧(c2=x∨c2=y)
    · have v1:=(f l1 h1 u1).1;have v2:=(f l2 h2 u2).1;have v3:=(f l3 h1 u3).1;have v4:=(f l4 h2 u4).1;rw[if_pos v.1] at v1 v3;rw[if_pos v.2] at v2 v4
      have q3:op d x y=op d c1 c2:=by
       rcases v with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl h12
       · rfl
       · exact f6 _ _ _
       · exact absurd rfl h12
      have q4:π c1=π' (op d c1 c2):=by rw[<-q3];simp only[π,v.1,if_true]
      have q5:π c2=π' (op d c1 c2):=by rw[<-q3];simp only[π,v.2,if_true]
      rw[q3] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C3 h12);have n3:=u3.2 c2 h2 (C3 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q4] at s1 s3;rw[q5] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold b9;simp only[a7]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (b8 h1) (b8 h2) (v8 hf h1 h2 h12 v) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[a7,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[a7,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro q6 w hw;rw[n];exact ht0' q6 _ (b8 hw)
  · intro a0 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' a0 l1 l2 l3 l4 (b8 hcS) (b8 hb1) (b8 hb2)
     (by rwa[<-n]) (by rwa[<-n]) (by rwa[<-n]) ?_ ?_
     (f l1 hcS u1) (f l2 hb1 u2) (f l3 hcS u3) (f l4 hb2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma am {k0:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(y2:Al R d x y)(h5:Live R m T k0 1 (insert (op d x y) U))(hm:a8 m T (k0+1) 1 (C m ((insert x (insert y U):I ℕ):Set ℕ)))(a4:x∈U)(q3:y∉U)(hc:(insert x (insert y U)).card+1=k0+1){w0 a b:ℕ}(g2:w0∈insert x (insert y U))(q7:nv N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q4:a≠b)(a3:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,y2⟩;have z1:op d x y∉insert x (insert y U):=λ h=>hu.fresh h5 hm (c5 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z1 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B1 (by simp[a4]);have h8:=hu.min h5 hm
 have t:(insert (op d x y) U).card+1=k0+1:=by rw[A2 hf];rw[eS,A2 q3] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=d9 h4 h5 g2 (λ e=>absurd e hne) (λ_=>q3) q7;have n:=dn h5 h8.2 t li lj (b8 g2) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect',-⟩:=bc h5 h8.2 t
 have h3:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧b9 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧b9 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · right;have c4:=d4 hs;have c2:=k5 hs;have n:=gx uxi.1 (uxi.2 y (by simp) (C3 h4)) c4;rw[c2] at n;exact⟨n,hs⟩
  · by_cases q0:w=x
    · subst w;left;exact⟨(k5 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q0;rw[d4 hs] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,b0,uip,c0,pip,b1⟩:=q7;have h1:=h3 lip uip;rw[pip] at h1;have h2:=h3 b0 c0;rw[b1] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h0:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have f2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    bg N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->b9 N (π w) w i=false:=by intro w hw q0;by_contra k;rw[C7] at k;have:=uxi.2 w (by simp[hw]) q0;rw[d4 k] at this;simp at this
   have q5:π x≠x.testBit i->b9 N (π x) x i=false:=by intro f;by_contra k;rw[C7] at k;exact f (k5 k).symm
   have h9:π (op d x y)≠x.testBit i->b9 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[C7] at k;have n:=gx uxi.1 (uxi.2 y (by simp) (C3 h4)) (d4 k);rw[k5 k] at n;exact f n
   rcases h3 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact h9 (by rw[<-q1];exact h6.symm)
     · exact hU w hw f
   · have w1:π x≠x.testBit i:=by rw[<-q1];exact h6
     rw[if_neg w1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact absurd rfl f
     · by_cases q0:w=x
       · subst w;exact q5 w1
       · exact hU w hw q0
  have f0:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    bg N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=f4 (A5 rfl) h5 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q3) uci;simp only[hxc.symm,E9] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[d4 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[C7] at k;have:=v.2 z hz f;rw[d4 k] at this;simp at this
  have w2:=f2 l1 u1;have c1:=f2 l3 u3;rw[<-p1] at c1;have b2:=f0 l2 u2;have b3:=f0 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have hzx:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[a4]
  have z2:zc∈insert (op d x y) U:=by
   have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
   dsimp only[zc];split_ifs with h;simp;simp[k.resolve_left h]
  by_cases h7:zx=zc
  · have q6:zx=op d x y∧c=y:=by
     dsimp only[zx,zc] at h7;have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
     split_ifs at h7 with q1 q2 q2
     · exfalso;exact hf (h7 ▸ a4)
     · exact absurd h7 hxc
     · exact⟨by dsimp only[zx];rw[if_neg q1],q2⟩
     · exfalso;exact hf (h7.symm ▸ k.resolve_left q2)
    obtain⟨hzx',hcy⟩:=q6;subst c;have q8:bg N π (insert (op d x y) U) zx i1:=w2;have a0:bg N π (insert (op d x y) U) zx j1:=c1;rw[hzx'] at q8 a0;have v1:a5 N true (op d x y) i1=true:=d4 q8.1;have v3:a5 N true (op d x y) j1=true:=d4 a0.1;have v2:a5 N true (op d x y) i2=true:=d4 (by simp only[if_pos rfl] at b2;exact b2.1);have v4:a5 N true (op d x y) j2=true:=d4 (by simp only[if_pos rfl] at b3;exact b3.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x1:=r1 y (by simp);have x2:=r2 y (by simp);have n1:=u1.2 y (by simp) (C3 h4);have n3:=u3.2 y (by simp) (C3 h4);have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x1 x2 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a5;simp only[a7,A9]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 hzx z2 h7 ?_ ?_ w2 b2 c1 b3
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a7,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases a1:a=x
 · subst a;exact h0 hb q4 a3
 · by_cases a2:b=x
   · subst b;exact h0 ha q4.symm a3.symm
   · have c3:=cw h4 (A5 rfl) h5 ha hb (λ e=>absurd e a1) (λ_=>q3) (λ e=>absurd e a2) (λ_=>q3) a3;simp only[a1,a2,E9] at c3;have y1:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have z0:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q4
      · intro e;exact hf (e ▸ z0.resolve_left q)
      · intro e;exact hf (e ▸ y1.resolve_left p)
      · exact q4
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=c3;exact yi h5 h8.2 t l1 l2 l3 l4 (by simpa[a1] using b8 ha) (by simpa[a2] using b8 hb) f r1 r2 u1 u2 u3 u4
lemma rc {k:ℕ}{S:I ℕ}(hl:Live R m T k 1 S) : a8 m T k 1 (C m (S:Set ℕ))->S.card+1=k -> ∀ {w0 a b:ℕ},w0∈S->nv N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 generalize ht:1=t at hl
 induction hl with
 | stop=>omega
 | @un k0 t0 x U hl _ =>
  obtain rfl:t0=0:=by omega
  intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]));have f:x∈U:=(j0 hl hw0 hbad).2;have eS:insert x U=U:=B1 f;have h4:=hu.min hl hm
  have h5:(insert (x^^^m) U).card=k0+1:=by rw[A2 hf];rw[eS] at hc;omega
  obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht
  have tr:∀ {c i:ℕ},Lg N m T i->c∈insert x U->Uq N true (insert x U) c i ->
    Uq N false (insert (x^^^m) U) (if c=x then (if x.testBit i then x else x^^^m) else c) i:=by
   intro c i hi hcS uci
   by_cases h8:c=x
   · subst c;rw[if_pos rfl]
     have q1:∀ w∈U,w≠x->a5 N false w i=false:=by intro w hw h9;have h2:=uci.2 w (by simp[hw]) h9;revert h2;unfold a5;cases w.testBit i<;>cases w.testBit (N+i)<;>simp
     cases h6:x.testBit i with
     | true =>
      rw[if_pos rfl]
      have q0:a5 N false x i=true:=by have h1:=uci.1;revert h1;unfold a5;simp[h6]
      refine⟨q0,λ w hw hne'=>?_⟩;simp only[A4] at hw
      rcases hw with rfl|hw
      · simp[a5,B4,h6,hi.1]
      · exact q1 w hw hne'
     | false =>
      rw[if_neg (by simp)]
      have q0:a5 N false (x^^^m) i=true:=by have h1:=uci.1;revert h1;unfold a5;simp[B4,h6,hi.1,hi.2.1]
      refine⟨q0,λ w hw hne'=>?_⟩;simp only[A4] at hw
      rcases hw with rfl|hw
      · exact absurd rfl hne'
      · by_cases h9:w=x
        · subst w;simp[a5,h6]
        · exact q1 w hw h9
   · rw[if_neg h8];have v:=w6 hi (λ e=>absurd e h8) hcS uci;rw[if_neg h8] at v;rw[eS] at hcS;exact kd hl hi (by simp[hcS]) v
  have v1:=tr l1 ha u1;have v2:=tr l2 hb u2;have v3:=tr l3 ha u3;have v4:=tr l4 hb u4
  have e3:(if a=x then if x.testBit j1=true then x else x^^^m else a) =
    (if a=x then if x.testBit i1=true then x else x^^^m else a):=by
   by_cases n:a=x
   · rw[if_pos n,if_pos n];rw[n] at p1;rw[p1]
   · rw[if_neg n,if_neg n]
  have e4:(if b=x then if x.testBit j2=true then x else x^^^m else b) =
    (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
   by_cases z:b=x
   · rw[if_pos z,if_pos z];rw[z] at p2;rw[p2]
   · rw[if_neg z,if_neg z]
  rw[e3] at v3;rw[e4] at v4
  have q2:(if a=x then if x.testBit i1=true then x else x^^^m else a)∈insert (x^^^m) U:=by rw[eS] at ha;split_ifs<;>simp[ha,f]
  have q3:(if b=x then if x.testBit i2=true then x else x^^^m else b)∈insert (x^^^m) U:=by rw[eS] at hb;split_ifs<;>simp[hb,f]
  have h3:(if a=x then if x.testBit i1=true then x else x^^^m else a) ≠
    (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
   rw[eS] at ha hb
   by_cases n:a=x
   · have z:b≠x:=λ e=>hab (n.trans e.symm);rw[if_pos n,if_neg z]
     split_ifs
     · exact λ e=>z e.symm
     · intro e;exact hf (e ▸ hb)
   · by_cases z:b=x
     · rw[if_neg n,if_pos z]
       split_ifs
       · exact n
       · intro e;exact hf (e.symm ▸ ha)
     · rw[if_neg n,if_neg z];exact hab
  refine jt hl h4.2 h5 l1 l2 l3 l4 q2 q3 h3 ?_ ?_ v1 v2 v3 v4
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r1 x (by simp),l1.1,l2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),l3.2.1,l4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k0 t0 d x y U hxy hal hl ih =>
  subst ht;intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have q5:op d x y∉insert x (insert y U):=λ h=>hu.fresh hl hm (c5 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>q5 (by simp[h]);have h4:=hu.min hl hm
  by_cases f:x∈U
  · by_cases h0:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B1 h0,B1 f]
      have q6:=h4.size.1;rw[A2 hf] at q6;rw[eS] at hc;omega
    · exact am hxy hal hl hm f h0 hc hw0 hbad ha hb hab hht
  · by_cases h0:y∈U
    · have h7:insert x (insert y U)=insert y (insert x U):=D9 _ _ _;rw[f6] at hl;rw[h7] at hm hc hw0 hbad ha hb hht;exact am hxy.symm hal.symm hl hm h0 f hc hw0 hbad ha hb hab hht
    · have q4:(insert (op d x y) U).card+1=k0:=by
       rw[A2 (by simp[hxy,f]),A2 h0] at hc;rw[A2 hf];omega
      by_cases h3:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases h3 with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact jb hxy (A5 rfl) hl f h0 this
      · exact ih rfl h4.2 q4 (b8 hw0) (d9 hxy hl hw0 (λ_=>f) (λ_=>h0) hbad)
         (b8 ha) (b8 hb) (v8 hf ha hb hab h3)
         (cw hxy (A5 rfl) hl ha hb (λ_=>f) (λ_=>h0) (λ_=>f) (λ_=>h0) hht)
end v3
section v4
variable {N m T:ℕ}
def c6 (N:ℕ)(p:Option Bool)(w i:ℕ):Bool :=
 match p with|none=>a5 N true w i|some b=>b9 N b w i
def p9 (N:ℕ)(σ:ℕ->Option Bool)(S:Finset ℕ)(a i:ℕ):Prop := c6 N (σ a) a i=true∧∀ c∈S,c≠a->c6 N (σ c) c i=false
def n7 (N m T:ℕ)(σ:ℕ->Option Bool)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := ∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ p9 N σ S a i1∧p9 N σ S b i2∧a.testBit i1=va∧b.testBit i2=vb
def n8 (N m T:ℕ)(σ:ℕ->Option Bool)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := ∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ p9 N σ S a j1∧p9 N σ S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb
def bf (N m T:ℕ)(σ:ℕ->Option Bool)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := n7 N m T σ S a b va vb∨n8 N m T σ S a b va vb
def be (N m T:ℕ)(σ:ℕ->Option Bool)(S:Finset ℕ)(a b:ℕ):Prop := bf N m T σ S a b true false∨bf N m T σ S a b false true ∨ (bf N m T σ S a b true true∧bf N m T σ S a b false false)
def HtO (N m T:ℕ)(σ:ℕ->Option Bool)(S:Finset ℕ)(a b:ℕ):Prop := ∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ p9 N σ S a i1∧p9 N σ S b i2∧p9 N σ S a j1∧p9 N σ S b j2 ∧ a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
structure R1Spec (N m T:ℕ) (S:Finset ℕ) (σ:ℕ->Option Bool):Prop where
 cov:∀ i,Lg N m T i->∃ w∈S,c6 N (σ w) w i=true
 no_conf:∀ a∈S,∀ b∈S,a≠b->σ a=none->σ b=none->¬ be N m T σ S a b
 no_ht:∀ a∈S,∀ b∈S,a≠b->¬ HtO N m T σ S a b
 no_hit10:∀ w∈S,∀ a1∈S,∀ a2∈S,∀ bw:Bool,σ w=some bw->σ a1=none->σ a2=none ->
  ¬ (n7 N m T σ S w a1 bw bw∧n8 N m T σ S w a2 (!bw) (!bw))
 no_uneg:∀ w∈S,∀ b1∈S,∀ b2∈S,σ w=some true ->
  ∀ i1 i2 j1 j2,Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
  (∀ u∈S,u.testBit i1=u.testBit i2)->(∀ u∈S,u.testBit (N+j1)=u.testBit (N+j2)) ->
  p9 N σ S w i1->p9 N σ S b1 i2->p9 N σ S w j1->p9 N σ S b2 j2 ->
  b1.testBit i2=false->b2.testBit j2=false->False
lemma j9 {p:Option J}{w i:ℕ}(h:c6 N p w i=true):a5 N true w i=true:=by
 cases p with
 | none=>exact h
 | some b=>exact d4 h
lemma g4 {b:J}{w i:ℕ}(h:c6 N (some b) w i=true):w.testBit i=b :=
 k5 h
lemma s7 {p:Option J}{w i:ℕ}(h:c6 N p w i=true):w.testBit (N+i)=!w.testBit i:=by have hs:=j9 h;revert hs;unfold a5;cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma n7.symm {σ:ℕ->Option J}{S:I ℕ}{a b:ℕ}{va vb:J}(h:n7 N m T σ S a b va vb):n7 N m T σ S b a vb va:=by obtain⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩:=h;exact⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
lemma n8.symm {σ:ℕ->Option J}{S:I ℕ}{a b:ℕ}{va vb:J}(h:n8 N m T σ S a b va vb):n8 N m T σ S b a vb va:=by obtain⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩:=h;exact⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
lemma bf.symm {σ:ℕ->Option J}{S:I ℕ}{a b:ℕ}{va vb:J}(h:bf N m T σ S a b va vb):bf N m T σ S b a vb va :=
 h.elim (λ h=>A5 h.symm) (λ h=>A7 h.symm)
lemma be.symm {σ:ℕ->Option J}{S:I ℕ}{a b:ℕ}(h:be N m T σ S a b):be N m T σ S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A7 (A5 h.symm)
 · exact A5 h.symm
 · exact A7 (A7 ⟨h1.symm,h2.symm⟩)
lemma HtO.symm {σ:ℕ->Option J}{S:I ℕ}{a b:ℕ}(h:HtO N m T σ S a b):HtO N m T σ S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma aj {x y i:ℕ}{d p:J}(f:a5 N true x i=true)(e:b9 N p (op d x y) i=true):p=x.testBit i:=by
 revert f e;unfold a5 b9;simp only[a7]
 cases p<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
  cases y.testBit i<;>cases y.testBit (N+i)<;>simp
lemma dv {p d:J}{x y i:ℕ}(e:a5 N true x i=false)(f:b9 N p y i=false):b9 N p (op d x y) i=false:=by
 revert e f;unfold a5 b9;simp only[a7]
 cases p<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
  cases y.testBit i<;>cases y.testBit (N+i)<;>simp
lemma w4 {p:Option J}{d:J}{x y i:ℕ}(e:c6 N p x i=false)(f:c6 N p y i=false):c6 N p (op d x y) i=false:=by
 revert e f;cases p with
 | none =>
  unfold c6 a5;simp only[a7]
  cases d<;>cases x.testBit i<;>cases x.testBit (N+i)<;>cases y.testBit i<;>cases y.testBit (N+i)<;>simp
 | some b =>
  unfold c6 b9;simp only[a7]
  cases b<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i)<;>cases y.testBit i<;>cases y.testBit (N+i)<;>simp
lemma al {p:Option J}{d:J}{x y i:ℕ}(f:c6 N p x i=true)(h:c6 N p y i=false)(e:c6 N p (op d x y) i=true) : (op d x y).testBit i=x.testBit i:=by
 revert f h e;cases p with
 | none =>
  unfold c6 a5;simp only[a7]
  cases d<;>cases x.testBit i<;>cases x.testBit (N+i)<;>cases y.testBit i<;>cases y.testBit (N+i)<;>simp
 | some b =>intro f _ e;rw[g4 e,g4 f]
lemma gz {d va vb:J}{x y e f:ℕ}(n:a5 N true x e=true)(t:a5 N true y f=true)(v:a5 N true y e=false)(z:a5 N true x f=false)(v1:a5 N true (op d x y) e=true)(v2:a5 N true (op d x y) f=true)(h:x.testBit e=x.testBit f)(k:y.testBit e=y.testBit f)(p1:x.testBit e=va)(p2:y.testBit f=vb):d=!vb∧d=!va:=by
 revert n t v z v1 v2 h k p1 p2;unfold a5;simp only[a7,A9]
 cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma el {d va vb:J}{x y e f:ℕ}(n:a5 N true x e=true)(t:a5 N true y f=true)(v:a5 N true y e=false)(z:a5 N true x f=false)(v1:a5 N true (op d x y) e=true)(v2:a5 N true (op d x y) f=true)(h:x.testBit (N+e)=x.testBit (N+f))(k:y.testBit (N+e)=y.testBit (N+f))(p1:x.testBit (N+e)=va)(p2:y.testBit (N+f)=vb):d=!vb∧d=!va:=by
 revert n t v z v1 v2 h k p1 p2;unfold a5;simp only[a7,A9]
 cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma ln {k0 x:ℕ}{U:I ℕ}(hl:Live R m T k0 0 (insert (x^^^m) U))(hm:a8 m T (k0+1) 1 (C m ((insert x U:I ℕ):Set ℕ)))(h6:x∈U)(hc:(insert x U).card+1=k0+1) : let σ:ℕ->Option J:=λ c=>if c=x then none else some true
  R1Spec N m T (insert x U) σ∧∀ c∈insert x U,σ c=none->c=x:=by
 have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (c5 _ _ (by simp[h]));have eS:insert x U=U:=B1 h6;have h3:=hu.min hl hm
 have h0:(insert (x^^^m) U).card=k0+1:=by rw[A2 hf];rw[eS] at hc;omega
 let σ:ℕ->Option J:=λ c=>if c=x then none else some true
 have k:∀ {c i:ℕ},Lg N m T i->c∈insert x U->p9 N σ (insert x U) c i ->
   Uq N false (insert (x^^^m) U) (if c=x then (if x.testBit i then x else x^^^m) else c) i:=by
  intro c i hi hcS uci
  by_cases h5:c=x
  · subst c;rw[if_pos rfl]
    have h8:∀ w∈U,w≠x->a5 N false w i=false:=by intro w hw d;have h2:=uci.2 w (by simp[hw]) d;simp only[σ,if_neg d,c6,b9,A9] at h2;simpa[a5] using h2
    cases h7:x.testBit i with
    | true =>
     rw[if_pos rfl]
     have h4:a5 N false x i=true:=by have h1:=uci.1;simp only[σ,if_pos rfl,c6] at h1;revert h1;unfold a5;simp[h7]
     refine⟨h4,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · simp[a5,B4,h7,hi.1]
     · exact h8 w hw hne'
    | false =>
     rw[if_neg (by simp)]
     have h4:a5 N false (x^^^m) i=true:=by have h1:=uci.1;simp only[σ,if_pos rfl,c6] at h1;revert h1;unfold a5;simp[B4,h7,hi.1,hi.2.1]
     refine⟨h4,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact absurd rfl hne'
     · by_cases d:w=x
       · subst w;simp[a5,h7]
       · exact h8 w hw d
  · rw[if_neg h5];have h1:=uci.1;simp only[σ,if_neg h5,c6,b9,A9] at h1;have h4:a5 N false c i=true:=by simpa[a5] using h1
    refine⟨h4,λ w hw hne'=>?_⟩;simp only[A4] at hw
    rcases hw with rfl|hw
    · have h2:=uci.2 x (by simp) (C3 h5);simp only[σ,if_pos rfl,c6] at h2;revert h2;unfold a5;simp[B4,hi.1,hi.2.1]
      cases x.testBit i<;>cases x.testBit (N+i)<;>simp
    · by_cases d:w=x
      · subst w;have h2:=uci.2 x (by simp) (C3 h5);simp only[σ,if_pos rfl,c6] at h2;revert h2;unfold a5;cases x.testBit i<;>cases x.testBit (N+i)<;>simp
      · have h2:=uci.2 w (by simp[hw]) hne';simp only[σ,if_neg d,c6,b9,A9] at h2;simpa[a5] using h2
 have v:∀ {i1 i2:ℕ},Lg N m T i1->Lg N m T i2->(∀ w∈insert x U,w.testBit i1=w.testBit i2) ->
   ∀ w∈insert (x^^^m) U,w.testBit i1=w.testBit i2:=by
  intro i1 i2 l1 l2 r1 w hw;simp at hw
  rcases hw with rfl|hw
  · simp[r1 x (by simp),l1.1,l2.1]
  · exact r1 w (by simp[hw])
 have f:∀ {j1 j2:ℕ},Lg N m T j1->Lg N m T j2->(∀ w∈insert x U,w.testBit (N+j1)=w.testBit (N+j2)) ->
   ∀ w∈insert (x^^^m) U,w.testBit (N+j1)=w.testBit (N+j2):=by
  intro j1 j2 l3 l4 r2 w hw;simp at hw
  rcases hw with rfl|hw
  · simp[r2 x (by simp),l3.2.1,l4.2.1]
  · exact r2 w (by simp[hw])
 have z:∀ c∈insert x U,σ c=none->c=x:=by intro c _ hsc;by_cases h:c=x;exact h;simp[σ,h] at hsc
 refine⟨⟨?_,?_,?_,?_,?_⟩,z⟩
 · intro i hi;obtain⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2;simp only[A4] at hw
   rcases hw with rfl|hw
   · refine⟨x,by simp,?_⟩;simp only[σ,if_pos rfl,c6];revert hs;unfold a5;simp[B4,hi.1,hi.2.1,pos']
     cases x.testBit i<;>cases x.testBit (N+i)<;>simp
   · by_cases d:w=x
     · subst w;refine⟨x,by simp,?_⟩;simp only[σ,if_pos rfl,c6];exact m9 _ hs
     · refine⟨w,by simp[hw],?_⟩;simp only[σ,if_neg d,c6,b9,A9];simpa[a5,pos'] using hs
 · intro a ha b hb hab hsa hsb;exact absurd ((z a ha hsa).trans (z b hb hsb).symm) hab
 · intro a ha b hb hab hht;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht;have v1:=k l1 ha u1;have v2:=k l2 hb u2;have v3:=k l3 ha u3;have v4:=k l4 hb u4
   have e3:(if a=x then if x.testBit j1=true then x else x^^^m else a) =
     (if a=x then if x.testBit i1=true then x else x^^^m else a):=by
    by_cases n:a=x
    · rw[if_pos n,if_pos n];rw[n] at p1;rw[p1]
    · rw[if_neg n,if_neg n]
   have e4:(if b=x then if x.testBit j2=true then x else x^^^m else b) =
     (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
    by_cases t:b=x
    · rw[if_pos t,if_pos t];rw[t] at p2;rw[p2]
    · rw[if_neg t,if_neg t]
   rw[e3] at v3;rw[e4] at v4;rw[eS] at ha hb
   refine jt hl h3.2 h0 l1 l2 l3 l4 (by split_ifs<;>simp[ha,h6]) (by split_ifs<;>simp[hb,h6]) ?_
    (v l1 l2 r1) (f l3 l4 r2) v1 v2 v3 v4
   by_cases n:a=x
   · have t:b≠x:=λ e=>hab (n.trans e.symm);rw[if_pos n,if_neg t];split_ifs
     · exact λ e=>t e.symm
     · intro e;exact hf (e ▸ hb)
   · by_cases t:b=x
     · rw[if_neg n,if_pos t];split_ifs
       · exact n
       · intro e;exact hf (e.symm ▸ ha)
     · rw[if_neg n,if_neg t];exact hab
 · intro w hw a1 ha1 a2 ha2 bw hsw hsa1 hsa2 ⟨hx1,hy2⟩;have q0:=z a1 ha1 hsa1;have q1:=z a2 ha2 hsa2;subst a1;subst a2;have d:w≠x:=λ e=>by rw[e] at hsw;simp[σ] at hsw
   have q4:bw=true:=by simp[σ,if_neg d] at hsw;exact hsw
   subst bw;obtain⟨i1,i2,l1,l2,r1,u1,u2,p1,p2⟩:=hx1;obtain⟨j1,j2,l3,l4,r2,u3,u4,p3,p4⟩:=hy2;have v1:=k l1 hw u1;have v2:=k l2 ha1 u2;have v3:=k l3 hw u3;have v4:=k l4 ha2 u4
   have h9:x.testBit j2=true:=by have hN:=s7 u4.1;rw[p4] at hN;cases h:x.testBit j2<;>rw[h] at hN<;>first|rfl|exact Bool.noConfusion hN
   simp only[if_neg d,if_pos rfl,p2,h9,if_true] at v1 v2 v3 v4;rw[eS] at hw
   exact jt hl h3.2 h0 l1 l2 l3 l4 (by simp[hw]) (by simp[h6]) d
    (v l1 l2 r1) (f l3 l4 r2) v1 v2 v3 v4
 · intro w hw b1 hb1 b2 hb2 hsw i1 i2 j1 j2 l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 pb1 pb2;have d:w≠x:=λ e=>by rw[e] at hsw;simp[σ] at hsw
   have q2:b1=x:=by by_contra hne';have h1:=u2.1;simp only[σ,if_neg hne'] at h1;rw[g4 h1] at pb1;simp at pb1
   have q3:b2=x:=by by_contra hne';have h1:=u4.1;simp only[σ,if_neg hne'] at h1;rw[g4 h1] at pb2;simp at pb2
   subst b1;subst b2;have v1:=k l1 hw u1;have v2:=k l2 hb1 u2;have v3:=k l3 hw u3;have v4:=k l4 hb2 u4;simp only[if_neg d,if_pos rfl,pb1,pb2,E2,if_false] at v1 v2 v3 v4;rw[eS] at hw
   exact jt hl h3.2 h0 l1 l2 l3 l4 (by simp[hw]) (by simp) (by rintro rfl;exact hf hw)
    (v l1 l2 r1) (f l3 l4 r2) v1 v2 v3 v4
lemma w3 {k0:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(hal:Al R d x y)(q8:Live R m T k0 1 (insert (op d x y) U))(hm:a8 m T (k0+1) 1 (C m ((insert x (insert y U):I ℕ):Set ℕ)))(a4:x∈U)(h9:y∉U)(hc:(insert x (insert y U)).card+1=k0+1){w0:ℕ}(c0:w0∈insert x (insert y U))(c1:nv N m T (insert x (insert y U)) w0) : ∃ σ:ℕ->Option J,R1Spec N m T (insert x (insert y U)) σ ∧ ∀ c∈insert x (insert y U),σ c=none->c=x:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,hal⟩;have hfS:op d x y∉insert x (insert y U):=λ h=>hu.fresh q8 hm (c5 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>hfS (by simp[h]);have eS:insert x (insert y U)=insert y U:=B1 (by simp[a4]);have c2:=hu.min q8 hm
 have h8:(insert (op d x y) U).card+1=k0+1:=by rw[A2 hf];rw[eS,A2 h9] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=d9 h4 q8 c0 (λ e=>absurd e hne) (λ_=>h9) c1;have c3:=dn q8 c2.2 h8 li lj (b8 c0) ui uj;rw[pi,pj] at c3;simp at c3
 subst w0;obtain⟨π,hcov',hrect',_,ht1'⟩:=bc q8 c2.2 h8;let σ:ℕ->Option J:=λ c=>if c=x then none else some (π (if c=y then op d x y else c))
 have h0:∀ c∈insert x (insert y U),σ c=none->c=x:=by intro c _ hsc;by_cases h:c=x;exact h;simp[σ,h] at hsc
 have h7:∀ {i:ℕ},Lg N m T i->p9 N σ (insert x (insert y U)) x i ->
   (π x=x.testBit i∧b9 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧b9 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · right;have h1:=uxi.1;simp only[σ,if_pos rfl,c6] at h1;exact⟨aj h1 hs,hs⟩
  · by_cases f:w=x
    · subst w;left;exact⟨(k5 hs).symm,hs⟩
    · exfalso;have q3:w≠y:=λ e=>h9 (e ▸ hw);have h2:=uxi.2 w (by simp[hw]) f;simp only[σ,if_neg f,if_neg q3,c6] at h2;rw[hs] at h2;simp at h2
 have h3:∀ {c i:ℕ},c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
   (c=x->p9 N σ (insert x (insert y U)) x i):=by
  intro c i _ uci hcx;subst c;refine⟨by simpa[σ,c6] using uci.1,λ w hw f=>?_⟩;by_contra h1;rw[C7] at h1;have:=uci.2 w hw f;rw[j9 h1] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,c4,uip,f2,pip,f0⟩:=c1;have h1:=h7 lip (h3 c0 uip rfl);rw[pip] at h1;have h2:=h7 c4 (h3 c0 f2 rfl);rw[f0] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩
  · rw[p1] at p2;exact Bool.noConfusion p2
  · rw[p1,p2];decide
  · rw[p1,p2];decide
  · rw[p1] at p2;exact Bool.noConfusion p2
 have a3:∀ {i:ℕ},Lg N m T i->p9 N σ (insert x (insert y U)) x i ->
   bg N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
  intro i hi uxi
  have hU:∀ w∈U,w≠x->b9 N (π w) w i=false:=by intro w hw f;have q3:w≠y:=λ e=>h9 (e ▸ hw);have h2:=uxi.2 w (by simp[hw]) f;simpa only [σ,if_neg f,if_neg q3,c6] using h2
  have b3:π x≠x.testBit i->b9 N (π x) x i=false:=by intro hne';by_contra hc';rw[C7] at hc';exact hne' (k5 hc').symm
  have a0:π (op d x y)≠x.testBit i->b9 N (π (op d x y)) (op d x y) i=false:=by intro hne';by_contra hc';rw[C7] at hc';have h1:=uxi.1;simp only[σ,if_pos rfl,c6] at h1;exact hne' (aj h1 hc')
  rcases h7 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
  · rw[if_pos q1];refine⟨q2,λ w hw hne'=>?_⟩;simp only[A4] at hw
    rcases hw with rfl|hw
    · exact a0 (by rw[<-q1];exact h6.symm)
    · exact hU w hw hne'
  · have q1':π x≠x.testBit i:=by rw[<-q1];exact h6
    rw[if_neg q1'];refine⟨q2,λ w hw hne'=>?_⟩;simp only[A4] at hw
    rcases hw with rfl|hw
    · exact absurd rfl hne'
    · by_cases f:w=x
      · subst w;exact b3 q1'
      · exact hU w hw f
 have v:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->c≠x->p9 N σ (insert x (insert y U)) c i ->
   bg N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
  intro c i hi hcS hcx uci
  have hU:∀ w∈U,w≠c->b9 N (π w) w i=false:=by
   intro w hw hwc
   by_cases f:w=x
   · subst w;by_contra hc';rw[C7] at hc';have:=uci.2 x (by simp) (C3 hcx);simp only[σ,if_pos rfl,c6] at this;rw[d4 hc'] at this;simp at this
   · have q3:w≠y:=λ e=>h9 (e ▸ hw);have h2:=uci.2 w (by simp[hw]) hwc;simpa only [σ,if_neg f,if_neg q3,c6] using h2
  by_cases q4:c=y
  · subst c;rw[if_pos rfl];obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hw
    · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;have hzU:=hz.resolve_left hne';exact hU z hzU (λ e=>h9 (e ▸ hzU))
    · exfalso;rw[hU w hw (λ e=>h9 (e ▸ hw))] at hs;simp at hs
  · rw[if_neg q4];have h1:=uci.1;simp only[σ,if_neg hcx,if_neg q4,c6] at h1;refine⟨h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
    rcases hw with rfl|hw
    · have hx0:=uci.2 x (by simp) (C3 hcx);have hy0:=uci.2 y (by simp) (C3 q4);simp only[σ,if_pos rfl,c6] at hx0;simp only[σ,if_neg h4.symm,↓reduceIte,c6] at hy0;exact dv hx0 hy0
    · exact hU w hw hne'
 have n:∀ {i1 i2:ℕ},(∀ w∈insert x (insert y U),w.testBit i1=w.testBit i2) ->
   ∀ w∈insert (op d x y) U,w.testBit i1=w.testBit i2:=by
  intro i1 i2 r1 w hw;simp at hw
  rcases hw with rfl|hw
  · simp only[a7,r1 x (by simp),r1 y (by simp)]
  · exact r1 w (by simp[hw])
 have k:∀ {j1 j2:ℕ},(∀ w∈insert x (insert y U),w.testBit (N+j1)=w.testBit (N+j2)) ->
   ∀ w∈insert (op d x y) U,w.testBit (N+j1)=w.testBit (N+j2):=by
  intro j1 j2 r2 w hw;simp at hw
  rcases hw with rfl|hw
  · simp only[a7,r2 x (by simp),r2 y (by simp)]
  · exact r2 w (by simp[hw])
 have q5:∀ {i1 i2 j1 j2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
   (∀ w∈insert x (insert y U),w.testBit i1=w.testBit i2) ->
   (∀ w∈insert x (insert y U),w.testBit (N+j1)=w.testBit (N+j2)) ->
   p9 N σ (insert x (insert y U)) x i1->p9 N σ (insert x (insert y U)) y i2 ->
   p9 N σ (insert x (insert y U)) x j1->p9 N σ (insert x (insert y U)) y j2 ->
   x.testBit i1=x.testBit j1->False:=by
  intro i1 i2 j1 j2 l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 p1;have q6:=a3 l1 u1;have q0:=a3 l3 u3;rw[<-p1] at q0;have g2:=v l2 (by simp) h4.symm u2;have w1:=v l4 (by simp) h4.symm u4;simp only[↓reduceIte] at g2 w1
  by_cases y1:π x=x.testBit i1
  · rw[if_pos y1] at q6 q0
    exact hrect' (a:=x) (b:=op d x y) l1 l2 l3 l4 (by simp[a4]) (by simp) (λ e=>hf (e ▸ a4))
     (n r1) (k r2) q6 g2 q0 w1
  · rw[if_neg y1] at q6 q0;have v1:=q6.1;have v2:=g2.1;have v3:=q0.1;have v4:=w1.1;have e1:=r1 x (by simp);have e2:=r2 x (by simp);have e1b:=r1 y (by simp);have e2b:=r2 y (by simp);have n1:=u1.2 y (by simp) h4.symm;have n3:=u3.2 y (by simp) h4.symm;have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;simp only[σ,if_pos rfl,if_neg h4.symm,↓reduceIte,c6] at n1 n2 n3 n4 s1 s2 s3 s4;revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1;unfold a5 b9;simp only[a7]
    cases π (op d x y)<;>cases d<;>simp<;>grind
 have t:∀ {c:ℕ},c∈insert x (insert y U)->x≠c ->
   ∀ {i1 i2 j1 j2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
   (∀ w∈insert x (insert y U),w.testBit i1=w.testBit i2) ->
   (∀ w∈insert x (insert y U),w.testBit (N+j1)=w.testBit (N+j2)) ->
   p9 N σ (insert x (insert y U)) x i1->p9 N σ (insert x (insert y U)) c i2 ->
   p9 N σ (insert x (insert y U)) x j1->p9 N σ (insert x (insert y U)) c j2 ->
   x.testBit i1=x.testBit j1->False:=by
  intro c hcS hxc i1 i2 j1 j2 l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 p1
  by_cases q4:c=y
  · subst c;exact q5 l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 p1
  · have x2:c∈U:=by rw[eS] at hcS;simp at hcS;exact hcS.resolve_left q4
    have q6:=a3 l1 u1;have q0:=a3 l3 u3;rw[<-p1] at q0;have uc2:=v l2 hcS hxc.symm u2;have uc4:=v l4 hcS hxc.symm u4;rw[if_neg q4] at uc2 uc4;refine hrect' l1 l2 l3 l4 (by split_ifs<;>simp[a4]) (by simp[x2]) ?_ (n r1) (k r2) q6 uc2 q0 uc4
    split_ifs
    · exact hxc
    · exact λ e=>hf (e ▸ x2)
 refine⟨σ,⟨?_,?_,?_,?_,?_⟩,h0⟩
 · intro i hi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
   rcases hw with rfl|hw
   · by_cases hxs:b9 N (π (op d x y)) x i=true
     · exact⟨x,by simp,by simp only[σ,if_pos rfl,c6];exact d4 hxs⟩
     · refine⟨y,by simp,?_⟩;simp only[σ,if_neg h4.symm,↓reduceIte,c6];revert hs hxs;unfold b9;simp only[a7]
       cases π (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
   · by_cases f:w=x
     · subst w;exact⟨x,by simp,by simp only[σ,if_pos rfl,c6];exact d4 hs⟩
     · have q3:w≠y:=λ e=>h9 (e ▸ hw);exact⟨w,by simp[hw],by simpa only [σ,if_neg f,if_neg q3,c6] using hs⟩
 · intro a ha b hb hab hsa hsb;exact absurd ((h0 a ha hsa).trans (h0 b hb hsb).symm) hab
 · intro a ha b hb hab hht
   by_cases x1:a=x
   · subst a;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hht;exact t hb hab l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 p1
   · by_cases q7:b=x
     · subst b;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hht.symm;exact t ha hab.symm l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 p1
     · obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=hht;have w2:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
       have b0:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
       refine hrect' l1 l2 l3 l4 (by split_ifs with h;simp;simp[w2.resolve_left h])
        (by split_ifs with h;simp;simp[b0.resolve_left h]) ?_ (n r1) (k r2)
        (v l1 ha x1 u1) (v l2 hb q7 u2) (v l3 ha x1 u3) (v l4 hb q7 u4)
       split_ifs with p q q
       · exact absurd (p.trans q.symm) hab
       · intro e;exact hf (e ▸ b0.resolve_left q)
       · intro e;exact hf (e ▸ w2.resolve_left p)
       · exact hab
 · intro w hw a1 ha1 a2 ha2 bw hsw hsa1 hsa2 ⟨hx1,hy2⟩;have ha1x:=h0 a1 ha1 hsa1;have ha2x:=h0 a2 ha2 hsa2;subst a1;subst a2;have f:w≠x:=λ e=>by rw[e] at hsw;simp[σ] at hsw
   obtain⟨i1,i2,l1,l2,r1,u1,u2,_,p2⟩:=hx1;obtain⟨j1,j2,l3,l4,r2,u3,u4,_,p4⟩:=hy2
   have px2:x.testBit j2=bw:=by have hN:=s7 u4.1;rw[p4] at hN;cases bw<;>cases h:x.testBit j2<;>rw[h] at hN<;>first|rfl|exact Bool.noConfusion hN
   exact t hw f.symm l2 l1 l4 l3 (λ u hu=>(r1 u hu).symm) (λ u hu=>(r2 u hu).symm)
    u2 u1 u4 u3 (by rw[p2,px2])
 · intro w hw b1 hb1 b2 hb2 hsw i1 i2 j1 j2 l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 pb1 pb2;have f:w≠x:=λ e=>by rw[e] at hsw;simp[σ] at hsw
   have hpw:π (if w=y then op d x y else w)=true:=by simp only[σ,if_neg f] at hsw;exact Option.some.inj hsw
   have hmw:(if w=y then op d x y else w)∈insert (op d x y) U:=by
    have hw':w=y∨w∈U:=by rw[eS] at hw;simpa using hw
    split_ifs with h;simp;simp[hw'.resolve_left h]
   have h5:∀ {b i:ℕ},Lg N m T i->b∈insert x (insert y U)->p9 N σ (insert x (insert y U)) b i ->
     b.testBit i=false->∃ z∈insert (op d x y) U,π z=false∧bg N π (insert (op d x y) U) z i:=by
    intro b i hi hbS ubi pbi
    by_cases q7:b=x
    · subst b;have ux:=a3 hi ubi;rw[pbi] at ux;refine⟨if π x=false then x else op d x y,by split_ifs<;>simp[a4],?_,ux⟩
      split_ifs with h
      · exact h
      · cases h1:π x<;>cases h2:π (op d x y)
        · exact absurd h1 h
        · exact absurd h1 h
        · rfl
        · exact absurd (h1.trans h2.symm) h6
    · have hzb:(if b=y then op d x y else b)∈insert (op d x y) U:=by
       have b0:b=y∨b∈U:=by rw[eS] at hbS;simpa using hbS
       split_ifs with h;simp;simp[b0.resolve_left h]
      have uc:=v hi hbS q7 ubi;refine⟨_,hzb,?_,uc⟩;have h1:=ubi.1;simp only[σ,if_neg q7] at h1;rw[<-pbi];exact(g4 h1).symm
   obtain⟨z1,hz1,y2,uz1⟩:=h5 l2 hb1 u2 pb1;obtain⟨z2,hz2,z0,uz2⟩:=h5 l4 hb2 u4 pb2
   exact ht1' rfl l1 l2 l3 l4 hmw hz1 hz2 hpw y2 z0 (n r1) (k r2)
    (v l1 hw f u1) uz1 (v l3 hw f u3) uz2
lemma qr {k:ℕ}{S:I ℕ}(hl:Live R m T k 1 S) : a8 m T k 1 (C m (S:Set ℕ))->S.card+1=k -> ∀ {w0:ℕ},w0∈S->nv N m T S w0->∃ σ:ℕ->Option J,R1Spec N m T S σ:=by
 generalize ht:1=t at hl
 induction hl with
 | stop=>omega
 | @un k0 t0 x U hl _ =>
  obtain rfl:t0=0:=by omega
  intro hm hc w0 hw0 hbad;have h9:x∈U:=(j0 hl hw0 hbad).2;exact⟨_,(ln hl hm h9 hc).1⟩
 | @bi k0 t0 d x y U hxy hal hl ih =>
  subst ht;intro hm hc w0 hw0 hbad;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have c2:op d x y∉insert x (insert y U):=λ h=>hu.fresh hl hm (c5 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>c2 (by simp[h]);have a0:=hu.min hl hm
  by_cases h9:x∈U
  · by_cases q3:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B1 q3,B1 h9]
      have f0:=a0.size.1;rw[A2 hf] at f0;rw[eS] at hc;omega
    · exact⟨(w3 hxy hal hl hm h9 q3 hc hw0 hbad).choose,(w3 hxy hal hl hm h9 q3 hc hw0 hbad).choose_spec.1⟩
  · by_cases q3:y∈U
    · have q5:insert x (insert y U)=insert y (insert x U):=D9 _ _ _;rw[f6] at hl;rw[q5] at hm hc hw0 hbad;obtain⟨σ,q6,_⟩:=w3 hxy.symm hal.symm hl hm q3 h9 hc hw0 hbad;rw[<-q5] at q6;exact⟨σ,q6⟩
    · have c1:(insert (op d x y) U).card+1=k0:=by
       rw[A2 (by simp[hxy,h9]),A2 q3] at hc;rw[A2 hf];omega
      obtain⟨σ',hsp'⟩:=ih rfl a0.2 c1 (b8 hw0) (d9 hxy hl hw0 (λ_=>h9) (λ_=>q3) hbad);let σ:ℕ->Option J:=λ c=>if c=x∨c=y then σ' (op d x y) else σ' c
      have n:∀ c,σ c=σ' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[σ];split_ifs<;>rfl
      have h3:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->p9 N σ (insert x (insert y U)) c i ->
        p9 N σ' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
       intro c i hi hcS hu
       by_cases h8:c=x∨c=y
       · rw[if_pos h8]
         have hU:∀ w∈U,c6 N (σ' w) w i=false:=by
          intro w hw;have q7:w≠x:=λ e=>h9 (e ▸ hw);have q8:w≠y:=λ e=>q3 (e ▸ hw);have f2:w≠c:=by rintro rfl;rcases h8 with rfl|rfl;exacts [h9 hw,q3 hw]
          have h2:=hu.2 w (by simp[hw]) f2;simpa only [σ,q7,q8,or_self,if_false] using h2
         obtain⟨w,hw,hs⟩:=hsp'.cov i hi;simp only[A4] at hw
         rcases hw with rfl|hw
         · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;exact hU z (hz.resolve_left hne')
         · rw[hU w hw] at hs;simp at hs
       · rw[if_neg h8];push Not at h8;refine⟨by have h1:=hu.1;simpa only [σ,h8.1,h8.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
         rcases hw with rfl|hw
         · have b3:=hu.2 x (by simp) (C3 h8.1);have c0:=hu.2 y (by simp) (C3 h8.2);simp only[σ,true_or,or_true,if_true] at b3 c0;exact w4 b3 c0
         · have q7:w≠x:=λ e=>h9 (e ▸ hw);have q8:w≠y:=λ e=>q3 (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [σ,q7,q8,or_self,if_false] using h2
      have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U) ->
        p9 N σ (insert x (insert y U)) c i ->
        (if c=x∨c=y then op d x y else c).testBit i=c.testBit i:=by
       intro c i hi hcS hu;have hv:=h3 hi hcS hu
       by_cases h8:c=x∨c=y
       · rw[if_pos h8] at hv⊢
         rcases h8 with rfl|rfl
         · have h1:=hu.1;have h2:=hu.2 y (by simp) hxy.symm;simp only[σ,true_or,or_true,if_true] at h1 h2;exact al h1 h2 hv.1
         · have h1:=hu.1;have h2:=hu.2 x (by simp) hxy;simp only[σ,true_or,or_true,if_true] at h1 h2;rw[f6] at h1 h2 hv⊢
           exact al h1 h2 hv.1
       · rw[if_neg h8]
      have h7:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U) ->
        p9 N σ (insert x (insert y U)) c i ->
        (if c=x∨c=y then op d x y else c).testBit (N+i)=c.testBit (N+i):=by
       intro c i hi hcS hu;have hv:=h3 hi hcS hu;rw[s7 hv.1,s7 hu.1,f hi hcS hu]
      have q0:∀ {i1 i2:ℕ},(∀ w∈insert x (insert y U),w.testBit i1=w.testBit i2) ->
        ∀ w∈insert (op d x y) U,w.testBit i1=w.testBit i2:=by
       intro i1 i2 r1 w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[a7,r1 x (by simp),r1 y (by simp)]
       · exact r1 w (by simp[hw])
      have h6:∀ {j1 j2:ℕ},(∀ w∈insert x (insert y U),w.testBit (N+j1)=w.testBit (N+j2)) ->
        ∀ w∈insert (op d x y) U,w.testBit (N+j1)=w.testBit (N+j2):=by
       intro j1 j2 r2 w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[a7,r2 x (by simp),r2 y (by simp)]
       · exact r2 w (by simp[hw])
      have v:∀ {a b:ℕ} {va vb:J},a∈insert x (insert y U)->b∈insert x (insert y U) ->
        n7 N m T σ (insert x (insert y U)) a b va vb ->
        n7 N m T σ' (insert (op d x y) U) (if a=x∨a=y then op d x y else a) (if b=x∨b=y then op d x y else b) va vb:=by
       intro a b va vb ha hb ⟨i1,i2,l1,l2,r1,u1,u2,p1,p2⟩;exact⟨i1,i2,l1,l2,q0 r1,h3 l1 ha u1,h3 l2 hb u2,by rw[f l1 ha u1,p1],by rw[f l2 hb u2,p2]⟩
      have h0:∀ {a b:ℕ} {va vb:J},a∈insert x (insert y U)->b∈insert x (insert y U) ->
        n8 N m T σ (insert x (insert y U)) a b va vb ->
        n8 N m T σ' (insert (op d x y) U) (if a=x∨a=y then op d x y else a) (if b=x∨b=y then op d x y else b) va vb:=by
       intro a b va vb ha hb ⟨j1,j2,l1,l2,r2,u1,u2,p1,p2⟩;exact⟨j1,j2,l1,l2,h6 r2,h3 l1 ha u1,h3 l2 hb u2,by rw[h7 l1 ha u1,p1],by rw[h7 l2 hb u2,p2]⟩
      have h5:∀ {va vb:J},σ' (op d x y)=none ->
        bf N m T σ (insert x (insert y U)) x y va vb->d=!vb∧d=!va:=by
       intro va vb q4 hsh
       rcases hsh with ⟨i1,i2,l1,l2,r1,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r2,u1,u2,p1,p2⟩
       · have v1:=(h3 l1 (by simp) u1).1;have v2:=(h3 l2 (by simp) u2).1;simp only[true_or,or_true,if_true,q4,c6] at v1 v2;have s1:=u1.1;have s2:=u2.1;have n1:=u1.2 y (by simp) hxy.symm;have n2:=u2.2 x (by simp) hxy;simp only[σ,true_or,or_true,if_true,q4,c6] at s1 s2 n1 n2;exact gz s1 s2 n1 n2 v1 v2 (r1 x (by simp)) (r1 y (by simp)) p1 p2
       · have v1:=(h3 l1 (by simp) u1).1;have v2:=(h3 l2 (by simp) u2).1;simp only[true_or,or_true,if_true,q4,c6] at v1 v2;have s1:=u1.1;have s2:=u2.1;have n1:=u1.2 y (by simp) hxy.symm;have n2:=u2.2 x (by simp) hxy;simp only[σ,true_or,or_true,if_true,q4,c6] at s1 s2 n1 n2;exact el s1 s2 n1 n2 v1 v2 (r2 x (by simp)) (r2 y (by simp)) p1 p2
      refine⟨σ,⟨?_,?_,?_,?_,?_⟩⟩
      · intro i hi;obtain⟨w,hw,hs⟩:=hsp'.cov i hi;simp only[A4] at hw
        rcases hw with rfl|hw
        · by_cases b0:c6 N (σ' (op d x y)) x i=true
          · exact⟨x,by simp,by simpa only [σ,true_or,if_true] using b0⟩
          · refine⟨y,by simp,?_⟩;simp only[σ,or_true,if_true];by_contra hys;rw[Bool.not_eq_true] at b0 hys;rw[w4 b0 hys] at hs;simp at hs
        · have q7:w≠x:=λ e=>h9 (e ▸ hw);have q8:w≠y:=λ e=>q3 (e ▸ hw);exact⟨w,by simp[hw],by simpa only [σ,q7,q8,or_self,if_false] using hs⟩
      · intro a ha b hb hab hsa hsb hcf
        by_cases h4:(a=x∨a=y)∧(b=x∨b=y)
        · have q4:σ' (op d x y)=none:=by rw[<-hsa];simp[σ,h4.1]
          have a3:be N m T σ (insert x (insert y U)) x y:=by
           rcases h4 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl hab
           · exact hcf
           · exact hcf.symm
           · exact absurd rfl hab
          rcases a3 with h|h|⟨h1,h2⟩
          · have:=h5 q4 h;simp at this
          · have:=h5 q4 h;simp at this
          · have q1:=h5 q4 h1;have q2:=h5 q4 h2;rw[q1.1] at q2;exact Bool.noConfusion q2.1
        · refine hsp'.no_conf _ (b8 ha) _ (b8 hb) (v8 hf ha hb hab h4)
           (by rwa[<-n]) (by rwa[<-n]) ?_
          rcases hcf with h|h|⟨h1,h2⟩
          · exact A5 (h.elim (λ h=>A5 (v ha hb h)) (λ h=>A7 (h0 ha hb h)))
          · exact A7 (A5 (h.elim (λ h=>A5 (v ha hb h)) (λ h=>A7 (h0 ha hb h))))
          · exact A7 (A7 ⟨h1.elim (λ h=>A5 (v ha hb h)) (λ h=>A7 (h0 ha hb h)),
             h2.elim (λ h=>A5 (v ha hb h)) (λ h=>A7 (h0 ha hb h))⟩)
      · intro a ha b hb hab hht;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht
        by_cases h4:(a=x∨a=y)∧(b=x∨b=y)
        · have v1:=(h3 l1 ha u1).1;have v2:=(h3 l2 hb u2).1;have v3:=(h3 l3 ha u3).1;have v4:=(h3 l4 hb u4).1;rw[if_pos h4.1] at v1 v3;rw[if_pos h4.2] at v2 v4
          have a4:op d x y=op d a b:=by
           rcases h4 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl hab
           · rfl
           · exact f6 _ _ _
           · exact absurd rfl hab
          have c3:σ a=σ' (op d a b):=by rw[<-a4];simp only[σ,h4.1,if_true]
          have c4:σ b=σ' (op d a b):=by rw[<-a4];simp only[σ,h4.2,if_true]
          rw[a4] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[c3] at s1 s3;rw[c4] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
          cases σ' (op d a b) with
          | none=>unfold c6 a5;simp only[a7];cases d<;>simp<;>grind
          | some pb=>unfold c6 b9;simp only[a7];cases pb<;>cases d<;>simp<;>grind
        · exact hsp'.no_ht _ (b8 ha) _ (b8 hb) (v8 hf ha hb hab h4)
           ⟨i1,i2,j1,j2,l1,l2,l3,l4,q0 r1,h6 r2,
            h3 l1 ha u1,h3 l2 hb u2,h3 l3 ha u3,h3 l4 hb u4,
            by rw[f l1 ha u1,f l3 ha u3,p1],
            by rw[f l2 hb u2,f l4 hb u4,p2]⟩
      · intro w hw a1 ha1 a2 ha2 bw hsw hsa1 hsa2 ⟨hx1,hy2⟩
        exact hsp'.no_hit10 _ (b8 hw) _ (b8 ha1) _ (b8 ha2) bw
         (by rwa[<-n]) (by rwa[<-n]) (by rwa[<-n])
         ⟨v hw ha1 hx1,h0 hw ha2 hy2⟩
      · intro w hw b1 hb1 b2 hb2 hsw i1 i2 j1 j2 l1 l2 l3 l4 r1 r2 u1 u2 u3 u4 pb1 pb2
        exact hsp'.no_uneg _ (b8 hw) _ (b8 hb1) _ (b8 hb2) (by rwa[<-n])
         i1 i2 j1 j2 l1 l2 l3 l4 (q0 r1) (h6 r2)
         (h3 l1 hw u1) (h3 l2 hb1 u2) (h3 l3 hw u3) (h3 l4 hb2 u4)
         (by rw[f l2 hb1 u2,pb1]) (by rw[f l4 hb2 u4,pb2])
end v4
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
def NN : Nat:=0x202
def AA : Nat:=0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff000000000
def HX : Nat:=0x200010000800040002000100008000400020001000080004000200010000000000000
def HY : Nat:=0x200040008001000200040008001000200040008001000200040008001000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def xh (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def qv (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 w.sp1 d
def xe (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def vm (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (qv d w) ih) v
def gd (l:Nat)(v:List W):Nat->Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b c3 k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)) (λ w _ ih a b c3 k=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k) v
def gc (l:Nat)(v:List W):Nat->Nat->(Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Bool)->Bool) (λ a b k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b)) (Nat.beq a l)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def m8 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def nq (d:Bool)(l:Nat)(v:List W):Nat:=m8 d l v 0 0
def aq (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def eg (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (aq f e))) (m))
def iy (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def bq (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (iy true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def i5 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def d8 (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def d6 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def n9 (f:HF)(m:List HF):List HF := @List.rec _ (λ_=>List HF) [] (λ e _ ih => @Bool.rec (λ_=>List HF) (@Bool.rec (λ_=>List HF) (e :: ih) ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def md (x y:List HF):List HF:=@List.rec _ (λ_=>List HF) y (λ e _ ih=>e :: ih) x
def vh (m:List HF):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (d6 f t)) m
def aa8 (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (vh (n9 f t))) t1) t) m
def rl (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (aa8 (n9 f t))) t2) t1) t) m
def rn (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (rl (n9 f t))) t3) t2) t1) t) m
def vk (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (rn (n9 f t))) t4) t3) t2) t1) t) m
def y0 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def i8 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>y0 t) xs
def w9 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>i8 t) xs
def i9 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (i8 c.b)) (ih true) (i8 c.a)) false s) (ih s) (y0 c.b)) cs
def y3 (k:List Cm->Nat)(f:HF)(cs:List Cm):List HF->List HF->List Cm->Nat := @List.rec _ (λ_=>List HF->List HF->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (md c.a S) (md c.b O) R) (d6 f c.b)) (@Bool.rec (λ_=>Nat) (ih (md c.b S) (md c.a O) R) 0 (d6 f c.b)) (d6 f c.a)) cs
def er (m:List HF):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (i9 cs false)) (λ f _ ih cs=>y3 ih f cs [f] [] []) m
def y8 (d:Bool)(o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (d6 f m)) (i5 (Nat.add u AA))) (ih m) (Nat.beq u 0)) (Nat.land (qv d w) o)) v
def j7 (d:Bool)(o:Nat)(v:List W):List HF := @List.rec _ (λ_=>List HF) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List HF) (i5 (Nat.add u0 AA) :: ih) (@Bool.rec (λ_=>List HF) ih ((λ u1=>@Bool.rec (λ_=>List HF) (i5 (Nat.add u1 AA) :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def yb (d:Bool)(o tw2:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>(λ u=>⟨w,w.s,w.p,w.q,u,Nat.beq w.r 0,Nat.beq u 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩ :: ih) (Nat.land (qv d w) o)) v
def s5 (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (h t) (Nat.beq w.s x)) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (s5 x t h) (Nat.beq w.s y)) (s5 y t h) (Nat.beq w.s x)) v
def z4 (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def ar (o:W)(x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (z4 o t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (s5 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def au (o:W)(x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ar o x t h) (Nat.beq w.s y)) (ar o y t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def d7 (f:Nat->Nat->List W->Bool)(g n':Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f n' z))) (Nat.beq (Nat.land z g) g)
def qd (f:Nat->Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc ok2:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (d7 f g (Nat.succ n) (s5 a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (d7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (d7 f g (Nat.succ n) (s5 a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (s5 c' r0 (f (Nat.succ n) za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f n z)) ok2) oc) oa)
def zn (f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>z4 ⟨s,x,y,w,0,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩ v (qd f g e n z0 a.c c.c a.s c.s oa oc ok2)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def qh (thr:Nat)(f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (zn f m g e n z v a c oa oc ok2 s p q x y) false (Nat.ble s thr)
def ur (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def us (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f1 (h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true ok2 s p q x y) oc) (h a c true oc ok2 s p q x y) oa
def jm (d:Bool)(h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := (λ ok2 => @Bool.rec (λ_=>Bool) (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0) ok2 (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) true (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0) ok2 (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def nk (d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0))) (λ sn pn qn x y => (λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>au ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) false (Nat.beq sn 0)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def gk (thr:Nat)(d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0)) false (Nat.ble c.s thr)) false (Nat.ble a.s thr))) (λ sn pn qn x y => @Bool.rec (λ_=>Bool) ((λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>au ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y)) false (Nat.ble sn thr))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def s6 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def jp (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (s6 (h a) r))) (xs))
def gp (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (s6 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def gu (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih a.r0) xs
def dl (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (s6 (h a) zs)) true (s6 (h a) r)) a.r0) xs []
def lf (h:X->X->Bool)(xs:List X):Bool:=jp h (fs xs)
def qk (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>z4 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (d7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (d7 (f s) g n (s5 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def ab (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def ag (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => z4 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (d7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (d7 (f s) g n (s5 a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def up (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := ab l v 0 0 (λ c0 o0=>ag f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def b4 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (nq d l v)
def v6 (f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (nk d f m g (Nat.pred n) z v) (yb d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (jm d (f1 h)) (yb d o tw2 v)) (go (jm d h) (yb d o tw2 v)) (Nat.ble (Nat.succ n) e)) (zn f m g e (Nat.pred n) z v)) (Nat.ble n e)
def fg (thr:Nat)(f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (gk thr d f m g (Nat.pred n) z v) (yb d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (jm d (f1 h)) (yb d o tw2 v)) (go (jm d h) (yb d o tw2 v)) (Nat.ble (Nat.succ n) e)) (qh thr f m g e (Nat.pred n) z v)) (Nat.ble n e)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: ih) v
def m5 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def prd (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (vm d v) l)) b d
def g6 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def l6 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (g6 l o w)) v
def i0 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (g6 l o w)) v
def g9 (d:Bool)(l e n:Nat)(v:List W):Bool:=@Bool.rec (λ_=>Bool) false (Nat.beq (vm d v) l) (Nat.ble n e)
def c9 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0 b.g0) 0)) false (Nat.beq (Nat.land a.g1 b.g1) 0)) (Nat.beq (Nat.land a.g0 b.g1) 0)) (Nat.beq (Nat.land a.g1 b.g0) 0)
def f5 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def q9 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (f5 f t)) m
def ac (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih => @Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (@Bool.rec (λ_=>List BV) (e :: ih) ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def ya (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (q9 (ac f t))) t1) t) m
def iq (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ya (ac f t))) t2) t1) t) m
def x7 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def dd (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (x7 c.a S) (x7 c.b O) R) (f5 f c.b)) (@Bool.rec (λ_=>Bool) (ih (x7 c.b S) (x7 c.a O) R) false (f5 f c.b)) (f5 f c.a)) cs
def kg (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>dd ih f cs [f] [] []) m
def d5 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def e5 (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def e6 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def dz (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (d6 f1 m)) (i5 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (d6 f0 m)) (i5 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (d6 f1 m)) (i5 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def rf (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (Nat.lor a x) (Nat.lor b (Nat.land a x))) xs
def rq (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def qw (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def r0S (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@Bool.rec (λ_=>Option (List W)) (@Bool.rec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (Nat.beq (Nat.land u w.spN) 0)) (@Bool.rec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.land w.c o)) ih) v
def ju (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (eg f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land w.c o)) v
def kx (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) ih) ih (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)) v
def zq (o:Nat)(v:List W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (!Nat.beq (Nat.land (Nat.land w.c o) w.sp0) 0&&aq (Nat.add u AA) (Nat.add (Nat.land w.c o) AA))) v) false (Nat.beq u 0)) (kx o v)
def r0F (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@Bool.rec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@Bool.rec (λ_=>Bool) (k v') (ju o v []||(Nat.beq t 1&&zq o v)) (last||Nat.beq (qw v') (qw v))) (r0S o v)) (Nat.beq (rq xs) l)) (Nat.xor l (rf xs 0 0))) (v.map W.c)
def r0G (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>r0F l t v true (λ_=>false)) (λ_ ih v=>r0F l t v false ih) fuel v
def ku (v:List W):List W:=v.map (λ w=>{w with c:=Nat.lor w.sp0 w.spN})
def dx (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d5 o v 2)) d) (Nat.beq r 1)) false (Nat.beq r 0)) (er m [])) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d5 o v 2)) d) (w9 m)) (j7 d o v)
def p7 (o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (er m [])) (F 0) (w9 m)) (j7 true o v)
def ai (bs:List BV):Nat:=@List.rec _ (λ_=>Nat) 0 (λ b _ ih=>Nat.lor b.g1 ih) bs
def ah (bs:List BV):Nat:=@List.rec _ (λ_=>Nat) 0 (λ b _ ih=>Nat.lor b.g0 ih) bs
def xm (A HX' HY' o a1 a0:Nat)(w:W)(k:Nat->Nat->Nat->List Nat->List W->Bool)(ds dt un:Nat)(fp:List Nat)(uf:List W):Bool := (λ u0 u1=>(λ un' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (k ds dt un' fp (w :: uf)) ((λ f=>(λ fx fy=>@Bool.rec (λ_=>Bool) ((!Nat.beq (Nat.land fx a1) 0&&!Nat.beq (Nat.land fy a0) 0) || k (Nat.lor ds w.spN) (Nat.lor dt (Nat.land ds w.spN)) un' (f :: fp) uf) (k ds dt un' fp (w :: uf)) (Nat.beq (Nat.land fx a0) 0&&Nat.beq (Nat.land fy a1) 0)) (Nat.land f HX') (Nat.land f HY')) (Nat.add u0 A)) (Nat.beq u1 0)) (@Bool.rec (λ_=>Bool) ((λ f=>(λ fx fy=>@Bool.rec (λ_=>Bool) ((!Nat.beq (Nat.land fx a0) 0&&!Nat.beq (Nat.land fy a1) 0) || k (Nat.lor ds w.sp0) (Nat.lor dt (Nat.land ds w.sp0)) un' fp uf) (k ds dt un' fp (w :: uf)) (Nat.beq (Nat.land fx a1) 0&&Nat.beq (Nat.land fy a0) 0)) (Nat.land f HX') (Nat.land f HY')) (Nat.add u1 A)) (k ds dt un' fp (w :: uf)) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.lor un u1)) (Nat.land w.sp0 o) (Nat.land w.spN o)
def xl (A o tw ds dt un:Nat)(fp:List Nat)(uf:List W):Bool := (!Nat.beq un 0&&eg (Nat.add un A) fp) || @Bool.rec (λ_=>Bool) (!Nat.beq (Nat.land dt tw) 0 || @Bool.rec (λ_=>Bool) (q9 (e6 (Nat.lor o (Nat.land ds tw)) uf)) false (Nat.beq (Nat.land ds tw) 0)) false (Nat.beq ds 0)
def dp (A HX' HY' o tw a1 a0:Nat)(v:List W):Nat->Nat->Nat->List Nat->List W->Bool := @List.rec _ (λ_=>Nat->Nat->Nat->List Nat->List W->Bool) (λ ds dt un fp uf=>xl A o tw ds dt un fp uf) (λ w _ ih ds dt un fp uf=>xm A HX' HY' o a1 a0 w ih ds dt un fp uf) v
def x0 (v:List W):Nat->Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat->Nat) (λ_ b c3=>Nat.xor b c3) (λ w _ ih a b c3=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))) v
def r1f (o:Nat)(v:List W)(tw:Nat)(bs:List BV):Bool := dp AA HX HY o tw (ai bs) (ah bs) v 0 0 0 [] []
def rb (o:Nat)(v:List W)(tw:Nat)(bs:List BV):Bool:=dz o v []||r1f o v tw bs
def b1B (o:Nat)(v:List W)(tw:Nat)(F:Nat->Bool)(bs:List BV):Bool := @List.rec _ (λ_=>Bool) (p7 o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (rb o v tw bs)) (λ_ _ _=>@Bool.rec (λ_=>Bool) (F 1) false (rb o v tw bs)) t1) bs
def j5 (o:Nat)(v:List W)(tw:Nat)(F:Nat->Bool):List W->List BV->Bool := @List.rec _ (λ_=>List BV->Bool) (λ bs=>b1B o v tw F bs) (λ w _ ih bs=>(λ u0=>@Bool.rec (λ_=>Bool) ((λ u1=>@Bool.rec (λ_=>Bool) ((λ fp fn=>(λ b=>@List.rec _ (λ_=>Bool) (ih [b]) (λ_ _ _=>@Bool.rec (λ_=>Bool) (ih (b :: bs)) false (f5 b bs)) bs) ⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add u0 AA) (Nat.add u1 AA)) (ih bs) (Nat.beq u1 0)) (Nat.land w.spN o)) (ih bs) (Nat.beq u0 0)) (Nat.land w.sp0 o))
def qy (t l tw:Nat)(d:Bool)(e n o:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (vk (j7 d o v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (rn (j7 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (iq (e6 o v)) (d5 o v 4)) (Nat.beq t 1))) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (rl (j7 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (kg (e6 o v) [])) (d5 o v 3)) (Nat.beq t 1))) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) (@Bool.rec (λ_=>Bool) (dx d o v F) (j5 o v tw F v []) (Nat.beq t 1)) (Nat.beq (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (y8 d o v [])) (@Bool.rec (λ_=>Bool) (F 0) false (d5 o v 1||r0G l t 4 (ku v))) d) (Nat.beq n e)
def ig (t l e n:Nat)(v:List W)(F:Nat->Nat->Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false ((λ d=>@Bool.rec (λ_=>Bool) (gc l v 0 0 (λ o=>qy t l 0 false e n o v (F o 0))) (gd l v 0 0 0 (λ o tw2=>qy t l tw2 true e n o v (F o tw2))) d) (pos t)) (Nat.ble n e)
def dh (d:Bool)(l:Nat)(f:Nat->Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (up f l m g e n z q v) (qk (λ q n' z v=>cv true l v (f q n' z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->Nat->List W->Bool)(l m g k t z n o tw2:Nat)(v:List W)(y:Nat):Bool := @Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>dh (pos s) l (λ q n1 z v=>ig s l (Nat.sub k s) n1 v (λ o1 tw1 y => @Bool.rec (λ_=>Bool) (prd s (λ s=>dh (pos s) l (λ q' n2 z v=>ig s l (Nat.sub (Nat.sub k 1) s) n2 v (λ o2 tw2' y => v6 (F (Nat.sub k 3) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) n2 o2 tw2' z v (gu q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 z (Nat.succ q) v)) true (v6 (F (Nat.sub k 2) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 o1 tw1 z v (gp q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (v6 (F (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v dl)
def eh (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>g9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (ig t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>mv ih l m g k t z n o tw2 v y)) (g9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
def e7 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>g9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (ig t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (mv (eh l m g K) l m g k t z n o tw2 v y) true (fg (m5 v) (ih (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v lf))) (g9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
end core
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma x4 (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma xf (v:Y W):xe v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ v ih=>change Nat.succ (xe v)=_;rw[ih];rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma ql (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma c7 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&a5 NN d s i):=by
 cases d<;>simp[sp,a5,nl,nx,ql,D2] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma m0 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma jz (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(m8 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(m8 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,B9,A1,J0,H7] at hb;refine⟨hb.1,?_,D1.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[B2] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma ra (d:J)(l i:ℕ)(v:Y W)(h:(nq d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (jz d l i v 0 0 h).2.2
def t8 (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma t8.mem {v:Y W}{S:I ℕ}(h:t8 v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma t8.inj {v:Y W}{S:I ℕ}(h:t8 v S){w f:W}(k:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 k d e
lemma t8.card {v:Y W}{S:I ℕ}(h:t8 v S):S.card=v.length:=by rw[<-h.2,J3 h.1,G3]
lemma r6 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:t8 v S){w:W}(k:w∈v)(f:(Nat.land (sp d l w.s) (b4 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,b4,nx,A1,B4,A3,c7] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(nq d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=ra d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall k hw' (λ e=>hne (by rw[e]));simp only[c7,hl,hs,H5,true_and] at this;simpa using this
lemma et {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(n:t8 r S){w:W}(t:w∈r) : ∃ u p,bq d l (b4 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (b4 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=r6 n t (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A1,c7,A3] at hi;have hs:=hi.1.2;revert hs;simp only[a5,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (iy false l (b4 true l r) w) (iy true l (b4 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (b4 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (b4 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (b4 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A1,c7,A3] at e
     obtain⟨q1,q2⟩:=r6 n t (d:=true) (by
      simp only[nl,A1,c7,A3]
      exact⟨⟨e.1.1,m9 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[a5,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (b4 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=r6 n t (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (b4 true l r)=0:=A6 h0;by_contra hwt;have k:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A1,c7,A3] at e
     have f:(Nat.land (sp false l w.s) (b4 true l r)).testBit i=true:=by simp only[nl,A1,c7,A3];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[a5,cond_true,cond_false,k];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def jw : List (ℕ × ℕ):=[(35,52),(52,69),(69,86),(86,103),(103,120),(120,137),(137,154),(154,171),(171,188),(188,205),(205,222),(222,239),(239,256),(256,273)]
def jx : List (ℕ × ℕ):=[(273,288),(288,303),(303,318),(318,333),(333,348),(348,363),(363,378),(378,393),(393,408),(408,423),(423,438),(438,453),(453,468),(468,483),(483,498),(498,513)]
def nm (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7 : jw.all nm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8 : jx.all nm=true:=by decide +kernel
def cq (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lw : HX=cq jw:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mc : HY=cq jx:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ii : HX&&&HY=0:=by decide +kernel
lemma i6 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(cq L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[cq] at d
 | cons s L ih =>
  change(2 ^ s.2|||cq L).testBit h=true at d;rw[B9,Nat.testBit_two_pow,C6] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma aa7 {u A p h:ℕ}(v:p< h)(t:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(k:u.testBit p=false)(n:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A8;intro i;simp only[H6]
  by_cases h1:i< p
  · simp[h1,show i< h by omega]
  · by_cases h2:i< h
    · rcases Nat.lt_or_ge p i with h3|h3
      · simp[h1,hno i h3 h2]
      · obtain rfl:i=p:=by omega
        simp[k]
    · simp[h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p);have l2:=Nat.mod_lt A (Nat.two_pow_pos p);have e:u % 2 ^ h+A % 2 ^ h< 2 ^ h:=by rw[e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
  have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h);rw[Nat.mul_add];omega
  rw[this,H2 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K3];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K3];simp
 rw[e2] at n;simp[Nat.testBit_zero] at n b1 b2;omega
def aa4 (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def ed (l s:ℕ):Prop:=(∀ i j,aa4 jw i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,aa4 jx i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma a9 {L:Y (ℕ × ℕ)}(e:L.all nm=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=E3.1 e s f;simp only[nm,A3,G2,B5] at h;refine aa7 h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma ct (a b:ℕ):aq a b=aq b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A8;intro i;simp only[nl,A1];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=E7 a b;simp only[aq,h1,h2]
lemma v5 {f e:ℕ}(h:aq f e=true) : (∃ s∈jw,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈jx,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=C0 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A8;intro i;simp only[nl,A1];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[aq,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,E2] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,E2] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[lw] at a3;rw[mc] at b3;obtain⟨s,hs,rfl⟩:=i6 a3;obtain⟨s',hs',rfl⟩:=i6 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma ks {f:ℕ}{m:Y ℕ}(h:∀ e∈m,aq f e=false):eg f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (eg f m) true (aq f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma cj (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma yd {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[cj,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma lm (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma k8 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma v9 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[lm];exact k8 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma jr {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=yd λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=yd λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[cj,cj];apply A8;intro i;rw[A1,H2 _ h1,H2 _ h2]
  split_ifs with hi
  · rw[<-A1,ih]
  · rw[<-A1,h3]
def cz (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma ye {n:ℕ}:∀ {x:ℕ},cz n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A8;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:cz n (x % 2 ^ (5*n)):=by intro i hi;simp only[H6,A3,G2] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A8;intro i;rw[K3]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[cj,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine k8 λ j hj=>?_;rw[H6];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma db {n x y:ℕ}(d:cz n x):cz n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma gi {n x y:ℕ}(d:cz n x)(e:cz n y):cz n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma m6 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma j6 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma k6 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:cz P.length w.a
 pb:cz P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):cz P.length w.c:=by rw[h.ec];exact gi h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : n5 (P.getD j 0) w.s:=by rw[h.ec,B9,C6] at d;exact d.elim (λ h1=>A5 (h.ca j e h1)) (λ h1=>A7 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
 es1:w.sp1=Nat.xor w.p w.q
lemma qi (l s a b c r:ℕ):SpOk l (xh l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl,rfl⟩;apply A8;intro i;simp only[xh,c7,nl,nx,ql,B4,A1,D2]
 cases l.testBit i
 · simp
 · simp only[F4,H5,a5,B3]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma dw {l:ℕ}{w:W}(h:SpOk l w)(d:J):qv d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A8;intro i;change w.sp1.testBit i=(sp true l w.s).testBit i;rw[h.es1,h.ep,h.eq];simp only[c7,nl,nx,ql,B4,A1,D2]
   cases l.testBit i
   · simp
   · simp only[F4,H5,a5,A9]
lemma gf {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):vm d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>change Nat.lor (qv d w) (vm d v)=Nat.lor (sp d l w.s) (cov d l v);rw[dw (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
def w5 (v:List W):ℕ->ℕ->ℕ->ℕ := @List.rec _ (λ_=>ℕ->ℕ->ℕ->ℕ) (λ_ b c3=>Nat.xor b c3) (λ w _ ih a b c3=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))) v
def c8 (d:Bool)(v:List W):ℕ:=bif d then w5 v 0 0 0 else 0
lemma kj {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,gc l v a b k=@Bool.rec (λ_=>J) false (k (Nat.xor l (m8 false l v a b))) (Nat.beq (Nat.lor a (cov false l v)) l):=by
 induction v with
 | nil=>intro a b k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b)) (Nat.beq a l)=_;rw[show Nat.lor a (cov false l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b k;change gc l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[(d w (by simp)).es0,ih (λ u hu=>d u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (m8 false l (w :: v) a b))) (Nat.beq (Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v)) from Nat.or_assoc _ _ _];rfl
lemma kl {l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b c3 k,gd l v a b c3 k=@Bool.rec (λ_=>J) false (k (Nat.xor l (m8 true l v a b)) (w5 v a b c3)) (Nat.beq (Nat.lor a (cov true l v)) l):=by
 induction v with
 | nil=>intro a b c3 k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)=_;rw[show Nat.lor a (cov true l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b c3 k;have hw:w.sp1=sp true l w.s:=dw (d:=true) (e w (by simp));change gd l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k=_;rw[ih (λ u hu=>e u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (m8 true l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)))) (w5 (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a w.sp1) (cov true l v)) l)=_;rw[hw];change @Bool.rec (λ_=>J) false (k (Nat.xor l (m8 true l (w :: v) a b)) (w5 (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)=Nat.lor a (Nat.lor (sp true l w.s) (cov true l v)) from Nat.or_assoc _ _ _];rfl
def st3 (k:ℕ):Bool × Bool × Bool:=match k with|0=>(false,false,false)|1=>(true,false,false)|2=>(true,true,false)|_=>(true,true,true)
lemma qz (i:ℕ)(v:Y W):∀ k a b c3,(a.testBit i,b.testBit i,c3.testBit i)=st3 k -> (w5 v a b c3).testBit i=decide (k+(v.filter (λ w=>w.sp1.testBit i)).length=2):=by
 induction v with
 | nil =>intro k a b c3 h;change(Nat.xor b c3).testBit i=decide (k+0=2);rw[nx,B4];rcases k with _|_|_|k<;>simp_all[st3]
 | cons w v ih =>
  intro k a b c3 h;change(w5 v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))).testBit i=_;rw[D3]
  cases hw:w.sp1.testBit i with
  | false =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=st3 k:=by simp only[no,nl,B9,A1,hw,Bool.and_false,Bool.or_false];exact h
   simpa[hw] using ih k _ _ _ h'
  | true =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=st3 (k+1):=by
    simp only[no,nl,B9,A1,hw,F4,Bool.or_true]
    rcases k with _|_|_|k<;>simp_all[st3]
   have:=ih (k+1) _ _ _ h';simp only[hw,ite_true,F8] at this⊢;rwa[show k+((v.filter (λ w=>w.sp1.testBit i)).length+1)=k+1+(v.filter (λ w=>w.sp1.testBit i)).length by omega]
lemma ia {v:Y W}{i:ℕ}(h:(w5 v 0 0 0).testBit i=true):(v.filter (λ w=>w.sp1.testBit i)).length=2:=by have:=qz i v 0 0 0 0 (by simp[st3]);rw[h] at this;simpa using this.symm
lemma vd {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A8;intro i;simp only[nl,nx,ql,B4,A1,D2,c7]
 cases d:l.testBit i
 · simp
 · obtain⟨f,k⟩:=e i d;simp only[d,H5,F4,a5,B3,B4,f,k]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:t8 v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,ed l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ap {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:t8 v S)(f:∀ w∈v,WOk P w)(z:Cl P T k b t S)(hm:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>z j hj q h hs
 have:cnt v j≤ (S.filter (n5 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[j6,ih,D3,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G3 W.s,<-J3 (d.1.sublist (E4.map _))];apply G4;intro x hx;simp only[F7,D6,B7] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma tx {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=ap X e.rep e.wok hc n h;rw[nl,hz,X.hg,jr];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma k4 {f:ℕ->ℕ->Y W->J}{v z t k e:ℕ}{r:Y W}{S:I ℕ}{n:(Y W->J)->J}(d:∀ h,n h=h r)(hr:StOk P T l k t z r S)(hm:Min R m T e t S)(hk:e≤ k)(h:d7 f g v n z=false):f v z r=false:=by simp only[d7,bR,x4,tx X hr hm hk,cond_true,d] at h;exact h
end sound
lemma bb (x:ℕ){v:Y W}(k:(v.map W.s).Nodup):∀ h,s5 x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B8,C2] at k;change(@Bool.rec (λ_=>J) (s5 x v (λ r=>h (w :: r))) (h v) (Nat.beq w.s x):J)=_;rw[bR,D3]
  cases n:Nat.beq w.s x with
  | false=>simp[ih k.2]
  | true =>
   have d:=A6 n
   have hf:v.filter (λ u=>!Nat.beq u.s x)=v:=List.filter_eq_self.2 λ u hu=>by
    have f:u.s≠x:=λ e=>k.1 (by rw[d,<-e];exact C8 hu);simp[B6.2 λ h0=>f (A6 h0)]
   simp[hf]
lemma ag2 (x y:ℕ){v:Y W}(f:(v.map W.s).Nodup):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B8,C2] at f;change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r))) (s5 x v h) (Nat.beq w.s y)) (s5 y v h) (Nat.beq w.s x):J)=_;rw[bR,bR,D3]
  cases t:Nat.beq w.s x with
  | true =>have k:=A6 t;simp only[Bool.true_or,H9,A9,bb y f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠x:=λ e=>f.1 (by rw[k,<-e];exact C8 hu);simp[B6.2 λ h0=>d (A6 h0)]
  | false =>
   cases z:Nat.beq w.s y with
   | true =>have n:=A6 z;simp only[Bool.false_or,H9,B3,A9,bb x f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠y:=λ e=>f.1 (by rw[n,<-e];exact C8 hu);simp[B6.2 λ h0=>d (A6 h0)]
   | false=>simp[ih f.2]
lemma r4 (o:W)(x:ℕ)(z:o.s≠x){v:Y W}(f:(v.map W.s).Nodup)(k:∀ w∈v,w.s≠o.s) : ∀ h,ar o x v h=z4 o v (λ r0=>s5 x r0 h):=by
 have d:Nat.beq o.s x=false:=B6.2 λ h0=>z (A6 h0)
 induction v with
 | nil=>intro h;change h [o]=@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s x);rw[d]
 | cons w t ih =>
  intro h;simp only[B8,C2] at f;have e:∀ u∈t,u.s≠o.s:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (ar o x t (λ r=>h (w :: r))) (z4 o t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (s5 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (z4 o t (λ r=>@Bool.rec (λ_=>J) (s5 x r (λ r'=>h (w :: r'))) (h r) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (s5 x (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases n:Nat.beq w.s x with
   | false=>exact ih f.2 e _
   | true=>rfl
  | true =>
   cases Nat.beq o.s w.s
   · change s5 x (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (s5 x (w :: t) (λ r=>h (o :: r))) (h (w :: t)) (Nat.beq o.s x);rw[d]
   · rfl
lemma ez (o:W)(x y:ℕ)(n:o.s≠x)(z:o.s≠y){v:Y W}(k:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠o.s) : ∀ h,au o x y v h=z4 o v (λ r0=>rm x y r0 h):=by
 have e:Nat.beq o.s x=false:=B6.2 λ h0=>n (A6 h0);have f:Nat.beq o.s y=false:=B6.2 λ h0=>z (A6 h0)
 induction v with
 | nil =>intro h;change h [o]=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s y)) (h []) (Nat.beq o.s x);rw[e,f]
 | cons w t ih =>
  intro h;simp only[B8,C2] at k;have d:∀ u∈t,u.s≠o.s:=λ u hu=>ho u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (au o x y t (λ r=>h (w :: r))) (ar o x t h) (Nat.beq w.s y)) (ar o y t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (z4 o t (λ r=>@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y r (λ r'=>h (w :: r'))) (s5 x r h) (Nat.beq w.s y)) (s5 y r h) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (rm x y (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases Nat.beq w.s x with
   | true=>exact r4 o y z k.2 d _
   | false =>
    cases Nat.beq w.s y with
    | true=>exact r4 o x n k.2 d _
    | false=>exact ih k.2 d _
  | true =>
   cases Nat.beq o.s w.s
   · change rm x y (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) (s5 x (w :: t) h) (Nat.beq o.s y)) (s5 y (w :: t) h) (Nat.beq o.s x);rw[e,f]
   · rfl
lemma cx (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,z4 o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,z4 o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else z4 o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (z4 o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=B6.2 λ h=>d w (by simp) (A6 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma f3 {v:Y W}(k:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B8,C2,D6,not_exists,not_and] at k;have f:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>B6.2 λ h'=>h (A6 h');simp only[B2] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (k.1 w' hw')];rfl
    rw[D3,this];simp
  · rw[D3,f w.s a.s (λ e=>k.1 a d e.symm)];simp only[J5,if_true];exact(List.Perm.swap _ _ _).trans ((ih k.2 d).cons w)
lemma wx {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma cf {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=k6 h j;simp only[j6] at this;simp;omega
 | tf h=>have:=k6 h j;simp only[j6] at this;simp;omega
 | ft h=>have:=k6 h j;simp only[j6] at this;simp;omega
 | tt h=>have:=k6 h j;simp only[j6] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:t8 v S)(ha:a∈v)(hc:c∈v)(h2:a.s≠c.s)(ho:o.s∉S)(t:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):t8 r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B8,C2];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B8,B2,f]
 have z:=(f a.s).1 (C8 ha);have h0:=(f c.s).1 (C8 hc);have k:a.s≠o.s:=λ e=>ho (e ▸ z);have n:c.s≠o.s:=λ e=>ho (e ▸ h0)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B8,C2,B2,not_or] at hn;refine⟨hn.2.2,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B8,B2] at hx;rw[F7,t];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A7 (A7 h1)) with e|e
    · exact A5 e
    · exact A7 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A5 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) k
      · exact absurd (e'.symm.trans e) n
      · exact e'
    · rcases hx.2 (A7 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B8,C2] at hn;refine⟨hn.2,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B8,B2] at hx;rw[F7,t];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A7 h1) with e|e
    · exact A5 e
    · exact A7 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>n (e'.symm.trans e)
    · exact(hx.2 (A7 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B8,C2] at hn;refine⟨hn.2,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B8,B2] at hx;rw[F7,t];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A7 h1) with e|e
    · exact A5 e
    · exact A7 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A7 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[F7,t,hx];simp
lemma qu {o a c:W}{v r:Y W}(ho:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(t:a∈v)(z:c∈v)(n:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B8,C2,D6,not_exists,not_and];exact⟨λ w hw=>ho w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[t]);have k:c∈r:=e.symm.subset (by simp[z]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[wx];have h1:=f3 d f
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[B7];refine⟨k,?_⟩;rw[B6.2 λ h=>n (A6 h).symm];rfl
   exact((f3 (d.sublist (E4.map _)) h2).cons a).trans (h1.trans e)
 · rw[cf];exact(f3 d k).trans e
 · rw[cf];exact(f3 d f).trans e
lemma mg {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=k6 (f3 e f) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[B7];refine⟨k,?_⟩;rw[B6.2 λ h=>d (A6 h).symm];rfl
 have h3:=k6 (f3 (e.sublist (E4.map _)) h2) j;simp only[j6] at h1 h3;omega
lemma mf {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=k6 (f3 e d) j;simp only[j6] at h1;omega
def qm (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def b5 (d:Bool)(a c:W):W:=qm 0 d a c
lemma di (e:ℕ)(d:J)(a c:W):(qm e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma ut {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (b5 d a c):=by
 have ep:(b5 d a c).p=Nat.land (b5 d a c).s l:=by cases d<;>(apply A8;intro i;simp only[b5,qm,B3,A9,nl,no,A1,B9,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(b5 d a c).q=Nat.land (Nat.shiftRight (b5 d a c).s NN) l:=by cases d<;>(apply A8;intro i;simp only[b5,qm,B3,A9,nl,no,ql,A1,B9,D2,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl,by cases d<;>rfl⟩
 have e:(b5 d a c).sp0=Nat.xor (b5 d a c).p (Nat.land (b5 d a c).p (b5 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A8;intro i;simp only[nl,nx,ql,c7,B4,A1,D2]
 cases l.testBit i
 · simp
 · simp only[F4,H5,a5,B3]
   cases (b5 d a c).s.testBit i<;>cases (b5 d a c).s.testBit (NN+i)<;>rfl
lemma t5 (d:J)(a c:W):(b5 d a c).s=op d a.s c.s:=di 0 d a c
lemma xj {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (qm k d a c):=by
 cases d
 · refine⟨gi e.pa f.pa,db e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[B9,C6] at h;rw[di k,x6]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A1,A3] at h;rw[di k,x6,e.cb j hj h.1,f.cb j hj h.2,ci]
 · refine⟨db e.pa,gi e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A1,A3] at h;rw[di k,x6,e.ca j hj h.1,f.ca j hj h.2,ci]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[B9,C6] at h;rw[di k,x6]
     rcases h with h|h
     · rw[e.cb j hj h];apply A8;intro i;simp[op]
     · rw[f.cb j hj h];apply A8;intro i;simp[op]
lemma zr {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (b5 d a c):=xj 0 d e f
lemma xk {l x y:ℕ}(d:J)(e:ed l x)(f:ed l y):ed l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[a7,a7,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[a7,a7,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma zg {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[ye (db (y:=c.c) d.pc)];refine k8 λ j _=>?_;rw[A1];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma bp {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=ye d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ik {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a2:ka=decide (a.s∈S'))(a3:kc=decide (c.s∈S'))(h3:Shape (b5 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (b5 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,h9,hz⟩:=n.bud;have a4:=ap X n.rep n.wok h9 hm (by omega);have h8:a.s≠c.s:=hb.1;have b2:=hb.fresh hl hm.2;have a1:(b5 f a c).s∉S:=by rw[t5];exact λ h=>b2 (c5 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=zr f wa wc
 have h6:t8 r S':=by
  refine h3.rep n.rep ha hc h8 a1 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[t5] at a1⊢
  rw[e2,A4];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A7 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a2,e2];simp[h]
      · rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a2,G2,e2,A4] at this;rw[h];exact this
      · have:=f2 h;rw[a3,G2,e2,A4] at this;rw[h];exact this
      · exact A7 h
 have h7:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q0:∀ w∈r,ed l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[t5];exact xk _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c0:=a4 j hj;have h2:=mg ha hc n.rep.1 h8 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h9 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=m6 a j;have:=m6 c j;omega
  · push Not at d;refine h9 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b0:=hb.min hl hm.2;have h5:=ap X h6 h7 h4 b0 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (b5 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=a4 j hj;have q2:=h5 j hj;have q3:=mg ha hc n.rep.1 h8 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=m6 a j;have q7:=m6 c j;have q8:=m6 (b5 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (b5 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (b5 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j):=by rw[hz,zg wa,bp wo,lm,v9];intro j hj;have:=h0 j hj;omega
 have a0:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact ut f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨h6,h7,q0,a0,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact bp wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact bp wc
   have b1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[m6]
   have b3:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[m6]
   rw[ea,ec,v9,v9]
   · exact k8 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=b1 j;have:=b3 j;omega
   · intro j hj;have:=h0 j hj;have:=b1 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact bp wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact bp wc|true=>simp[pk]
   rw[e1,e2,e3,v9,v9,nl,X.hg,jr];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=m6 a j;have q7:=m6 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=m6 a j;have:=m6 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=m6 a j;cases da<;>simp<;>omega
lemma mh {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:t8 v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hk:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (b4 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨z,u1,u2⟩:=r6 hr ha hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i z;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have k:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A4] at d
 have hg:a5 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have n:=u2 c.s hb.sub.2.1 k;revert hg n u1;unfold a5;simp only[a7]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def z5 (d:Bool)(l o tw2:ℕ)(w:W):X := ⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o,Nat.beq w.r 0,Nat.beq (Nat.land (sp d l w.s) o) 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩
lemma fe {d:J}{l o e:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : yb d o e v=v.map (z5 d l o e):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (qv d w) o,Nat.beq w.r 0,Nat.beq (Nat.land (qv d w) o) 0,Nat.land w.sp0 e,Nat.land w.spN e⟩ :: yb d o e t=z5 d l o e w :: t.map (z5 d l o e);rw[ih (λ u hu=>f u (by simp[hu])),dw (f w (by simp))];rfl
lemma ps {l o:ℕ}{w:W}(e:SpOk l w)(f:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=bq true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A6 f
 unfold bq;dsimp only;rw[d,F6];dsimp only;unfold iy;congr 1;apply A8;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[e.esN,e.ep,e.eq];simp only[c7,a5,B3,A9,nl,nx,ql,A1,B4,D2,F1] at b0⊢
 cases hl:l.testBit i<;>cases h:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases ho:o.testBit i<;>simp_all
lemma hitHF_mkHF' (f e:ℕ):d8 (i5 f) (i5 e)=aq f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-F3,Nat.and_right_comm f HX e,F3,J2,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-F3,Nat.and_right_comm f HY e,F3,J2]
 unfold d8 i5 aq;simp only[nl];rw[ex,ey]
lemma p5 (a b:HF):d8 a b=d8 b a:=by unfold d8;simp only[bR,nl];rw[E7 a.x b.x,E7 a.y b.y]
lemma cu (f:HF):d6 f []=false:=by cases f;rfl
lemma bv (f e:HF)(m:Y HF):d6 f (e :: m)=@Bool.rec (λ_=>J) (d6 f m) true (d8 f e):=by
 cases f;cases e;unfold d6 d8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma kq (f:HF):n9 f []=[]:=by cases f;rfl
lemma ix (f e:HF)(m:Y HF):n9 f (e :: m)=@Bool.rec (λ_=>Y HF) (n9 f m) (e :: n9 f m) (d8 f e):=by
 cases f;cases e;unfold n9 d8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma hitsHF_false' {f:HF}{m:Y HF}(h:∀ e∈m,d8 f e=false):d6 f m=false:=by
 induction m with
 | nil=>exact cu f
 | cons e m ih=>rw[bv,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma af {f:HF}{m:Y HF}(h:d6 f m=true):∃ e∈m,d8 f e=true:=by
 induction m with
 | nil=>rw[cu] at h;simp at h
 | cons e m ih =>
  rw[bv] at h
  cases h1:d8 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma bu {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : j7 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>i5 (bq d l o w)):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @Bool.rec (λ_=>Y HF) (i5 (Nat.add (Nat.land w.sp0 o) AA) :: j7 d o v)
   (@Bool.rec (λ_=>Y HF) (j7 d o v)
    (@Bool.rec (λ_=>Y HF) (i5 (Nat.add (Nat.land w.spN o) AA) :: j7 d o v) (j7 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[D3,h0,J5,Bool.true_or,A9,B8];congr 2;unfold bq;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[D3,h0,H9,Bool.false_and,Bool.or_self,B3];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[D3,h0,h1,H9,Bool.and_false,Bool.or_self,B3];rfl
    | false =>simp only[D3,h0,h1,H9,J5,H5,Bool.false_or,A9,B8];congr 2;exact ps hw h0
lemma gy {d:J}{l o:ℕ}{v:Y W}{m:Y HF}(n:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>aq (iy d l o b) (iy d l o a)=false))(k:∀ f∈m,∀ w∈v,d8 f (i5 (iy d l o w))=false) : y8 d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D1] at h;have hw:=n w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>n u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (y8 d o v (i5 (Nat.add (Nat.land (qv d w) o) AA) :: m)) true (d6 (i5 (Nat.add (Nat.land (qv d w) o) AA)) m))
   (y8 d o v m) (Nat.beq (Nat.land (qv d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (qv d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>k f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (qv d w) o) AA=iy d l o w:=by rw[dw hw];rfl
   rw[ef,hitsHF_false' (λ f hf=>by rw[p5];exact k f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[B2] at hf
    rcases hf with rfl|hf
    · rw[p5,hitHF_mkHF'];exact h.1 u hu'
    · exact k f hf u (by simp[hu']))
lemma kt {f:ℕ}{m:Y ℕ}(h:eg f m=true):∃ e∈m,aq f e=true:=by
 induction m with
 | nil=>simp[eg] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (eg f m) true (aq f e):J)=true at h
  cases h1:aq f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma gh {d:Y HF}(h:y0 d=false):d≠[]:=by cases d<;>simp[y0] at h⊢
lemma s9 {d:Y HF}(h:i8 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[i8,y0] at h⊢
lemma fw (x y:Y HF):md x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: md r y=a :: (r++y);rw[ih]
def cp (F0:W->HF)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,d8 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,d8 (F0 u) (F0 v)=true))
def cn (F0:W->HF)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>cp F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma jd {F0:W->HF}{r:Y W}{col:ℕ->ℕ}{w:W}(b3:col w.s≤ 1)(a2:∀ w'∈r,d8 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y HF) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>cp F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>cp F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,d8 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,d8 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',cn F0 (w :: r) col cs'∧∀ k,y3 k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,b3,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D5,H1] using hnd
  · intro u hu;simp only[D5,D4] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact C9 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D5,hu]);have t:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D5,hu])
   have q3:d6 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,d8 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=af h;obtain⟨u0,f,rfl⟩:=D6.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h3:d6 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,d8 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=af h;obtain⟨u0,f,rfl⟩:=D6.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h0:∀ k,y3 k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (y3 k (F0 w) cs S O (c :: Q)) (y3 k (F0 w) cs (md c.a S) (md c.b O) Q) (d6 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (y3 k (F0 w) cs (md c.b S) (md c.a O) Q) 0 (d6 (F0 w) c.b)) (d6 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D5,H1] using hnd
   cases h1:d6 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,n⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a2 u0 (h4 u0 f) n;rwa[hκa u0 f] at this
    cases h2:d6 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b0,b1⟩:=h3 h2;have:=a2 u1 (t u1 b0) b1;rw[hκb u1 b0] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K6];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,H1] using this
     obtain⟨cs',q2,h9⟩:=ih (md c.b S) (md c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[fw,q5,hS,J1]) (by rw[fw,q4,hO,J1])
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (G1 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[D4] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (J7 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[p5]⟩
        · by_cases h7:B0=[]
          · have a1:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a1 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[D4] at hv
        rcases hv with hv|hv
        · by_cases a3:Cb=[]
          · have a0:=hCb0 a3
            rcases Ca with _|⟨x,_|_⟩
            · simp at a0
            · have b2:v=x:=by simpa using hv
              have a4:u0=x:=by simpa using f
              exact⟨w,by simp[hwA],by rw[b2,<-a4];exact n⟩
            · simp at a0
          · obtain⟨u,hu,h5⟩:=(hCab a3).1 v hv;exact⟨u,by simp[hu],by rwa[p5]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J7 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[D4] at hu;rcases hu with (h|h)|(h|h);exact C9 _ (t u h);exact hABr u (by simp[h]);exact C9 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D5,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:d6 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,n⟩:=h3 h2;have h8:Cb≠[]:=J7 f;have hκeq:col w.s=κ:=by have:=a2 u0 (t u0 f) n;rw[hκb u0 f] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K6];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,H1] using this
     obtain⟨cs',q2,h9⟩:=ih (md c.a S) (md c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[fw,q4,hS,J1]) (by rw[fw,q5,hO,J1])
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (G1 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[D4] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a1:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a1 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[D4] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J7 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[D4] at hu;rcases hu with (h|h)|(h|h);exact C9 _ (h4 u h);exact hABr u (by simp[h]);exact C9 _ (t u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D5,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K6];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D5,H1] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D5,hu]))
      (λ u hu=>by simp only[D5,D4] at hu;rcases hu with (h|h)|h;exact h4 u h;exact t u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma kh {F0:W->HF}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->cn F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,d8 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>d8 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',cn F0 (v++r) col cs'∧er (v.map F0) cs=(bif i9 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,er];cases i9 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[D1] at h4;obtain⟨ws,q2,h0,k⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have n:=C2.1 hnd;exact⟨λ hv=>n.1 (G1 r hv),λ hr=>n.1 (H0 v hr),n.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (k w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using C2.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=jd (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) k (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[B2] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,f,t⟩:=h9
  refine⟨q1,⟨q3,h2,f,λ u hu=>by
   have:=t u hu;simp only[D4,B2] at this⊢
   rcases this with h|rfl|h;exact A5 (A7 h);exact A5 (A5 rfl);exact A7 h⟩,?_⟩
  change y3 (er (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma p8 {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(k:cp F0 col c A B)(v:B≠[])(t:W)(d:t∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠t∧q≠t∧d8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=k;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B v;obtain⟨x,hx,n⟩:=(hAB v).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),n⟩
lemma cd {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h4:cp F0 col c A B)(v:(A++B).Nodup)(h0:2≤ A.length)(f:2≤ B.length)(n:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧d8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h4;have k:B≠[]:=by intro e;rw[e] at f;simp at f
 have h1:A.Nodup:=(K0.1 v).1;have h2:B.Nodup:=(K0.1 v).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(K0.1 v).2.2 x hx x hB rfl
 by_cases h3:n∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at h0
   · simp at h0
   · have t:x1≠x2:=λ e=>(C2.1 h1).1 (by simp[e])
     obtain⟨x,hx,h5⟩:∃ x∈x1 :: x2 :: At,x≠n:=by by_cases h:x1=n;exact⟨x2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,z⟩:=(hAB k).1 x hx;exact⟨x,y,G1 _ hx,H0 _ hy,λ e=>d x hx (e ▸ hy),h5,λ e=>d n h3 (e ▸ hy),z⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have t:y1≠y2:=λ e=>(C2.1 h2).1 (by simp[e])
     obtain⟨y,hy,h6⟩:∃ y∈y1 :: y2 :: Bt,y≠n:=by by_cases h:y1=n;exact⟨y2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,z⟩:=(hAB k).2 y hy;exact⟨x,y,G1 _ hx,H0 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h3 (e ▸ hx),h6,z⟩
lemma cc {F0:W->HF}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>cp F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,cp F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> i9 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧d8 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[i9] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D5] at hnd;have d:=K0.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D5];exact G1 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D5];exact H0 _ hu)
   have k:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (i9 cs true) (i8 c.b)) (i9 cs true) (i8 c.a))
     false s)
    (i9 cs s) (y0 c.b):J)=false at hst
   cases t:y0 c.b with
   | true =>
    rw[t] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D5];exact H0 _ hmem)⟩) hst
   | false =>
    have n:B≠[]:=by intro e;have:=gh t;rw[hc0.2.1,e] at this;exact this rfl
    rw[t] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D5];exact G1 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=p8 hc0 n wa h9;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=p8 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:i8 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,f,k⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:i8 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,f,k⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=s9 h7;rw[hc0.1,G3] at this;exact this
       have q1:2≤ B.length:=by have:=s9 h8;rw[hc0.2.1,G3] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=cd hc0 d.1 q0 q1 wa;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
lemma ay (u d:ℕ):ur u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold ur;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A6 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B3]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A6 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply B6.2;intro h0;have e0:(u&&&d)^^^u=0:=A6 h0
   have f:u&&&d=u:=by
    apply A8;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B4,F1] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from f,F6] at h;simp at h
lemma az (u d:ℕ):us u d=Nat.beq (Nat.land u d) 0:=by
 unfold us;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A6 hu;subst e;simp[nl]
 | false=>rfl
def ek (d:Bool)(tw2:ℕ)(a c:W):Bool := bif d then (Nat.beq (Nat.land (Nat.land a.sp0 tw2) c.spN) 0&&Nat.beq (Nat.land (Nat.land a.spN tw2) c.sp0) 0) else true
def y5 (useO:Bool)(thr:ℕ)(d:Bool)(f:ℕ->ℕ->List W->Bool)(m g e n z:ℕ)(v:List W):X->X->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then jm d (bif useO then qh thr f m g e (Nat.pred n) z v else zn f m g e (Nat.pred n) z v) else jm d (f1 (bif useO then qh thr f m g e (Nat.pred n) z v else zn f m g e (Nat.pred n) z v))) else (bif useO then gk thr d f m g (Nat.pred n) z v else nk d f m g (Nat.pred n) z v)
lemma xi (f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o h z:ℕ)(v:Y W)(k:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : v6 f d m g e n o h z v go=go (y5 false 0 d f m g e n z v) (v.map (z5 d l o h)):=by
 rw[<-fe k];unfold v6 y5
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma um (h:ℕ)(f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o k z:ℕ)(v:Y W)(t:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : fg h f d m g e n o k z v go=go (y5 true h d f m g e n z v) (v.map (z5 d l o k)):=by
 rw[<-fe t];unfold fg y5
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
def x3 (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma qe {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A8;intro i;simp only[nl,c7,A1];cases l.testBit i<;>simp
lemma qf {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A8;intro i;simp only[nl,ql,c7,A1];cases l.testBit i<;>simp
lemma fh {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : ur (Nat.land (sp d l a.s) o) c.p=ur (Nat.land (sp d l a.s) o) c.s:=by unfold ur;rw[qe e]
lemma fi {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : us (Nat.land (sp d l a.s) o) c.q=us (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold us;rw[qf e]
lemma gj (d:J)(e:ℕ)(a c:W) : (@Bool.rec (λ_=>J) true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.land a.spN e) c.sp0) 0) (Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0)) d:J)=ek d e a c:=by cases d<;>simp only[ek,bR]<;>cases Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0<;>rfl
lemma dk {h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o e:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(k:jm d h (z5 d l o e a) (z5 d l o e c)=false)(f:J) : h a c (Nat.beq (x3 d f l o a c) 0) (Nat.beq (x3 d f l o c a) 0) (ek d e a c) (b5 f a c).s (b5 f a c).p (b5 f a c).q (b5 f a c).a (b5 f a c).b=false:=by
 unfold jm at k;dsimp only[z5] at k;have v:=gj d e a c;rw[v] at k
 have n:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (x3 d false l o a c) 0:=by change ur (Nat.land (sp d l a.s) o) c.p=_;rw[fh hc,ay];rfl
 have t:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (x3 d false l o c a) 0:=by change ur (Nat.land (sp d l c.s) o) a.p=_;rw[fh ha,ay];rfl
 have z:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (x3 d true l o a c) 0:=by change us (Nat.land (sp d l a.s) o) c.q=_;rw[fi hc,az];rfl
 have h0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (x3 d true l o c a) 0:=by change us (Nat.land (sp d l c.s) o) a.q=_;rw[fi ha,az];rfl
 rw[n,t,z,h0,bR,Bool.cond_eq_ite] at k
 split_ifs at k with h1
 · cases f
   · rw[Bool.not_eq_true] at h1;exact h1
   · exact k
lemma aw {f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{t k h4:J}{d:J}(h:zn f m g e n z v a c t k h4 (b5 d a c).s (b5 d a c).p (b5 d a c).q (b5 d a c).a (b5 d a c).b=false)(h9:(b5 d a c).s≠0)(q0:(b5 d a c).s≠m)(h8:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c)) g) g=true)(h3:∀ h',z4 (b5 d a c) v h'=h' r0) : qd f g e n (z+(a.c&&&c.c) - (b5 d a c).c) a.c c.c a.s c.s t k h4 r0=false:=by
 have h5:Nat.beq (b5 d a c).s 0=false:=B6.2 λ h0=>h9 (A6 h0);have h6:Nat.beq (b5 d a c).s m=false:=B6.2 λ h1=>q0 (A6 h1)
 have h7:(⟨(b5 d a c).s,(b5 d a c).a,(b5 d a c).b,(b5 d a c).c,0,(b5 d a c).p,(b5 d a c).q,Nat.xor (b5 d a c).p (Nat.land (b5 d a c).p (b5 d a c).q),Nat.xor (b5 d a c).q (Nat.land (b5 d a c).p (b5 d a c).q),Nat.xor (b5 d a c).p (b5 d a c).q⟩:W)=b5 d a c:=by cases d<;>rfl
 have q1:Nat.lor (b5 d a c).a (b5 d a c).b=(b5 d a c).c:=by cases d<;>rfl
 have q2:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) a.c) k) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) k) t) =
   z+(a.c&&&c.c) - (b5 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c):=by
  cases t<;>cases k<;>simp
 unfold zn at h;simp only[q1,q2,bR] at h;have h2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c)) g) g=true:=h8;rw[h2] at h;simp only[A9,h5,h6,B3] at h;rw[h7,h3] at h;exact h
lemma df {k:ℕ}{f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{da dc h1:J}{d:J}(h:qh k f m g e n z v a c da dc h1 (b5 d a c).s (b5 d a c).p (b5 d a c).q (b5 d a c).a (b5 d a c).b=false)(h6:k< (b5 d a c).s)(h4:(b5 d a c).s≠0)(h5:(b5 d a c).s≠m)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true)(t:∀ h',z4 (b5 d a c) v h'=h' r0) : qd f g e n (z+(a.c&&&c.c) - (b5 d a c).c) a.c c.c a.s c.s da dc h1 r0=false:=by
 have h2:Nat.ble (b5 d a c).s k=false:=B6.2 λ h0=>by have:=E0 h0;omega
 unfold qh at h;rw[bR,h2,B3] at h;exact aw h h4 h5 h3 t
lemma jn {d:J}{f:ℕ->ℕ->Y W->J}{l o h2 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(b5 e a c).s)(hp:nk d f m g n' z v (z5 d l o h2 a) (z5 d l o h2 c)=false)(h3:Nat.beq (x3 d e l o a c) 0=true)(h4:Nat.beq (x3 d e l o c a) 0=true)(h6:ek d h2 a c=true)(q3:(b5 e a c).s≠0)(q4:(b5 e a c).s≠m)(n:(b5 e a c).s≠a.s)(t:(b5 e a c).s≠c.s)(q2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 e a c).c) g) g=true)(h5:∀ h',z4 (b5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (b5 e a c).c))=false:=by
 have h7:Nat.beq (b5 e a c).s 0=false:=B6.2 λ h0=>q3 (A6 h0);have h8:Nat.beq (b5 e a c).s m=false:=B6.2 λ h1=>q4 (A6 h1)
 have h9:(⟨(b5 e a c).s,(b5 e a c).a,(b5 e a c).b,(b5 e a c).c,0,(b5 e a c).p,(b5 e a c).q,Nat.xor (b5 e a c).p (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).q (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).p (b5 e a c).q⟩:W)=b5 e a c:=by cases e<;>rfl
 have q5:Nat.lor (b5 e a c).a (b5 e a c).b=(b5 e a c).c:=by cases e<;>rfl
 unfold nk at hp;dsimp only[z5] at hp;rw[gj,h6] at hp;dsimp only at hp
 have q0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (x3 d false l o a c) 0:=by change ur (Nat.land (sp d l a.s) o) c.p=_;rw[fh hc,ay];rfl
 have q1:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (x3 d false l o c a) 0:=by change ur (Nat.land (sp d l c.s) o) a.p=_;rw[fh ha,ay];rfl
 have q7:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (x3 d true l o a c) 0:=by change us (Nat.land (sp d l a.s) o) c.q=_;rw[fi hc,az];rfl
 have q8:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (x3 d true l o c a) 0:=by change us (Nat.land (sp d l c.s) o) a.q=_;rw[fi ha,az];rfl
 rw[q0,q1,q7,q8] at hp;have q6:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=q6 hp
 have k:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J) false
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>au ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     false (Nat.beq sn 0))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
   (b5 e a c).s (b5 e a c).p (b5 e a c).q (b5 e a c).a (b5 e a c).b=false:=by
  cases e
  · rw[h3,h4] at hF;exact hF
  · rw[h3,h4] at hT;exact hT
 dsimp only at k;simp only[x4,q5,bR] at k;have a0:Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 e a c).c=z+(a.c&&&c.c) - (b5 e a c).c:=rfl;rw[a0,q2,h7,h8] at k;simp only[A9,B3] at k;rw[h9,ez _ _ _ n t hv ho,h5] at k;exact k
lemma gl {n:ℕ}{d:J}{f:ℕ->ℕ->Y W->J}{l o h6 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(b5 e a c).s)(hp:gk n d f m g n' z v (z5 d l o h6 a) (z5 d l o h6 c)=false)(h7:Nat.beq (x3 d e l o a c) 0=true)(h8:Nat.beq (x3 d e l o c a) 0=true)(q0:ek d h6 a c=true)(a4:n< (b5 e a c).s)(q7:(b5 e a c).s≠m)(h3:(b5 e a c).s≠a.s)(h5:(b5 e a c).s≠c.s)(q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 e a c).c) g) g=true)(h9:∀ h',z4 (b5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (b5 e a c).c))=false:=by
 have q2:Nat.ble (b5 e a c).s n=false:=B6.2 λ h0=>by have:=E0 h0;omega
 have q1:Nat.beq (b5 e a c).s m=false:=B6.2 λ h1=>q7 (A6 h1)
 have q3:(⟨(b5 e a c).s,(b5 e a c).a,(b5 e a c).b,(b5 e a c).c,0,(b5 e a c).p,(b5 e a c).q,Nat.xor (b5 e a c).p (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).q (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).p (b5 e a c).q⟩:W)=b5 e a c:=by cases e<;>rfl
 have q8:Nat.lor (b5 e a c).a (b5 e a c).b=(b5 e a c).c:=by cases e<;>rfl
 unfold gk at hp;dsimp only[z5] at hp;rw[gj,q0] at hp;dsimp only at hp
 have q4:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (x3 d false l o a c) 0:=by change ur (Nat.land (sp d l a.s) o) c.p=_;rw[fh hc,ay];rfl
 have q5:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (x3 d false l o c a) 0:=by change ur (Nat.land (sp d l c.s) o) a.p=_;rw[fh ha,ay];rfl
 have a1:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (x3 d true l o a c) 0:=by change us (Nat.land (sp d l a.s) o) c.q=_;rw[fi hc,az];rfl
 have a2:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (x3 d true l o c a) 0:=by change us (Nat.land (sp d l c.s) o) a.q=_;rw[fi ha,az];rfl
 rw[q4,q5,a1,a2] at hp;have a0:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=a0 hp
 have k:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>au ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
    false (Nat.ble sn n))
   (b5 e a c).s (b5 e a c).p (b5 e a c).q (b5 e a c).a (b5 e a c).b=false:=by
  cases e
  · have t:Nat.ble a.s n=false:=B6.2 λ h0=>by
     have h1:=E0 h0;have h2:(b5 false a c).s≤ a.s:=Nat.and_le_left;omega
    have h4:Nat.ble c.s n=false:=B6.2 λ h0=>by
     have h1:=E0 h0;have h2:(b5 false a c).s≤ c.s:=Nat.and_le_right;omega
    rw[t,h4,h7,h8] at hF;exact hF
  · rw[h7,h8] at hT;exact hT
 dsimp only at k;simp only[x4,q8,bR] at k;have a3:Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 e a c).c=z+(a.c&&&c.c) - (b5 e a c).c:=rfl;rw[a3,q2,q6,q1] at k;simp only[A9,B3] at k;rw[q3,ez _ _ _ h3 h5 hv ho,h9] at k;exact k
lemma m7 {h2:J}{q7:ℕ}{d:J}{l o h8 n e:ℕ}{f:ℕ->ℕ->Y W->J}{m g z:ℕ}{v r0:Y W}{a c:W}{k:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(b5 k a c).s)(hf:y5 h2 q7 d f m g e n z v (z5 d l o h8 a) (z5 d l o h8 c)=false)(q5:h2=true->q7< (b5 k a c).s)(h7:(b5 k a c).s≠0)(h4:(b5 k a c).s≠m)(h5:(b5 k a c).s≠a.s)(h6:(b5 k a c).s≠c.s)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 k a c).c - (bif Nat.beq (x3 d k l o a c) 0 then 0 else a.c) - (bif Nat.beq (x3 d k l o c a) 0 then 0 else c.c)) g) g=true)(t:∀ h',z4 (b5 k a c) v h'=h' r0)(h0:¬ n≤ e->Nat.beq (x3 d k l o a c) 0=true∧Nat.beq (x3 d k l o c a) 0=true∧ek d h8 a c=true)(h1:¬ n+1≤ e->Nat.beq (x3 d k l o a c) 0=true∨Nat.beq (x3 d k l o c a) 0=true) : (¬ n≤ e->rm a.s c.s r0 (f (Nat.pred n) (z+(a.c&&&c.c) - (b5 k a c).c))=false) ∧ (n≤ e->qd f g e (Nat.pred n) (z+(a.c&&&c.c) - (b5 k a c).c) a.c c.c a.s c.s (Nat.beq (x3 d k l o a c) 0) (Nat.beq (x3 d k l o c a) 0) (ek d h8 a c) r0=false):=by
 unfold y5 at hf
 cases b1:Nat.ble n e with
 | false =>
  have q1:¬ n≤ e:=λ h=>by rw[C4 h] at b1;simp at b1
  obtain⟨q3,q4,q2⟩:=h0 q1;rw[b1,B3] at hf
  have h9:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 k a c).c) g) g=true:=by rw[q3,q4] at h3;simpa using h3
  refine⟨λ_=>?_,λ h=>absurd h q1⟩
  cases h2
  · exact jn ha hc hv ho hf q3 q4 q2 h7 h4 h5 h6 h9 t
  · exact gl ha hc hv ho hf q3 q4 q2 (q5 rfl) h4 h5 h6 h9 t
 | true =>
  have a0:n≤ e:=E0 b1;refine⟨λ hn=>absurd a0 hn,λ_=>?_⟩
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have q6:¬ n+1≤ e:=λ h=>by rw[C4 h] at b2;simp at b2
   rw[b1,b2,A9,B3] at hf;have hp:=dk ha hc hf k
   have q8:∀ (h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J) oa oc ok2 s p q x y,
     (oa=true∨oc=true)->f1 h a c oa oc ok2 s p q x y=h a c oa oc ok2 s p q x y:=by
    intro h oa oc ok2 s p q x y hor;cases oa<;>cases oc<;>simp_all[f1]
   have q0:(bif h2 then qh q7 f m g e (Nat.pred n) z v else zn f m g e (Nat.pred n) z v) a c (Nat.beq (x3 d k l o a c) 0) (Nat.beq (x3 d k l o c a) 0) (ek d h8 a c) (b5 k a c).s (b5 k a c).p (b5 k a c).q (b5 k a c).a (b5 k a c).b=false:=by rw[q8 _ _ _ _ _ _ _ _ _ (h1 q6)] at hp;exact hp
   cases h2
   · exact aw q0 h7 h4 h3 t
   · exact df q0 (q5 rfl) h7 h4 h3 t
  | true =>
   rw[b1,b2,A9,A9] at hf;have hp:=dk ha hc hf k
   cases h2
   · exact aw hp h7 h4 h3 t
   · exact df hp (q5 rfl) h7 h4 h3 t
lemma s0 {f:ℕ->ℕ->Y W->J}{g e n z x y a c:ℕ}{t v k:J}{r0:Y W}(h:qd f g e n z x y a c t v k r0=false) : (t=true->v=true->k=true->rm a c r0 (f n z)=false) ∧ (v=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->s5 c r0 (f (n+1) (z - x))=false) ∧ (t=true->n+1≤ e->d7 f g (n+1) (s5 a r0) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->d7 f g (n+2) (λ h=>h r0) (z - x - y)=false):=by
 simp only[qd,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>C4 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>C4 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2 h3;subst h1 h2 h3;revert h;simp only[A9];cases rm a c r0 (f n z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[A9]
   cases s5 c r0 (f (Nat.succ n) (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[A9,B3]
   · cases d7 f g (Nat.succ n) (s5 a r0) (Nat.sub z y)<;>simp
   · cases d7 f g (Nat.succ n) (s5 a r0) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[A9]
   cases d7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(k:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,k _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma xp {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(v:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):y8 (pos' t) (b4 (pos' t) l r) r []=false:=by
 cases f:y8 (pos' t) (b4 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=v.size;have h0:=e.rep.card;have h2:0< S.card:=v.1.pos;have d:S.card+t=k'+1:=by omega
   rw[gy e.spok] at f;· simp at f
   · have h1:r.Pairwise (λ a b=>a.s≠b.s):=E5.1 e.rep.1;refine h1.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[C7] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=v5 hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (b4 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A1,c7,A3] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=a9 f7 (hu b.s) n x1;obtain⟨i1,a1,a2,a3⟩:=a9 f7 (hu a.s) n x2;obtain⟨j2,d1,d2,d3⟩:=a9 f8 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=a9 f8 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=r6 e.rep ha a3;obtain⟨l2,u2⟩:=r6 e.rep hb' b3;obtain⟨l3,u3⟩:=r6 e.rep ha c3;obtain⟨l4,u4⟩:=r6 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases J6 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact jt v.1 v.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact yi v.1 v.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma ud {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(v:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:aq (bq d l (b4 d l r) a) (bq d l (b4 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h2,f⟩:=et v.rep ha;obtain⟨ub,pb,h3,n⟩:=et v.rep hb;rw[h2,h3] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=v5 h;have h0:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have h1:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (n i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=a9 f7 h0 e x1;obtain⟨i2,b1,b2,b3⟩:=a9 f7 h1 e x2;obtain⟨j1,c1,c2,c3⟩:=a9 f8 h0 hs2 y1;obtain⟨j2,d1,d2,d3⟩:=a9 f8 h1 hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=n i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=n j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=v.rep.mem.1 hw;exact(v.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=v.rep.mem.1 hw;exact(v.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma kf : ∀ {m:Y HF},m.Pairwise (λ p q=>d8 p q=false)->vh m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[D1] at h;change(@Bool.rec (λ_=>J) (vh t) true (d6 f t):J)=false;rw[bR,hitsHF_false' h.1,ih h.2];rfl
lemma pm (F:W->HF)(f:HF)(t:Y W):n9 f (t.map F)=(t.filter (λ q=>d8 f (F q))).map F:=by
 induction t with
 | nil=>exact kq f
 | cons x t ih =>
  rw[B8,ix,D3]
  cases d8 f (F x)<;>simp[ih]
lemma rg {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):vh (v.map F)=false:=by
 refine kf ?_;rw[E5];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:d8 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma z9 {d g:Y HF->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (n9 a t)))(hg:∀ {F:W->HF} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->HF}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[D1] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B8,h1,bR,pm]
    have f:g ((t.filter (λ q=>d8 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B7] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E4).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B7] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma rk {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):aa8 (v.map F)=false :=
 z9 (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>rg h1 h2) d e
lemma ir {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):rl (v.map F)=false :=
 z9 (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>rk h1 h2) d e
lemma it {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):rn (v.map F)=false :=
 z9 (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>ir h1 h2) d e
lemma rp {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):vk (v.map F)=false :=
 z9 (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>it h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma t8.nodup {v:Y W}{S:I ℕ}(h:t8 v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma uk {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A5 h;subst h
  rcases J6 t with h|h;exact A7 h;exact A5 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha k;have h0:=hb.1;have h4:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (c5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h4 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B1 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=il (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A7 rfl));rw[A2 hf] at h1;rw[eS,A2 k] at hx;obtain⟨p,q,hp,hq,z,n,v,hh⟩:=av a (by simp);have:=cw h0 (A7 rfl) hl hp hq (λ e=>absurd e n) (λ_=>k) (λ e=>absurd e v) (λ_=>k) hh;have m1:=b8 (g:=op d a b) hp;have m2:=b8 (g:=op d a b) hq
  have h8:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[n,v,E9];have h6:p=b∨p∈U:=by simp at hp;grind
   have h7:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) z
   · intro e;exact hf (e ▸ h7.resolve_left s)
   · intro e;exact hf (e ▸ h6.resolve_left r)
   · exact z
  have k1:=h3 _ m1 _ m2 h8 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h0,U,e1,e2,q0⟩:=id hb;have h4:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (c5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h4 (by rw[e1];simp[h]);have q1:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h9:S1.card=U.card+1:=by rw[e2,A2 hf]
   by_cases ha:a∈U
   · by_cases k:b∈U
     · have:S=U:=by rw[e1,B1 k,B1 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha k
   · by_cases k:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,D9]) (by rw[e2,f6]) k ha
     · have:S.card=U.card+2:=by rw[e1,A2 (by simp[h0,ha]),A2 k]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (c5 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A2 hf,A2 ha] at hc;omega
   have eS:insert a U=U:=B1 ha;obtain⟨x,f,h1,h2,h3⟩:=il (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A5 rfl);rw[A2 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,z,n,v,hh⟩:=av a (by simp);have h5:pos' (t0+1)=true:=by simp[pos']
   rw[h5] at hh;have:=af5 hp hq (λ e=>absurd e n) (λ e=>absurd e v) hh;simp only[n,v,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 z this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma g3 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : g9 (pos' t) l (k+1 - t) v.length v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[G7];apply A8;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(m0 _ _ _ _).1 hc;rw[c7,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,h0⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=n.rep.mem.1 ha;exact(m0 _ _ _ _).2 ⟨w,hw,by rw[c7,d,h0];rfl⟩
 have h1:=hm.size;have f:=n.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[g9,bR,gf n.spok,C4 h,e,A9]
omit X in
lemma u9 {l o:ℕ}{v:Y W}{S:I ℕ}(t:t8 v S){w:W}(z:w∈v)(ho:o=b4 true l v)(hb:g6 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold g6 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (b4 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=C0 d;rw[A1,A3] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (A8 hc)
   rw[A1] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=r6 t z hi.1;obtain⟨lj,uj⟩:=r6 t z k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma u5 {l o:ℕ}:∀ {v:Y W},l6 l o v=true->∃ w∈v,g6 l o w=true
 | [],h=>by simp[l6] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (l6 l o v) true (g6 l o w):J)=true at h;rw[bR] at h
  cases hb:g6 l o w with
  | true=>exact⟨w,J8,hb⟩
  | false =>rw[hb,B3] at h;obtain⟨w',hw',h'⟩:=u5 h;exact⟨w',C9 _ hw',h'⟩
omit X in
lemma k3 {l o:ℕ}:∀ {v:Y W} {seen:J},i0 l o v seen=true -> (seen=true∧∃ w∈v,g6 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧g6 l o w1=true∧g6 l o w2=true)
 | [],_,h=>by simp[i0] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (i0 l o v seen) (@Bool.rec (λ_=>J) (i0 l o v true) true seen) (g6 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:g6 l o w with
  | false =>
   rw[hb,B3] at h
   rcases k3 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A5 ⟨hs,w',C9 _ hw',h'⟩
   · exact A7 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,A9] at h
   cases seen with
   | true=>exact A5 ⟨rfl,w,J8,hb⟩
   | false =>
    rw[B3] at h
    rcases k3 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A7 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A7 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma fu {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):l6 l (b4 (pos' t) l r) r=false:=by
 cases h:l6 l (b4 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=u5 h;obtain⟨i,j,li,lj,ui,uj,v⟩:=u9 hr.rep hw rfl e;have hs:=n.size;have f:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (dn n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma ax {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q5:pos' t=true)(h2:i0 l (b4 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q5] at h2
 obtain⟨w1,w2,h5,q3,q4⟩:∃ w1 w2,[w1,w2].Sublist v∧g6 l (b4 true l v) w1=true ∧
   g6 l (b4 true l v) w2=true:=by
  rcases k3 h2 with ⟨hc,_⟩|h
  · simp at hc
  · exact h
 have q1:w1∈v:=h5.subset (by simp);have q2:w2∈v:=h5.subset (by simp)
 have q0:w1.s≠w2.s:=by
  have n:w1≠w2:=by have:=hs.rep.nodup.sublist h5;simpa using this
  exact λ e=>n (hs.rep.inj q1 q2 e)
 have av:∀ a:ℕ,∃ p∈S,p≠a∧∃ i j,Lg NN m T i∧Lg NN m T j∧Uq NN true S p i∧Uq NN true S p j ∧
   p.testBit i≠p.testBit j:=by
  intro a
  by_cases h1:w1.s=a
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=u9 hs.rep q2 rfl q4;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q2,rfl⟩,λ e=>q0 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=u9 hs.rep q1 rfl q3;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q1,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have h7:=hb.1;have h9:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (c5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B1 (by simp[ha]);have h3:=hb.min hl hm.2;have h6:=h3.size.1;rw[A2 hf] at h6;rw[eS,A2 f] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A2 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=f4 (A5 rfl) hl li hp (λ e=>absurd e h4) (λ_=>f) ui;have vj:=f4 (A5 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>f) uj;have h8:=dn hl h3.2 h0 li lj (b8 (g:=op d a b) hp) vi vj;rw[k9 h7 ui vi,k9 h7 uj vj] at h8;exact n h8
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h7,U,e1,e2,_⟩:=id hb;have h9:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (c5 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by rw[e1];simp[h]);have q7:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q6:S1.card=U.card+1:=by rw[e2,A2 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B1 f,B1 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,D9]) (by rw[e2,f6]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A2 (by simp[h7,ha]),A2 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (c5 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A2 hf,A2 ha] at hc;omega
   have eS:insert a U=U:=B1 ha;have h3:=hu.min hl hm.2;have h6:=h3.size.1;rw[A2 hf] at h6;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A2 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=w6 li (λ e=>absurd e h4) hp ui;have vj:=w6 lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (dn hl h3.2 h0 li lj mp vi vj)
omit X in
lemma bl (a b:BV):c9 a b=c9 b a:=by
 unfold c9;simp only[bR,nl];rw[E7 b.g1 a.g0,E7 b.g0 a.g1,E7 b.g1 a.g1,E7 b.g0 a.g0]
 cases Nat.beq (a.g1&&&b.g0) 0<;>cases Nat.beq (a.g0&&&b.g1) 0<;>rfl
omit X in
lemma ew (f:BV):f5 f []=false:=by cases f;rfl
omit X in
lemma r9 (f e:BV)(m:Y BV):f5 f (e :: m)=@Bool.rec (λ_=>J) (f5 f m) true (c9 f e):=by
 cases f;cases e;unfold f5 c9;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma pl (f:BV):ac f []=[]:=by cases f;rfl
omit X in
lemma kp (f e:BV)(m:Y BV):ac f (e :: m)=@Bool.rec (λ_=>Y BV) (ac f m) (e :: ac f m) (c9 f e):=by
 cases f;cases e;unfold ac c9;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma ja {f:BV}{m:Y BV}(h:∀ e∈m,c9 f e=false):f5 f m=false:=by
 induction m with
 | nil=>exact ew f
 | cons e m ih=>rw[r9,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma x9 {f:BV}{m:Y BV}(h:f5 f m=true):∃ e∈m,c9 f e=true:=by
 induction m with
 | nil=>rw[ew] at h;simp at h
 | cons e m ih =>
  rw[r9] at h
  cases h1:c9 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma u6 : ∀ {m:Y BV},m.Pairwise (λ p q=>c9 p q=false)->q9 m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[D1] at h;change(@Bool.rec (λ_=>J) (q9 t) true (f5 f t):J)=false;rw[bR,ja h.1,u6 h.2];rfl
omit X in
lemma tq (F:W->BV)(f:BV)(t:Y W) : ac f (t.map F)=(t.filter (λ q=>c9 f (F q))).map F:=by
 induction t with
 | nil=>exact pl f
 | cons x t ih =>
  rw[B8,kp,D3]
  cases c9 f (F x)<;>simp[ih]
omit X in
lemma en {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>c9 (F a) (F b)=true->col a.s≠col b.s)):q9 (v.map F)=false:=by
 refine u6 ?_;rw[E5];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:c9 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma es {d g:Y BV->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (ac a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>c9 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>c9 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[D1] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B8,h1,bR,tq]
    have f:g ((t.filter (λ q=>c9 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B7] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E4).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B7] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma pe {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>c9 (F a) (F b)=true->col a.s≠col b.s)):ya (v.map F)=false :=
 es (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>en h1 h2) d e
omit X in
lemma pf {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>c9 (F a) (F b)=true->col a.s≠col b.s)):iq (v.map F)=false :=
 es (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>pe h1 h2) d e
omit X in
lemma z7 {x y:Y BV}{e:BV}:e∈x7 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[x7]
 | cons a x ih=>change e∈a :: x7 x y ↔ _;simp only[B2,ih,or_assoc]
def em (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma ue {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,c9 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,em F r col c)->(∀ c∈Q,em F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',em F (w :: r) col c)∧∀ k,dd k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[B2] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have n:∀ c'∈cs,em F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,dd k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (dd k (F w) cs S O (c :: Q)) (dd k (F w) cs (x7 c.a S) (x7 c.b O) Q) (f5 (F w) c.b))
     (@Bool.rec (λ_=>J) (dd k (F w) cs (x7 c.b S) (x7 c.a O) Q) false (f5 (F w) c.b))
     (f5 (F w) c.a):=λ_=>rfl
  cases h1:f5 (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=x9 h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:f5 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=x9 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (x7 c.b S) (x7 c.a O) Q n hQ
     (λ e he=>by
      rcases z7.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases z7.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:f5 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=x9 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (x7 c.a S) (x7 c.b O) Q n hQ
     (λ e he=>by
      rcases z7.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases z7.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:em F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) n (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma gb {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,em F r col c) -> (∀ w∈v,∀ w'∈r,c9 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>c9 (F b) (F a)=true->col b.s≠col a.s) -> kg (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[D1] at hpw
  obtain⟨f,e,d⟩:=ue (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change dd (kg (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[B2] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma rj {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>c9 (F a) (F b)=true->col a.s≠col b.s)) : kg (v.map F) []=true :=
 gb v [] [] d (by simp) (by simp) (e.imp λ h hh=>C3 (h (by rwa[bl])))
def a6 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma u8 (o:ℕ)(v:Y W):e6 o v=(v.filter (a6 o)).map (e5 o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (e5 o w :: e6 o v) (e6 o v) (Nat.beq (Nat.land w.spN o) 0))
   (e6 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,D3];unfold a6
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma f9 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,c7];simp only[a5,B3]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma g8 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,ql,B4,A1,D2]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma b6 {l i:ℕ}{v:Y W}{S:I ℕ}(k:t8 v S){w:W}(n:w∈v)(f:SpOk l w)(h:(Nat.land w.sp0 (b4 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A1,f9 f,A3,B5] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (b4 true l v)).testBit i=true:=by simp only[nl,A1,c7,a5,A9,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=r6 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma b7 {l i:ℕ}{v:Y W}{S:I ℕ}(k:t8 v S){w:W}(n:w∈v)(f:SpOk l w)(h:(Nat.land w.spN (b4 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A1,g8 f,A3,B5] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (b4 true l v)).testBit i=true:=by simp only[nl,A1,c7,a5,A9,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=r6 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma r5 {l o:ℕ}{w:W}(e:SpOk l w):a6 o w=g6 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A8;intro i;simp only[nl,A1,c7,f9 e,a5,A9]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have z:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A6 h;rw[G7];apply A8;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A1,F1,g8 e] at b;simp only[nl,A1,f9 e,c7,a5,A9]
   cases f:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
  | false =>
   apply B6.2;intro h1;have h2:=A6 h1
   have h0:w.spN&&&o=0:=by
    apply A8;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A1,f9 e,c7,a5,A9] at b;simp only[A1,F1,g8 e]
    cases f:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,F6] at h;simp at h
 unfold a6 g6;dsimp only;rw[bR,bR,z,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma r3 (o:ℕ)(v:Y W):∀ k,d5 o v k=decide (k≤ (v.filter (a6 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (d5 o v (Nat.pred k)) true (Nat.beq k 1))
    (d5 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (d5 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[D3]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:a6 o w=true:=by unfold a6;rw[h0,h1];rfl
    simp only[d,ite_true,F8]
    cases k with
    | zero=>change d5 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (d5 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:a6 o w=false:=by unfold a6;rw[h0,h1];rfl
    simp only[d,E2,K1];exact ih k
  · have d:a6 o w=false:=by unfold a6;rw[h0,h1];rfl
    simp only[d,E2,K1];exact ih k
  · have d:a6 o w=false:=by unfold a6;rw[h0,h1];rfl
    simp only[d,E2,K1];exact ih k
omit X in
lemma k7 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:d5 o v 2=true):i0 l o v false=true:=by
 rw[r3,G2] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (a6 o)).length ≥ 1∨(u.filter (a6 o)).length ≥ 2) ->
   i0 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (i0 l o u seen) (@Bool.rec (λ_=>J) (i0 l o u true) true seen) (g6 l o w):J)=true;rw[bR,bR,<-r5 hw];rw[D3] at hs
   cases hb:a6 o w with
   | false =>
    rw[hb] at hs;simp only[E2,K1,B3] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,A9,F8] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B3];refine ih d (A5 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A7 h)
lemma p6 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:a6 (b4 true l v) w=true):nv NN m T S w.s:=by
 unfold a6 at hb;simp only[A3,B5] at hb;have d:(Nat.land w.sp0 (b4 true l v))≠0:=λ e=>by rw[e,F6] at hb;simp at hb
 have f:(Nat.land w.spN (b4 true l v))≠0:=λ e=>by rw[e,F6] at hb;simp at hb
 obtain⟨i,hi⟩:=C0 d;obtain⟨j,hj⟩:=C0 f;obtain⟨li,ui,pi,_⟩:=b6 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=b7 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma l8 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v))+AA&&&HX)≠0) : bx NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C0 h;simp only[A1,A3] at e;rw[lw] at e;obtain⟨s,n,rfl⟩:=i6 e.1.2
 have h0:∀ i,(bif va then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (b6 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (b7 d.rep f (d.spok a f) hi).1).2
 have h1:∀ i,(bif vb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (b6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (b7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=a9 f7 h0 n e.1.1;obtain⟨i2,b1,b2,b3⟩:=a9 f7 h1 n e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=b6 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=b7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=b6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=b7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A5 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma l9 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (b4 true l v) else Nat.land a.sp0 (b4 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (b4 true l v) else Nat.land b.sp0 (b4 true l v))+AA&&&HY)≠0) : bx NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C0 h;simp only[A1,A3] at e;rw[mc] at e;obtain⟨s,n,rfl⟩:=i6 e.1.2
 have h0:∀ i,(bif va then Nat.land a.spN (b4 true l v) else Nat.land a.sp0 (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (b7 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (b6 d.rep f (d.spok a f) hi).1).2
 have h1:∀ i,(bif vb then Nat.land b.spN (b4 true l v) else Nat.land b.sp0 (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (b7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (b6 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=a9 f8 h0 n e.1.1;obtain⟨j2,b1,b2,b3⟩:=a9 f8 h1 n e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=b7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=b6 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=b7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=b6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A7 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma g5 {a b c d:ℕ}(h:((a&&&HX)|||(b&&&HY))&&&((c&&&HX)|||(d&&&HY))≠0) : (a&&&HX)&&&(c&&&HX)≠0∨(b&&&HY)&&&(d&&&HY)≠0:=by
 obtain⟨i,hi⟩:=C0 h;have hd:=congrArg (λ n=>n.testBit i) ii;simp only[A1,B9,F1,A3,C6] at hi hd
 rcases hi.1 with hx|hy
 · left;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A1,F1] at h0;rcases hi.2 with hx2|hy2<;>simp_all
 · right;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A1,F1] at h0;rcases hi.2 with hx2|hy2<;>simp_all
omit X in
lemma bm {a b:BV}(d:c9 a b=true) : a.g1&&&b.g0≠0∨a.g0&&&b.g1≠0∨(a.g1&&&b.g1≠0∧a.g0&&&b.g0≠0):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,F6] at h;simp at h
 unfold c9 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1&&&b.g0) 0;· exact A5 (bn _ h1)
 cases h2:Nat.beq (a.g0&&&b.g1) 0;· exact A7 (A5 (bn _ h2))
 rw[h1,h2] at d;simp only[A9] at d
 cases h3:Nat.beq (a.g1&&&b.g1) 0
 · rw[h3] at d;simp only[B3] at d
   cases h4:Nat.beq (a.g0&&&b.g0) 0
   · exact A7 (A7 ⟨bn _ h3,bn _ h4⟩)
   · rw[h4] at d;simp at d
 · rw[h3] at d;simp at d
lemma iu {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:c9 (e5 (b4 true l v) a) (e5 (b4 true l v) b)=true) : fm NN m T S a.s b.s:=by
 rcases bm f with h|h|⟨h1,h2⟩
 · rcases g5 h with h|h
   · exact A5 (l8 X e d hb (va:=true) (vb:=false) h)
   · exact A5 (l9 X e d hb (va:=true) (vb:=false) h)
 · rcases g5 h with h|h
   · exact A7 (A5 (l8 X e d hb (va:=false) (vb:=true) h))
   · exact A7 (A5 (l9 X e d hb (va:=false) (vb:=true) h))
 · rcases g5 h1 with h1|h1<;>rcases g5 h2 with h2|h2
   · exact A7 (A7 ⟨l8 X e d hb (va:=true) (vb:=true) h1,l8 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A7 (A7 ⟨l8 X e d hb (va:=true) (vb:=true) h1,l9 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A7 (A7 ⟨l9 X e d hb (va:=true) (vb:=true) h1,l8 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A7 (A7 ⟨l9 X e d hb (va:=true) (vb:=true) h1,l9 X e d hb (va:=false) (vb:=false) h2⟩)
lemma qc {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(hh:aq ((bif pa then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v))+AA) ((bif pb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=v5 hh
 have h:∀ i,(bif pa then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (b6 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (b7 d.rep e (d.spok a e) hi).1).2
 have n:∀ i,(bif pb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (b6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (b7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=a9 f7 h f x1;obtain⟨i2,b1,b2,b3⟩:=a9 f7 n f x2;obtain⟨j1,c1,c2,c3⟩:=a9 f8 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=a9 f8 n hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=b6 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=b7 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=b6 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=b7 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma ae {f:ℕ}{m:Y ℕ}(h:∀ e∈m,aq f e=false) : d6 (i5 f) (m.map i5)=false :=
 hitsHF_false' λ e he=>by obtain⟨e',he',rfl⟩:=D6.1 he;rw[hitHF_mkHF'];exact h e' he'
omit X in
lemma v0 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : d5 o v 1=l6 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:a6 o w=g6 l o w:=r5 hw;rw[r3,D3];change _=(@Bool.rec (λ_=>J) (l6 l o v) true (g6 l o w):J);rw[bR,<-hb]
  cases f:a6 o w
  · simp only[B3,E2,K1];rw[<-ih d,r3]
  · simp only[A9,ite_true,F8,G2];omega
omit X in
lemma ke {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,aq ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(t:∀ f∈m,∀ w∈v,∀ p:J,aq ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : dz o v (m.map i5)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D1] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (dz o v (i5 (Nat.add (Nat.land w.spN o) AA) :: i5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map i5)) true (d6 (i5 (Nat.add (Nat.land w.spN o) AA)) (m.map i5)))
     (dz o v (i5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map i5)) (Nat.beq (Nat.land w.spN o) 0))
    true (d6 (i5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map i5)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (dz o v (i5 (Nat.add (Nat.land w.spN o) AA) :: m.map i5)) true (d6 (i5 (Nat.add (Nat.land w.spN o) AA)) (m.map i5)))
    (dz o v (m.map i5)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have k:d6 (i5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map i5)=false :=ae λ f hf=>t f hf w (by simp) true
  have n:d6 (i5 (Nat.add (Nat.land w.spN o) AA)) (m.map i5)=false :=ae λ f hf=>t f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,aq ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,aq ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[B2] at hf
   rcases hf with rfl|hf
   · rw[ct];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,aq ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>t f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[k,n];exact ih h.2 (d false _ (d true m e))
  · simp only[k];exact ih h.2 (d true m e)
  · simp only[n];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma ij (o:ℕ)(v:Y W)(e:ℕ)(F:ℕ->J)(w:W)(u:Y W)(d:Y BV) : j5 o v e F (w :: u) d = @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) (j5 o v e F u [e5 o w]) (λ_ _ _=>@Bool.rec (λ_=>J) (j5 o v e F u (e5 o w :: d)) false (f5 (e5 o w) d)) d) (j5 o v e F u d) (Nat.beq (Nat.land w.spN o) 0)) (j5 o v e F u d) (Nat.beq (Nat.land w.sp0 o) 0):=rfl
omit X in
lemma u7 (o:ℕ)(v:Y W)(tw:ℕ)(F:ℕ->J):∀ (u:Y W) (bs:Y BV), q9 ((u.filter (a6 o)).map (e5 o))=false -> (∀ b∈(u.filter (a6 o)).map (e5 o),f5 b bs=false) -> j5 o v tw F u bs=b1B o v tw F (((u.filter (a6 o)).map (e5 o)).reverse++bs):=by
 have t:∀ (g:Y BV->J) (b:BV) (bs:Y BV),f5 b bs=false ->
   @List.rec _ (λ_=>J) (g [b])
    (λ_ _ _=>@Bool.rec (λ_=>J) (g (b :: bs)) false (f5 b bs)) bs=g (b :: bs):=by
  intro g b bs h;cases bs with|nil=>rfl|cons _ _=>dsimp only;rw[h]
 intro u;induction u with
 | nil=>intro bs _ _;rfl
 | cons w u ih =>
  intro bs h1 h2;rw[ij];rw[D3] at h1 h2⊢
  cases z:Nat.beq (Nat.land w.sp0 o) 0 with
  | true =>
   have f:a6 o w=false:=by unfold a6;rw[z];rfl
   simp only[f,E2,K1] at h1 h2⊢
   exact ih bs h1 h2
  | false =>
   cases h0:Nat.beq (Nat.land w.spN o) 0 with
   | true =>
    have f:a6 o w=false:=by unfold a6;rw[z,h0];rfl
    simp only[f,E2,K1] at h1 h2⊢
    exact ih bs h1 h2
   | false =>
    have f:a6 o w=true:=by unfold a6;rw[z,h0];rfl
    simp only[f,ite_true,B8,List.reverse_cons,H1,List.singleton_append] at h1 h2⊢
    change @Bool.rec (λ_=>J) (q9 ((u.filter (a6 o)).map (e5 o))) true (f5 (e5 o w) ((u.filter (a6 o)).map (e5 o)))=false at h1;rw[bR] at h1
    have n:f5 (e5 o w) ((u.filter (a6 o)).map (e5 o))=false:=by cases hh:f5 (e5 o w) ((u.filter (a6 o)).map (e5 o))<;>simp_all
    have k:q9 ((u.filter (a6 o)).map (e5 o))=false:=by rw[n] at h1;exact h1
    have h3:f5 (e5 o w) bs=false:=h2 (e5 o w) (by simp)
    have d:∀ b∈(u.filter (a6 o)).map (e5 o),f5 b (e5 o w :: bs)=false:=by
     intro b hb;rw[r9,bR,h2 b (by simp[hb])]
     have h5:c9 b (e5 o w)=false:=by
      by_contra hc;rw[C7] at hc;have h4:c9 (e5 o w) b=true:=by rwa[bl]
      have:f5 (e5 o w) ((u.filter (a6 o)).map (e5 o))=true:=by
       clear n k h3 h1 h2;generalize (u.filter (a6 o)).map (e5 o)=ms at hb⊢
       induction ms with
       | nil=>simp at hb
       | cons e m ihm =>
        rw[r9,bR];simp only[B2] at hb
        rcases hb with rfl|hb
        · rw[h4];rfl
        · rw[ihm hb];cases c9 (e5 o w) e<;>rfl
      rw[this] at n;simp at n
     rw[h5];rfl
    rw[t (j5 o v tw F u) (e5 o w) bs h3];exact ih (e5 o w :: bs) k d
omit X in
lemma xy {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(rf xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(rf xs (Nat.lor a x) (Nat.lor b (Nat.land a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,B9,A1,J0,H7] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,D1.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[B2] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma rs {i:ℕ}:∀ xs:Y ℕ,(rq xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[rq]
 | cons x xs ih=>change(Nat.lor x (rq xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->b9 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[B9,f9 h.1,g8 h.1] at this;revert this;cases l.testBit i<;>simp
lemma uqA {π:ℕ->J}{S:I ℕ}{u:Y W}(t:t8 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,b9 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(Nat.land w.c (Nat.xor l (rf (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧bg NN π S w.s i:=by
 simp only[nl,nx,A1,B4,A3] at h;have hl:=(f w hw).lb h.1;have n:(rf (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have k:=E5.1 (xy _ 0 0 n).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>k.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=t.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((f w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=t.mem.1 hc';by_contra h3;rw[C7] at h3;exact d hw'' hne ((f w'' hw'').2.2 i hl h3)
omit X in
lemma ba {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(Nat.land w.c o).testBit i=true->bg NN π S w.s i){b:J}(h:Nat.beq (Nat.land (Nat.land w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=C0 (Nat.ne_of_beq_eq_false h);simp only[nl,A1,A3] at hi;have h1:=k5 (q i (by simp[nl,A1,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[A9,B3,f9 d,g8 d,A3] at h2<;>simp_all
lemma zu {π:ℕ->J}{S:I ℕ}{u:Y W}(k:t8 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,b9 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',r0S (Nat.xor l (rf (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=f w hw;have q:=λ i hi=>(uqA X k f hcov hw (i:=i) hi).2;simp only[r0S] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->b9 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[B9],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[b9,f9 d.1,g8 d.1,hl]
  cases h0:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (rf (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (rf (u.map W.c) 0 0))) w.spN) 0
  · have:=(ba d.1 q (b:=true) h0).symm.trans (ba d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (ba d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (ba d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma nd {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){n u2:ℕ}(e:∀ i,n.testBit i=true->l.testBit i=true)(f:∀ i,u2.testBit i=true->l.testBit i=true)(hh:aq (n+AA) (u2+AA)=true) : ∃ i1 i2 j1 j2,n.testBit i1=true∧u2.testBit i2=true∧n.testBit j1=true∧u2.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=v5 hh;obtain⟨i1,a1,a2,a3⟩:=a9 f7 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=a9 f7 (hu f) d x2;obtain⟨j1,c1,c2,c3⟩:=a9 f8 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=a9 f8 (hu f) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (f _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (f _ d3)
omit X in
lemma jv {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>aq ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,aq f ((w.c&&&o)+AA)=false):ju o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D1] at d
  change @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ju o v (Nat.add (Nat.land w.c o) AA :: m)) true
   (eg (Nat.add (Nat.land w.c o) AA) m)) (ju o v m) (Nat.beq (Nat.land w.c o) 0)=false
  cases Nat.beq (Nat.land w.c o) 0
  · rw[ks (λ f hf=>by rw[ct];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[B2] at hf
     rcases hf with rfl|hf
     · rw[ct];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma aa6 {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@Bool.rec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @Bool.rec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact aa6 (λ x hx=>h x (by simp[hx]))
omit X in
lemma dg {o i:ℕ}:∀ {u:Y W},(kx o u).testBit i=true -> ∃ w∈u,Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0=false∧(Nat.land w.c o).testBit i=true
 | [],h=>by simp[kx] at h
 | w :: u,h=>by
  change(@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) (kx o u)) (kx o u)
   (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)).testBit i=true at h
  cases hb:Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,B9,C6] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=dg h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=dg h;exact⟨x,by simp[hx],h'⟩
lemma af8 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(f:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(q6:pos' t=true):r0G l t 4 (ku v)=false:=by
 have q5:=hm.size;have h6:=f.rep.card;obtain⟨π,d,e,-,q0⟩:=bc (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,t8 u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',t8 u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->r0F l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uqA X hr hp d hw (i:=i) hi
  have hc:Nat.beq (rq (u.map W.c)) l=true:=by
   rw[G7];apply A8;intro i;rw[Bool.eq_iff_iff,rs];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=D6.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,f⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,C8 hw,(hp w hw).2.2 i h f⟩
  obtain⟨u',h1,h2,h3⟩:=zu X hr hp d u (λ_ h=>h);have h8:t8 u' S:=by unfold t8;rw[h2];exact hr
  have h7:=E5.1 hr.1
  have hR:ju (Nat.xor l (rf (u.map W.c) 0 0)) u []=false:=by
   refine jv (h7.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[C7] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=nd X f (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (C3 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:Nat.beq t 1=true->zq (Nat.xor l (rf (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold zq;dsimp only
   cases q4:Nat.beq (kx (Nat.xor l (rf (u.map W.c) 0 0)) u) 0
   · refine aa6 (λ w hw=>?_);by_contra hcon;rw[C7,A3,B5] at hcon
     have hb:∀ {i},(kx (Nat.xor l (rf (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧bg NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=dg h;exact⟨x,hx,ba (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=nd X f (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q2,p1,l1,u1⟩:=hb e1;obtain⟨x2,q3,p2,l2,u2⟩:=hb e3
     exact q0 (A6 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q2,rfl⟩) (hr.mem.2 ⟨x2,q3,rfl⟩) (ba (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold r0F;dsimp only;rw[hc,h1];dsimp only;rw[hkk u' h8 h3,hR]
  cases h:Nat.beq t 1
  · cases (last||Nat.beq (qw u') (qw u))<;>rfl
  · rw[hN h];cases (last||Nat.beq (qw u') (qw u))<;>rfl
 have h4:∀ w∈ku v,PP (l:=l) π w:=by
  intro w hw;obtain⟨w0,q1,rfl⟩:=D6.1 hw;have h0:=f.spok w0 q1;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=d4 hsp;dsimp only at this⊢
  simp only[a5,A9] at this;rw[no,B9,f9 h0,g8 h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have h9:t8 (ku v) S:=by unfold t8 ku;rw[List.map_map];exact f.rep
 have kG:∀ n u,t8 u S->(∀ w∈u,PP (l:=l) π w)->r0G l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ h9 h4
omit X in
lemma i7 {x k:ℕ}(h:x.testBit k=true):x≠0:=by rintro rfl;simp at h
omit X in
lemma g7 {x:ℕ}(h:Nat.beq x 0=false):∃ k,x.testBit k=true:=by
 have:x≠0:=λ e=>by rw[e] at h;exact absurd h (by decide)
 exact C0 this
omit X in
lemma e9 {σ:ℕ->Option J}{S:I ℕ}(e:R1Spec NN m T S σ){a i:ℕ}(n:Lg NN m T i)(k:Uq NN true S a i):p9 NN σ S a i:=by
 obtain⟨w,hw,d⟩:=e.cov i n
 have f:w=a:=by by_contra hne;have:=k.2 w hw hne;rw[j9 d] at this;exact absurd this (by decide)
 subst f;refine⟨d,λ c hc hne=>?_⟩
 cases h:c6 NN (σ c) c i
 · rfl
 · have:=k.2 c hc hne;rw[j9 h] at this;exact this
omit X in
lemma ri {σ:ℕ->Option J}{S:I ℕ}(d:R1Spec NN m T S σ){a:ℕ}(hb:nv NN m T S a) : σ a=none:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb;have hi:=(e9 d li ui).1;have hj:=(e9 d lj uj).1
 cases h:σ a with
 | none=>rfl
 | some b =>rw[h] at hi hj;have e1:=g4 hi;have e2:=g4 hj;rw[pi] at e1;rw[pj,<-e1] at e2;exact absurd e2 (by decide)
lemma nt {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){w:W}(f:w∈v){i:ℕ}(h:(Nat.land w.sp0 (b4 true l v)).testBit i=true) : p9 NN σ S w.s i∧Lg NN m T i∧w.s.testBit i=true:=by obtain⟨l1,u1,p1,_⟩:=b6 e.rep f (e.spok w f) h;exact⟨e9 d (X.lg i l1).1 u1,(X.lg i l1).1,p1⟩
lemma nu {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){w:W}(f:w∈v){i:ℕ}(h:(Nat.land w.spN (b4 true l v)).testBit i=true) : p9 NN σ S w.s i∧Lg NN m T i∧w.s.testBit i=false:=by obtain⟨l1,u1,p1,_⟩:=b7 e.rep f (e.spok w f) h;exact⟨e9 d (X.lg i l1).1 u1,(X.lg i l1).1,p1⟩
lemma xr {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){σ:ℕ->Option J}(h0:R1Spec NN m T S σ){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v))+AA&&&HX)≠0) : n7 NN m T σ S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C0 h;simp only[A1,A3] at e;rw[lw] at e;obtain⟨s,n,rfl⟩:=i6 e.1.2
 have h1:∀ i,(bif va then Nat.land a.sp0 (b4 true l v) else Nat.land a.spN (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (b6 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (b7 d.rep f (d.spok a f) hi).1).2
 have h2:∀ i,(bif vb then Nat.land b.sp0 (b4 true l v) else Nat.land b.spN (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (b6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (b7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=a9 f7 h1 n e.1.1;obtain⟨i2,b1,b2,b3⟩:=a9 f7 h2 n e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=b6 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=b7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=b6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=b7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,e9 h0 (X.lg i1 qa.1).1 qa.2.1,
  e9 h0 (X.lg i2 qb.1).1 qb.2.1,qa.2.2,qb.2.2⟩
 intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma xt {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){σ:ℕ->Option J}(h0:R1Spec NN m T S σ){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (b4 true l v) else Nat.land a.sp0 (b4 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (b4 true l v) else Nat.land b.sp0 (b4 true l v))+AA&&&HY)≠0) : n8 NN m T σ S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C0 h;simp only[A1,A3] at e;rw[mc] at e;obtain⟨s,n,rfl⟩:=i6 e.1.2
 have h1:∀ i,(bif va then Nat.land a.spN (b4 true l v) else Nat.land a.sp0 (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (b7 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (b6 d.rep f (d.spok a f) hi).1).2
 have h2:∀ i,(bif vb then Nat.land b.spN (b4 true l v) else Nat.land b.sp0 (b4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (b7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (b6 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=a9 f8 h1 n e.1.1;obtain⟨j2,b1,b2,b3⟩:=a9 f8 h2 n e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=b7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=b6 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=b7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=b6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,e9 h0 (X.lg j1 qa.1).1 qa.2.1,
  e9 h0 (X.lg j2 qb.1).1 qb.2.1,qa.2.2,qb.2.2⟩
 intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma y4 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){w:W}(e:w∈v):w.s∈S :=
 d.rep.mem.2 ⟨w,e,rfl⟩
omit X in
def s8 (σ:ℕ->Option Bool)(w:W)(p:ℕ):Prop := (σ w.s=some true∧w.spN.testBit p=true)∨(σ w.s=some false∧w.sp0.testBit p=true)
lemma cr {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){σ:ℕ->Option J}{w:W}(f:w∈v){p:ℕ}(hd:s8 σ w p) : c6 NN (σ w.s) w.s p=false∧l.testBit p=true∧a5 NN true w.s p=true:=by
 have d:=e.spok w f
 rcases hd with ⟨hσ,hb⟩|⟨hσ,hb⟩
 · rw[g8 d] at hb;simp only[A3,B5] at hb;refine⟨?_,hb.1.1,?_⟩
   · rw[hσ];change b9 NN true w.s p=false;simp[b9,hb.1.2]
   · simp[a5,hb.1.2,hb.2]
 · rw[f9 d] at hb;simp only[A3,B5] at hb;refine⟨?_,hb.1.1,?_⟩
   · rw[hσ];change b9 NN false w.s p=false;simp[b9,hb.1.2]
   · simp[a5,hb.1.2,hb.2]
omit X in
lemma z3 {L:Y W}(d:L.length=2){a b c:W}(f:a∈L)(hb:b∈L)(e:a≠b)(h:c∈L) : c=a∨c=b:=by
 rcases L with _|⟨x,_|⟨y,_|⟨z,L⟩⟩⟩
 · simp at d
 · simp at d
 · simp only[B2,F2,E8] at f hb h
   rcases f with rfl|rfl<;>rcases hb with rfl|rfl<;>rcases h with rfl|rfl <;>
    first|exact A5 rfl|exact A7 rfl|exact absurd rfl e
 · simp only[F8] at d;omega
omit X in
lemma y9 {d:ℕ}{w:W}(h:SpOk d w){p:ℕ}(e:d.testBit p=true)(f:a5 NN true w.s p=true):w.sp1.testBit p=true:=by rw[h.es1,h.ep,h.eq];simp only[nx,nl,ql,B4,A1,D2,e,F4];simpa[a5] using f
lemma vf {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){σ:ℕ->Option J}(h2:R1Spec NN m T S σ){p:ℕ}(ht:(x0 v 0 0 0).testBit p=true){n w2:W}(e:n∈v)(f:w2∈v)(h1:n≠w2)(d1:s8 σ n p)(d2:s8 σ w2 p):False:=by
 have h0:=ia (v:=v) ht;obtain⟨c1,l1,x1⟩:=cr X h e d1;obtain⟨c2,_,x2⟩:=cr X h f d2;obtain⟨u,hu,d⟩:=h2.cov p (X.lg p l1).1;obtain⟨w',hw',rfl⟩:=h.rep.mem.1 hu;have h3:a5 NN true w'.s p=true:=j9 d;have m1:n∈v.filter (λ w=>w.sp1.testBit p):=B7.2 ⟨e,y9 (h.spok n e) l1 x1⟩;have m2:w2∈v.filter (λ w=>w.sp1.testBit p):=B7.2 ⟨f,y9 (h.spok w2 f) l1 x2⟩;have m3:w'∈v.filter (λ w=>w.sp1.testBit p):=B7.2 ⟨hw',y9 (h.spok w' hw') l1 h3⟩
 rcases z3 h0 m1 m2 h1 m3 with rfl|rfl
 · rw[c1] at d;exact absurd d (by decide)
 · rw[c2] at d;exact absurd d (by decide)
omit X in
lemma jl {d:Y BV}{k:ℕ}(h:(ai d).testBit k=true):∃ b∈d,b.g1.testBit k=true:=by
 induction d with
 | nil=>change(0:ℕ).testBit k=true at h;simp at h
 | cons b d ih =>
  change(Nat.lor b.g1 (ai d)).testBit k=true at h;rw[no,B9,C6] at h
  rcases h with h|h
  · exact⟨b,by simp,h⟩
  · obtain⟨c,hc,r⟩:=ih h;exact⟨c,C9 _ hc,r⟩
omit X in
lemma jk {d:Y BV}{k:ℕ}(h:(ah d).testBit k=true):∃ b∈d,b.g0.testBit k=true:=by
 induction d with
 | nil=>change(0:ℕ).testBit k=true at h;simp at h
 | cons b d ih =>
  change(Nat.lor b.g0 (ah d)).testBit k=true at h;rw[no,B9,C6] at h
  rcases h with h|h
  · exact⟨b,by simp,h⟩
  · obtain⟨c,hc,r⟩:=ih h;exact⟨c,C9 _ hc,r⟩
omit X in
lemma w8 {k:ℕ}(d:HX.testBit k=true)(e:HY.testBit k=true):False:=by have hd:=congrArg (λ n=>n.testBit k) ii;revert hd;simp only[A1,F1,d,e];decide
omit X in
lemma nc {o k:ℕ}{x:W}(h:(e5 o x).g1.testBit k=true) : (Nat.land (Nat.add (Nat.land x.sp0 o) AA) HX).testBit k=true∨(Nat.land (Nat.add (Nat.land x.spN o) AA) HY).testBit k=true:=by have e:(e5 o x).g1=Nat.lor (Nat.land (Nat.add (Nat.land x.sp0 o) AA) HX) (Nat.land (Nat.add (Nat.land x.spN o) AA) HY):=rfl;rw[e,no,B9,C6] at h;exact h
omit X in
lemma na {o k:ℕ}{x:W}(h:(e5 o x).g0.testBit k=true) : (Nat.land (Nat.add (Nat.land x.spN o) AA) HX).testBit k=true∨(Nat.land (Nat.add (Nat.land x.sp0 o) AA) HY).testBit k=true:=by have e:(e5 o x).g0=Nat.lor (Nat.land (Nat.add (Nat.land x.spN o) AA) HX) (Nat.land (Nat.add (Nat.land x.sp0 o) AA) HY):=rfl;rw[e,no,B9,C6] at h;exact h
lemma z6 {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(h:R1Spec NN m T S σ){n:Y BV}(f:∀ b∈n,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){b:BV}(hb:b∈n) : ∃ x∈v,σ x.s=none∧Nat.beq (Nat.land x.sp0 (b4 true l v)) 0=false ∧ Nat.beq (Nat.land x.spN (b4 true l v)) 0=false∧b=e5 (b4 true l v) x:=by obtain⟨x,hx,e,rfl⟩:=f b hb;have d:=e;unfold a6 at d;simp only[A3,B5] at d;exact⟨x,hx,ri h (p6 X hs hx e),d.1,d.2,rfl⟩
lemma lX0 {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(n:R1Spec NN m T S σ){bs:Y BV}(e:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){f:ℕ}(h:Nat.beq (Nat.land (Nat.land f HX) (ah bs)) 0=false) : ∃ x∈v,σ x.s=none∧Nat.beq (Nat.land x.sp0 (b4 true l v)) 0=false∧Nat.beq (Nat.land x.spN (b4 true l v)) 0=false ∧ ∃ k,f.testBit k=true∧HX.testBit k=true∧(Nat.add (Nat.land x.spN (b4 true l v)) AA).testBit k=true:=by
 obtain⟨k,hk⟩:=g7 h;rw[nl,nl,A1,A1,A3,A3] at hk;obtain⟨b,hb,d⟩:=jk hk.2;obtain⟨x,hx,hn,h0,h1,rfl⟩:=z6 X hs n e hb
 rcases na d with hq|hq
 · rw[nl,A1,A3] at hq;exact⟨x,hx,hn,h0,h1,k,hk.1.1,hk.1.2,hq.1⟩
 · rw[nl,A1,A3] at hq;exact(w8 hk.1.2 hq.2).elim
lemma lY1 {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(n:R1Spec NN m T S σ){bs:Y BV}(e:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){f:ℕ}(h:Nat.beq (Nat.land (Nat.land f HY) (ai bs)) 0=false) : ∃ x∈v,σ x.s=none∧Nat.beq (Nat.land x.sp0 (b4 true l v)) 0=false∧Nat.beq (Nat.land x.spN (b4 true l v)) 0=false ∧ ∃ k,f.testBit k=true∧HY.testBit k=true∧(Nat.add (Nat.land x.spN (b4 true l v)) AA).testBit k=true:=by
 obtain⟨k,hk⟩:=g7 h;rw[nl,nl,A1,A1,A3,A3] at hk;obtain⟨b,hb,d⟩:=jl hk.2;obtain⟨x,hx,hn,h0,h1,rfl⟩:=z6 X hs n e hb
 rcases nc d with hq|hq
 · rw[nl,A1,A3] at hq;exact(w8 hq.2 hk.1.2).elim
 · rw[nl,A1,A3] at hq;exact⟨x,hx,hn,h0,h1,k,hk.1.1,hk.1.2,hq.1⟩
lemma lX1 {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(n:R1Spec NN m T S σ){bs:Y BV}(e:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){f:ℕ}(h:Nat.beq (Nat.land (Nat.land f HX) (ai bs)) 0=false) : ∃ x∈v,σ x.s=none∧Nat.beq (Nat.land x.sp0 (b4 true l v)) 0=false∧Nat.beq (Nat.land x.spN (b4 true l v)) 0=false ∧ ∃ k,f.testBit k=true∧HX.testBit k=true∧(Nat.add (Nat.land x.sp0 (b4 true l v)) AA).testBit k=true:=by
 obtain⟨k,hk⟩:=g7 h;rw[nl,nl,A1,A1,A3,A3] at hk;obtain⟨b,hb,d⟩:=jl hk.2;obtain⟨x,hx,hn,h0,h1,rfl⟩:=z6 X hs n e hb
 rcases nc d with hq|hq
 · rw[nl,A1,A3] at hq;exact⟨x,hx,hn,h0,h1,k,hk.1.1,hk.1.2,hq.1⟩
 · rw[nl,A1,A3] at hq;exact(w8 hk.1.2 hq.2).elim
lemma lY0 {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(n:R1Spec NN m T S σ){bs:Y BV}(e:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){f:ℕ}(h:Nat.beq (Nat.land (Nat.land f HY) (ah bs)) 0=false) : ∃ x∈v,σ x.s=none∧Nat.beq (Nat.land x.sp0 (b4 true l v)) 0=false∧Nat.beq (Nat.land x.spN (b4 true l v)) 0=false ∧ ∃ k,f.testBit k=true∧HY.testBit k=true∧(Nat.add (Nat.land x.sp0 (b4 true l v)) AA).testBit k=true:=by
 obtain⟨k,hk⟩:=g7 h;rw[nl,nl,A1,A1,A3,A3] at hk;obtain⟨b,hb,d⟩:=jk hk.2;obtain⟨x,hx,hn,h0,h1,rfl⟩:=z6 X hs n e hb
 rcases na d with hq|hq
 · rw[nl,A1,A3] at hq;exact(w8 hq.2 hk.1.2).elim
 · rw[nl,A1,A3] at hq;exact⟨x,hx,hn,h0,h1,k,hk.1.1,hk.1.2,hq.1⟩
lemma py {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){bs:Y BV}(h4:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){w:W}(hw:w∈v)(h0:Nat.beq (Nat.land w.sp0 (b4 true l v)) 0=false)(h1:Nat.beq (Nat.land w.spN (b4 true l v)) 0=true)(h5:(Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 (b4 true l v)) AA) HX) (ah bs)) 0 && Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 (b4 true l v)) AA) HY) (ai bs)) 0)=false) : σ w.s=some true:=by
 have hc:∃ b∈v,σ b.s=none∧w≠b∧be NN m T σ S w.s b.s:=by
  rcases H7.1 h5 with hx|hy
  · obtain⟨b,hb,hn,_,f,k,h2,n,h3⟩:=lX0 X hs d h4 hx;refine⟨b,hb,hn,λ e=>by subst e;rw[h1] at f;exact absurd f (by decide),A5 (A5 ?_)⟩
    refine xr X hs d hw hb (va:=true) (vb:=false) (i7 (k:=k) ?_);simp only[A1,cond_true,cond_false,A3];exact⟨⟨h2,n⟩,h3,n⟩
  · obtain⟨b,hb,hn,_,f,k,h2,n,h3⟩:=lY1 X hs d h4 hy;refine⟨b,hb,hn,λ e=>by subst e;rw[h1] at f;exact absurd f (by decide),A7 (A5 (A7 ?_))⟩
    refine xt X hs d hw hb (va:=false) (vb:=true) (i7 (k:=k) ?_);simp only[A1,cond_true,cond_false,A3];exact⟨⟨h2,n⟩,h3,n⟩
 obtain⟨b,hb,hn,h7,h6⟩:=hc;obtain⟨i,hi⟩:=g7 h0;have hu:=nt X hs d hw hi
 cases hσ:σ w.s with
 | none =>exact absurd h6 (d.no_conf _ (y4 X hs hw) _ (y4 X hs hb) (λ e=>h7 (hs.rep.inj hw hb e)) hσ hn)
 | some bw =>have:=hu.1.1;rw[hσ] at this;have e:=g4 this;rw[hu.2.2] at e;rw[e]
lemma pv {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){bs:Y BV}(h4:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){w:W}(hw:w∈v)(h0:Nat.beq (Nat.land w.sp0 (b4 true l v)) 0=true)(h1:Nat.beq (Nat.land w.spN (b4 true l v)) 0=false)(h5:(Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN (b4 true l v)) AA) HX) (ai bs)) 0 && Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN (b4 true l v)) AA) HY) (ah bs)) 0)=false) : σ w.s=some false:=by
 have hc:∃ b∈v,σ b.s=none∧w≠b∧be NN m T σ S w.s b.s:=by
  rcases H7.1 h5 with hx|hy
  · obtain⟨b,hb,hn,f,_,k,h2,n,h3⟩:=lX1 X hs d h4 hx;refine⟨b,hb,hn,λ e=>by subst e;rw[h0] at f;exact absurd f (by decide),A7 (A5 (A5 ?_))⟩
    refine xr X hs d hw hb (va:=false) (vb:=true) (i7 (k:=k) ?_);simp only[A1,cond_true,cond_false,A3];exact⟨⟨h2,n⟩,h3,n⟩
  · obtain⟨b,hb,hn,f,_,k,h2,n,h3⟩:=lY0 X hs d h4 hy;refine⟨b,hb,hn,λ e=>by subst e;rw[h0] at f;exact absurd f (by decide),A5 (A7 ?_)⟩
    refine xt X hs d hw hb (va:=true) (vb:=false) (i7 (k:=k) ?_);simp only[A1,cond_true,cond_false,A3];exact⟨⟨h2,n⟩,h3,n⟩
 obtain⟨b,hb,hn,h7,h6⟩:=hc;obtain⟨i,hi⟩:=g7 h1;have hu:=nu X hs d hw hi
 cases hσ:σ w.s with
 | none =>exact absurd h6 (d.no_conf _ (y4 X hs hw) _ (y4 X hs hb) (λ e=>h7 (hs.rep.inj hw hb e)) hσ hn)
 | some bw =>have:=hu.1.1;rw[hσ] at this;have e:=g4 this;rw[hu.2.2] at e;rw[e]
lemma px {k t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){bs:Y BV}(h2:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){w:W}(hw:w∈v)(hσ:σ w.s=some true)(hx:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 (b4 true l v)) AA) HX) (ai bs)) 0=false)(hy:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 (b4 true l v)) AA) HY) (ah bs)) 0=false):False:=by
 obtain⟨b1,h0,h5,_,_,k1,h3,e,h7⟩:=lX1 X n d h2 hx;obtain⟨b2,h1,h6,_,_,k2,h4,f,h8⟩:=lY0 X n d h2 hy
 have e1:n7 NN m T σ S w.s b1.s true true:=by refine xr X n d hw h0 (i7 (k:=k1) ?_);simp only[A1,cond_true,A3];exact⟨⟨h3,e⟩,h7,e⟩
 have e2:n8 NN m T σ S w.s b2.s false false:=by refine xt X n d hw h1 (i7 (k:=k2) ?_);simp only[A1,cond_false,A3];exact⟨⟨h4,f⟩,h8,f⟩
 exact d.no_hit10 _ (y4 X n hw) _ (y4 X n h0) _ (y4 X n h1) true hσ h5 h6 ⟨e1,e2⟩
lemma pu {k t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){bs:Y BV}(h2:∀ b∈bs,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x){w:W}(hw:w∈v)(hσ:σ w.s=some false)(hx:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN (b4 true l v)) AA) HX) (ah bs)) 0=false)(hy:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN (b4 true l v)) AA) HY) (ai bs)) 0=false):False:=by
 obtain⟨b1,h0,h5,_,_,k1,h3,e,h7⟩:=lX0 X n d h2 hx;obtain⟨b2,h1,h6,_,_,k2,h4,f,h8⟩:=lY1 X n d h2 hy
 have e1:n7 NN m T σ S w.s b1.s false false:=by refine xr X n d hw h0 (i7 (k:=k1) ?_);simp only[A1,cond_false,A3];exact⟨⟨h3,e⟩,h7,e⟩
 have e2:n8 NN m T σ S w.s b2.s true true:=by refine xt X n d hw h1 (i7 (k:=k2) ?_);simp only[A1,cond_true,A3];exact⟨⟨h4,f⟩,h8,f⟩
 exact d.no_hit10 _ (y4 X n hw) _ (y4 X n h0) _ (y4 X n h1) false hσ h5 h6 ⟨e1,e2⟩
lemma pt {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){σ:ℕ->Option J}(e:R1Spec NN m T S σ){un:ℕ}(h1:∀ i,un.testBit i=true->∃ x∈v,(Nat.land x.spN (b4 true l v)).testBit i=true){w:W}(hw:w∈v)(hσ:σ w.s=some true)(hh:aq (Nat.add un AA) (Nat.add (Nat.land w.sp0 (b4 true l v)) AA)=true):False:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hsY,y1,y2⟩⟩:=v5 hh
 have h2:∀ i,un.testBit i=true->AA.testBit i=true:=by intro i hi;obtain⟨b,hb,h6⟩:=h1 i hi;exact(X.lg i (b7 d.rep hb (d.spok b hb) h6).1).2
 have h3:∀ i,(Nat.land w.sp0 (b4 true l v)).testBit i=true->AA.testBit i=true:=by intro i hi;exact(X.lg i (b6 d.rep hw (d.spok w hw) hi).1).2
 obtain⟨i2,a1,a2,a3⟩:=a9 f7 h2 f x1;obtain⟨i1,b1',b2',b3⟩:=a9 f7 h3 f x2;obtain⟨j2,c1,c2,c3⟩:=a9 f8 h2 hsY y1;obtain⟨j1,d1,d2,d3⟩:=a9 f8 h3 hsY y2;obtain⟨u1,n,h4⟩:=h1 i2 a3;obtain⟨u2,h0,h5⟩:=h1 j2 c3;have q1:=b7 d.rep n (d.spok u1 n) h4;have q2:=b7 d.rep h0 (d.spok u2 h0) h5;have r1:=b6 d.rep hw (d.spok w hw) b3;have r2:=b6 d.rep hw (d.spok w hw) d3
 refine e.no_uneg _ (y4 X d hw) _ (y4 X d n) _ (y4 X d h0) hσ i1 i2 j1 j2
  (X.lg i1 r1.1).1 (X.lg i2 q1.1).1 (X.lg j1 r2.1).1 (X.lg j2 q2.1).1 ?_ ?_
  (e9 e (X.lg i1 r1.1).1 r1.2.1) (e9 e (X.lg i2 q1.1).1 q1.2.1)
  (e9 e (X.lg j1 r2.1).1 r2.2.1) (e9 e (X.lg j2 q2.1).1 q2.2.1) q1.2.2.1 q2.2.2.1
 · intro x hx;obtain⟨x',hx',rfl⟩:=d.rep.mem.1 hx;exact(d.good x' hx').1 _ _ ⟨s,f,b1',b2',a1,a2⟩ r1.1 q1.1
 · intro x hx;obtain⟨x',hx',rfl⟩:=d.rep.mem.1 hx;exact(d.good x' hx').2 _ _ ⟨s',hsY,d1,d2,c1,c2⟩ r2.1 q2.1
omit X in
lemma xu {e:ℕ}{w:W}(h:SpOk e w){i:ℕ}(d:w.sp0.testBit i=true∨w.spN.testBit i=true) : e.testBit i=true∧a5 NN true w.s i=true:=by
 rcases d with d|d
 · rw[f9 h] at d;simp only[A3,B5] at d;exact⟨d.1.1,by simp[a5,d.1.2,d.2]⟩
 · rw[g8 h] at d;simp only[A3,B5] at d;exact⟨d.1.1,by simp[a5,d.1.2,d.2]⟩
lemma nn {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}{a b:W}(ha:a∈v)(hb:b∈v){d:ℕ}(qa:∀ i,(Nat.land a.sp0 d).testBit i=true∨(Nat.land a.spN d).testBit i=true->p9 NN σ S a.s i)(qb:∀ i,(Nat.land b.sp0 d).testBit i=true∨(Nat.land b.spN d).testBit i=true->p9 NN σ S b.s i){va vb:J}(h:((bif va then Nat.land a.sp0 d else Nat.land a.spN d)+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 d else Nat.land b.spN d)+AA&&&HX)≠0) : n7 NN m T σ S a.s b.s va vb:=by
 obtain⟨k0,f⟩:=C0 h;simp only[A1,A3] at f;rw[lw] at f;obtain⟨s,h1,rfl⟩:=i6 f.1.2
 have fa:∀ i,(bif va then Nat.land a.sp0 d else Nat.land a.spN d).testBit i=true ->
   l.testBit i=true∧p9 NN σ S a.s i∧a.s.testBit i=va:=by
  intro i hi;cases va with
  | true =>have h2:=hi;rw[cond_true,nl,A1,A3] at h2;have e:=h2.1;rw[f9 (hs.spok a ha)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qa i (A5 hi),e.1.2⟩
  | false =>have h2:=hi;rw[cond_false,nl,A1,A3] at h2;have e:=h2.1;rw[g8 (hs.spok a ha)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qa i (A7 hi),e.1.2⟩
 have fb:∀ i,(bif vb then Nat.land b.sp0 d else Nat.land b.spN d).testBit i=true ->
   l.testBit i=true∧p9 NN σ S b.s i∧b.s.testBit i=vb:=by
  intro i hi;cases vb with
  | true =>have h2:=hi;rw[cond_true,nl,A1,A3] at h2;have e:=h2.1;rw[f9 (hs.spok b hb)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qb i (A5 hi),e.1.2⟩
  | false =>have h2:=hi;rw[cond_false,nl,A1,A3] at h2;have e:=h2.1;rw[g8 (hs.spok b hb)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qb i (A7 hi),e.1.2⟩
 obtain⟨i1,a1,a2,a3⟩:=a9 f7 (λ i hi=>(X.lg i (fa i hi).1).2) h1 f.1.1;obtain⟨i2,b1,b2,b3⟩:=a9 f7 (λ i hi=>(X.lg i (fb i hi).1).2) h1 f.2.1;have n:=fa i1 a3;have h0:=fb i2 b3;refine⟨i1,i2,(X.lg i1 n.1).1,(X.lg i2 h0.1).1,?_,n.2.1,h0.2.1,n.2.2,h0.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw;exact(hs.good w' hw').1 _ _ ⟨s,h1,a1,a2,b1,b2⟩ n.1 h0.1
lemma np {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}{a b:W}(ha:a∈v)(hb:b∈v){d:ℕ}(qa:∀ i,(Nat.land a.sp0 d).testBit i=true∨(Nat.land a.spN d).testBit i=true->p9 NN σ S a.s i)(qb:∀ i,(Nat.land b.sp0 d).testBit i=true∨(Nat.land b.spN d).testBit i=true->p9 NN σ S b.s i){va vb:J}(h:((bif va then Nat.land a.spN d else Nat.land a.sp0 d)+AA&&&HY) &&& ((bif vb then Nat.land b.spN d else Nat.land b.sp0 d)+AA&&&HY)≠0) : n8 NN m T σ S a.s b.s va vb:=by
 obtain⟨k0,f⟩:=C0 h;simp only[A1,A3] at f;rw[mc] at f;obtain⟨s,h1,rfl⟩:=i6 f.1.2
 have fa:∀ i,(bif va then Nat.land a.spN d else Nat.land a.sp0 d).testBit i=true ->
   l.testBit i=true∧p9 NN σ S a.s i∧a.s.testBit (NN+i)=va:=by
  intro i hi;cases va with
  | true =>have h2:=hi;rw[cond_true,nl,A1,A3] at h2;have e:=h2.1;rw[g8 (hs.spok a ha)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qa i (A7 hi),e.2⟩
  | false =>have h2:=hi;rw[cond_false,nl,A1,A3] at h2;have e:=h2.1;rw[f9 (hs.spok a ha)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qa i (A5 hi),e.2⟩
 have fb:∀ i,(bif vb then Nat.land b.spN d else Nat.land b.sp0 d).testBit i=true ->
   l.testBit i=true∧p9 NN σ S b.s i∧b.s.testBit (NN+i)=vb:=by
  intro i hi;cases vb with
  | true =>have h2:=hi;rw[cond_true,nl,A1,A3] at h2;have e:=h2.1;rw[g8 (hs.spok b hb)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qb i (A7 hi),e.2⟩
  | false =>have h2:=hi;rw[cond_false,nl,A1,A3] at h2;have e:=h2.1;rw[f9 (hs.spok b hb)] at e;simp only[A3,B5] at e;exact⟨e.1.1,qb i (A5 hi),e.2⟩
 obtain⟨j1,a1,a2,a3⟩:=a9 f8 (λ i hi=>(X.lg i (fa i hi).1).2) h1 f.1.1;obtain⟨j2,b1,b2,b3⟩:=a9 f8 (λ i hi=>(X.lg i (fb i hi).1).2) h1 f.2.1;have n:=fa j1 a3;have h0:=fb j2 b3;refine⟨j1,j2,(X.lg j1 n.1).1,(X.lg j2 h0.1).1,?_,n.2.1,h0.2.1,n.2.2,h0.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw;exact(hs.good w' hw').2 _ _ ⟨s,h1,a1,a2,b1,b2⟩ n.1 h0.1
lemma cm {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){σ:ℕ->Option J}(n:R1Spec NN m T S σ){ds:ℕ}{x:W}(hx:x∈v)(hd:∀ p,ds.testBit p=true->∃ y∈v,y≠x∧s8 σ y p){i:ℕ}(f:(Nat.land x.sp0 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0)))).testBit i=true ∨ (Nat.land x.spN (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0)))).testBit i=true):p9 NN σ S x.s i:=by
 have h7:(x.sp0.testBit i=true∨x.spN.testBit i=true) ∧
   ((b4 true l v).testBit i=true∨(ds.testBit i=true∧(x0 v 0 0 0).testBit i=true)):=by
  rcases f with f|f<;>rw[nl,no,nl,A1,B9,A1] at f <;>
   simp only[A3,C6] at f
  · exact⟨A5 f.1,f.2⟩
  · exact⟨A7 f.1,f.2⟩
 obtain⟨h3,h6⟩:=h7
 rcases h6 with ho|⟨hdi,hti⟩
 · rcases h3 with h0|h1
   · exact(nt X d n hx (by rw[nl,A1,h0,ho];rfl)).1
   · exact(nu X d n hx (by rw[nl,A1,h1,ho];rfl)).1
 · obtain⟨y,hy,h4,h5⟩:=hd i hdi;have h2:=ia (v:=v) hti;obtain⟨cy,ly,sy⟩:=cr X d hy h5;obtain⟨lx,sx⟩:=xu (d.spok x hx) h3;have mx:x∈v.filter (λ w=>w.sp1.testBit i):=B7.2 ⟨hx,y9 (d.spok x hx) lx sx⟩;have my:y∈v.filter (λ w=>w.sp1.testBit i):=B7.2 ⟨hy,y9 (d.spok y hy) ly sy⟩;obtain⟨u,hu,h⟩:=n.cov i (X.lg i lx).1;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hu;have mw:w'∈v.filter (λ w=>w.sp1.testBit i):=B7.2 ⟨hw',y9 (d.spok w' hw') lx (j9 h)⟩
   rcases z3 h2 mx my (C3 h4) mw with e|e
   · subst e;refine⟨h,λ c hc hne=>?_⟩;by_contra hh;rw[C7] at hh;obtain⟨w'',hw'',rfl⟩:=d.rep.mem.1 hc;have m2:w''∈v.filter (λ w=>w.sp1.testBit i):=B7.2 ⟨hw'',y9 (d.spok w'' hw'') lx (j9 hh)⟩
     rcases z3 h2 mx my (C3 h4) m2 with e2|e2
     · exact hne (by rw[e2])
     · subst e2;rw[cy] at hh;exact absurd hh (by decide)
   · subst e;rw[cy] at h;exact absurd h (by decide)
lemma bh {k t z:ℕ}{v:Y W}{S:I ℕ}(f:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){ds:ℕ}{x:W}(n:x∈v)(hd:∀ p,ds.testBit p=true->∃ y∈v,y≠x∧s8 σ y p)(hb:a6 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0))) x=true):σ x.s=none:=by
 unfold a6 at hb;simp only[A3,B5] at hb;obtain⟨i,hi⟩:=g7 hb.1;obtain⟨j,hj⟩:=g7 hb.2;have ui:=(cm X f d n hd (A5 hi)).1;have uj:=(cm X f d n hd (A7 hj)).1
 have pi:x.s.testBit i=true:=by have h2:=hi;rw[nl,A1,A3] at h2;have e:=h2.1;rw[f9 (f.spok x n)] at e;simp only[A3,B5] at e;exact e.1.2
 have pj:x.s.testBit j=false:=by have h2:=hj;rw[nl,A1,A3] at h2;have e:=h2.1;rw[g8 (f.spok x n)] at e;simp only[A3,B5] at e;exact e.1.2
 cases h:σ x.s with
 | none=>rfl
 | some b =>rw[h] at ui uj;have e1:=g4 ui;have e2:=g4 uj;rw[pi] at e1;rw[pj,<-e1] at e2;exact absurd e2 (by decide)
lemma vl {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){σ:ℕ->Option J}(n:R1Spec NN m T S σ){ds:ℕ}{a b:W}(f:a∈v)(hb:b∈v)(h0:∀ p,ds.testBit p=true->∃ y∈v,y≠a∧s8 σ y p)(h3:∀ p,ds.testBit p=true->∃ y∈v,y≠b∧s8 σ y p)(h5:a6 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0))) a=true)(h6:a6 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0))) b=true)(h4:a≠b) : c9 (e5 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0))) a) (e5 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0))) b)=false:=by
 by_contra hc;rw[C7] at hc;have qa:=λ i hi=>cm X d n f h0 (i:=i) hi;have qb:=λ i hi=>cm X d n hb h3 (i:=i) hi
 have h7:be NN m T σ S a.s b.s:=by
  rcases bm hc with h|h|⟨h1,h2⟩
  · rcases g5 h with h|h
    · exact A5 (A5 (nn X d f hb qa qb (va:=true) (vb:=false) h))
    · exact A5 (A7 (np X d f hb qa qb (va:=true) (vb:=false) h))
  · rcases g5 h with h|h
    · exact A7 (A5 (A5 (nn X d f hb qa qb (va:=false) (vb:=true) h)))
    · exact A7 (A5 (A7 (np X d f hb qa qb (va:=false) (vb:=true) h)))
  · refine A7 (A7 ⟨?_,?_⟩)
    · rcases g5 h1 with h1|h1
      · exact A5 (nn X d f hb qa qb (va:=true) (vb:=true) h1)
      · exact A7 (np X d f hb qa qb (va:=true) (vb:=true) h1)
    · rcases g5 h2 with h2|h2
      · exact A5 (nn X d f hb qa qb (va:=false) (vb:=false) h2)
      · exact A7 (np X d f hb qa qb (va:=false) (vb:=false) h2)
 exact n.no_conf _ (y4 X d f) _ (y4 X d hb) (λ e=>h4 (d.rep.inj f hb e))
  (bh X d n f h0 h5) (bh X d n hb h3 h6) h7
lemma pd {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(h:R1Spec NN m T S σ){ds:ℕ}{n:Y W}(hn:n.Nodup)(d:∀ x∈n,x∈v∧∀ p,ds.testBit p=true->∃ y∈v,y≠x∧s8 σ y p) : q9 (e6 (Nat.lor (b4 true l v) (Nat.land ds (x0 v 0 0 0))) n)=false:=by rw[u8];apply u6;rw[E5];refine List.Pairwise.imp_of_mem (λ{a b} ha hb hab=>?_) (hn.filter _);have e:=B7.1 ha;have f:=B7.1 hb;exact vl X hs h (d a e.1).1 (d b f.1).1 (d a e.1).2 (d b f.1).2 e.2 f.2 hab
omit X in
lemma lq (A HX' HY' o n e d:ℕ)(w:W)(u:Y W)(f h un:ℕ)(k:Y ℕ)(t:Y W) : dp A HX' HY' o n e d (w :: u) f h un k t=xm A HX' HY' o e d w (dp A HX' HY' o n e d u) f h un k t:=rfl
omit X in
lemma qs (A HX' HY' o h t n:ℕ)(d e un:ℕ)(f:Y ℕ)(k:Y W) : dp A HX' HY' o h t n [] d e un f k=xl A o h d e un f k:=rfl
omit X in
lemma lp {A o e d h un:ℕ}{f:Y ℕ}{k:Y W}(n:Nat.beq (Nat.land h e) 0=true)(t:Nat.beq un 0=false->eg (Nat.add un A) f=false)(v:Nat.beq (Nat.land d e) 0=false->q9 (e6 (Nat.lor o (Nat.land d e)) k)=false) : xl A o e d h un f k=false:=by
 unfold xl
 have e2:(!Nat.beq un 0&&eg (Nat.add un A) f)=false:=by
  cases hu:Nat.beq un 0
  · rw[t hu];rfl
  · rfl
 rw[e2,n]
 cases hd:Nat.beq (Nat.land d e) 0
 · rw[v hd];cases Nat.beq d 0<;>rfl
 · cases Nat.beq d 0<;>rfl
omit X in
lemma lr {A HX' HY' o f e:ℕ}{w:W}{k:ℕ->ℕ->ℕ->Y ℕ->Y W->J}{h n un:ℕ}{t:Y ℕ}{z:Y W}(v:k h n (Nat.lor un (Nat.land w.spN o)) t (w :: z)=false)(hp:Nat.beq (Nat.land w.sp0 o) 0=false->Nat.beq (Nat.land w.spN o) 0=true -> (Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 o) A) HX') e) 0&&Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 o) A) HY') f) 0)=false -> ((!Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 o) A) HX') f) 0&&!Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 o) A) HY') e) 0) || k (Nat.lor h w.spN) (Nat.lor n (Nat.land h w.spN)) (Nat.lor un (Nat.land w.spN o)) (Nat.add (Nat.land w.sp0 o) A :: t) z)=false)(hn:Nat.beq (Nat.land w.sp0 o) 0=true->Nat.beq (Nat.land w.spN o) 0=false -> (Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN o) A) HX') f) 0&&Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN o) A) HY') e) 0)=false -> ((!Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN o) A) HX') e) 0&&!Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN o) A) HY') f) 0) || k (Nat.lor h w.sp0) (Nat.lor n (Nat.land h w.sp0)) (Nat.lor un (Nat.land w.spN o)) t z)=false) : xm A HX' HY' o f e w k h n un t z=false:=by
 unfold xm;beta_reduce
 cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
 · exact v
 · cases d:(Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 o) A) HX') e) 0&&Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 o) A) HY') f) 0)
   · exact hp h0 h1 d
   · exact v
 · cases d:(Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN o) A) HX') f) 0&&Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN o) A) HY') e) 0)
   · exact hn h0 h1 d
   · exact v
 · exact v
lemma js {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(d:R1Spec NN m T S σ){n:Y BV}(h3:∀ b∈n,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x):∀ (u:Y W),u.Nodup->(∀ w∈u,w∈v)->∀ (ds dt un:ℕ) (fp:Y ℕ) (uf:Y W), uf.Nodup->(∀ x∈uf,x∈v∧x∉u) -> (∀ p,ds.testBit p=true->∃ w∈v,w∉u∧w∉uf∧s8 σ w p) -> (∀ p,dt.testBit p=true->∃ w1∈v,∃ w2∈v,w1≠w2∧s8 σ w1 p∧s8 σ w2 p) -> (∀ i,un.testBit i=true->∃ x∈v,(Nat.land x.spN (b4 true l v)).testBit i=true) -> (∀ e∈fp,∃ w∈v,σ w.s=some true∧e=Nat.add (Nat.land w.sp0 (b4 true l v)) AA) -> dp AA HX HY (b4 true l v) (x0 v 0 0 0) (ai n) (ah n) u ds dt un fp uf=false:=by
 intro u
 induction u with
 | nil =>
  intro _ _ ds dt un fp uf hufn huf hds hdt hun hfp;rw[qs];refine lp ?_ (λ_=>?_) (λ_=>?_)
  · cases h:Nat.beq (Nat.land dt (x0 v 0 0 0)) 0 with
    | true=>rfl
    | false =>exfalso;obtain⟨p,hp⟩:=g7 h;rw[nl,A1,A3] at hp;obtain⟨w1,q3,w2,q4,q2,d1,d2⟩:=hdt p hp.1;exact vf X hs d hp.2 q3 q4 q2 d1 d2
  · by_contra hh;rw[C7] at hh;obtain⟨e,he,q1⟩:=kt hh;obtain⟨w,hw,hσ,rfl⟩:=hfp e he;exact pt X hs d hun hw hσ q1
  · refine pd X hs d hufn (λ x hx=>⟨(huf x hx).1,λ p hp=>?_⟩);obtain⟨y,hy,_,f,hd⟩:=hds p hp;exact⟨y,hy,λ e=>f (e ▸ hx),hd⟩
 | cons w u ih =>
  intro hn hsub ds dt un fp uf hufn huf hds hdt hun hfp;have hw:w∈v:=hsub w (by simp);have h9:w∉u:=(C2.1 hn).1;have h6:w∉uf:=λ h=>(huf w h).2 (by simp);have q0:=ih (C2.1 hn).2 (λ x hx=>hsub x (by simp[hx]))
  have h5:∀ i,(Nat.lor un (Nat.land w.spN (b4 true l v))).testBit i=true ->
    ∃ x∈v,(Nat.land x.spN (b4 true l v)).testBit i=true:=by
   intro i hi;rw[no,B9,C6] at hi
   rcases hi with hi|hi
   · exact hun i hi
   · exact⟨w,hw,hi⟩
  have h4:∀ x∈uf,x∈v∧x∉u:=λ x hx =>
   ⟨(huf x hx).1,λ e=>(huf x hx).2 (C9 _ e)⟩
  have h8:dp AA HX HY (b4 true l v) (x0 v 0 0 0) (ai n) (ah n) u
    ds dt (Nat.lor un (Nat.land w.spN (b4 true l v))) fp (w :: uf)=false:=by
   refine q0 ds dt _ fp (w :: uf) (C2.2 ⟨h6,hufn⟩) ?_ (λ p hp=>?_) hdt h5 hfp
   · intro x hx
     rcases B2.1 hx with e|hx
     · subst e;exact⟨hw,h9⟩
     · exact h4 x hx
   · obtain⟨y,hy,f,h2,hd⟩:=hds p hp;refine⟨y,hy,λ e=>f (C9 _ e),λ e=>?_,hd⟩
     rcases B2.1 e with e|e
     · exact f (by rw[e];simp)
     · exact h2 e
  have h7:∀ (dr:ℕ) (fp':Y ℕ),(∀ p,dr.testBit p=true->s8 σ w p) ->
    (∀ e∈fp',∃ w∈v,σ w.s=some true∧e=Nat.add (Nat.land w.sp0 (b4 true l v)) AA) ->
    dp AA HX HY (b4 true l v) (x0 v 0 0 0) (ai n) (ah n) u
     (Nat.lor ds dr) (Nat.lor dt (Nat.land ds dr)) (Nat.lor un (Nat.land w.spN (b4 true l v))) fp' uf=false:=by
   intro dr fp' hdr hfp';refine q0 _ _ _ _ uf hufn h4 (λ p hp=>?_) (λ p hp=>?_) h5 hfp'
   · rw[no,B9,C6] at hp
     rcases hp with hp|hp
     · obtain⟨y,hy,f,h2,hd⟩:=hds p hp;exact⟨y,hy,λ e=>f (C9 _ e),h2,hd⟩
     · exact⟨w,hw,h9,h6,hdr p hp⟩
   · rw[no,B9,C6] at hp
     rcases hp with hp|hp
     · exact hdt p hp
     · rw[nl,A1,A3] at hp;obtain⟨w',hw',hn',_,hd⟩:=hds p hp.1;exact⟨w',hw',w,hw,λ e=>hn' (by simp[e]),hd,hdr p hp.2⟩
  rw[lq];refine lr h8 (λ h0 h1 hout=>?_) (λ h0 h1 hout=>?_)
  · have hσ:=py X hs d h3 hw h0 h1 hout;refine J0.2 ⟨?_,h7 w.spN _ (λ p hp=>A5 ⟨hσ,hp⟩) ?_⟩
    · cases hx:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 (b4 true l v)) AA) HX) (ai n)) 0 <;>
       cases hy:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.sp0 (b4 true l v)) AA) HY) (ah n)) 0
      · exact(px X hs d h3 hw hσ hx hy).elim
      all_goals rfl
    · intro e he
      rcases B2.1 he with rfl|he
      · exact⟨w,hw,hσ,rfl⟩
      · exact hfp e he
  · have hσ:=pv X hs d h3 hw h0 h1 hout;refine J0.2 ⟨?_,h7 w.sp0 fp (λ p hp=>A7 ⟨hσ,hp⟩) hfp⟩
    cases hx:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN (b4 true l v)) AA) HX) (ah n)) 0 <;>
     cases hy:Nat.beq (Nat.land (Nat.land (Nat.add (Nat.land w.spN (b4 true l v)) AA) HY) (ai n)) 0
    · exact(pu X hs d h3 hw hσ hx hy).elim
    all_goals rfl
lemma qt {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){σ:ℕ->Option J}(f:R1Spec NN m T S σ){n:Y BV}(d:∀ b∈n,∃ x∈v,a6 (b4 true l v) x=true∧b=e5 (b4 true l v) x):r1f (b4 true l v) v (x0 v 0 0 0) n=false :=
 js X hs f d v hs.rep.nodup (λ_ h=>h) 0 0 0 [] [] List.nodup_nil (λ x h=>by simp at h)
  (λ p h=>by simp at h) (λ p h=>by simp at h) (λ i h=>by simp at h) (λ e h=>by simp at h)
lemma n0 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->ℕ->ℕ->J,ig t l (k+1 - t) v.length v F=F (b4 (pos' t) l v) (c8 (pos' t) v) y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=b4 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->HF:=λ w=>i5 (bq d l o w);have n:v'.Sublist v:=E4
 have a1:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>d8 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=il (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases J6 t with h|h;exact A7 h;exact A5 (by simp[d,pos',h]))
  have c3:v.Pairwise (λ a b=>a.s≠b.s):=E5.1 hs.rep.1;refine⟨x,f,q1,q2,(c3.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;rw[hitHF_mkHF'] at hh;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (ud X hs (n.subset ha) (n.subset hb) hh)
 let o1:=b4 true l v;let vb:=v.filter (a6 o1);let FB:W->BV:=e5 o1;have h0:vb.Sublist v:=E4
 have q7:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>c9 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=yl (N:=NN) hm.1 hm.2;have c3:v.Pairwise (λ a b=>a.s≠b.s):=E5.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(c3.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=h0.subset hw;have hwb:a6 o1 w=true:=(B7.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (p6 X hs hwv hwb)
  · have x2:=h0.subset ha;have y1:=h0.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,x2,rfl⟩) b.s (hs.rep.mem.2 ⟨b,y1,rfl⟩) hab
     (p6 X hs x2 (B7.1 ha).2) (p6 X hs y1 (B7.1 hb).2)
     (iu X hs x2 y1 hc)
 have q8:=g3 X hs hm hk;simp only[g9,bR,gf hs.spok] at q8;have v2:Nat.ble v.length (k+1 - t)=true:=by cases h:Nat.ble v.length (k+1 - t)<;>simp_all
 have v3:Nat.beq (cov (pos' t) l v) l=true:=by rw[v2] at q8;simpa using q8
 have e:∀ F:ℕ->J,qy t l (c8 d v) d (k+1 - t) v.length o v F =
   bif Nat.beq v.length (k+1 - t) then (bif pos' t then (bif (d5 o v 1||r0G l t 4 (ku v)) then false else F 0) else (bif y8 (pos' t) o v [] then false else F 0)) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then j5 o v (c8 d v) F v [] else dx d o v F) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif d5 o v 3 then (bif kg (e6 o v) [] then false else true) else false) else false) then false else
      (bif Nat.ble 4 v.length then (bif rl (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif d5 o v 4 then iq (e6 o v) else false) else false) then false else
      (bif Nat.ble 5 v.length then (bif rn (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif vk (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;unfold qy;simp only[bu hs.spok,bR];dsimp only[d,v',F0];all_goals (cases pos' t<;>cases d5 o v 1<;>try rfl)
 have etst:∀ F:ℕ->ℕ->ℕ->J,ig t l (k+1 - t) v.length v F=qy t l (c8 d v) d (k+1 - t) v.length o v (F o (c8 d v)):=by
  intro F;have hpe:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold ig;dsimp only;rw[bR,v2,A9,hpe]
  cases g2:pos' t
  · dsimp only[d,o,c8];rw[g2];rw[kj hs.spok,show Nat.lor 0 (cov false l v)=cov false l v from Nat.zero_or _];have y2:Nat.beq (cov false l v) l=true:=by rwa[g2] at v3
    rw[y2];rfl
  · dsimp only[d,o,c8];rw[g2];rw[kl hs.spok,show Nat.lor 0 (cov true l v)=cov true l v from Nat.zero_or _];have y2:Nat.beq (cov true l v) l=true:=by rwa[g2] at v3
    rw[y2];rfl
 suffices ∃ y,(∀ F:ℕ->J,qy t l (c8 d v) d (k+1 - t) v.length o v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) by
  obtain⟨y,hy,hk'⟩:=this;exact⟨y,λ F=>(etst F).trans (hy (F o (c8 d v))),hk'⟩
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A6 h1;have hr:=xp X hs hm hk (by omega)
  have hb:pos' t=true->(d5 o v 1||r0G l t 4 (ku v))=false:=λ q4=>by
   have q:d5 o v 1=false:=by rw[v0 hs.spok];exact fu X hs hm hk (by omega) q4
   rw[q,af8 X hs hm hk (by omega) q4];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases q4:pos' t;rfl;rw[hb q4];rfl,A5 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A6 h2
   have a3:∃ y,(∀ F:ℕ->J,dx d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have a4:∀ F:ℕ->J,dx d o v F =
      (bif w9 (v'.map F0) then (bif (pos' t&&d5 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&d5 o v 2) then F 1 else F 0) else F 1) (er (v'.map F0) [])):=by
     intro F;unfold dx;simp only[bu hs.spok,bR];dsimp only[d,v',F0];cases pos' t<;>cases d5 o v 2<;>rfl
    cases q0:w9 (v'.map F0) with
    | true =>
     cases hg:(pos' t&&d5 o v 2) with
     | false=>exact⟨0,λ F=>by rw[a4,q0,hg];rfl,A5 rfl⟩
     | true =>
      obtain⟨q4,x1⟩:pos' t=true∧d5 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[a4,q0,hg];rfl,A7 ⟨rfl,by omega,ax X hs hm (by omega) q4 (k7 hs.spok x1)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=a1
     have c4:v'.Pairwise (λ a b=>d8 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C3 (h (by rwa[p5]))
     have hnd':(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,z0,h9⟩:=kh (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) c4
     cases u4:i9 cs false with
     | true =>
      cases hg:(pos' t&&d5 o v 2) with
      | false=>exact⟨0,λ F=>by rw[a4,q0,h9,u4,hg];rfl,A5 rfl⟩
      | true =>
       obtain⟨q4,x1⟩:pos' t=true∧d5 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[a4,q0,h9,u4,hg];rfl,A7 ⟨rfl,by omega,ax X hs hm (by omega) q4 (k7 hs.spok x1)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[a4,q0,h9,u4];rfl,A7 ⟨rfl,by omega,uk hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,z1,hrws⟩:=z0;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=cc cs ws false wa hcw z1 hrws (by simp) u4;have u2:p∈v:=n.subset (by simpa using hp);have u3:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,u2,rfl⟩,hs.rep.mem.2 ⟨q,u3,rfl⟩,
       λ eq=>hpq (hs.rep.inj u2 u3 eq),λ eq=>hpw (hs.rep.inj u2 hwa eq),
       λ eq=>hqw (hs.rep.inj u3 hwa eq),ud X hs u2 u3 (by rwa[hitHF_mkHF'] at hh)⟩
   cases h8:Nat.beq t 1 with
   | false =>obtain⟨y,f0,hy⟩:=a3;exact⟨y,λ F=>by rw[e,h1,h2,h8];exact f0 F,hy⟩
   | true =>
    have h6:t=1:=A6 h8;have f2:d=true:=by dsimp only[d];rw[h6];rfl
    have h7:o=o1:=by dsimp only[o,o1];rw[f2]
    cases q5:vb with
    | nil =>
     obtain⟨y,f0,hy⟩:=a3;rw[f2] at f0;have hhb2:d5 o v 2=false:=by rw[h7,r3];change decide (2≤ vb.length)=false;rw[q5];rfl
     have u1:∀ F:ℕ->J,p7 o v F=dx true o v F:=λ F=>by
      unfold p7 dx;rw[hhb2]
     have c0:∀ F:ℕ->J,j5 o v (c8 d v) F v []=p7 o v F:=λ F=>by
      rw[h7];have:=u7 o1 v (c8 d v) F v [] (by change q9 (vb.map FB)=false;rw[q5];rfl) (λ_ _=>rfl);change j5 o1 v (c8 d v) F v []=@List.rec _ (λ_=>J) (p7 o1 v F) _ ((vb.map FB).reverse++[]) at this;rw[q5] at this;exact this
     exact⟨y,λ F=>by rw[e,h1,h2,h8];change j5 o v (c8 d v) F v []=_;rw[c0 F,u1 F];exact f0 F,hy⟩
    | cons w0 wr =>
     have hw0:w0∈vb:=by rw[q5];simp
     have a2:w0∈v:=h0.subset hw0;have q6:nv NN m T S w0.s:=p6 X hs a2 (B7.1 hw0).2
     have c2:S.card+1=k':=by
      by_contra hne;have v1:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=q6;have v4:=dn hm.1 hm.2 v1 li lj (hs.rep.mem.2 ⟨w0,a2,rfl⟩) ui uj;rw[pi,pj] at v4;simp at v4
     have z2:dz o v []=false:=by
      rw[h7];have c3:v.Pairwise (λ a b=>a.s≠b.s):=E5.1 hs.rep.1;refine ke (m:=[]) ?_ (by simp);refine c3.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[C7] at hh;subst h6
      exact rc hm.1 hm.2 c2 (hs.rep.mem.2 ⟨w0,a2,rfl⟩) q6
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (qc X hs ha hb hh)
     have w2:rb o v (c8 d v) ((vb.map FB).reverse++[])=false:=by have hm1:Min R m T k' 1 S:=h6 ▸ hm;obtain⟨σ,hsp⟩:=qr (N:=NN) hm1.1 hm1.2 c2 (hs.rep.mem.2 ⟨w0,a2,rfl⟩) q6;unfold rb;rw[z2,Bool.false_or,h7,show c8 d v=x0 v 0 0 0 by rw[f2];rfl];refine qt X hs hsp (λ b hb=>?_);rw[List.append_nil,List.mem_reverse,D6] at hb;obtain⟨x,hx,rfl⟩:=hb;exact⟨x,h0.subset hx,(B7.1 hx).2,rfl⟩
     cases wr with
     | nil =>
      have c0:∀ F:ℕ->J,j5 o v (c8 d v) F v []=@Bool.rec (λ_=>J) (F 0) false (rb o v (c8 d v) ((vb.map FB).reverse++[])):=λ F=>by
       rw[h7];have h:=u7 o1 v (c8 d v) F v [] (by change q9 (vb.map FB)=false;rw[q5];rfl) (λ_ _=>rfl);rw[h];show b1B o1 v (c8 d v) F ((vb.map FB).reverse++[])=_;generalize hL:(vb.map FB).reverse++[]=L;have hL':L=[FB w0]:=by rw[<-hL,q5];rfl
       subst hL';rfl
      exact⟨0,λ F=>by rw[e,h1,h2,h8];change j5 o v (c8 d v) F v []=_;rw[c0 F,w2],A5 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=q7 h6;have hEB:q9 (vb.map FB)=false:=en (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have c0:∀ F:ℕ->J,j5 o v (c8 d v) F v []=@Bool.rec (λ_=>J) (F 1) false (rb o v (c8 d v) ((vb.map FB).reverse++[])):=λ F=>by
       rw[h7];have h:=u7 o1 v (c8 d v) F v [] hEB (λ_ _=>rfl);rw[h];show b1B o1 v (c8 d v) F ((vb.map FB).reverse++[])=_;have a0:2≤ ((vb.map FB).reverse++[]).length:=by simp[q5]
       generalize hL:(vb.map FB).reverse++[]=L at a0⊢
       rcases L with _|⟨b0,_|⟨b1,br⟩⟩
       · simp at a0
       · simp at a0
       · rfl
      have hb2:d5 o v 2=true:=by rw[h7,r3,G2];change 2≤ vb.length;rw[q5];simp
      have h2bp:i0 l (b4 (pos' t) l v) v false=true :=k7 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,h8];change j5 o v (c8 d v) F v []=_;rw[c0 F,w2],
       A7 ⟨rfl,by omega,ax X hs hm (by omega) f2 h2bp⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A6 h3;obtain⟨x,f,q1,q2,q3⟩:=a1;have c1:rl (v'.map F0)=false:=ir (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have hv3r2:(bif Nat.beq t 1 then (bif d5 o v 3 then (bif kg (e6 o v) [] then false else true) else false) else false)=false:=by
     cases h8:Nat.beq t 1 with
     | false=>rfl
     | true =>
      have h6:=A6 h8;have h7:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=q7 h6
      have h9:kg (e6 o v) []=true:=by rw[h7,u8];exact rj (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[h9]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,hv3r2];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[c1],A5 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A6 h4;obtain⟨x,f,q1,q2,q3⟩:=a1;have c1:rn (v'.map F0)=false:=it (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have hv3r3:(bif Nat.beq t 1 then (bif d5 o v 4 then iq (e6 o v) else false) else false)=false:=by
      cases h8:Nat.beq t 1 with
      | false=>rfl
      | true =>
       have h6:=A6 h8;have h7:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=q7 h6
       have hclB:iq (e6 o v)=false:=by rw[h7,u8];exact pf (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[hclB]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,hv3r3];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[c1],A5 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A6 h5;obtain⟨x,f,q1,q2,q3⟩:=a1;have c1:vk (v'.map F0)=false:=rp (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[c1],A5 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A5 rfl⟩
lemma ab0 {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(n:StOk P T l k t z v S)(hl:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[G7];apply A8;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(m0 _ _ _ _).1 (by simpa using hc);rw[c7,d] at hw;simp at hw
  | true =>rw[m0];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact⟨w',hw',by rw[c7,d,f];rfl⟩
 simp only[cv,bR,gf n.spok,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma pg {d':J}{k' t:ℕ}{v:Y W}{S S':I ℕ}{a c:W}(h:t8 v S)(f:∀ w∈v,SpOk l w)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q0:a.s∉S')(q1:c.s∉S') : ek (pos' t) (c8 (pos' t) v) a c=true:=by
 cases b3:pos' t with
 | false=>rfl
 | true =>
  unfold ek c8;simp only[A9,A3,G7]
  have h8:∀ {x y:W},x∈v->y∈v->x.s≠y.s->x.s∉S'->y.s∉S' ->
    Bi R d' x.s y.s S S'->Nat.land (Nat.land x.sp0 (w5 v 0 0 0)) y.spN=0:=by
   intro x y hx hy hxy hnx hny hbi;apply A8;intro i;simp only[F1]
   cases h1:(Nat.land (Nat.land x.sp0 (w5 v 0 0 0)) y.spN).testBit i
   · rfl
   · exfalso;simp only[nl,A1,A3] at h1;obtain⟨⟨b2,a4⟩,hyN⟩:=h1;have h4:=(f9 (f x hx) i).symm.trans b2;have h5:=(g8 (f y hy) i).symm.trans hyN;simp only[A3,B5] at h4 h5;obtain⟨⟨h0,q4⟩,hx2⟩:=h4;obtain⟨⟨_,q6⟩,hy2⟩:=h5;have h9:=ia a4;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i h0;obtain⟨z,hz,a3⟩:=hl.cov m1 m2 t1 t2;have n:a5 NN true z i=true:=m9 _ a3;have q7:=hbi.sub.2.2 hz;simp only[A4] at q7
     rcases q7 with rfl|hzS
     · simp only[a5,A9,a7,q4,hx2,q6,hy2] at n
       cases d'<;>simp at n
     · obtain⟨w,q3,h7⟩:=h.mem.1 hzS;have b0:w≠x:=λ e=>hnx (by rw[<-e,h7];exact hz);have b1:w≠y:=λ e=>hny (by rw[<-e,h7];exact hz);have q5:x≠y:=λ e=>hxy (congrArg W.s e)
       have k:∀ u∈v,u.sp1.testBit i=(l.testBit i&&a5 NN true u.s i):=λ u hu=>by
        change(qv true u).testBit i=_;rw[dw (d:=true) (f u hu),c7]
       have a0:x∈v.filter (λ u=>u.sp1.testBit i):=B7.2 ⟨hx,by rw[k x hx,h0,a5,A9,q4,hx2];rfl⟩;have a1:y∈v.filter (λ u=>u.sp1.testBit i):=B7.2 ⟨hy,by rw[k y hy,h0,a5,A9,q6,hy2];rfl⟩;have q8:w∈v.filter (λ u=>u.sp1.testBit i):=B7.2 ⟨q3,by rw[k w q3,h0,h7,n];rfl⟩;have a2:(v.filter (λ u=>u.sp1.testBit i)).Nodup:=h.nodup.sublist E4
       classical
       have q2:({x,y,w}:I W)⊆(v.filter (λ u=>u.sp1.testBit i)).toFinset:=by
        intro u hu;simp only[A4,Finset.mem_singleton,F7] at hu⊢
        rcases hu with rfl|rfl|rfl;exacts [a0,a1,q8]
       have h3:=G4 q2;rw[J3 a2,h9] at h3;rw[A2 (by simp[q5,C3 b0]),A2 (by simp[C3 b1]),Finset.card_singleton] at h3;omega
  refine⟨h8 ha hc hb.1 q0 q1 hb,?_⟩;have h2:=h8 hc ha (C3 hb.1) q1 q0 hb.symm
  have h6:Nat.land (Nat.land a.spN (w5 v 0 0 0)) c.sp0=Nat.land (Nat.land c.sp0 (w5 v 0 0 0)) a.spN:=by simp only[nl];rw[E7 a.spN,F3,E7 _ c.sp0,<-F3,E7 c.sp0]
  rw[h6];exact h2
lemma r8 {a3:J}{f0:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(g2:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q7:a3=true->f0< (b5 d' a c).s)(hp:y5 a3 f0 d f m g e n z v (z5 d l (b4 d l v) (c8 d v) a) (z5 d l (b4 d l v) (c8 d v) c)=false) : ∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b5 d' a c∨w∈v:=by
 subst hd hn;have c0:=hb.min hl hm.2;have f2:=hl.pos;have a4:=hb.fresh hl hm.2
 have h0:∀ w∈v,w.s≠(b5 d' a c).s:=λ w hw e=>a4 (by
  rw[<-t5,<-e];exact c5 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have q8:(b5 d' a c).s≠0:=λ e=>a4 (by rw[<-t5,e];simp[C]);have a0:(b5 d' a c).s≠m:=λ e=>a4 (by rw[<-t5,e];simp[C]);obtain⟨r0,c2,q5⟩:=cx (b5 d' a c) v h0
 have h9:(r0.map W.s).Nodup:=by refine(c2.map W.s).nodup_iff.2 ?_;simp only[B8,C2,D6,not_exists,not_and];exact⟨λ w hw=>h0 w hw,hs.rep.1⟩
 obtain⟨s1,s2,s3,s4⟩:=qu h0 c2 hs.rep.1 ha hc hb.1;generalize hoa:Nat.beq (x3 (pos' t) d' l (b4 (pos' t) l v) a c) 0=da;generalize hoc:Nat.beq (x3 (pos' t) d' l (b4 (pos' t) l v) c a) 0=dc
 have a1:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (b4 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   x3 (pos' t) d' l (b4 (pos' t) l v) x y=0:=by
  intro x y hu;unfold x3;generalize Nat.land (sp (pos' t) l x.s) (b4 (pos' t) l v)=u at *
  cases d'
  · simp only[B3,nl,nx] at hu⊢
    apply A8;intro i;have:=hu i;rw[B4,A1];cases h1:u.testBit i<;>simp_all
  · simp only[A9,nl,ql] at hu⊢
    apply A8;intro i;have:=hu i;rw[A1,D2];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,a1 λ i hi=>mh X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,a1 λ i hi=>mh X hs.rep hb.symm hl hc h hi];rfl
 have u2:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G4 this;rwa[Finset.card_pair hb.1] at h2
 have u1:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have q6:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (b5 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (b5 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=b5 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(ik X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have b1:∀ {n' z':ℕ} {r:Y W} {mk:(Y W->J)->J},n'=r.length->(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=b5 d' a c∨w∈v) ->
   d7 f g n' mk z'=false->∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b5 d' a c∨w∈v :=
  λ{n' z' r mk} hn' h1 h2 h3 h4=>⟨z',r,hn' ▸ k4 X h1 h2 c0 hk h4,h2,h3⟩
 have h6:(b5 d' a c).s≠a.s:=(h0 a ha).symm;have h7:(b5 d' a c).s≠c.s:=(h0 c hc).symm
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s4;have h5:=s4.len;simp at h5;have h8:=(ik X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have b0:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d' a c).c - a.c) g) g=true:=by simpa using h8 false true (λ_=>rfl) (λ h=>by simp at h)
   have q0:=(m7 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a0 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ_=>rfl) (λ_=>rfl)) q5 (λ h=>by omega) (λ h=>by omega)).2 (by omega)
   exact b1 (by omega) (λ_=>rfl) c3 c4 ((s0 q0).2.2.2 (by omega) b0)
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s2;have h5:=s2.len;simp only[A9,B3] at h5;have h8:=(ik X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have b0:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d' a c).c - a.c) g) g=true:=by simpa using h8 false true (λ_=>rfl) (λ h=>by simp at h)
   have q0:=(m7 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a0 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) q5 (λ h=>by omega) (λ h=>A7 (by rw[hoc];exact fc q2))).2 (by omega)
   have q3:=(s0 q0).2.1 (by rw[hoc];exact fc q2) (by omega) b0;rw[bb c.s h9] at q3;have q4:Nat.pred v.length+1=(r0.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))).length:=by omega
   rw[q4] at q3;exact⟨_,_,q3,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s3;have h5:=s3.len;simp only[A9,B3] at h5;have h8:=(ik X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have q0:=(m7 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a0 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) q5 (λ h=>by omega) (λ h=>A5 (by rw[hoa];exact fa q1))).2 (by omega)
   exact b1 (by omega) (λ h=>bb a.s h9 h) (by simpa using c3) c4 ((s0 q0).2.2.1 (by rw[hoa];exact fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s1;have h5:=s1.len;simp only[B3] at h5;have h8:=(ik X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have a2:=pg X hs.rep hs.spok hb hl ha hc q1 q2;have b3:=m7 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a0 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) q5 (λ h=>⟨by rw[hoa];exact fa q1,by rw[hoc];exact fc q2,a2⟩) (λ h=>A5 (by rw[hoa];exact fa q1))
   have q3:rm a.s c.s r0 (f (Nat.pred v.length) (z+(a.c&&&c.c) - (b5 d' a c).c))=false:=by
    by_cases b2:v.length≤ e
    · exact(s0 (b3.2 b2)).1 (by rw[hoa];exact fa q1) (by rw[hoc];exact fc q2) a2
    · exact b3.1 b2
   rw[ag2 a.s c.s h9] at q3;have q4:Nat.pred v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))).length:=by omega
   rw[q4] at q3;exact⟨_,_,q3,by simpa using c3,c4⟩
end sound
def j8 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩
lemma qj {l m:ℕ}{a:W}(f:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(d:SpOk l a) : SpOk l (j8 l m a):=by
 have ep:(j8 l m a).p=Nat.land (j8 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[d.ep];apply A8;intro i;simp only[nl,nx,B4,A1]
  cases e:l.testBit i;· simp
  · simp[(f i e).1]
 have eq:(j8 l m a).q=Nat.land (Nat.shiftRight (j8 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[d.eq];apply A8;intro i;simp only[nl,nx,ql,B4,A1,D2]
  cases e:l.testBit i;· simp
  · simp[(f i e).2]
 refine⟨ep,eq,vd f d,?_,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[d.es0,d.ep,d.eq];apply A8;intro i;simp only[nl,nx,ql,c7,B4,A1,D2]
 cases l.testBit i
 · simp
 · simp only[F4,H5,a5,B3]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
 change a.sp1=Nat.xor (Nat.xor a.p l) (Nat.xor a.q l);rw[d.es1];apply A8;intro i;simp only[nx,B4]
 cases a.p.testBit i<;>cases a.q.testBit i<;>cases l.testBit i<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ns {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a3:ka=decide (a.s∈S'))(d:bif ka then r.Perm (j8 l m a :: v) else (a :: r).Perm (j8 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h6,q7,hz⟩:=n.bud;have h5:=ap X n.rep n.wok q7 hm (by omega);have b2:=hb.fresh hl hm.2;have a2:a.s^^^m∉S:=λ h=>b2 (c5 _ _ (by simpa using h));have wa:=n.wok a ha;have b1:a.s∈S:=hb.sub.1
 have wo:WOk P (j8 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[w7 (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[w7 (X.hP j hj).1,wa.ca j hj h];simp
 have b0:((j8 l m a :: v).map W.s).Nodup:=by simp only[B8,C2];refine⟨λ hm=>a2 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[j8] using hm
 have h8:∀ x,x∈(j8 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[j8]
 have h4:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A4];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A7 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h
      · have:=f1 h;rw[a3,G2,e2,A4] at this;rw[h];exact this
      · exact A7 h
 have b3:a.s≠a.s^^^m:=λ e=>a2 (e ▸ b1)
 have h9:t8 r S':=by
  cases h0:ka with
  | true =>rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b0;refine⟨hn,J4 λ x=>?_⟩;rw[F7,(d.map W.s).mem_iff,h8,h4];simp
  | false =>
   rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b0;simp only[B8,C2] at hn;refine⟨hn.2,J4 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h8] at hx;simp only[B8,B2] at hx;rw[F7,h4];constructor
   · intro h1
     rcases hx.1 (A7 h1) with e|e
     · exact A5 e
     · exact A7 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A5 e)).resolve_left λ e'=>b3 (e'.symm.trans e)
     · exact(hx.2 (A7 e)).resolve_left λ e'=>by simpa using f1 e'
 have h3:∀ w∈r,w=j8 l m a∨w∈v:=by
  intro w hw
  have:w∈j8 l m a :: v:=by
   cases h0:ka<;>rw[h0] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a1:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (j8 l m a) j=fl a j:=rfl
  cases h0:ka<;>rw[h0] at d
  · have:=k6 d j;simp only[j6,ef] at this;simp;omega
  · have:=k6 d j;simp only[j6,ef] at this;simp;omega
 have q0:∀ w∈r,WOk P w:=λ w hw=>(h3 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q8:∀ w∈r,ed l w.s:=λ w hw=>by
  rcases h3 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B4,B4,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B4,B4,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have h7:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c1:=h5 j hj;have h2:=mf ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine q7 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine q7 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have a4:=ap X h9 q0 h7 (hb.min hl hm.2) hk
 have a0:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3 w hw with rfl|hw;exact qj (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨h9,q0,q8,a0,b',λ j hj=>?_,h7,?_⟩
 · have:=h6 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact bp wa
   have c0:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[m6]
   rw[ea,hz]
   conv_lhs=>rw[bp wa]
   rw[v9,v9]
   · refine k8 λ j hj=>?_;have q1:=h5 j hj;have q2:=a4 j hj;have q3:=mf ha n.rep.1 j;have q4:=h6 j hj;have q5:=a1 j;have q6:=m6 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h5 j hj;have:=c0 j;have:=m6 a j;omega
   · intro j hj;have:=h5 j hj;have:=m6 a j;omega
end sound
lemma ky {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:qk f l m g e n z q v r=false){a:W}(d:a∈r)(k:a.s+1≠q):z4 (j8 l m a) v (λ v => (bif (bif Nat.ble n e then d7 (f (a.s^^^m)) g n (s5 a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then d7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (qk f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>z4 ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (d7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (d7 (f s) g n (s5 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[x4,bR] at h;simp only[B2] at d
  rcases d with rfl|d
  · rw[B6.2 λ h=>k (A6 h),B3] at h
    cases hh:z4 (j8 l m a) v (λ v =>
     (bif (bif Nat.ble n e then d7 (f (a.s^^^m)) g n (s5 a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then d7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif z4 (j8 l m a) v (λ v =>
      (bif (bif Nat.ble n e then d7 (f (a.s^^^m)) g n (s5 a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then d7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) then true
      else qk f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases qk f l m g e n z q v r<;>simp
lemma iv {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,ab l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (m8 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change ab l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma ee {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : ab l v 0 0 k=k (cov false l v) (b4 false l v):=by rw[iv d];simp[no,b4,nq]
lemma ej {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(k:t8 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have z:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[vd z h0,G7];apply A8;intro i;simp only[nl,nx,A1,B4]
 cases d:l.testBit i
 · have n:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(m0 false l i v).1 hc;rw[c7,d] at hw;simp at hw
   simp[n]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,F4];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change a5 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A4] at e
     rcases e with rfl|hwS
     · rw[c7,d,h];rfl
     · obtain⟨w',e,rfl⟩:=k.mem.1 hwS;have t:(cov false l v).testBit i=true:=(m0 false l i v).2 ⟨w',e,by rw[c7,d,h];rfl⟩;rw[t] at hc;simp at hc
   · simp
lemma jj {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(n:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(h:t8 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(z:a.s∉S') : Nat.beq (Nat.land a.sp0 (b4 false l v)) 0=true:=by
 rw[h0.es0,G7];apply A8;intro i;simp only[F1]
 cases hu:(Nat.land (sp false l a.s) (b4 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨t,d,h3⟩:=r6 h ha hu;obtain⟨m1,m2,t1,t2⟩:=n i t;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change a5 NN false w i=true at f;have k:=hb.sub.2 hw;simp only[A4] at k
   rcases k with rfl|hwS
   · simp only[a5,B3,B4,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h3 w hwS (λ e=>z (e ▸ hw))];simp)
lemma jc {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->z4 o u P1=true->z4 o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (z4 o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (z4 o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma ei {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q d t:ℕ}{v r:Y W}(h:ag f l m g e n z q d t v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(h0:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 t) 0=true -> z4 (j8 l m a) v (λ v'=>d7 (f (a.s^^^m)) g n (s5 a.s v') (z - a.c))=false) ∧ (Nat.ble (n+1) e=true -> z4 (j8 l m a) v (λ v'=>d7 (f (a.s^^^m)) g (n+1) (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (ag f l m g e n z q d t v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        z4 ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (d7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (d7 (f s) g n (s5 w.s v') z1) okRm)))))
       (@Bool.rec (λ_=>J) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 t) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[B2] at ha
  rcases ha with rfl|ha
  · have h4:Nat.beq (Nat.succ a.s) q=false:=B6.2 λ e=>hq (A6 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         z4 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (d7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (d7 (f s) g n (s5 a.s v') z1) okRm)))))
        (@Bool.rec (λ_=>J) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases ag f l m g e n z q d t v r<;>simp
    rw[h4] at h1;dsimp only at h1;rw[h0] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;simp only[x4] at h1;by_contra hc
      have k:=jc (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (d7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (d7 (f (a.s^^^m)) g n (s5 a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',A9]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (k.symm.trans h1)
    · intro hkp;have h2:Nat.ble (Nat.succ n) e=true:=hkp;rw[h2] at h1;dsimp only at h1
      have h3:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e)<;>rfl
      rw[h3] at h1;simp only[x4] at h1;by_contra hc
      have k:=jc (P2:=λ v'=>@Bool.rec (λ_=>J)
       (d7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) true
       (@Bool.rec (λ_=>J) false (d7 (f (a.s^^^m)) g n (s5 a.s v') (z - a.c))
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (d7 (f (a.s^^^m)) g n (s5 a.s v') (z - a.c))
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (k.symm.trans h1)
  · refine ih ?_ ha;revert h;cases ag f l m g e n z q d t v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma la {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q5:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h7:a∈rr)(hp:qk f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=j8 l m a∨w∈v:=by
 subst hn;have h3:=hb.min hl hm.2;have q3:=hb.fresh hl hm.2
 have h4:∀ w∈v,w.s≠(j8 l m a).s:=λ w hw e=>q3 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact c5 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,h0,h8⟩:=cx (j8 l m a) v h4;have h:=ky hp h7 hq;rw[h8] at h;have q4:r0.length=v.length+1:=by rw[h0.length_eq];simp
 have q0:(r0.map W.s).Nodup:=by refine(h0.map W.s).nodup_iff.2 ?_;simp only[B8,C2,D6,not_exists,not_and];exact⟨λ w hw=>h4 w hw,hs.rep.1⟩
 have q2:a∈r0:=h0.symm.subset (by simp[ha]);have h2:∀ w∈r0,w=j8 l m a∨w∈v:=λ w hw=>by simpa using h0.subset hw
 by_cases q1:a.s∈S'
 · have d:=ns X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h0;have hc:=d.rep.card;have h5:Nat.ble (v.length+1) e=true:=C4 (by omega);rw[h5] at h
   have h:d7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[A9]
    cases d7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,q4 ▸ k4 X (λ h=>rfl) d h3 hk h,d,h2⟩
 · have h1:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (j8 l m a :: v):=by
    rw[cf];exact(f3 q0 q2).trans h0
   have d:=ns X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h9:=h1.length_eq;simp only[F8] at h9;have h5:Nat.ble v.length e=true:=C4 (by omega);rw[h5] at h
   have h:d7 (f (a.s^^^m)) g v.length (s5 a.s r0) (z - a.c)=false:=by
    revert h;simp only[A9]
    cases d7 (f (a.s^^^m)) g v.length (s5 a.s r0) (z - a.c)<;>simp
   have h6:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
   exact⟨_,_,h6 ▸ k4 X (bb _ q0) d h3 hk h,d,λ w hw=>h2 w (G9 hw)⟩
lemma v7 {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q3:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:dh (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=j8 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,h0⟩:=la X hs hm hk hn q3 hb hl ha hq ha hp;exact⟨z',r,ab0 X d hl hf,d,h0⟩
 | zero =>
  subst hn;change up f l m g e v.length z q v=false at hp;unfold up at hp;rw[ee hs.spok] at hp;have h4:=hb.min hl hm.2;have q5:=hb.fresh hl hm.2
  have h5:∀ w∈v,w.s≠(j8 l m a).s:=λ w hw e=>q5 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact c5 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,h1,h3⟩:=cx (j8 l m a) v h5;have h7:=ej (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨q2,q0⟩:=ei hp ha hq h7;have q6:r0.length=v.length+1:=by rw[h1.length_eq];simp
  have h9:(r0.map W.s).Nodup:=by refine(h1.map W.s).nodup_iff.2 ?_;simp only[B8,C2,D6,not_exists,not_and];exact⟨λ w hw=>h5 w hw,hs.rep.1⟩
  have q4:a∈r0:=h1.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=j8 l m a∨w∈v:=λ w hw=>by simpa using h1.subset hw
  by_cases q1:a.s∈S'
  · have d:=ns X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h1;have hc:=d.rep.card;have h:=q0 (C4 (by omega));rw[h3] at h;exact⟨_,_,q6 ▸ k4 X (λ h=>rfl) d h4 hk h,d,h0⟩
  · have h2:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (j8 l m a :: v):=by
     rw[cf];exact(f3 h9 q4).trans h1
    have d:=ns X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h2;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h8:=h2.length_eq;simp only[F8] at h8;have h:=q2 (C4 (by omega)) (jj (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h3] at h;have h6:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
    exact⟨_,_,h6 ▸ k4 X (bb _ h9) d h4 hk h,d,λ w hw=>h0 w (G9 hw)⟩
end sound
lemma l7 {p:X->J}{d:Y X}(h:s6 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (s6 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[B2] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases s6 p r<;>simp
lemma jq {h:X->X->J}{e:Y X}(d:jp h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (jp h r) true (s6 (h a) r):J)=false at d;rw[bR] at d;rw[D1];constructor
  · apply l7;revert d;cases s6 (h a) r<;>simp
  · apply ih;revert d;cases jp h r<;>simp
lemma bj {x y:ℕ}(h:x≠y):Nat.beq x y=false:=B6.2 λ h'=>h (A6 h')
lemma gr {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(n:(d.map X.s).Nodup)(hp:gp q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(k:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (s6 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   s6 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B8,C2,D6] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[B2] at ha'
   rcases ha' with rfl|ha'
   · rw[v,F6] at hp';exact hp'
   · have t:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[bj t] at hp';exact ih hnd'.2 ha' hp'
 have h2:=l7 (f d n z hp) c hc;beta_reduce at h2;rw[bR,bj k,B3] at h2;exact h2
lemma gw {h:X->X->J}{d:Y X}{q k:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:gu q k h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=k):h a c=false:=by
 have n:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s k)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s k)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B8,C2,D6] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[B2] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,F6] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[bj f] at hp';exact ih hnd'.2 ha' hp'
 have t:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s k)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B8,C2,D6] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s k)=false at hp';simp only[B2] at hc'
   rcases hc' with rfl|hc'
   · rw[v,F6] at hp';exact hp'
   · have f:u.s≠k:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[bj f] at hp';exact ih hnd'.2 hc' hp'
 exact t d z hc (n d z ha hp)
lemma y7 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma gg {e:Y X}{a:X}(d:a∈e)(h:a.r0=false):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) x.r0;simp only[B2] at d
  rcases d with rfl|d
  · rw[h];simp
  · cases x.r0
    · exact C9 _ (ih d)
    · exact ih d
lemma qp {h:X->X->J}{f:Y X}(t:jp h f=false){a c:X}(k:a∈f)(n:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=jq t;have:Std.Symm (λ a c:V_meta_124935__k14.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A5 h).forall k n d
lemma ld {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>J) (ih (a :: zs)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih zs) true (s6 (h a) zs)) true (s6 (h a) r)) a.r0) xs zs=false -> (∀ a∈xs,a.r0=true->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.r0=true∨c.r0=true)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @Bool.rec (λ_=>J) _ _ u.r0=false at hp
  cases hu:u.r0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have f:u.r0≠true:=by rw[hu];simp
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[B2] at ha;rcases ha with rfl|ha;exact absurd ha0 f;exact h1 a ha ha0 c (by simp[hc])
   · simp only[B2] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A7 (h1 c hc (hr.resolve_left f) a (by simp))
     · exact A5 (h1 a ha (hr.resolve_right f) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:s6 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases e:s6 (h u) zs with
    | true=>rw[e] at hp;simp at hp
    | false =>
     rw[e] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[B2] at ha;rcases ha with rfl|ha;exact l7 e c hc;exact h1 a ha ha0 c hc
     · simp only[B2] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A5 (l7 d c hc)
       · exact A7 (l7 d a ha)
       · exact h2 a ha c hc hne hr
lemma gn {h:X->X->J}{d:Y X}(n:dl h d=false){a c:X}(f:a∈d)(k:c∈d)(e:a≠c)(t:a.r0=true∨c.r0=true):h a c=false∨h c a=false :=
 (ld d [] n).2 a f c k e t
def xz (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma ng (d:J)(a c:W):(b5 d a c).r=0:=by cases d<;>rfl
lemma ev (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma mu (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (ev v);simpa using this
lemma cg {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN,w0.sp1⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN,u.sp1⟩ :: frz v) at d;simp only[B2] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma wz (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma xa {v:Y W}{S:I ℕ}(h:t8 v S):t8 (frz v) S:=by refine⟨?_,?_⟩<;>rw[ev];exact h.1;exact h.2
lemma xb {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=cg hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma tu {l:ℕ}{v:Y W}(h:∀ w∈v,ed l w.s):∀ w∈frz v,ed l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=cg hw;exact h w0 d
lemma tv {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=cg hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN,h0.es1⟩
lemma nf {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):m5 v≤ d:=by
 induction v with
 | nil=>simp[m5]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (m5 v) (@Bool.rec (λ_=>ℕ) w.s (m5 v) (Nat.ble w.s (m5 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A6 hr)
   cases Nat.ble w.s (m5 v)<;>simpa using (by omega:_)
lemma jg {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ m5 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (m5 v) (@Bool.rec (λ_=>ℕ) u.s (m5 v) (Nat.ble u.s (m5 v))) (Nat.beq u.r 0);simp only[B2] at d
  rcases d with rfl|d
  · rw[f,F6]
    cases hb:Nat.ble w.s (m5 v)
    · exact le_rfl
    · exact E0 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (m5 v)
      · have:m5 v< u.s:=by by_contra hc;rw[C4 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma qg {v:Y W}(h:∀ w∈v,w.r≠0):m5 v=0 :=
 Nat.eq_zero_of_le_zero (nf λ w hw hr=>absurd hr (h w hw))
lemma zh {R0 R1:ℕ->ℕ}{m T:ℕ}(h3:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a8 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E6,D8,G0] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A7 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>n (A5 (A7 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact n (A5 (A5 h))
  have h1:a8 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A7 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A7 (A5 (A5 hx))
   · simp only[E6,D8,G0] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A7 (A5 (A7 (by simp[hx])))
   · exact A7 (A7 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,v⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h2:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C3 nx,C3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
       exact this
    refine A7 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,v⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[D9,D7 h2]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h4:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A7 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h4,hl⟩
  have v:Al R1 d0 a b:=h3 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E6,D8,G0] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A7 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>n (A5 (A7 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact n (A5 (A5 h))
  have h1:a8 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A7 (by simp))) (A5 (A7 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A7 (A5 (A5 hx))
   · simp only[E6,D8,G0] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A7 (A5 (A7 (by simp[hx])))
   · exact A7 (A7 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A5 (.bi hab v h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h2:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[h0,C3 nx,C3 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
       exact this
    refine A7 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D9,<-ho,D7 h2]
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
 | bi hab _ _ ih=>exact .bi hab (vg _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(n:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A5 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:a8 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A7 (by omega)) (ih (hb.min f h).2)
lemma wy {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){h5 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h5 m T k t S)(hm:a8 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h5< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E6,D8,G0] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A7 (by simp[hx]))
  have h1:a^^^m∉U:=λ h=>n (A5 (A7 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact n (A5 (A5 h))
  have v:a8 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A7 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A7 (A5 (A5 hx))
   · simp only[E6,D8,G0] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A7 (A5 (A7 (by simp[hx])))
   · exact A7 (A7 hx)
  rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h3⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h0:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h1,C3 nx,C3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
       exact this
    refine A7 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h3⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[D9,D7 h0]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h7:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,vg _ _ _⟩
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E6,D8,G0] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A7 (by simp[hx]))
  have h1:op d0 a b∉U:=λ h=>n (A5 (A7 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact n (A5 (A5 h))
  have v:a8 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A7 (by simp))) (A5 (A7 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A7 (A5 (A5 hx))
   · simp only[E6,D8,G0] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A7 (A5 (A7 (by simp[hx])))
   · exact A7 (A7 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h2:h5< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A7 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h2,h7,h.toGt hR⟩
    · have h4:op d x y≠op d0 a b:=by
       intro e;have h9:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h9.fresh hl1.toZ0 (v.mono (x5 G5)) (c5 _ _ (by rw[e];simp))
      rcases lt_or_gt_of_ne h4 with hlt|hgt
      · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
        have h0:o∈V:=by
         have:o∈insert x (insert y V):=by rw[<-e1];simp
         simp at this;rcases this with h|h|h
         · exact absurd h.symm nx
         · exact absurd h.symm ny
         · exact h
        have eU:U=insert x (insert y (V.erase o)):=by
         ext z;by_cases hz:z=o
         · subst hz;simp[h1,C3 nx,C3 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
           exact this
        refine A7 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A7 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D9,<-ho,D7 h0]
          rw[this];exact hl1
      · refine A7 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h2,h7,?_⟩;rw[e1];exact .bi (d:=d) hxy (A7 hgt) (hl1.mono (le_of_lt hgt))
  · have h6:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h3:Al R d0 a b:=h8 _ _ _ h6
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A5 (.bi hab h3 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have h0:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h1,C3 nx,C3 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
         exact this
      refine A7 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A5 h6) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D9,<-ho,D7 h0]
        rw[this];exact hl1
lemma eu {R0 R1:ℕ->ℕ}{m T:ℕ}(h1:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h6:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:a8 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h2,U,rfl,rfl,n⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have h0:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E6,D8,G0] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A5 (A7 (by simp[hx]))
 have h3:op f a b∉U:=λ h=>h0 (A5 (A7 (by simp[h])));have v:R1 (op f a b)=0:=by by_contra h;exact h0 (A5 (A5 h))
 have h4:a8 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A5 (A7 (by simp))) (A5 (A7 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A7 (A5 (A5 hx))
  · simp only[E6,D8,G0] at hx
    rcases hx with rfl|hx
    · exact A5 rfl
    · exact A7 (A5 (A7 (by simp[hx])))
  · exact A7 (A7 hx)
 rcases zh h1 hl h4 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A5 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ v);have ny:y≠o:=λ e=>hy (e ▸ v)
   have h5:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h3,C3 nx,C3 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
      exact this
   refine A7 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h2 n ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D9,<-ho,D7 h5]
     rw[this];exact hl1
lemma x8 {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨h0,V,e1,e2,hal'⟩:=hb;have n:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have v:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[n,C3 nx,C3 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨h0,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A4];grind
 · ext z;simp only[A4];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[D9,D7 v]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨xa d.rep,xb d.wok,tu d.good,tv d.spok,b,h1,h2,?_⟩;rw[h3];exact k8 λ j _=>by rw[wz]
lemma uh (F:ℕ->ℕ->ℕ->ℕ->Y W->J)(l m g k t z n o d:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z n o d v y=false) : v6 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v dl=false ∧ ∀ s,t=s+1->dh (pos' s) l (λ q n1 z v=>ig s l (k - s) n1 v (λ o1 tw1 y => bif v6 (F (k - 2) s) (pos' s) m g (k - 1 - s - y) n1 o1 tw1 z v (gp q) then true else prd s (λ s=>dh (pos' s) l (λ q' n2 z v=>ig s l (k - 1 - s) n2 v (λ o2 tw2' y => v6 (F (k - 3) s) (pos' s) m g (k - 2 - s - y) n2 o2 tw2' z v (gu q q'))) m g (k - 1 - s - y) n1 z (q+1) v))) m g (k - s - y) n z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (prd t (λ s=>(λ v'=>dh (pos s) l (λ q n1 z v=>ig s l (k - s) n1 v (λ o1 tw1 y =>
   (@Bool.rec (λ_=>J) (prd s (λ s=>dh (pos s) l (λ q' n2 z v=>ig s l (k - 1 - s) n2 v (λ o2 tw2' y =>
    v6 (F (k - 3) s) (pos s) m g (k - 2 - s - y) n2 o2 tw2' z v (gu q q')))
    m g (k - 1 - s - y) n1 z (q+1) v)) true
    (v6 (F (k - 2) s) (pos s) m g (k - 1 - s - y) n1 o1 tw1 z v (gp q)):J))) m g (k - s - y) n z 0 v')
   (frz v))) true
   (v6 (F (k - 1) t) (pos t) m g (k - t - y) n o d z v dl):J)=false at h
 simp only[bR,y7] at h
 cases h1:v6 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v dl with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B3] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[prd] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
lemma NK.sizeB {m T k e t:ℕ}{S S1:I ℕ}{d:J}{a b n y:ℕ}(hn:S.card=n)(h:Min R m T (e+1) t S)(z:e+1≤ k)(hb:Bi R d a b S S1)(f:Live R m T e t S1)(v:y=0∨(y=1∧n+t=k∧NK R m T (e+1) t S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min f h.2).size.1
 rcases v with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 e rfl hb f;omega
lemma NK.sizeU {m T k d t:ℕ}{S S1:I ℕ}{a n y:ℕ}(hn:S.card=n)(f:Min R m T (d+1) (t+1) S)(v:d+1≤ k)(hb:Un m a S S1)(e:Live R m T d t S1)(h:y=0∨(y=1∧n+(t+1)=k∧NK R m T (d+1) (t+1) S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min e f.2).size.1
 rcases h with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 d t rfl rfl hb e;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ul {h5:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_124935__k14.X->V_meta_124935__k14.X->J)->Y V_meta_124935__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(h0:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h4:h5< op d' x y)(h6:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (z5 d l (b4 d l v) (c8 d v)) -> h (z5 d l (b4 d l v) (c8 d v) a) (z5 d l (b4 d l v) (c8 d v) c)=false∨h (z5 d l (b4 d l v) (c8 d v) c) (z5 d l (b4 d l v) (c8 d v) a)=false)(hp:fg h5 f d m g e n (b4 d l v) (c8 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[um _ _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h6 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=r8 X hs hm hk hd hn h0 hb hl ha hc (λ_=>by rw[t5];exact h4) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,t5],by rw[e,ng]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=r8 X hs hm hk hd hn h0 hb.symm hl hc ha (λ_=>by rw[t5,f6];exact h4) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,t5,f6],by rw[e,ng]⟩) id⟩
lemma ch {f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_124935__k14.X->V_meta_124935__k14.X->J)->Y V_meta_124935__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(h4:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h5:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (z5 d l (b4 d l v) (c8 d v)) -> h (z5 d l (b4 d l v) (c8 d v) a) (z5 d l (b4 d l v) (c8 d v) c)=false∨h (z5 d l (b4 d l v) (c8 d v) c) (z5 d l (b4 d l v) (c8 d v) a)=false)(hp:v6 f d m g e n (b4 d l v) (c8 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[xi _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h5 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=r8 X hs hm hk hd hn h4 hb hl ha hc (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,t5],by rw[e,ng]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=r8 X hs hm hk hd hn h4 hb.symm hl hc ha (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,t5,f6],by rw[e,ng]⟩) id⟩
lemma ji {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t v.length z v=false->StOk P T l k t z v S->xz R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(a0:xz R v)(hlen:2≤ v.length)(h:mv F l m g k t z v.length (b4 (pos' t) l v) (c8 (pos' t) v) v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=uh F l m g k t z v.length (b4 (pos' t) l v) (c8 (pos' t) v) v y h;have q0:=hs.rep.card
 have q6:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},xz R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->xz R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A5 h
  · exact hv w h
 have q7:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},xz R' v->(∀ w∈r,w=j8 l m a∨w∈v)->xz R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A5 (by rw[h];rfl)
  · exact hv w h
 have q3:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,a4,h0⟩:=ch X hs hm (by omega) rfl rfl (NK.sizeB q0 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine gn hp (C8 ha) (C8 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_124935__k14.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
   · by_contra hc';push Not at hc';obtain⟨_,U,_,_,q8⟩:=hb;have g1:a.r≠0:=λ e=>hc'.1 (by change Nat.beq a.r 0=true;rw[e];rfl);have g2:c.r≠0:=λ e=>hc'.2 (by change Nat.beq c.r 0=true;rw[e];rfl);have h1:a.r=R a.s:=(a0 a ha).resolve_left g1;have h2:c.r=R c.s:=(a0 c hc).resolve_left g2;rw[<-hax,<-hcy] at q8
     exact hR _ _ _ (by rw[<-h1];exact g1) (by rw[<-h2];exact g2) q8) hA
  exact hF hR _ _ _ _ _ hf a4 (q6 a0 h0) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have v1:RR R1:=by
  intro d' x y hx hy q8;have x2:x∈S:=by by_contra h';simp[R1,h'] at hx
  have b0:y∈S:=by by_contra h';simp[R1,h'] at hy
  simp only[Al,R1,if_pos x2,if_pos b0] at q8
  cases d'<;>simp at q8
 have h5:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
 have a1:xz R1 (frz v):=by intro w hw;right;obtain⟨w0,w2,rfl⟩:=cg hw;have x1:w0.s∈S:=hs.rep.mem.2 ⟨w0,w2,rfl⟩;simp[R1,x1]
 rcases kr k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q3 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q1:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q1 hm.2 (c5 _ _ (by simpa using h))
   have v2:a8 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (c5 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A7 (A5 h9)
    · have q5:=hu.sub.2 hx;simp only[A4] at q5
      rcases q5 with rfl|q5
      · exact A5 rfl
      · exact A7 (A5 q5)
    · exact A7 (A7 hx)
   have f0:R1 (a^^^m)=0∨R1 c=0:=A5 (by simp[R1,h4])
   rcases eu h5 f0 hb hl v2 with hl'|⟨k1,d',x,y,S1',hk1,hx,b0,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨c3,U,e1,e2,_⟩:=hb;exact⟨c3,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have a3:=hs.frz;obtain⟨wa,u3,rfl⟩:=a3.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q2⟩:=v7 X (k:=k+1) a3 hm (by omega) (mu v).symm (NK.sizeU q0 hm hk hu q1 hy) hu q1 u3 (by omega) h2;have h6:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q1 hm.2).2⟩;obtain⟨y1,c2,u4⟩:=n0 X n h6 (by omega);have h3:=(c2 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[Bool.not_eq_true] at hf2
     obtain⟨z',r,hf,a4,h0⟩:=ch X n h6 (by omega) rfl rfl (NK.sizeB n.rep.card h6 (by omega) f hl' u4) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (gr (by rw[List.map_map];simpa[Function.comp_def,z5] using n.rep.1) hp (C8 ha) hax (C8 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF v1 _ _ _ _ _ hf a4 (q6 (q7 a1 q2) h0) k0 (by simpa using hk) (f.min hl' h6.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have b3:y∈S:=by by_contra h';simp[R1,h'] at b0
     obtain⟨S',c4,f2⟩:=x8 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ b3)) f hl1';exact q3 (by omega) c4 f2
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q1:=hb.live hl;have a2:=hu'.live q1;have h4:a^^^m∉S:=λ h=>hu.fresh a2 hm.2 (c5 _ _ (by simpa using h));have c1:a'^^^m∉S1:=λ h=>hu'.fresh q1 (hu.min a2 hm.2).2 (c5 _ _ (by simpa using h))
   have c0:a'^^^m∉S:=by
    intro h0
    have u2:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,v4⟩:=hu;rw[eS,A4] at h0
    rcases h0 with h1|h1
    · exact u2 h1
    · exact c1 (by rw[v4];simp[h1])
   have v3:a8 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (c5 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A4] at h1
       rcases h1 with rfl|h1
       · exact A5 rfl
       · exact A7 (c5 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A7 (A7 (A5 h9))
    · have h8:=hu'.sub.2 hx;simp only[A4] at h8
      rcases h8 with rfl|h8
      · exact A5 rfl
      · have h7:=hu.sub.2 h8;simp only[A4] at h7
        rcases h7 with rfl|h7
        · exact A7 (A5 rfl)
        · exact A7 (A7 (A5 h7))
    · exact A7 (A7 (A7 hx))
   have f0:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A5 (by simp[R1,h4])
   rcases eu h5 f0 hb hl v3 with hl'|⟨k1,d',x,y,S2',hk1,hx,b0,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨c3,U,e1,e2,_⟩:=hb;exact⟨c3,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have a3:=hs.frz;obtain⟨wa,u3,rfl⟩:=a3.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q2⟩:=v7 X (k:=k+2) a3 hm (by omega) (mu v).symm (NK.sizeU q0 hm hk hu a2 hy) hu a2 u3 (by omega) h2;have h6:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min a2 hm.2).2⟩;obtain⟨y1,c2,u4⟩:=n0 X n h6 (by omega);have h3:=(c2 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b1,q4,u1⟩:=v7 X (k:=k+1) n h6 (by omega) rfl (NK.sizeU n.rep.card h6 (by omega) hu' (f.live hl') u4) hu' (f.live hl') hwa' (by omega) h3;have b2:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') h6.2).2⟩;obtain⟨y2,w1,z0⟩:=n0 X q4 b2 (by omega);have b1:=(w1 _).symm.trans b1;beta_reduce at b1
     obtain⟨z',r,hf,a4,h0⟩:=ch X q4 b2 (by omega) rfl rfl (NK.sizeB q4.rep.card b2 (by omega) f hl' z0) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (gw (by rw[List.map_map];simpa[Function.comp_def,z5] using q4.rep.1) hp (C8 ha) hax (C8 hc) hcy)) b1
     exact hF v1 _ _ _ _ _ hf a4 (q6 (q7 (q7 a1 q2) u1) h0) k0 (by simpa using hk) (f.min hl' b2.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have b3:y∈S:=by by_contra h';simp[R1,h'] at b0
     obtain⟨S1',hb1',hl1'⟩:=x8 hu' c1 (λ e=>c0 (e ▸ h9)) (λ e=>c0 (e ▸ b3)) hb2 hl2';obtain⟨S',c4,f2⟩:=x8 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ b3)) hb1' hl1';exact q3 (by omega) c4 f2
theorem kw : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),eh l m g fuel k t v.length z v=false->StOk P T l k t z v S->xz R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change g9 (pos t) l (k+1 - t) v.length v=false at h;rw[y7,g3 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@Bool.rec (λ_=>J) (ig t l (k+1 - t) v.length v (λ o tw2 y=>mv (eh l m g fuel) l m g k t z v.length o tw2 v y)) (g9 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h;rw[bR,y7] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0,A9,g3 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[C4 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=n0 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact ji X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>vg d a b) (hl.rel λ d a b _=>vg d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>vg d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma fj {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (m5 v) m T n t S->a8 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(h6:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (m5 v) m T n t S)(h0:a8 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (eh l m g K) l m g k t z v.length (b4 (pos' t) l v) (c8 (pos' t) v) v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->m5 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t r.length z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h7:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (x5 G5)⟩
 rcases wy hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact ji X hR (λ hR'=>kw X K hR') hs (λ w hw=>A7 (h3 w hw)) h6 h2 n hk ⟨hlR,h7.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A4] at e
    rcases e with rfl|e
    · exact A5 (A5 hne)
    · exact A5 (A7 e)
   have h5:m5 r≤ op d a b:=nf λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ m5 v:=jg hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A5 (A7 hb.sub.1)) (A5 (A7 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A7 (A5 (A5 hx))
     · have e:=hb.sub.2.2 hx;simp only[A4] at e
       rcases e with rfl|e
       · exact A5 rfl
       · exact A7 (A5 (A7 e))
     · exact A7 (A7 hx)
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem jf {R:ℕ->ℕ}(hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), e7 l m g K fuel k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (m5 v) m T k' t S->a8 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change g9 (pos t) l (k+1 - t) v.length v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (x5 G5)⟩;rw[y7,g3 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (ig t l (k+1 - t) v.length v (λ o tw2 y=>@Bool.rec (λ_=>J) (mv (eh l m g K) l m g k t z v.length o tw2 v y) true
    (fg (m5 v) (e7 l m g K fuel (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v lf))) (g9 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h
  rw[bR,y7] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (x5 G5)⟩;rw[h0,A9,g3 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h1:2≤ v.length:=by by_contra hc;rw[C4 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (x5 G5)⟩;obtain⟨y,h3,h2⟩:=n0 X hs f hk;have hy:=(h3 _).symm.trans h;beta_reduce at hy;obtain⟨h7,h8⟩:=or_false' X hy;refine fj X hR h4 ih hs hcod h1 hk hl hmW h2 h8 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact ul X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h2) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h5:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h6:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact qp hp (gg (C8 hwa) (bj h5)) (gg (C8 hwc) (bj h6)) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_124935__k14.X.s e))) h7
end sound
def rawP : List ℕ:=[0xfffdfffbfff00038001c000e000700038001c000e000700038001c000e000700038001c0000000000038007000e001c0038007000e001c0038007000e001c0038007000e001c00000000000000000000000000000000000000000000003fffdfffeffff00000003f,0x7ffefffdfffbfff7ffe00000000000007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e00000000000040008001000200040008001000200040008001000200040008001000200000000000000000000000000000000000000000007fff8000000000000000000fc0,0xfffdfffbfff000000000000000000000000000000038001c000e000700038001c000e000700038001c000e000700038001c00000000000038007000e001c0038007000e001c0038007000e001c0038007000e001c0000000000000000000000000000003fffdfffeffff0000000000000000000003f000,0x1fffbfff7ffe000000000000000000000000000000000000000001c000e000700038001c000e000700038001c000e000700038001c000e0000000000001c0038007000e001c0038007000e001c0038007000e001c0038007000e0000000000000000001fffeffff7fff800000000000000000000000000000000fc0000,0x3f000000,0x7ffefffc00000000000000000000000000000000000000000000000000006000300018000c0006000300018000c0006000300018000c000600030000000000001e003c007800f001e003c007800f001e003c007800f001e003c007800f001fffeffff7fffbfffc000000000000000000000000000000000000000000fc0000000,0x7ffe00000003fff0000000000000007ffe000000000000484024201210090804840242012100908048402420121009080484024200000000002008401080210042008401080210042008401080210042008401080210040000000000003fffc00000000000000000000000000000000000000ffff041041041,0x1fff8000000000000003fff000000000003fff010880844042202110108808440422021101088084404220211010880844000000000440088011002200440088011002200440088011002200440088011002200000000007fff80000000000007fff800000000000000000000000000000082082082,0x1fff800000000001fff80000011000880044002200110008800440022001100088004400220011000880000000008881110222044408881110222044408881110222044408881110222044400000ffff0000000000000ffff0000000000000ffff00000000000000000104104104,0x3fff0000000000000000000fffc00000000000fffc0000000082204110208810440822041102088104408220411020881044082204110000000001010202040408081010202040408081010202040408081010202040408081fffe000000000000000000000000000001fffe000000000000000000000208208208,0xfffc0000000000000000000000000000000000000000000000000000200010000800040002000100008000400020001000080004000200010000000000000125024a04940928125024a04940928125024a04940928125024a0494092800000000000000001fffe000000003fffc000000007fff80001fffe0000410410410,0x7ffe0001fff80000000fffc00000007ffe000000000000000000000000005240292014900a4805240292014900a4805240292014900a48052402920000000000000200040008001000200040008001000200040008001000200040008001000000000000000000000000000000000000000000000003fffc00000000820820820]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def ak (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def xn : List ℕ:=ak six
def FPM : ℕ:=2 ^ 36 - 1
def aa1 : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x1fffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff3d059c431
def KL : List ℕ:=[0x38007000e001c0038007000e001c0038007000e001c003bfff7ffefffc000e000700038001c000e000700038001c000e00070003bfffdfffeffff00000003f,0x4000800100020004000800100021fffbfff7ffefffdfff80080010002001f000f8007c003e001f000f8007c003e001f000f87fff803e001f000f8000000fc0,0x38007000e001c00383fff7ffefffc038007000e001c0038007000e001c00e000700038001c000e00070003803fffdfffeffff038001c000e00070000003f000,0x1c003807ffefffdfff838007000e001c0038007000e001c0038007000e00700038001c000e001fffeffff7fff8e000700038001c000e00070003800000fc0000,0x3f000000,0x1fffbfff7800f001e003c007800f001e003c007800f001e003c007800f001fffeffff7fffbfffd8000c0006000300018000c0006000300018000c000fc0000000,0x200840108021005fff84010802fffc200840108021005fff8401080210041210090804843fffc12100908048402420121009080484024201210ffff041041041,0x44008801100220044008807ffe220044008801100fffc44008801100fffc042202117fff80844042202117fff808440422021101088084404220211082082082,0x88811102220444088811102220444088811107ffe444088811107ffe44400044ffff0011000880044ffff0011000880044ffff00110008800440022104104104,0x101020204040fffd0102020404080810103fff404080810103fff40408081fffe104408220411020881044082204111fffe104408220411020881044208208208,0x1253fff04940928125024a04940928125024a04940928125024a0494092880004000200010001fffe400020003fffc800040007fff90001fffe4000410410410,0x1fff80047ffe00100023fff00080011fff8004000800100020004000800114900a4805240292014900a4805240292014900a48052403fffd4900a480820820820]
def ai2 : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>Nat.lor (@Bool.rec (λ_=>ℕ) 0 k (Nat.beq (Nat.land Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=ai2 KL Z
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) aa1)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) aa1)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa0 : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa5 : TG< 2 ^ NN:=by decide +kernel
lemma fd (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A1,A3] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) aa0;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,B9,Nat.shiftLeft_eq,C6];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A1,hT,m1];rfl
 · simp only[tz,nl,A1];rw[K4 (lt_of_lt_of_le aa5 (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def ck (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uw : xn.all (λ w=>jw.all (ck w 0)&&jx.all (ck w NN))=true:=by decide +kernel
lemma du {w o:ℕ}{s:ℕ × ℕ}(h:ck w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[H6,D2,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[ck,C6,G7] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma re {w:ℕ}(d:w∈xn)(Z:ℕ):ed (lz Z) (w&&&mz Z):=by
 have h:=E3.1 uw w d;simp only[A3,E3] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=du (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A1,A1,this,(fd Z i h1).1.1,(fd Z j h2).1.1]
 · have:=du (h.2 s hs) a1 a2 a3 a4;rw[A1,A1,this,(fd Z i h1).1.2.1,(fd Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma ni (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma yc (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[ni,ih,pk,pk,F8,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma uu {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[ni,H2 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases J6 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K4 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[F8,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma nj {L:Y ℕ}(h:∀ d∈L,d≤ 1):cz L.length (pL L):=λ i hi=>by
 have:=(uu h i).1 hi;exact⟨this.1,this.2.1⟩
def bk (b:Bool):ℕ:=bif b then 1 else 0
def xg (l:ℕ)(P:List ℕ)(s:ℕ):W:=xh l s (pL (P.map λ n=>bk (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bk (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>bk (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bk (Nat.beq (Nat.land s n) n)))) 3
lemma ug (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (xg l P s):=qi l _ _ _ _ _
lemma zp (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (xg l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>bk (f n)),d≤ 1:=by intro f d hd;simp only[D6] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[bk]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>bk (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((uu (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[bk,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=nj (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G3] at this
 · have:=nj (e λ n=>Nat.beq (Nat.land s n) n);rwa[G3] at this
 · exact A6 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A6 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def bz (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def ie (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (bz (xg l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r)) v
def an (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def ls (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=733
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def y6 (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (s6 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def xx (l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ig t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (eh l m g K) l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (v6 (e7 l m g K K (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>y6 H h (fs xs))))) true (Nat.ble n 1)
def ty (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
end
lemma ts (v:Y W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r))=_;simp only[x4];rw[ih]
lemma fv {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->an d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have t:=List.sublist_nil.1 hr;subst t
  have k:Nat.beq c l=true:=by
   rw[G7];apply A8;intro i
   cases e:l.testBit i with
   | false =>
    cases n:c.testBit i with
    | false=>rfl
    | true=>rw[hcl i n] at e;simp at e
   | true =>
    rcases hcov i e with h1|h1
    · exact h1
    · simp[cov] at h1
  change(@Bool.rec (λ_=>J) false (h []) (Nat.beq c l):J)=false at hh;rw[k] at hh;exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (an d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>an d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,x4] at hh
  cases h1:an d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B3] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(m0 _ _ _ _).1 hi;rw[c7,A3] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[G7];apply A8;intro i;rw[no,B9]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[C7,C6] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(m0 _ _ _ _).1 h;rw[(m0 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,A9] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,B9,C6] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[c7,A3] at h;exact h.1
    · intro i hi;rw[no,B9,C6]
      rcases hcov i hi with h|h
      · exact A5 (A5 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,B9,C6] at h
        rcases h with h|h
        · exact A5 (A7 h)
        · exact A7 h
lemma nw (o w:W)(t:Y W):bz o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: bz o t:=by
 change @Bool.rec (λ_=>Y W) (w :: bz o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma nz {o:W}{v:Y W}(f:Srt v):Srt (bz o v)∧(∀ w∈bz o v,w=o∨w∈v) ∧ (∃ w∈bz o v,w.s=o.s)∧∀ w∈v,w∈bz o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[bz],⟨o,by simp[bz],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=D1.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[nw]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have k:=E0 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨f,λ w hw=>A7 hw,⟨x,by simp,(A6 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have n:o.s≠x.s:=λ e=>by rw[e,F6] at h2;simp at h2
    refine⟨D1.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[B2] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[C4 (by omega)] at h1;simp at h1
   refine⟨D1.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B3,B2] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B3,B2] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A7 (i4 w hw)
lemma rh (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (ie l P m L)∧(∀ w∈ie l P m L,∃ x∈L,w=xg l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈ie l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[ie],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:ie l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then ie l P m L else bif Nat.beq (Nat.land y m) m then ie l P m L else bz (xg l P (Nat.land y m)) (ie l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (bz (xg l P (Nat.land y m)) (ie l P m L)) (ie l P m L) (Nat.beq (Nat.land y m) m)) (ie l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈ie l P m L,∃ x∈y :: L,w=xg l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[B2] at hx
   rcases hx with rfl|hx
   · exact absurd (A6 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[B2] at hx
    rcases hx with rfl|hx
    · exact absurd (A6 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=nz (o:=xg l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[B2] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma gm {H:ℕ}{h:X->X->J}{e:Y X}(d:y6 H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (y6 H h r) true
   (s6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[D1];constructor
  · intro b hbm hi
    have h1:s6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases s6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=l7 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,A9] at h2
  · apply ih;revert d;cases y6 H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma zk (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈ak E,x=w&&&mz Z}
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d H8)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
lemma ib {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,F3];rw[E7 (mz Z),h]
lemma xv {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):ls v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[ls,pk,cnt]
 | cons w v ih =>change w.c+ls v=_;rw[ih λ x hx=>d x (by simp[hx]),bp (d w (by simp)),lm];exact k8 λ j _=>by rw[j6]
lemma ai3 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[yc,PZ,G3,G3];refine k8 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
lemma xc {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):ty p v=true:=by
 unfold ty;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[B2] at hw
     rcases hw with rfl|hw
     · rw[F6];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
def WZB (B:List ℕ)(Z:ℕ):Set ℕ:={x|∃ w∈B,x=w&&&mz Z}
def ImpB2 (B:List ℕ)(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZB B Z))
lemma ImpB2.mono {B:Y ℕ}{Z L u t:ℕ}(h:ImpB2 B u Z L)(d:t≤ u):ImpB2 B t Z L:=
 λ q hq hs=>h q hq (hs.mono le_rfl d H8)
lemma ImpB2.subB {B1 B2:Y ℕ}{u Z L:ℕ}(hs:∀ w∈B1,w∈B2)(h:ImpB2 B2 u Z L):ImpB2 B1 u Z L:=
 λ q hq hsol=>h q hq (hsol.mono le_rfl le_rfl (x5 (λ _ ⟨w,hw,e⟩=>⟨w,hs w hw,e⟩)))
lemma WZB_rawP (Z:ℕ):WZB rawP Z=WZ [] Z:=by
 ext x;simp[WZB,WZ,ak]
lemma ImpB2_rawP {u Z L:ℕ}:ImpB2 rawP u Z L ↔ ImpB [] u Z L:=by
 simp[ImpB2,ImpB,WZB_rawP]
def rawSel (I:List ℕ):List ℕ:=I.map (λ i=>rawP.getD i 0)
lemma rawSel_sub {I:Y ℕ}(h:I.all (λ i=>Nat.ble i 11)=true):∀ w∈rawSel I,w∈rawP:=by
 intro w hw;simp only[rawSel,D6] at hw;obtain⟨i,hi,rfl⟩:=hw
 have hle:i≤ 11:=E0 (E3.1 h i hi)
 have hlen:i< rawP.length:=by have : rawP.length=12:=(by decide); omega
 rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen];simp
lemma rawSel_all : rawSel [0,1,2,3,4,5,6,7,8,9,10,11]=rawP:=by decide +kernel
def dropW (B:List ℕ)(w:ℕ):List ℕ:=B.filter (λ y=>!Nat.beq y w)
lemma dropW_sub {B:Y ℕ}{w:ℕ}:∀ y∈dropW B w,y∈B:=λ y hy=>(B7.1 hy).1
lemma dropW_mem {B:Y ℕ}{w y:ℕ}(hy:y∈B)(hne:y≠w):y∈dropW B w:=by
 rw[dropW,B7];refine⟨hy,?_⟩
 cases h:Nat.beq y w with
 | false=>rfl
 | true=>exact absurd (A6 h) hne
noncomputable section
def tyR (R:List ℕ)(v:List W):Bool:=R.all (λ p=>ty p v)
def veB (l m g B K t:ℕ)(R:List ℕ)(H ph:ℕ)(v:List W):Bool:=
 @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (d7 (λ n z r=>xx l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (ls v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (xe v)) (tyR R v)
end
noncomputable def chkB (B R:List ℕ)(Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool:=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ Bv => frc (ie l P m B) (λ v=>st l λ l=>st m λ m=>st g λ g=>st Bv λ Bv => an (pos t) l v 0 (λ r=>veB l m g Bv K t R H ph r))) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma aa2B {B:Y ℕ}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZB B Z):Im (mz Z') S⊆WZB B Z':=by
 rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[F3];rw[E7 (mz Z),h]⟩
open Classical in
noncomputable def RZB (B:List ℕ)(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZB B Z then 3 else 0
lemma ykB (B:Y ℕ)(Z:ℕ):{x|RZB B Z x≠0}=WZB B Z:=by ext x;simp only[RZB,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma ag4B (B:Y ℕ)(Z:ℕ):RR (RZB B Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZB B Z x≠0->RZB B Z x=3:=by
  intro x hx;unfold RZB at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h;cases d<;>simp at h
lemma aa3B (B:Y ℕ)(Z:ℕ):∀ d a b,(RZB B Z a=0∨RZB B Z b=0)->Al (RZB B Z) d a b:=by
 intro d a b h;unfold Al;rcases h with h|h<;>rw[h]<;>simp
lemma xcR {R:Y ℕ}{v:Y W}(h:∀ p∈R,p=0∨∃ w∈v,w.s=p):tyR R v=true:=
 E3.2 λ p hp=>xc (h p hp)
theorem imp_of_live_B_case {B R:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}{M:Y (ℕ × ℕ)}
 (hSub:∀ w∈B,w∈rawP)(hReq:∀ p∈R,p=0∨p∈S)(hp:pOk Z Q=true)(hL:L≤ 15)
 (hI:∀ e∈Q,ImpB2 B t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZB B Z))
 (hl:Live Z0 (mz Z) (tz Z) k t S)(b0:a8 (mz Z) (tz Z) k t (C (mz Z) (WZB B Z)))
 (q4:∀ p∈M,chkB B R Q Z (L - 1) t p.1 p.2=false)
 (hcase:(∃ p0∈M,p0.2=1∧Live (RZB B Z) (mz Z) (tz Z) k t S)∨
  (∃ p∈M,∃ k0 d a b S1,k=k0+1∧RZB B Z a≠0∧RZB B Z b≠0∧hb p.1 (a+b)=true∧Bi Z0 d a b S S1∧LiveGt (RZB B Z) (op d a b) (mz Z) (tz Z) k0 t S1)):False:=by
 simp only[pOk,A3,B5,E3] at hp;obtain⟨⟨c4,f0⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F6] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F3,J2]
 classical
 have b2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZB B Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A7 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b0.mono b2⟩
 have c1:∀ x∈S,x&&&mz Z=x:=by
  intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[F3,J2]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb c4) (nb f0) c1
 have h9:(S:Set ℕ)⊆WZB B Z:=by
  intro x hx;rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h5:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A6 a,nb b,nb c⟩
 have a4:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[ib h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (x5 (aa2B h3 h9)))
 have u2:=hm.size.2
 obtain⟨a1,a2,a3⟩:=rh (lz Z) (PZ Q) (mz Z) B;set v:=(ie (lz Z) (PZ Q) (mz Z) B).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (ie (lz Z) (PZ Q) (mz Z) B):=E4
 have c3:(v.map W.s).Nodup:=by rw[List.Nodup,E5];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:t8 v S:=by
  refine⟨c3,J4 λ x=>?_⟩;rw[F7,D6];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,B7] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h9 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,B7];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact zp _ _ _
 have q6:∀ w∈v,w.r=RZB B Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZB B Z:=⟨x,hx,rfl⟩;change 3=RZB B Z (x&&&mz Z);rw[RZB,if_pos this]
 have q0:∀ w∈v,ed (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact re (by simp[xn,ak,hSub x hx]) Z
 have h7:(PZ Q).length=Q.length:=by simp[PZ]
 have h6:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h7] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>fd Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h6 j hj;have h3:=h5 _ e2;rw[e1,ib h3.1];exact h3
  · rw[yc,G3,h7];refine k8 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q5:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h6 j hj;have g2:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact a4 _ e2 q (by omega)
 have a0:=ap X h4 h8 q5 hm (by omega)
 have b1:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - ls v) v S:=by
  have q2:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact ug _ _ _
  refine⟨h4,h8,q0,q2,_,λ j _=>by omega,q5,?_⟩;rw[xv h8,ai3,v9];intro j hj;have:=a0 j hj;omega
 have q7:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m0];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=fd Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[c7,hli,y7,hs];rfl⟩
 have u1:=hm.size.1;have c2:=h4.card
 have q3:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=C4 (by change v.length≤ L - 1+1 - t;omega)
 have q8:tyR R v=true:=xcR (λ p hp=>(hReq p hp).imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,xx (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t v.length (pL (Q.map λ e=>16+(L - 1 - e.2)) - ls v) v=false:=by
  intro p hpM;have h2:=q4 p hpM;simp only[chkB,ts,x4] at h2;have h3:=fv (by simp) h2 v d q7;simp only[veB,xf,q8,q3] at h3
  exact k4 X (f:=λ n z r=>xx (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t n z r) (λ h=>rfl) b1 hm (by omega) h3
 have un:∀ p∈M,2≤ v.length∧ig t (lz Z) (L - 1+1 - t) v.length v (λ o tw2 y =>
  @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (eh (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1)) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - ls v) v.length o tw2 v y) (Nat.beq p.2 1)) true
  (v6 (e7 (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) (L - 1) (L - 1 - 1) t) (pos' t) (mz Z) (pL (Q.map λ_=>16)) (L - 1 - t - y) v.length o tw2 (pL (Q.map λ e=>16+(L - 1 - e.2)) - ls v) v (λ h xs=>y6 p.1 h (fs xs))))=false:=by
  intro p hpM;have h:=all p hpM
  change(@Bool.rec (λ_=>J) (ig t (lz Z) (Nat.sub (Nat.succ (L - 1)) t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (eh (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1)) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - ls v) v.length o tw2 v y) (Nat.beq p.2 1)) true
   (v6 (e7 (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) (L - 1) (Nat.sub (L - 1) 1) t) (pos t) (mz Z) (pL (Q.map λ_=>16)) (Nat.sub (Nat.sub (L - 1) t) y) v.length o tw2 (pL (Q.map λ e=>16+(L - 1 - e.2)) - ls v) v (λ h xs=>y6 p.1 h (fs xs))))) true (Nat.ble v.length 1):J)=false at h
  rw[bR,y7] at h
  cases h0':Nat.ble v.length 1 with
  | true=>rw[h0'] at h;simp at h
  | false=>rw[h0',Bool.cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[C4 (by omega)] at h0';simp at h0'
 obtain⟨y,q1',h9'⟩:=n0 X b1 hm (by omega)
 have q0':=λ p hpM=>(q1' _).symm.trans (un p hpM).2
 have h6':a8 (mz Z) (tz Z) k t (C (mz Z) ({x|RZB B Z x≠0}∪(S:Set ℕ))):=by
  intro q u hu hq hqt hs;rw[ykB] at hs;refine b0 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
  · exact A5 hx
  · exact A5 (h9 hx)
  · exact A7 hx
 rcases hcase with ⟨p0,hp0,hp01,hlR⟩|⟨p,hpM,k0,d',a,b,S1,rfl,ha,hb',hhb,hbi,hl1⟩
 · have hmv:=(or_false' X (q0' p0 hp0)).2;rw[bR,hp01] at hmv;simp only[F6,Bool.cond_true] at hmv
   exact ji X (ag4B B Z) (λ hR'=>kw X (L - 1) hR') b1 (λ w hw=>A7 (q6 w hw)) (un p0 hp0).1 hmv k (by omega) ⟨hlR,hm.2⟩ (h9'.imp id λ⟨x1,x2,x3⟩=>⟨x1,x2,x3.toR⟩)
 · generalize hK:L - 1=K at b1 q0' h9'
   obtain⟨k',rfl⟩:∃ j,K=j+1:=⟨K - 1,by omega⟩
   have hv0:m5 v=0:=qg λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[xg,xh]
   have hq0p:=(or_false' X (q0' p hpM)).1;rw[Nat.add_sub_cancel] at hq0p
   obtain⟨z',r,hf,q0r,h4r⟩:=ch X b1 hm (by omega) rfl rfl (NK.sizeB h4.card hm (by omega) hbi hl1.toZ0 h9') hbi hl1.toZ0 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q3':wa.r≠0:=by rw[q6 wa hwa,hax];exact ha
    have q4':wc.r≠0:=by rw[q6 wc hwc,hcy];exact hb'
    have q7':=gm hp
    have:Std.Symm (λ u w:V_meta_124935__k14.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)):=⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q7'.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A5 (h e)).forall (gg (C8 hwa) (bj q3')) (gg (C8 hwc) (bj q4'))
     (λ e=>hbi.1 (by rw[←hax,←hcy];exact congrArg V_meta_124935__k14.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact hhb)) hq0p
   have h9R:RZB B Z (op d' a b)=0:=by
    by_contra hne;refine h6' k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have e:=hbi.sub.2.2 hx;simp only[A4] at e;rcases e with rfl|e
    · exact A5 (A5 hne)
    · exact A5 (A7 e)
   have h5r:m5 r≤ op d' a b:=nf λ w hw hr0=>by
    rcases h4r w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4'':w.s≤ m5 v:=jg hwv hr0;omega
   refine jf X (ag4B B Z) (aa3B B Z) (K:=k'+1) (k'+1) k' t z' r S1 hf q0r ?_ k0 (by omega) (hl1.mono h5r) ?_
   · intro w hw;rcases h4r w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9R]
     · exact q6 w h
   · intro q u hu' hq hqt hs';refine h6' (q+1) u hu' (by omega) (by omega) (.bi (d:=d') (a:=a) (b:=b) (A5 (A7 hbi.sub.1)) (A5 (A7 hbi.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     · exact A7 (A5 (A5 hx))
     · have e:=hbi.sub.2.2 hx;simp only[A4] at e;rcases e with rfl|e
       · exact A5 rfl
       · exact A7 (A5 (A7 e))
     · exact A7 (A7 hx)
theorem imp_of_live_B {B R:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}
 (hSub:∀ w∈B,w∈rawP)(hReq:∀ p∈R,p=0∨p∈S)(z:pOk Z Q=true)(n:L≤ 15)
 (hI:∀ e∈Q,ImpB2 B t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZB B Z))
 (hl:Live Z0 (mz Z) (tz Z) k t S)(b0:a8 (mz Z) (tz Z) k t (C (mz Z) (WZB B Z)))
 (hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chkB B R Q Z (L - 1) t p.1 p.2=false):False:=by
 have hp:=z;simp only[pOk,A3,B5,E3] at hp;obtain⟨⟨c4,f0⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F6] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F3,J2]
 classical
 have b2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZB B Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A7 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b0.mono b2⟩
 have c1:∀ x∈S,x&&&mz Z=x:=by
  intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[F3,J2]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb c4) (nb f0) c1
 have h9:(S:Set ℕ)⊆WZB B Z:=by
  intro x hx;rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 rcases hb with ⟨e,he,a0⟩|⟨M,c0,q4⟩
 · obtain⟨⟨h3',hnt0⟩,hnt1⟩:=hp2 e he;have h3:mz e.1&&&mz Z=mz e.1:=A6 h3'
   obtain⟨q',g2,hs'⟩:=hm.const h3 (by rw[ib h3];exact nb hnt0) (by rw[ib h3];exact nb hnt1)
   rw[ib h3] at hs';exact hI e he q' (by omega) (hs'.mono le_rfl le_rfl (x5 (aa2B h3 h9)))
 · simp only[mFull,A3,E3,K5,K2,G7] at c0;obtain⟨q2,p0,hp0,hp01⟩:=c0
   have h6:a8 (mz Z) (tz Z) k t (C (mz Z) ({x|RZB B Z x≠0}∪(S:Set ℕ))):=by
    intro q u hu hq hqt hs;rw[ykB] at hs;refine b0 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
    · exact A5 hx
    · exact A5 (h9 hx)
    · exact A7 hx
   rcases wy (ag4B B Z) (aa3B B Z) (hl.toGt0 hm.2) h6 with hLR|⟨k0,d',a,b,S1,rfl,ha,hb',_,hbi,hl1⟩
   · exact imp_of_live_B_case hSub hReq z n hI hk hS hl b0 q4 (A5 ⟨p0,hp0,hp01,hLR⟩)
   · obtain⟨p,hpM,hhb⟩:=q2 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[←zk] at hhb
     exact imp_of_live_B_case hSub hReq z n hI hk hS hl b0 q4 (A7 ⟨p,hpM,k0,d',a,b,S1,rfl,ha,hb',hhb,hbi,hl1⟩)
theorem impB2_run {B reqW:Y ℕ}{Q:Y (ℕ × ℕ)}{Z u L:ℕ}
  (hSub:∀ w∈B,w∈rawP)(hDrop:∀ w∈reqW,ImpB2 (dropW B w) u Z L)
  (z:pOk Z Q=true)(n:L≤ 15)(h:∀ e∈Q,ImpB2 B u e.1 e.2)
  (hb:∀ t≤ u,t< L->(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chkB B (reqW.map (·&&&mz Z)) Q Z (L - 1) t p.1 p.2=false):ImpB2 B u Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz Z) (tz Z) q u (C (mz Z) (WZB B Z)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a8 (mz Z) (tz Z) k t (C (mz Z) (WZB B Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H8)
 have hReq:∀ p∈reqW.map (·&&&mz Z),p=0∨p∈S:=by
  intro p hp;simp only[D6] at hp;obtain⟨w,hw,rfl⟩:=hp
  by_cases hmem:w&&&mz Z∈S
  · exact A7 hmem
  · exfalso;refine hDrop w hw k (by omega) (hl.steps.solB.mono le_rfl ht ?_)
    intro x hx;rcases hS hx with ⟨w',hw',rfl⟩|h2
    · exact A5 ⟨w',dropW_mem hw' (λ e=>hmem (e ▸ hx)),rfl⟩
    · exact A7 h2
 have h0:t≤ k:=hl.t_le
 exact imp_of_live_B hSub hReq z n (λ e he=>(h e he).mono ht) (by omega) hS hl f (hb t ht (by omega))
def cutOk (w Z Z':ℕ):Bool:=
 Nat.beq (Nat.land (mz Z') (mz Z)) (mz Z') &&
 (Nat.beq (Nat.land w (mz Z')) 0 || Nat.beq (Nat.land w (mz Z')) (mz Z')) &&
 !Nat.beq (tz Z') 0 && !Nat.beq (tz Z') (mz Z') &&
 !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z)
theorem ImpB2_cut {B:Y ℕ}{w Z Z' u L:ℕ}(hc:cutOk w Z Z'=true)
  (hDrop:ImpB2 (dropW B w) u Z L)(hSub:ImpB2 B u Z' (L - 1)):ImpB2 B u Z L:=by
 simp only[cutOk,A3,C6,B5] at hc
 obtain⟨⟨⟨⟨⟨hZ,hfl⟩,ht0⟩,ht1⟩,hZ0⟩,hZ1⟩:=hc
 have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F6] at h;simp at h
 have hZ':mz Z'&&&mz Z=mz Z':=A6 hZ
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz Z) (tz Z) q u (C (mz Z) (WZB B Z)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a8 (mz Z) (tz Z) k t (C (mz Z) (WZB B Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H8)
 have b2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZB B Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A7 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,f.mono b2⟩
 have c1:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w',_,rfl⟩|h
  · rw[F3,J2]
  · simp at h;rcases h with rfl|rfl<;>simp
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F3,J2]
 obtain⟨h0,h1⟩:=hm.proper hT (nb hZ0) (nb hZ1) c1
 have h9:(S:Set ℕ)⊆WZB B Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 by_cases hmem:w&&&mz Z∈S
 · have hflat:n5 (mz Z') (w&&&mz Z):=by
    unfold n5;rw[F3,E7 (mz Z),hZ']
    rcases hfl with h|h
    · exact A5 (A6 h)
    · exact A7 (A6 h)
   have hcard:0< (S.filter (n5 (mz Z'))).card:=Finset.card_pos.2 ⟨w&&&mz Z,by simp[hmem,hflat]⟩
   obtain⟨q',hq',hs'⟩:=hm.const hZ' (by rw[ib hZ'];exact nb ht0) (by rw[ib hZ'];exact nb ht1)
   rw[ib hZ'] at hs'
   exact hSub q' (by omega) (hs'.mono le_rfl ht (x5 (aa2B hZ' h9)))
 · refine hDrop k (by omega) (hl.steps.solB.mono le_rfl ht ?_)
   intro x hx;rcases hS hx with ⟨w',hw',rfl⟩|h2
   · exact A5 ⟨w',dropW_mem hw' (λ e=>hmem (e ▸ hx)),rfl⟩
   · exact A7 h2
lemma SolB.proj {m n T q u:ℕ}{S:Set ℕ}(hn:n&&&m=n)(h:SolB m T q u S):SolB n (T&&&n) q u ((·&&&n) '' S):=by
 induction h with
 | done h=>exact .done ⟨_,h,rfl⟩
 | un ha _ ih=>
  refine .un ⟨_,ha,rfl⟩ (ih.mono le_rfl le_rfl ?_)
  rintro _ ⟨y,hy|hy,rfl⟩
  · subst hy;exact A5 (w7 hn _)
  · exact A7 ⟨y,hy,rfl⟩
 | @bi q u S d a b ha hb _ ih=>
  refine .bi (d:=d) ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (ih.mono le_rfl le_rfl ?_)
  rintro _ ⟨y,hy|hy,rfl⟩
  · subst hy;exact A5 (x6 d a b n)
  · exact A7 ⟨y,hy,rfl⟩
theorem ImpB2_lift {B:Y ℕ}{Z Z' u L:ℕ}(hZ:Nat.beq (Nat.land (mz Z') (mz Z)) (mz Z')=true)(hSub:ImpB2 B u Z' L):ImpB2 B u Z L:=by
 have hZ':mz Z'&&&mz Z=mz Z':=A6 hZ
 intro q hq hsol
 have hs:=hsol.proj hZ'
 rw[ib hZ'] at hs
 refine hSub q hq (hs.mono le_rfl le_rfl ?_)
 rintro _ ⟨y,⟨w,hw,rfl⟩|hy,rfl⟩
 · exact A5 ⟨w,hw,by simp only[F3];rw[E7 (mz Z),hZ']⟩
 · simp at hy;rcases hy with rfl|rfl
   · exact A7 (by simp)
   · exact A7 (by simp[E7 (mz Z),hZ'])
def clashOk (B:List ℕ)(Z i j:ℕ):Bool:=
 (mz Z).testBit i && (mz Z).testBit j && ((tz Z).testBit i != (tz Z).testBit j) && B.all (λ w=>w.testBit i == w.testBit j)
lemma SolB.eqBit {m T q u i j:ℕ}{S:Set ℕ}(hm:m.testBit i=m.testBit j)(hS:∀ x∈S,x.testBit i=x.testBit j)(h:SolB m T q u S):T.testBit i=T.testBit j:=by
 induction h with
 | done h=>exact hS _ h
 | un ha _ ih=>
  refine ih (λ x hx=>?_)
  rcases hx with rfl|hx
  · simp[B4,hS _ ha,hm]
  · exact hS x hx
 | @bi q u S d a b ha hb _ ih=>
  refine ih (λ x hx=>?_)
  rcases hx with rfl|hx
  · simp[a7,hS _ ha,hS _ hb]
  · exact hS x hx
theorem ImpB2_clash {B:Y ℕ}{Z i j u L:ℕ}(h:clashOk B Z i j=true):ImpB2 B u Z L:=by
 simp only[clashOk,A3,E3,bne_iff_ne,beq_iff_eq] at h
 obtain⟨⟨⟨hi,hj⟩,hne⟩,hall⟩:=h
 intro q _ hsol
 apply hne
 refine hsol.eqBit (by rw[hi,hj]) ?_
 rintro x (⟨w,hw,rfl⟩|hx)
 · simp[A1,hi,hj,hall w hw]
 · simp at hx;rcases hx with rfl|rfl
   · simp
   · rw[hi,hj]
def pull : ℕ->ℕ->(ℕ->ℕ)->ℕ->ℕ
 | 0,_,_,_=>0
 | n+1,m2,σ,x=>pull n m2 σ x ||| (if m2.testBit n && x.testBit (σ n) then 1 <<< n else 0)
lemma pull_testBit (n m2:ℕ)(σ:ℕ->ℕ)(x k:ℕ):(pull n m2 σ x).testBit k=(decide (k< n) && m2.testBit k && x.testBit (σ k)):=by
 induction n with
 | zero=>simp[pull]
 | succ n ih=>
  simp only[pull,B9,ih]
  by_cases hkn:k< n
  · have h1:k< n+1:=by omega
    have h2:(if m2.testBit n && x.testBit (σ n) then 1 <<< n else 0).testBit k=false:=by
     split_ifs
     · rw[Nat.testBit_shiftLeft];simp[show ¬(n≤ k) by omega]
     · simp
    rw[decide_eq_true hkn,decide_eq_true h1,h2];simp
  · by_cases hke:k=n
    · subst hke
      have h1:¬(k< k):=by omega
      have h2:k< k+1:=by omega
      simp only[h1,h2,decide_false,decide_true,Bool.false_and,Bool.true_and,Bool.false_or]
      split_ifs with hb
      · rw[Nat.testBit_shiftLeft];simp[hb]
      · simp[hb]
    · have h1:¬(k< n+1):=by omega
      have h2:(if m2.testBit n && x.testBit (σ n) then 1 <<< n else 0).testBit k=false:=by
       split_ifs
       · rw[Nat.testBit_shiftLeft];have : k - n ≠ 0:=by omega
         have : (1:ℕ).testBit (k - n)=false:=by cases hkn2:k - n with | zero=>omega | succ d=>simp[Nat.testBit_succ]
         simp[this]
       · simp
      rw[decide_eq_false hkn,decide_eq_false h1,h2];simp
lemma pull_zero (n m2:ℕ)(σ:ℕ->ℕ):pull n m2 σ 0=0:=by
 apply A8;intro k;simp[pull_testBit]
lemma pull_mask {n m1 m2:ℕ}{σ:ℕ->ℕ}(hm2:m2< 2^n)(hσ:∀ k< n,m2.testBit k=true->m1.testBit (σ k)=true):pull n m2 σ m1=m2:=by
 apply A8;intro k;rw[pull_testBit]
 by_cases hk:k< n
 · cases hm:m2.testBit k with
   | false=>simp[hk,hm]
   | true=>simp[hk,hm,hσ k hk hm]
 · have h0:m2.testBit k=false:=K4 (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by decide) (by omega)))
   simp[hk,h0]
lemma pull_op (n m2:ℕ)(σ:ℕ->ℕ)(d:J)(a b:ℕ):pull n m2 σ (op d a b)=op d (pull n m2 σ a) (pull n m2 σ b):=by
 apply A8;intro k;simp only[a7,pull_testBit]
 cases d<;>cases decide (k< n)<;>cases m2.testBit k<;>cases a.testBit (σ k)<;>cases b.testBit (σ k)<;>rfl
lemma pull_xor {n m1 m2:ℕ}{σ:ℕ->ℕ}(hm2:m2< 2^n)(hσ:∀ k< n,m2.testBit k=true->m1.testBit (σ k)=true)(a:ℕ):pull n m2 σ (a^^^m1)=pull n m2 σ a ^^^ m2:=by
 apply A8;intro k;simp only[B4,pull_testBit]
 by_cases hk:k< n
 · cases hm:m2.testBit k with
   | false=>simp[hk,hm]
   | true=>simp[hk,hm,hσ k hk hm]
 · have h0:m2.testBit k=false:=K4 (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by decide) (by omega)))
   simp[hk,h0]
lemma SolB.pull {n m1 m2 T1 q u:ℕ}{σ:ℕ->ℕ}{S:Set ℕ}(hm2:m2< 2^n)(hσ:∀ k< n,m2.testBit k=true->m1.testBit (σ k)=true)(h:SolB m1 T1 q u S):SolB m2 (PEqualNP.Outside.V_meta_124935__k14.pull n m2 σ T1) q u (PEqualNP.Outside.V_meta_124935__k14.pull n m2 σ '' S):=by
 induction h with
 | done h=>exact .done ⟨_,h,rfl⟩
 | un ha _ ih=>
  refine .un ⟨_,ha,rfl⟩ (ih.mono le_rfl le_rfl ?_)
  rintro _ ⟨y,hy|hy,rfl⟩
  · subst hy;exact A5 (pull_xor hm2 hσ _)
  · exact A7 ⟨y,hy,rfl⟩
 | @bi q u S d a b ha hb _ ih=>
  refine .bi (d:=d) ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (ih.mono le_rfl le_rfl ?_)
  rintro _ ⟨y,hy|hy,rfl⟩
  · subst hy;exact A5 (pull_op n m2 σ d a b)
  · exact A7 ⟨y,hy,rfl⟩
def ones14 : List ℕ:=[0,4,5,10,14,15,16,19,20,22,30,31,32,33]
def zeros16 : List ℕ:=[1,2,3,6,7,8,9,11,12,13,17,18,21,23,34,35]
def cellFn (k:ℕ):ℕ:=
 if k< 36 then k
 else if k< 274 then ones14.getD ((k - 36)/17) 0
 else if k< NN then ones14.getD ((k - 274)%15) 0
 else let d:=k - NN; if d< 36 then 0 else if d< 274 then zeros16.getD ((d - 36)%17) 0 else zeros16.getD ((d - 274)/15) 0
def cellOkOne (k:ℕ):Bool:=
 !(mz 0).testBit k ||
 (let c:=cellFn k; let k':=if k< NN then k else k - NN
  Nat.ble c 35 && (TG.testBit k == TG.testBit c) &&
  rawP.all (λ w=>w.testBit k == w.testBit c) &&
  KL.all (λ kl=>!kl.testBit c || kl.testBit k'))
def cellOkRange : ℕ->Bool
 | 0=>true
 | k+1=>cellOkOne k && cellOkRange k
lemma cellOkRange_spec : ∀ n, cellOkRange n=true -> ∀ k< n, cellOkOne k=true
 | 0,_,k,hk=>by omega
 | n+1,h,k,hk=>by
  simp only[cellOkRange,A3] at h
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt|rfl
  · exact cellOkRange_spec n h.2 k hlt
  · exact h.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cellOk : cellOkRange (2*NN)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa_lt : AA< 2^NN:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fpm_lt : FPM< 2^NN:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kz0 : kz 0=0:=by decide +kernel
lemma ai2_mono {L:Y ℕ}{Z i j:ℕ}(himp:∀ x∈L,x.testBit i=true->x.testBit j=true)(h:(ai2 L Z).testBit j=false):(ai2 L Z).testBit i=false:=by
 induction L generalizing Z with
 | nil=>simp[ai2]
 | cons x L ih=>
  change (Nat.lor (@Bool.rec (λ_=>ℕ) 0 x (Nat.beq (Nat.land Z 1) 1)) (ai2 L (Nat.shiftRight Z 1))).testBit j=false at h
  change (Nat.lor (@Bool.rec (λ_=>ℕ) 0 x (Nat.beq (Nat.land Z 1) 1)) (ai2 L (Nat.shiftRight Z 1))).testBit i=false
  rw[no,B9,J0] at h⊢
  refine⟨?_,ih (λ y hy=>himp y (by simp[hy])) h.2⟩
  have hx:=h.1
  cases hb:Nat.beq (Nat.land Z 1) 1 with
  | false=>simp
  | true=>
   simp only[hb] at hx⊢
   cases hi:x.testBit i with
   | false=>rfl
   | true=>rw[himp x (by simp) hi] at hx;simp at hx
lemma mz_lt (Z:ℕ):mz Z< 2^(2*NN):=by
 have h1:lz Z< 2^NN:=lt_of_le_of_lt Nat.and_le_left aa_lt
 have h2:fz Z< 2^NN:=lt_of_le_of_lt Nat.and_le_left fpm_lt
 have h3:lz Z ||| fz Z< 2^NN:=Nat.or_lt_two_pow h1 h2
 have h4_gen:∀ n a:ℕ,a< 2^n->a <<< n< 2^(2*n):=by intro n a ha;rw[Nat.shiftLeft_eq,show 2*n=n+n by omega,pow_add];exact Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide))
 have h4:lz Z <<< NN< 2^(2*NN):=h4_gen NN (lz Z) h1
 change (lz Z ||| fz Z) ||| (lz Z <<< NN)< 2^(2*NN)
 exact Nat.or_lt_two_pow (lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) (by omega))) h4
lemma nsl (a b:ℕ):Nat.shiftLeft a b=a <<< b:=rfl
lemma mz_sub_mz0 (Z k:ℕ)(h:(mz Z).testBit k=true):(mz 0).testBit k=true:=by
 have hlz:∀ i,(lz Z).testBit i=true->(lz 0).testBit i=true:=by
  intro i hi;simp only[lz,nl,nx,A1,A3] at hi⊢;refine⟨hi.1,?_⟩
  have hlt:i< NN:=by by_contra hge;have:=K4 (lt_of_lt_of_le aa_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)));rw[this] at hi;simp at hi
  rw[kz0,Nat.zero_xor,aa1,Nat.testBit_two_pow_sub_one];exact decide_eq_true hlt
 have hfz:∀ i,(fz Z).testBit i=true->(fz 0).testBit i=true:=by
  intro i hi;simp only[fz,nl,nx,A1,A3] at hi⊢;refine⟨hi.1,?_⟩
  have hlt:i< NN:=by by_contra hge;have:=K4 (lt_of_lt_of_le fpm_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)));rw[this] at hi;simp at hi
  rw[kz0,Nat.zero_xor,aa1,Nat.testBit_two_pow_sub_one];exact decide_eq_true hlt
 simp only[mz,no,nsl,B9,C6] at h⊢
 rcases h with (h1|h2)|h3
 · exact A5 (A5 (hlz k h1))
 · exact A5 (A7 (hfz k h2))
 · right;rw[Nat.testBit_shiftLeft] at h3⊢;simp only[A3] at h3⊢;exact⟨h3.1,hlz _ h3.2⟩
lemma mz_kz_false (Z k:ℕ)(h:(mz Z).testBit k=true):(kz Z).testBit (if k< NN then k else k - NN)=false:=by
 have hlz:∀ i,(lz Z).testBit i=true->i< NN∧(kz Z).testBit i=false:=by
  intro i hi;simp only[lz,nl,nx,A1,A3,B4] at hi
  have hlt:i< NN:=by by_contra hge;have:=K4 (lt_of_lt_of_le aa_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)));rw[this] at hi;simp at hi
  have ha:aa1.testBit i=true:=by rw[aa1,Nat.testBit_two_pow_sub_one];exact decide_eq_true hlt
  have h2:=hi.2;rw[ha] at h2;cases hk:(kz Z).testBit i with | false=>exact⟨hlt,rfl⟩ | true=>rw[hk] at h2;simp at h2
 have hfz:∀ i,(fz Z).testBit i=true->i< NN∧(kz Z).testBit i=false:=by
  intro i hi;simp only[fz,nl,nx,A1,A3,B4] at hi
  have hlt:i< NN:=by by_contra hge;have:=K4 (lt_of_lt_of_le fpm_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)));rw[this] at hi;simp at hi
  have ha:aa1.testBit i=true:=by rw[aa1,Nat.testBit_two_pow_sub_one];exact decide_eq_true hlt
  have h2:=hi.2;rw[ha] at h2;cases hk:(kz Z).testBit i with | false=>exact⟨hlt,rfl⟩ | true=>rw[hk] at h2;simp at h2
 simp only[mz,no,nsl,B9,C6] at h
 rcases h with (h1|h2)|h3
 · obtain⟨hlt,hf⟩:=hlz k h1;rw[if_pos hlt];exact hf
 · obtain⟨hlt,hf⟩:=hfz k h2;rw[if_pos hlt];exact hf
 · rw[Nat.testBit_shiftLeft,A3] at h3
   have hge:¬(k< NN):=by have:=of_decide_eq_true h3.1;omega
   rw[if_neg hge];exact (hlz _ h3.2).2
lemma fz_of_kz_false {Z c:ℕ}(hc:c< 36)(hk:(kz Z).testBit c=false):(fz Z).testBit c=true:=by
 simp only[fz,nl,nx,A1,B4,FPM,aa1,Nat.testBit_two_pow_sub_one,hk]
 have h1:c< NN:=by have : 36≤ NN:=(by decide); omega
 simp[hc,h1]
lemma mz_of_fz {Z c:ℕ}(h:(fz Z).testBit c=true):(mz Z).testBit c=true:=by
 simp only[mz,no,B9,C6];exact A5 (A7 h)
def symmOk (π wmap:ℕ->ℕ):Bool:=
 (List.range 36).all (λ c=>Nat.ble (π c) 35 && (TG.testBit (π c) == TG.testBit c)) &&
 (List.range 12).all (λ i=>Nat.ble (wmap i) 11 && (List.range 36).all (λ c=>(rawP.getD i 0).testBit (π c) == (rawP.getD (wmap i) 0).testBit c))
def symmInst (π wmap:ℕ->ℕ)(I1 I2:List ℕ)(Z1 Z2:ℕ):Bool:=
 I1.all (λ i=>Nat.ble i 11) &&
 I2.all (λ j=>Nat.ble j 11 && I1.any (λ i=>Nat.beq (wmap j) i)) &&
 (List.range 36).all (λ c=>!(fz Z1).testBit c || (fz Z2).testBit (π c))
theorem ImpB2_symm {π wmap:ℕ->ℕ}{I1 I2:Y ℕ}{Z1 Z2 u L:ℕ}
 (hok:symmOk π wmap=true)(hinst:symmInst π wmap I1 I2 Z1 Z2=true)
 (h1:ImpB2 (rawSel I1) u Z1 L):ImpB2 (rawSel I2) u Z2 L:=by
 simp only[symmOk,A3,E3,K5,beq_iff_eq] at hok;obtain⟨hπ,hwm⟩:=hok
 simp only[symmInst,A3,E3,K2,K5,C6,B5,G7] at hinst;obtain⟨⟨hI1,hI2⟩,hZ⟩:=hinst
 let σ:ℕ->ℕ:=λ k=>π (cellFn k)
 have hcell:∀ k< 2*NN,(mz Z1).testBit k=true->let c:=cellFn k; c< 36∧TG.testBit k=TG.testBit c∧(∀ w∈rawP,w.testBit k=w.testBit c)∧(fz Z1).testBit c=true:=by
  intro k hk hm1;have hm0:=mz_sub_mz0 Z1 k hm1;have hco:=cellOkRange_spec (2*NN) cellOk k hk
  simp only[cellOkOne,hm0,H9,Bool.false_or,A3,E3,C6,B5,beq_iff_eq] at hco;obtain⟨⟨⟨hc35,hTG⟩,hraw⟩,hkl⟩:=hco
  have hc:cellFn k< 36:=by have:=E0 hc35;omega
  refine⟨hc,hTG,hraw,fz_of_kz_false hc ?_⟩;refine ai2_mono (λ kl hklm hkc=>?_) (mz_kz_false Z1 k hm1)
  rcases hkl kl hklm with h1|h1
  · rw[hkc] at h1;simp at h1
  · exact h1
 have hσ:∀ k< 2*NN,(mz Z1).testBit k=true->(mz Z2).testBit (σ k)=true:=by
  intro k hk hm1;obtain⟨hc,_,_,hfz1⟩:=hcell k hk hm1
  rcases hZ _ hc with h1|h1
  · rw[hfz1] at h1;simp at h1
  · exact mz_of_fz h1
 intro q hq hsol;have hp:=hsol.pull (n:=2*NN) (m2:=mz Z1) (σ:=σ) (mz_lt Z1) hσ
 have hT:pull (2*NN) (mz Z1) σ (tz Z2)=tz Z1:=by
  apply A8;intro k;rw[pull_testBit]
  by_cases hk:k< 2*NN
  · cases hm1:(mz Z1).testBit k with
    | false=>simp[hk,hm1,tz]
    | true=>obtain⟨hc,hTG,_,_⟩:=hcell k hk hm1;have hm2:=hσ k hk hm1;simp only[tz,nl,A1,hm1,hm2,decide_eq_true hk,Bool.true_and,Bool.and_true];exact(hπ _ hc).2.trans hTG.symm
  · have h0:(mz Z1).testBit k=false:=K4 (lt_of_lt_of_le (mz_lt Z1) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)));simp[hk,h0,tz]
 rw[hT] at hp;refine h1 q hq (hp.mono le_rfl le_rfl ?_)
 rintro _ ⟨y,⟨w2,hw2,rfl⟩|hy,rfl⟩
 · simp only[rawSel,D6] at hw2;obtain⟨j,hj,rfl⟩:=hw2;obtain⟨hj11,i,hi,hwi⟩:=hI2 j hj
   have hj12:j< 12:=by have:=E0 hj11;omega
   have hrawi:rawP.getD i 0∈rawP:=rawSel_sub (E3.2 hI1) _ (by simp[rawSel];exact⟨i,hi,rfl⟩)
   refine A5 ⟨rawP.getD i 0,by simp[rawSel];exact⟨i,hi,rfl⟩,?_⟩;apply A8;intro k;rw[pull_testBit]
   by_cases hk:k< 2*NN
   · cases hm1:(mz Z1).testBit k with
     | false=>simp[hk,hm1]
     | true=>obtain⟨hc,_,hraw,_⟩:=hcell k hk hm1;have hm2:=hσ k hk hm1;have hwpi:=(hwm j hj12).2 _ hc;rw[hwi] at hwpi;simp only[A1,hm1,hm2,decide_eq_true hk,Bool.true_and,Bool.and_true];exact hwpi.trans (hraw _ hrawi).symm
   · have h0:(mz Z1).testBit k=false:=K4 (lt_of_lt_of_le (mz_lt Z1) (Nat.pow_le_pow_right (by decide) (by omega)));simp[hk,h0]
 · simp at hy;rcases hy with rfl|rfl
   · rw[pull_zero];exact A7 (by simp)
   · rw[pull_mask (mz_lt Z1) hσ];exact A7 (by simp)
def pi14 (c:ℕ):ℕ:=if 6≤ c ∧ c< 12 then c+18 else if 24≤ c ∧ c< 30 then c - 18 else c
def w14 (i:ℕ):ℕ:=if i=1 then 4 else if i=4 then 1 else i
lemma symm14_ok : symmOk pi14 w14=true:=by decide +kernel
def pi2313 (c:ℕ):ℕ:=6*(if c/6=2 then 3 else if c/6=3 then 2 else c/6)+(if c%6=1 then 3 else if c%6=3 then 1 else c%6)
def w2313 (i:ℕ):ℕ:=if i=2 then 3 else if i=3 then 2 else if i=7 then 9 else if i=9 then 7 else i
lemma symm2313_ok : symmOk pi2313 w2313=true:=by decide +kernel
noncomputable def okEB2 (B:List ℕ)(u:ℕ)(Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=
 pOk e.1 Q&&Nat.ble e.2 15 && (Q.any (λ x=>Nat.ble e.2 x.2)||(List.range (min (u+1) e.2)).all (λ t=>!chkB B [] Q e.1 (e.2 - 1) t FF 1))
lemma impB2_okE {B:Y ℕ}{Q:Y (ℕ × ℕ)}{u:ℕ}{e:ℕ × ℕ}(hSub:∀ w∈B,w∈rawP)(h:okEB2 B u Q e=true)(d:∀ e'∈Q,ImpB2 B u e'.1 e'.2):ImpB2 B u e.1 e.2:=by
 simp only[okEB2,A3,C6,K2,E3,K5,B5] at h
 refine impB2_run (reqW:=[]) hSub (λ _ hw=>False.elim (List.not_mem_nil hw)) h.1.1 (E0 h.1.2) d (λ t ht htL=>?_)
 rcases h.2 with ⟨x,hx,hx2⟩|h2
 · exact A5 ⟨x,hx,E0 hx2⟩
 · refine A7 ⟨[(FF,1)],ffull,λ p hp=>?_⟩;simp only[C1] at hp;subst hp;exact h2 t (by omega)
lemma okAllB2 {B:Y ℕ}{T U:Y (ℕ × ℕ)}{u:ℕ}(hSub:∀ w∈B,w∈rawP)(h:U.all (λ e=>okEB2 B u (pr T e.1) e)=true)(d:∀ e∈T,ImpB2 B u e.1 e.2):∀ e∈U,ImpB2 B u e.1 e.2:=
 λ e he=>impB2_okE hSub (E3.1 h e he) (λ e' h'=>d e' (G9 h'))
lemma apIB2 {B:Y ℕ}{u:ℕ}{A C:Y (ℕ × ℕ)}(d:∀ e∈A,ImpB2 B u e.1 e.2)(hb:∀ e∈C,ImpB2 B u e.1 e.2):∀ e∈A++C,ImpB2 B u e.1 e.2:=
 λ e he=>(D4.1 he).elim (d e) (hb e)
lemma impB2_one {B reqW:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L:ℕ}
  (hSub:∀ w∈B,w∈rawP)(hDrop:∀ w∈reqW,ImpB2 (dropW B w) 1 Z L)
  (hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 B 1 e.1 e.2)
  (h0:chkB B (reqW.map (·&&&mz Z)) Q Z (L - 1) 0 FF 1=false)
  {M:Y (ℕ × ℕ)}(hM:mFull M=true)
  (h1:∀ p∈M,chkB B (reqW.map (·&&&mz Z)) Q Z (L - 1) 1 p.1 p.2=false):ImpB2 B 1 Z L:=by
 refine impB2_run hSub hDrop hp hL hQ (λ t ht _=>?_)
 interval_cases t
 · refine A7 ⟨[(FF,1)],ffull,λ p hp=>?_⟩;simp only[C1] at hp;subst hp;exact h0
 · exact A7 ⟨M,hM,h1⟩
lemma subSel {I1 I2:Y ℕ}(h:I1.all (λ i=>I2.any (λ j=>Nat.beq i j))=true):∀ w∈rawSel I1,w∈rawSel I2:=by
 intro w hw;simp only[rawSel,D6] at hw⊢;obtain⟨i,hi,rfl⟩:=hw
 obtain⟨j,hj,heq⟩:=K2.1 (E3.1 h i hi);exact⟨j,hj,by rw[A6 heq]⟩
def HLo : ℕ:=2^366 - 1
def HHi : ℕ:=FF - HLo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mFull2 : mFull [(HLo,1),(HHi,0)]=true:=by decide +kernel
lemma impB2_two {B reqW:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L:ℕ}
  (hSub:∀ w∈B,w∈rawP)(hDrop:∀ w∈reqW,ImpB2 (dropW B w) 1 Z L)
  (hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 B 1 e.1 e.2)
  (h0:chkB B (reqW.map (·&&&mz Z)) Q Z (L - 1) 0 FF 1=false)
  (h1a:chkB B (reqW.map (·&&&mz Z)) Q Z (L - 1) 1 HLo 1=false)
  (h1b:chkB B (reqW.map (·&&&mz Z)) Q Z (L - 1) 1 HHi 0=false):ImpB2 B 1 Z L:=
 impB2_one hSub hDrop hp hL hQ h0 mFull2 (by
  intro p hp;simp only[B2,F2,E8] at hp
  rcases hp with rfl|rfl
  · exact h1a
  · exact h1b)
def flatOk (w Z:ℕ):Bool:=Nat.beq (Nat.land w (mz Z)) 0 || Nat.beq (Nat.land w (mz Z)) (mz Z)
theorem ImpB2_dropFlat {B:Y ℕ}{w Z u L:ℕ}(hf:flatOk w Z=true)(h:ImpB2 (dropW B w) u Z L):ImpB2 B u Z L:=by
 simp only[flatOk,C6,G7,nl] at hf;intro q hq hsol;refine h q hq (hsol.mono le_rfl le_rfl ?_)
 rintro x (⟨y,hy,rfl⟩|hx)
 · by_cases heq:y=w
   · subst heq;rcases hf with h0|h1
     · rw[h0];exact A7 (by simp)
     · rw[h1];exact A7 (by simp)
   · exact A5 ⟨y,dropW_mem hy heq,rfl⟩
 · exact A7 hx
lemma ImpB2_leL {B:Y ℕ}{u Z L1 L2:ℕ}(hle:L1≤ L2)(h:ImpB2 B u Z L2):ImpB2 B u Z L1:=λ q hq=>h q (by omega)
def mirP : List ℕ:=[0,1,2,3,8,7,9,5,4,6,10,13,12,11]
def mirQ : List ℕ:=[2,1,0,3,6,5,4,7,11,12,13,8,9,10,14,15]
def mirLow (k:ℕ):ℕ:=
 if k< 36 then pi2313 k
 else if k< 274 then let d:=k - 36; 36 + mirP.getD (d/17) 0 * 17 + mirQ.getD (d%17) 0
 else let d:=k - 274; 274 + mirQ.getD (d/15) 0 * 15 + mirP.getD (d%15) 0
def mir (k:ℕ):ℕ:=if k< NN then mirLow k else NN + mirLow (k - NN)
def mirOkOne (k:ℕ):Bool:=
 !(mz 16).testBit k ||
 (let j:=mir k
  Nat.ble (j+1) (2*NN) && (mz 16).testBit j && Nat.beq (mir j) k &&
  (TG.testBit j == TG.testBit k) &&
  (List.range 12).all (λ i=>(rawP.getD i 0).testBit j == (rawP.getD (w2313 i) 0).testBit k))
def mirOkRange : ℕ->Bool
 | 0=>true
 | k+1=>mirOkOne k && mirOkRange k
lemma mirOkRange_spec : ∀ n, mirOkRange n=true -> ∀ k< n, mirOkOne k=true
 | 0,_,k,hk=>by omega
 | n+1,h,k,hk=>by
  simp only[mirOkRange,A3] at h
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt|rfl
  · exact mirOkRange_spec n h.2 k hlt
  · exact h.1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mirOk : mirOkRange (2*NN)=true:=by decide +kernel
def mirZOkRange (Z:ℕ):ℕ->Bool
 | 0=>true
 | k+1=>(!(mz Z).testBit k || (mz Z).testBit (mir k)) && mirZOkRange Z k
lemma mirZOkRange_spec (Z:ℕ): ∀ n, mirZOkRange Z n=true -> ∀ k< n, (mz Z).testBit k=true -> (mz Z).testBit (mir k)=true
 | 0,_,k,hk,_=>by omega
 | n+1,h,k,hk,hm=>by
  simp only[mirZOkRange,A3,C6,B5] at h
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt|rfl
  · exact mirZOkRange_spec Z n h.2 k hlt hm
  · rcases h.1 with h1|h1
    · rw[hm] at h1;simp at h1
    · exact h1
def sym2313 (Z x:ℕ):ℕ:=pull (2*NN) (mz Z) mir x
lemma sym2313_props {Z:ℕ}(hZ16:Nat.beq (Nat.land (mz Z) (mz 16)) (mz Z)=true)(hmZ:mirZOkRange Z (2*NN)=true):
 (∀ x,sym2313 Z x &&& mz Z=sym2313 Z x)∧(∀ x,x&&&mz Z=x->sym2313 Z (sym2313 Z x)=x)∧
 (sym2313 Z (tz Z)=tz Z)∧(∀ d a b,sym2313 Z (op d a b)=op d (sym2313 Z a) (sym2313 Z b))∧
 (∀ a,sym2313 Z (a^^^mz Z)=sym2313 Z a ^^^ mz Z)∧
 (∀ i< 12,sym2313 Z (rawP.getD i 0 &&& mz Z)=rawP.getD (w2313 i) 0 &&& mz Z):=by
 have h16:mz Z&&&mz 16=mz Z:=A6 hZ16
 have hbit16:∀ k,(mz Z).testBit k=true->(mz 16).testBit k=true:=by intro k hk;have:=congrArg (λ x=>x.testBit k) h16;simp only[A1,hk,Bool.true_and] at this;exact this
 have hmZ':=mirZOkRange_spec Z (2*NN) hmZ
 have hmir:∀ k< 2*NN,(mz Z).testBit k=true->mir k< 2*NN∧mir (mir k)=k∧TG.testBit (mir k)=TG.testBit k∧∀ i< 12,(rawP.getD i 0).testBit (mir k)=(rawP.getD (w2313 i) 0).testBit k:=by
  intro k hk hm;have h1:=mirOkRange_spec (2*NN) mirOk k hk;have h16k:=hbit16 k hm
  simp only[mirOkOne,h16k,H9,Bool.false_or,A3,E3,K5,G7,beq_iff_eq] at h1
  obtain⟨⟨⟨⟨hle,_⟩,hinv⟩,hTG⟩,hraw⟩:=h1;exact⟨by have:=E0 hle;omega,hinv,hTG,hraw⟩
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · intro x;apply A8;intro k;simp only[A1,sym2313,pull_testBit];cases (mz Z).testBit k<;>simp
 · intro x hx;apply A8;intro k;simp only[sym2313,pull_testBit]
   by_cases hk:k< 2*NN
   · cases hm:(mz Z).testBit k with
     | false=>have:=congrArg (λ y=>y.testBit k) hx;simp only[A1,hm,Bool.and_false] at this;simp[hk,this.symm]
     | true=>obtain⟨hj,hinv,_,_⟩:=hmir k hk hm;simp[decide_eq_true hk,decide_eq_true hj,hmZ' k hk hm,hinv]
   · have hm0:(mz Z).testBit k=false:=K4 (lt_of_lt_of_le (mz_lt Z) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
     have:=congrArg (λ y=>y.testBit k) hx;simp only[A1,hm0,Bool.and_false] at this;simp[hk,this.symm]
 · apply A8;intro k;simp only[sym2313,pull_testBit,tz,nl,A1]
   by_cases hk:k< 2*NN
   · cases hm:(mz Z).testBit k with
     | false=>simp[hk]
     | true=>obtain⟨_,_,hTG,_⟩:=hmir k hk hm;simp[decide_eq_true hk,hmZ' k hk hm,hTG]
   · have hm0:(mz Z).testBit k=false:=K4 (lt_of_lt_of_le (mz_lt Z) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)));simp[hk,hm0]
 · intro d a b;exact pull_op (2*NN) (mz Z) mir d a b
 · intro a;exact pull_xor (mz_lt Z) hmZ' a
 · intro i hi;apply A8;intro k;simp only[sym2313,pull_testBit,A1]
   by_cases hk:k< 2*NN
   · cases hm:(mz Z).testBit k with
     | false=>simp[hk]
     | true=>obtain⟨_,_,_,hraw⟩:=hmir k hk hm;have hmj:=hmZ' k hk hm;simp only[decide_eq_true hk,hmj,Bool.true_and,Bool.and_true];exact hraw i hi
   · have hm0:(mz Z).testBit k=false:=K4 (lt_of_lt_of_le (mz_lt Z) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)));simp[hk,hm0]
lemma Live.map_sym {m T:ℕ}{f:ℕ->ℕ}(hT:f T=T)(hop:∀ d a b,f (op d a b)=op d (f a) (f b))(hxor:∀ a,f (a^^^m)=f a^^^m)(hinj:∀ a b,a&&&m=a->b&&&m=b->f a=f b->a=b):∀ {k t:ℕ}{S:I ℕ},Live Z0 m T k t S->(∀ x∈S,x&&&m=x)->Live Z0 m T k t (S.image f):=by
 intro k t S hl
 induction hl with
 | stop=>intro _;simp[hT];exact .stop
 | @un k t a U hl ih=>
  intro hS;have ha:a&&&m=a:=hS a (by simp)
  have h1:∀ x∈insert (a^^^m) U,x&&&m=x:=by
   intro x hx;simp only[A4] at hx;rcases hx with rfl|hx
   · rw[w7 (J2 m),ha]
   · exact hS x (by simp[hx])
  have:=ih h1;rw[Finset.image_insert,hxor] at this;rw[Finset.image_insert];exact .un this
 | @bi k t d a b U hab _ hl ih=>
  intro hS;have ha:a&&&m=a:=hS a (by simp);have hb:b&&&m=b:=hS b (by simp)
  have h1:∀ x∈insert (op d a b) U,x&&&m=x:=by
   intro x hx;simp only[A4] at hx;rcases hx with rfl|hx
   · rw[x6,ha,hb]
   · exact hS x (by simp[hx])
  have:=ih h1;rw[Finset.image_insert,hop] at this;rw[Finset.image_insert,Finset.image_insert];exact .bi (λ e=>hab (hinj a b ha hb e)) (vg _ _ _) this
lemma Bi.map_sym {m:ℕ}{f:ℕ->ℕ}(hop:∀ d a b,f (op d a b)=op d (f a) (f b))(hinj:∀ a b,a&&&m=a->b&&&m=b->f a=f b->a=b){d:J}{a b:ℕ}{S S1:I ℕ}(hbi:Bi Z0 d a b S S1)(hS:∀ x∈S,x&&&m=x):Bi Z0 d (f a) (f b) (S.image f) (S1.image f):=by
 obtain⟨hab,U,rfl,rfl,_⟩:=hbi;refine⟨λ e=>hab (hinj a b (hS a (by simp)) (hS b (by simp)) e),U.image f,?_,?_,vg _ _ _⟩
 · rw[Finset.image_insert,Finset.image_insert]
 · rw[Finset.image_insert,hop]
def HasMinBi (R:ℕ->ℕ)(m T k t:ℕ)(S:I ℕ)(g:ℕ):Prop:=
 ∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧op d a b=g∧Bi Z0 d a b S S1∧LiveGt R g m T k0 t S1
lemma wy_le_of_bi {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){m T k0 t:ℕ}{d0:J}{a b:ℕ}{S S1:I ℕ}
 (ha:R a≠0)(hb:R b≠0)(hbi:Bi Z0 d0 a b S S1)(hl1:Live Z0 m T k0 t S1)
 (hm:a8 m T (k0+1) t (C m ({x|R x≠0}∪(S:Set ℕ)))):∃ g≤ op d0 a b,HasMinBi R m T (k0+1) t S g:=by
 obtain⟨hab,U,rfl,rfl,_⟩:=hbi;set Q:Set ℕ:={x|R x≠0}
 have h7:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,vg _ _ _⟩
 have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k0 t le_rfl (by omega) (by omega);refine hl1.steps.widen λ x hx=>?_
  simp only[E6,D8,G0] at hx;rcases hx with rfl|hx
  · exact hg
  · exact A5 (A7 (by simp[hx]))
 have h1:op d0 a b∉U:=λ h=>n (A5 (A7 (by simp[h])))
 have f:R (op d0 a b)=0:=by by_contra h;exact n (A5 (A5 h))
 have v:a8 m T k0 t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A7 (by simp))) (A5 (A7 (by simp))) (hs.widen ?_))
  rintro x ((hx|hx)|hx)
  · exact A7 (A5 (A5 hx))
  · simp only[E6,D8,G0] at hx;rcases hx with rfl|hx
    · exact A5 rfl
    · exact A7 (A5 (A7 (by simp[hx])))
  · exact A7 (A7 hx)
 rcases wy hR h8 (hl1.toGt0 (v.mono (x5 G5))) v with h|⟨k1,d,x,y,S2,rfl,hx,hy,_,⟨hxy,V,e1,rfl,hal'⟩,hl2⟩
 · exact⟨op d0 a b,le_rfl,k0,d0,a,b,_,rfl,ha,hb,rfl,h7,h.toGt hR⟩
 · have h4:op d x y≠op d0 a b:=by
    intro e;have h9:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩
    exact h9.fresh hl2.toZ0 (v.mono (x5 G5)) (c5 _ _ (by rw[e];simp))
   rcases lt_or_gt_of_ne h4 with hlt|hgt
   · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
     have h0:o∈V:=by
      have:o∈insert x (insert y V):=by rw[←e1];simp
      simp at this;rcases this with h|h|h
      · exact absurd h.symm nx
      · exact absurd h.symm ny
      · exact h
     have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o
      · subst hz;simp[h1,C3 nx,C3 ny]
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
        simp only[A4,hz,E9,G8,ne_eq,G6,true_and] at this⊢;exact this
     refine⟨op d x y,le_of_lt hlt,k1+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,rfl,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
     · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
     · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
     · refine .bi (d:=d0) hab (A7 hlt) ?_;have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D9,←ho,D7 h0]
       rw[this];exact hl2
   · refine⟨op d0 a b,le_rfl,k1+1,d0,a,b,insert (op d0 a b) U,rfl,ha,hb,rfl,h7,?_⟩;rw[e1];exact .bi (d:=d) hxy (A7 hgt) (hl2.mono (le_of_lt hgt))
def symCov (Is:List ℕ)(Z:ℕ)(M:List (ℕ × ℕ)):Bool:=
 M.any (λ p=>Nat.beq p.2 1) &&
 (let m:=mz Z
  Is.all (λ i=>Is.all (λ j=>
   let a:=rawP.getD i 0 &&& m; let b:=rawP.getD j 0 &&& m
   let a':=rawP.getD (w2313 i) 0 &&& m; let b':=rawP.getD (w2313 j) 0 &&& m
   let ok0:= !Nat.beq (a&&&b) 0 && !Nat.beq (a&&&b) m && !Nat.beq (a&&&b) a && !Nat.beq (a&&&b) b && Nat.ble (a&&&b) (a'&&&b')
   let ok1:= !Nat.beq (a|||b) 0 && !Nat.beq (a|||b) m && !Nat.beq (a|||b) a && !Nat.beq (a|||b) b && Nat.ble (a|||b) (a'|||b')
   Nat.beq a b || ((!ok0 && !ok1) || M.any (λ p=>hb p.1 (a+b))))))
def invI (Is:List ℕ):Bool:=Is.all (λ i=>Nat.ble i 11 && Is.any (λ j=>Nat.beq (w2313 i) j))
theorem impB2_sym2313 {Is:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L:ℕ}{reqAll:Bool}
 (hInv:invI Is=true)(hZ16:Nat.beq (Nat.land (mz Z) (mz 16)) (mz Z)=true)(hmZ:mirZOkRange Z (2*NN)=true)
 (hDrop:reqAll=true->∀ w∈rawSel Is,ImpB2 (dropW (rawSel Is) w) 1 Z L)
 (hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 (rawSel Is) 1 e.1 e.2)
 (h0:chkB (rawSel Is) (if reqAll then (rawSel Is).map (·&&&mz Z) else []) Q Z (L - 1) 0 FF 1=false)
 {M:Y (ℕ × ℕ)}(hCov:symCov Is Z M=true)
 (h1:∀ p∈M,chkB (rawSel Is) (if reqAll then (rawSel Is).map (·&&&mz Z) else []) Q Z (L - 1) 1 p.1 p.2=false):ImpB2 (rawSel Is) 1 Z L:=by
 set B:=rawSel Is
 simp only[invI,E3,A3,K2] at hInv;have hI11:Is.all (λ i=>Nat.ble i 11)=true:=E3.2 λ i hi=>(hInv i hi).1
 have hSub:∀ w∈B,w∈rawP:=rawSel_sub hI11
 have hIw:∀ i∈Is,w2313 i∈Is:=by intro i hi;obtain⟨j,hj,heq⟩:=(hInv i hi).2;rwa[A6 heq]
 obtain⟨_,hs_inv,hs_T,hs_op,hs_xor,hs_raw⟩:=sym2313_props hZ16 hmZ
 set σ:=sym2313 Z
 have hs_inj:∀ a b,a&&&mz Z=a->b&&&mz Z=b->σ a=σ b->a=b:=by intro a b ha hb h;have:=congrArg σ h;rwa[hs_inv a ha,hs_inv b hb] at this
 have hs_W:∀ x,x∈WZB B Z->σ x∈WZB B Z:=by
  rintro x ⟨w,hw,rfl⟩;simp only[B,rawSel,D6] at hw;obtain⟨i,hi,rfl⟩:=hw
  have hi12:i< 12:=by have:=E0 (E3.1 hI11 i hi);omega
  rw[hs_raw i hi12];exact⟨rawP.getD (w2313 i) 0,by simp[B,rawSel];exact⟨w2313 i,hIw i hi,rfl⟩,rfl⟩
 have hs_R:∀ x,x&&&mz Z=x->RZB B Z (σ x)=RZB B Z x:=by
  intro x hx;unfold RZB;by_cases h:x∈WZB B Z
  · rw[if_pos h,if_pos (hs_W x h)]
  · rw[if_neg h,if_neg (λ h'=>h (by rw[←hs_inv x hx];exact hs_W _ h'))]
 intro q hq hsol;classical
 have d:∃ q,SolB (mz Z) (tz Z) q 1 (C (mz Z) (WZB B Z)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol
 obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a8 (mz Z) (tz Z) k t (C (mz Z) (WZB B Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H8)
 have hReqGen:∀ S':I ℕ,(S':Set ℕ)⊆C (mz Z) (WZB B Z)->Live Z0 (mz Z) (tz Z) k t S'->∀ p∈(if reqAll then B.map (·&&&mz Z) else []),p=0∨p∈S':=by
  intro S' hS' hl' p hpR;cases hreq:reqAll with
  | false=>rw[hreq] at hpR;simp at hpR
  | true=>
   rw[hreq] at hpR;simp only[ite_true,D6] at hpR;obtain⟨w,hw,rfl⟩:=hpR
   by_cases hmem:w&&&mz Z∈S'
   · exact A7 hmem
   · exfalso;refine hDrop hreq w hw k (by omega) (hl'.steps.solB.mono le_rfl ht ?_);intro x hx;rcases hS' hx with ⟨w',hw',rfl⟩|h2
     · exact A5 ⟨w',dropW_mem hw' (λ e=>hmem (e ▸ hx)),rfl⟩
     · exact A7 h2
 interval_cases t
 · exact imp_of_live_B hSub (hReqGen S hS hl) hp hL (λ e he=>(hQ e he).mono (by omega)) (by omega) hS hl f (A7 ⟨[(FF,1)],ffull,λ p hp'=>by simp only[C1] at hp';subst hp';exact h0⟩)
 · have hp0:=hp;simp only[pOk,A3,B5,E3] at hp0;obtain⟨⟨c4,f0⟩,_⟩:=hp0
   have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F6] at h;simp at h
   have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F3,J2]
   have hSm:∀ x∈S,x&&&mz Z=x:=by
    intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
    · rw[F3,J2]
    · simp at h;rcases h with rfl|rfl<;>simp
   have hmS:Min Z0 (mz Z) (tz Z) k 1 S:=⟨hl,f.mono (by
    rintro x (hx|hx)
    · exact hS hx
    · exact A7 hx)⟩
   obtain⟨h0S,h1S⟩:=hmS.proper hT (nb c4) (nb f0) hSm
   have h9S:(S:Set ℕ)⊆WZB B Z:=by
    intro x hx;rcases hS hx with h|h
    · exact h
    · simp at h;rcases h with rfl|rfl
      · exact absurd hx h0S
      · exact absurd hx h1S
   have hS'_sub:(S.image σ:Set ℕ)⊆WZB B Z:=by intro x hx;simp at hx;obtain⟨y,hy,rfl⟩:=hx;exact hs_W y (h9S hy)
   have hl':Live Z0 (mz Z) (tz Z) k 1 (S.image σ):=hl.map_sym hs_T hs_op hs_xor hs_inj hSm
   have h6_of:∀ S':I ℕ,(S':Set ℕ)⊆WZB B Z->a8 (mz Z) (tz Z) k 1 (C (mz Z) ({x|RZB B Z x≠0}∪(S':Set ℕ))):=by
    intro S' h9' q' u' hu' hq' hqt' hs;rw[ykB] at hs;refine f q' u' hu' hq' hqt' (hs.widen ?_);rintro x ((hx|hx)|hx)
    · exact A5 hx
    · exact A5 (h9' hx)
    · exact A7 hx
   simp only[symCov,A3,K2,E3,G7] at hCov;obtain⟨⟨p0,hp0,hp01⟩,hCovP⟩:=hCov
   by_cases hLR:Live (RZB B Z) (mz Z) (tz Z) k 1 S
   · exact imp_of_live_B_case hSub (hReqGen S hS hl) hp hL hQ (by omega) hS hl f h1 (A5 ⟨p0,hp0,hp01,hLR⟩)
   · have hne:∃ g,HasMinBi (RZB B Z) (mz Z) (tz Z) k 1 S g∨HasMinBi (RZB B Z) (mz Z) (tz Z) k 1 (S.image σ) g:=by
      rcases wy (ag4B B Z) (aa3B B Z) (hl.toGt0 hmS.2) (h6_of S h9S) with h|⟨k0,d',a,b,S1,rfl,ha,hb',_,hbi,hl1⟩
      · exact absurd h hLR
      · exact⟨op d' a b,A5 ⟨k0,d',a,b,S1,rfl,ha,hb',rfl,hbi,hl1⟩⟩
     set gs:=Nat.find hne;have hgs:=Nat.find_spec hne
     have hcan:∀ (S' S'':I ℕ),((S'=S∧S''=S.image σ)∨(S'=S.image σ∧S''=S))->HasMinBi (RZB B Z) (mz Z) (tz Z) k 1 S' gs->False:=by
      intro S' S'' hpair ⟨k0,d',a,b,S1,hk_eq,ha,hb',hop_eq,hbi,hl1⟩
      have hS'9:(S':Set ℕ)⊆WZB B Z:=by
       rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩
       · exact h9S
       · exact hS'_sub
      have hS''9:(S'':Set ℕ)⊆WZB B Z:=by
       rcases hpair with ⟨_,rfl⟩|⟨_,rfl⟩
       · exact hS'_sub
       · exact h9S
      have hS'm:∀ x∈S',x&&&mz Z=x:=by intro x hx;obtain⟨w,_,rfl⟩:=hS'9 hx;rw[F3,J2]
      have hS'img:S'.image σ=S'':=by
       rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
       · rfl
       · ext x;simp only[Finset.mem_image];constructor
         · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩;rw[hs_inv z (hSm z hz)];exact hz
         · intro hx;exact⟨σ x,⟨x,hx,rfl⟩,hs_inv x (hSm x hx)⟩
      have hle_sym:gs≤ σ gs:=by
       by_contra hlt;have hlt':σ gs< gs:=Nat.lt_of_not_le hlt
       have hbi':Bi Z0 d' (σ a) (σ b) S'' (S1.image σ):=by rw[←hS'img];exact hbi.map_sym hs_op hs_inj hS'm
       have hS1m:∀ x∈S1,x&&&mz Z=x:=by
        intro x hx;have:=hbi.sub.2.2 hx;simp only[A4] at this;rcases this with rfl|hx
        · rw[x6,hS'm a hbi.sub.1,hS'm b hbi.sub.2.1]
        · exact hS'm x hx
       have hl1':Live Z0 (mz Z) (tz Z) k0 1 (S1.image σ):=hl1.toZ0.map_sym hs_T hs_op hs_xor hs_inj hS1m
       obtain⟨g2,hg2le,hg2⟩:=wy_le_of_bi (ag4B B Z) (aa3B B Z) (by rw[hs_R a (hS'm a hbi.sub.1)];exact ha) (by rw[hs_R b (hS'm b hbi.sub.2.1)];exact hb') hbi' hl1' (by rw[←hk_eq];exact h6_of S'' hS''9)
       rw[←hs_op,hop_eq] at hg2le
       have hmem2:HasMinBi (RZB B Z) (mz Z) (tz Z) k 1 S g2∨HasMinBi (RZB B Z) (mz Z) (tz Z) k 1 (S.image σ) g2:=by
        rw[hk_eq];rcases hpair with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact A7 hg2
        · exact A5 hg2
       exact Nat.find_min hne (show g2< gs by omega) hmem2
      obtain⟨wa,hwa,rfl⟩:(a∈WZB B Z):=by by_contra hn;simp[RZB,hn] at ha
      obtain⟨wb,hwb,rfl⟩:(b∈WZB B Z):=by by_contra hn;simp[RZB,hn] at hb'
      simp only[B,rawSel,D6] at hwa hwb;obtain⟨ia,hia,rfl⟩:=hwa;obtain⟨ib',hib,rfl⟩:=hwb
      have hia12:ia< 12:=by have:=E0 (E3.1 hI11 ia hia);omega
      have hib12:ib'< 12:=by have:=E0 (E3.1 hI11 ib' hib);omega
      set va:=rawP.getD ia 0 &&& mz Z;set vb:=rawP.getD ib' 0 &&& mz Z
      have hcp:=hCovP ia hia ib' hib;simp only[C6] at hcp
      have hb_ne:∀ {x y:ℕ},x≠y->(!Nat.beq x y)=true:=by
       intro x y hne;cases he:Nat.beq x y
       · rfl
       · exact absurd (A6 he) hne
      have hfr:op d' va vb∉C (mz Z) (S':Set ℕ):=hbi.fresh hl1.toZ0 (by
       rw[←hk_eq];refine f.mono ?_;rintro x (hx|hx)
       · exact A5 (hS'9 hx)
       · exact A7 hx)
      have hne0:op d' va vb≠0:=λ e=>hfr (by rw[e];exact A7 (Set.mem_insert _ _))
      have hnem:op d' va vb≠mz Z:=λ e=>hfr (by rw[e];exact A7 (Set.mem_insert_of_mem _ rfl))
      have hnea:op d' va vb≠va:=λ e=>hfr (by rw[e];exact A5 hbi.sub.1)
      have hneb:op d' va vb≠vb:=λ e=>hfr (by rw[e];exact A5 hbi.sub.2.1)
      have hp_ex:∃ p∈M,hb p.1 (va+vb)=true:=by
       rcases hcp with heq|hskip|hany
       · exact absurd (A6 heq) hbi.1
       · exfalso;simp only[A3,B5] at hskip;rw[←hop_eq,hs_op,hs_raw ia hia12,hs_raw ib' hib12] at hle_sym
         cases d' with
         | false=>
          simp only[op,Bool.cond_false] at hne0 hnem hnea hneb hle_sym;dsimp only[va,vb] at hne0 hnem hnea hneb hle_sym
          have h1:=hskip.1;simp only[hb_ne hne0,hb_ne hnem,hb_ne hnea,hb_ne hneb,C4 hle_sym,Bool.and_true] at h1;exact Bool.noConfusion h1
         | true=>
          simp only[op,Bool.cond_true] at hne0 hnem hnea hneb hle_sym;dsimp only[va,vb] at hne0 hnem hnea hneb hle_sym
          have h2:=hskip.2;simp only[hb_ne hne0,hb_ne hnem,hb_ne hnea,hb_ne hneb,C4 hle_sym,Bool.and_true] at h2;exact Bool.noConfusion h2
       · exact K2.1 hany
      obtain⟨p,hpM,hhb⟩:=hp_ex
      have hS'C:(S':Set ℕ)⊆C (mz Z) (WZB B Z):=λ x hx=>A5 (hS'9 hx)
      have hlS':Live Z0 (mz Z) (tz Z) k 1 S':=by
       rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩
       · exact hl
       · exact hl'
      exact imp_of_live_B_case hSub (hReqGen S' hS'C hlS') hp hL hQ (by omega) hS'C hlS' f h1 (A7 ⟨p,hpM,k0,d',va,vb,S1,hk_eq,ha,hb',hhb,hbi,by rwa[hop_eq]⟩)
     rcases hgs with h|h
     · exact hcan S (S.image σ) (A5 ⟨rfl,rfl⟩) h
     · exact hcan (S.image σ) S (A7 ⟨rfl,rfl⟩) h
abbrev LP:=List (ℕ × ℕ)
def mkH (L:Y ℕ):ℕ:=L.foldl (λ a k=>a|||(1<<<k)) 0
lemma fromT {B:Y ℕ}{T Q:LP}(h:Q.all (λ e=>T.any (λ x=>Nat.beq e.1 x.1&&Nat.beq e.2 x.2))=true)(hT:∀ e∈T,ImpB2 B 1 e.1 e.2):∀ e∈Q,ImpB2 B 1 e.1 e.2:=by
 intro e he;obtain⟨x,hx,h1⟩:=K2.1 (E3.1 h e he);simp only[A3,G7] at h1
 rcases e with ⟨z1,l1⟩;rcases x with ⟨z2,l2⟩;simp only at h1;rw[h1.1,h1.2];exact hT _ hx
lemma symmAll2313 {Is:Y ℕ}{U V:LP}(h:V.all (λ e=>U.any (λ x=>Nat.beq e.2 x.2&&symmInst pi2313 w2313 Is Is x.1 e.1))=true)(hU:∀ e∈U,ImpB2 (rawSel Is) 1 e.1 e.2):∀ e∈V,ImpB2 (rawSel Is) 1 e.1 e.2:=by
 intro e he;obtain⟨x,hx,h1⟩:=K2.1 (E3.1 h e he);simp only[A3,G7] at h1
 rw[h1.1];exact ImpB2_symm (I1:=Is) (I2:=Is) symm2313_ok h1.2 (hU x hx)
lemma subT {B1 B2:Y ℕ}{T:LP}(hs:∀ w∈B1,w∈B2)(hT:∀ e∈T,ImpB2 B2 1 e.1 e.2):∀ e∈T,ImpB2 B1 1 e.1 e.2:=
 λ e he=>(hT e he).subB hs
lemma consIB2 {B:Y ℕ}{e:ℕ × ℕ}{T:LP}(he:ImpB2 B 1 e.1 e.2)(hT:∀ x∈T,ImpB2 B 1 x.1 x.2):∀ x∈e::T,ImpB2 B 1 x.1 x.2:=by
 intro x hx;simp only[B2] at hx;rcases hx with rfl|hx
 · exact he
 · exact hT x hx
lemma s23 {Is:Y ℕ}{Z1 Z2 L:ℕ}(hi:symmInst pi2313 w2313 Is Is Z1 Z2=true)(h:ImpB2 (rawSel Is) 1 Z1 L):ImpB2 (rawSel Is) 1 Z2 L:=
 ImpB2_symm (I1:=Is) (I2:=Is) symm2313_ok hi h
lemma t2 {B:Y ℕ}{Q:LP}{Z L:ℕ}(hS:∀ w∈B,w∈rawP)(hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 B 1 e.1 e.2)
 (h0:chkB B [] Q Z (L - 1) 0 FF 1=false)(ha:chkB B [] Q Z (L - 1) 1 HLo 1=false)(hb:chkB B [] Q Z (L - 1) 1 HHi 0=false):ImpB2 B 1 Z L:=
 impB2_two (reqW:=[]) hS (λ _ h=>False.elim (List.not_mem_nil h)) hp hL hQ h0 ha hb
lemma sym1 {Is:Y ℕ}{Q:LP}{Z L m0:ℕ}(hI:invI Is=true)(hZ:Nat.beq (Nat.land (mz Z) (mz 16)) (mz Z)=true)(hM:mirZOkRange Z (2*NN)=true)
 (hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 (rawSel Is) 1 e.1 e.2)(h0:chkB (rawSel Is) [] Q Z (L - 1) 0 FF 1=false)
 (hc:symCov Is Z [(m0,1)]=true)(ha:chkB (rawSel Is) [] Q Z (L - 1) 1 m0 1=false):ImpB2 (rawSel Is) 1 Z L:=
 impB2_sym2313 (Is:=Is) (reqAll:=false) hI hZ hM (λ h=>Bool.noConfusion h) hp hL hQ h0 hc (by intro p hp;simp only[B2,F2,E8] at hp;subst hp;exact ha)
lemma sym2 {Is:Y ℕ}{Q:LP}{Z L m0 m1:ℕ}(hI:invI Is=true)(hZ:Nat.beq (Nat.land (mz Z) (mz 16)) (mz Z)=true)(hM:mirZOkRange Z (2*NN)=true)
 (hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 (rawSel Is) 1 e.1 e.2)(h0:chkB (rawSel Is) [] Q Z (L - 1) 0 FF 1=false)
 (hc:symCov Is Z [(m0,1),(m1,0)]=true)(ha:chkB (rawSel Is) [] Q Z (L - 1) 1 m0 1=false)(hb:chkB (rawSel Is) [] Q Z (L - 1) 1 m1 0=false):ImpB2 (rawSel Is) 1 Z L:=
 impB2_sym2313 (Is:=Is) (reqAll:=false) hI hZ hM (λ h=>Bool.noConfusion h) hp hL hQ h0 hc (by
  intro p hp;simp only[B2,F2,E8] at hp;rcases hp with rfl|rfl
  · exact ha
  · exact hb)
lemma sym4 {Is:Y ℕ}{Q:LP}{Z L m0 m1 m2 m3:ℕ}(hI:invI Is=true)(hZ:Nat.beq (Nat.land (mz Z) (mz 16)) (mz Z)=true)(hM:mirZOkRange Z (2*NN)=true)
 (hp:pOk Z Q=true)(hL:L≤ 15)(hQ:∀ e∈Q,ImpB2 (rawSel Is) 1 e.1 e.2)(h0:chkB (rawSel Is) [] Q Z (L - 1) 0 FF 1=false)
 (hc:symCov Is Z [(m0,1),(m1,0),(m2,0),(m3,0)]=true)(ha:chkB (rawSel Is) [] Q Z (L - 1) 1 m0 1=false)(hb:chkB (rawSel Is) [] Q Z (L - 1) 1 m1 0=false)
 (hc':chkB (rawSel Is) [] Q Z (L - 1) 1 m2 0=false)(hd:chkB (rawSel Is) [] Q Z (L - 1) 1 m3 0=false):ImpB2 (rawSel Is) 1 Z L:=
 impB2_sym2313 (Is:=Is) (reqAll:=false) hI hZ hM (λ h=>Bool.noConfusion h) hp hL hQ h0 hc (by
  intro p hp;simp only[B2,F2,E8] at hp;rcases hp with rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc'
  · exact hd)
def I12 : Y ℕ:=[0,1,2,3,4,5,6,7,8,9,10,11]
def I10 : Y ℕ:=[0,2,3,5,6,7,8,9,10,11]
def I_c0 : Y ℕ:=[0,2,3,5,7,8,9,10,11]
def I_c1 : Y ℕ:=[0,2,3,5,6,8,9,10,11]
def I_c2 : Y ℕ:=[0,2,3,5,6,7,9,10,11]
def I_c3 : Y ℕ:=[0,2,3,5,6,7,8,10,11]
def I_c4 : Y ℕ:=[0,2,3,5,6,7,8,9,11]
def I_c5 : Y ℕ:=[0,2,3,5,6,7,8,9,10]
def B12 : Y ℕ:=rawSel I12
def B10 : Y ℕ:=rawSel I10
def B_c0 : Y ℕ:=rawSel I_c0
def B_c1 : Y ℕ:=rawSel I_c1
def B_c2 : Y ℕ:=rawSel I_c2
def B_c3 : Y ℕ:=rawSel I_c3
def B_c4 : Y ℕ:=rawSel I_c4
def B_c5 : Y ℕ:=rawSel I_c5
lemma hS10 : ∀ w∈B10,w∈rawP:=rawSel_sub (by decide)
lemma hSc0 : ∀ w∈B_c0,w∈rawP:=rawSel_sub (by decide)
lemma hSc1 : ∀ w∈B_c1,w∈rawP:=rawSel_sub (by decide)
lemma hSc2 : ∀ w∈B_c2,w∈rawP:=rawSel_sub (by decide)
lemma hSc4 : ∀ w∈B_c4,w∈rawP:=rawSel_sub (by decide)
lemma hSc5 : ∀ w∈B_c5,w∈rawP:=rawSel_sub (by decide)
def T0 : LP:=[]
lemma hT0 : ∀ e∈T0,ImpB2 B10 1 e.1 e.2:=by intro _ h;cases h
def U6_0 : LP:=[(470,6),(474,6),(726,6),(1238,6),(1266,6),(1366,6),(1434,6),(1686,6),(2261,6),(2262,6),(2387,6),(2389,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l6_0 : U6_0.all (λ e=>okEB2 B10 1 (pr T0 e.1) e)=true:=by decide +kernel
lemma h6_0 : ∀ e∈U6_0,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l6_0 hT0
def U6_1 : LP:=[(2390,6),(2451,6),(2454,6),(2458,6),(2460,6),(2710,6),(2716,6),(3250,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l6_1 : U6_1.all (λ e=>okEB2 B10 1 (pr T0 e.1) e)=true:=by decide +kernel
lemma h6_1 : ∀ e∈U6_1,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l6_1 hT0
def U6 : LP:=U6_0++U6_1
lemma hU6 : ∀ e∈U6,ImpB2 B10 1 e.1 e.2:=apIB2 (h6_0) h6_1
def V6 : LP:=[(858,6),(854,6),(730,6),(1626,6),(1650,6),(1370,6),(1814,6),(1690,6),(2649,6),(2650,6),(2393,6),(2394,6),(2835,6),(2842,6),(2838,6),(2844,6),(2714,6),(3634,6)]
lemma hV6 : ∀ e∈V6,ImpB2 B10 1 e.1 e.2:=symmAll2313 (Is:=I10) (by decide +kernel) hU6
def T1 : LP:=U6++V6++T0
lemma hT1 : ∀ e∈T1,ImpB2 B10 1 e.1 e.2:=apIB2 (apIB2 hU6 hV6) hT0
def U5_0 : LP:=[(214,8),(339,7),(342,8),(412,7),(466,7),(1138,7),(1174,7),(1178,7),(1202,7),(1302,7),(1362,7),(1426,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l5_0 : U5_0.all (λ e=>okEB2 B10 1 (pr T1 e.1) e)=true:=by decide +kernel
lemma h5_0 : ∀ e∈U5_0,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l5_0 hT1
def U5_1 : LP:=[(2195,7),(2226,7),(2257,7),(2258,7),(2323,7),(2326,7),(2385,7),(2386,7),(2450,7),(2456,7),(2708,7),(3122,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l5_1 : U5_1.all (λ e=>okEB2 B10 1 (pr T1 e.1) e)=true:=by decide +kernel
lemma h5_1 : ∀ e∈U5_1,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l5_1 hT1
def U5_2 : LP:=[(3218,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l5_2 : U5_2.all (λ e=>okEB2 B10 1 (pr T1 e.1) e)=true:=by decide +kernel
lemma h5_2 : ∀ e∈U5_2,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l5_2 hT1
def U5 : LP:=U5_0++U5_1++U5_2
lemma hU5 : ∀ e∈U5,ImpB2 B10 1 e.1 e.2:=apIB2 (apIB2 (h5_0) h5_1) h5_2
def V5 : LP:=[(602,8),(346,8),(796,7),(850,7),(1562,7),(1558,7),(1586,7),(1306,7),(1810,7),(2579,7),(2610,7),(2641,7),(2642,7),(2330,7),(2834,7),(2836,7),(2712,7),(3602,7)]
lemma hV5 : ∀ e∈V5,ImpB2 B10 1 e.1 e.2:=symmAll2313 (Is:=I10) (by decide +kernel) hU5
def T2 : LP:=U5++V5++T1
lemma hT2 : ∀ e∈T2,ImpB2 B10 1 e.1 e.2:=apIB2 (apIB2 hU5 hV5) hT1
def U4_0 : LP:=[(209,8),(210,9),(212,9),(275,8),(284,8),(337,8),(338,10),(340,9),(1046,8),(1074,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l4_0 : U4_0.all (λ e=>okEB2 B10 1 (pr T2 e.1) e)=true:=by decide +kernel
lemma h4_0 : ∀ e∈U4_0,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l4_0 hT2
def U4_1 : LP:=[(1106,8),(1170,9),(1298,9),(2067,8),(2098,8),(2129,9),(2130,9),(2193,8),(2194,9),(2196,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l4_1 : U4_1.all (λ e=>okEB2 B10 1 (pr T2 e.1) e)=true:=by decide +kernel
lemma h4_1 : ∀ e∈U4_1,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l4_1 hT2
def U4_2 : LP:=[(2322,10),(2324,8),(2384,8),(2448,8),(3090,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l4_2 : U4_2.all (λ e=>okEB2 B10 1 (pr T2 e.1) e)=true:=by decide +kernel
lemma h4_2 : ∀ e∈U4_2,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l4_2 hT2
def U4 : LP:=U4_0++U4_1++U4_2
lemma hU4 : ∀ e∈U4,ImpB2 B10 1 e.1 e.2:=apIB2 (apIB2 (h4_0) h4_1) h4_2
def V4 : LP:=[(593,8),(594,9),(600,9),(344,9),(1050,8),(1554,9),(2577,8),(2578,9),(2584,8),(2328,8),(2832,8)]
lemma hV4 : ∀ e∈V4,ImpB2 B10 1 e.1 e.2:=symmAll2313 (Is:=I10) (by decide +kernel) hU4
def T3 : LP:=U4++V4++T2
lemma hT3 : ∀ e∈T3,ImpB2 B10 1 e.1 e.2:=apIB2 (apIB2 hU4 hV4) hT2
def U3_0 : LP:=[(19,9),(81,10),(146,10),(208,10),(273,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l3_0 : U3_0.all (λ e=>okEB2 B10 1 (pr T3 e.1) e)=true:=by decide +kernel
lemma h3_0 : ∀ e∈U3_0,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l3_0 hT3
def U3_1 : LP:=[(400,9),(1104,9),(2065,10),(2192,10)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma l3_1 : U3_1.all (λ e=>okEB2 B10 1 (pr T3 e.1) e)=true:=by decide +kernel
lemma h3_1 : ∀ e∈U3_1,ImpB2 B10 1 e.1 e.2:=okAllB2 hS10 l3_1 hT3
def U3 : LP:=U3_0++U3_1
lemma hU3 : ∀ e∈U3,ImpB2 B10 1 e.1 e.2:=apIB2 (h3_0) h3_1
def V3 : LP:=[(530,10),(592,10),(784,9),(2576,10)]
lemma hV3 : ∀ e∈V3,ImpB2 B10 1 e.1 e.2:=symmAll2313 (Is:=I10) (by decide +kernel) hU3
def q_82 : LP:=[(338,10),(210,9),(594,9),(2130,9),(214,8),(342,8),(346,8),(602,8),(1106,8),(339,7),(466,7),(850,7),(1138,7),(1362,7),(2258,7),(2386,7),(2642,7),(470,6),(474,6),(726,6)]
lemma inv_I10 : invI I10=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma mZ_82 : mirZOkRange 82 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_82_0 : chkB B10 [] q_82 82 10 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_82_1 : chkB B10 [] q_82 82 10 1 (mkH [32,88,96,108,120,125,157,194,250,310,311,348,399,404,473,513,525,550,562,606,618,675,687,727]) 1=false:=by decide +kernel
lemma hb_82 : ImpB2 B10 1 82 11:=sym1 inv_I10 (by decide +kernel) mZ_82 (by decide +kernel) (by decide) (fromT (by decide) hT3) lb_82_0 (by decide +kernel) lb_82_1
def q_274 : LP:=[(338,10),(2322,10),(1298,9),(342,8),(346,8),(275,8),(339,7),(466,7),(850,7),(1302,7),(1306,7),(1362,7),(1426,7),(1810,7),(2323,7),(2326,7),(2330,7),(2386,7),(2450,7),(2834,7)]
set_option maxRecDepth 100000 in
lemma mZ_274 : mirZOkRange 274 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_274_0 : chkB B10 [] q_274 274 10 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_274_1 : chkB B10 [] q_274 274 10 1 (mkH [152,197,237,257,271,302,305,311,362,365,379,410,424,443,455,484,515,529,551,596,656,670,701]) 1=false:=by decide +kernel
lemma hb_274 : ImpB2 B10 1 274 11:=sym1 inv_I10 (by decide +kernel) mZ_274 (by decide +kernel) (by decide) (fromT (by decide) hT3) lb_274_0 (by decide +kernel) lb_274_1
def q_1042 : LP:=[(1170,9),(1298,9),(1554,9),(1046,8),(1050,8),(1074,8),(1106,8),(3090,8),(1138,7),(1174,7),(1178,7),(1202,7),(1302,7),(1306,7),(1362,7),(1426,7),(1558,7),(1562,7),(1586,7),(1810,7)]
set_option maxRecDepth 100000 in
lemma mZ_1042 : mirZOkRange 1042 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_1042_0 : chkB B10 [] q_1042 1042 10 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_1042_1 : chkB B10 [] q_1042 1042 10 1 (mkH [8,97,173,183,241,283,351,370,437,459,566,720]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_1042_2 : chkB B10 [] q_1042 1042 10 1 (mkH [76,154,175,205,262,348,369,391,458,480,637]) 0=false:=by decide +kernel
lemma hb_1042 : ImpB2 B10 1 1042 11:=sym2 inv_I10 (by decide +kernel) mZ_1042 (by decide +kernel) (by decide) (fromT (by decide) hT3) lb_1042_0 (by decide +kernel) lb_1042_1 lb_1042_2
def q_2066 : LP:=[(2322,10),(2130,9),(2194,9),(2578,9),(2067,8),(2098,8),(3090,8),(2195,7),(2226,7),(2258,7),(2323,7),(2326,7),(2330,7),(2386,7),(2450,7),(2579,7),(2610,7),(2642,7),(2834,7),(3122,7)]
set_option maxRecDepth 100000 in
lemma mZ_2066 : mirZOkRange 2066 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_2066_0 : chkB B10 [] q_2066 2066 10 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_2066_1 : chkB B10 [] q_2066 2066 10 1 (mkH [74,79,89,129,152,220,226,262,296,330,353,399,430,453,467,469,490,537,560,600,621,670,689,712]) 1=false:=by decide +kernel
lemma hb_2066 : ImpB2 B10 1 2066 11:=sym1 inv_I10 (by decide +kernel) mZ_2066 (by decide +kernel) (by decide) (fromT (by decide) hT3) lb_2066_0 (by decide +kernel) lb_2066_1
def T4 : LP:=[(82,11),(274,11),(1042,11),(2066,11)]++U3++V3++T3
lemma hT4 : ∀ e∈T4,ImpB2 B10 1 e.1 e.2:=consIB2 hb_82 (consIB2 hb_274 (consIB2 hb_1042 (consIB2 hb_2066 (apIB2 (apIB2 hU3 hV3) hT3))))
def q_17 : LP:=[(81,10),(2065,10),(2129,9),(273,9),(209,8),(337,8),(593,8),(2193,8),(2577,8),(2257,7),(2385,7),(2641,7),(2261,6),(2389,6),(2393,6),(2649,6),(19,9),(2323,7),(2451,6),(2835,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_17 : okEB2 B10 1 q_17 (17,11)=true:=by decide +kernel
lemma hb_17 : ImpB2 B10 1 17 11:=impB2_okE hS10 lb_17 (fromT (by decide) hT4)
def q_18 : LP:=[(82,11),(274,11),(1042,11),(2066,11),(338,10),(2322,10),(146,10),(530,10),(210,9),(594,9),(1170,9),(1298,9),(1554,9),(2130,9),(2194,9),(2578,9),(214,8),(342,8),(346,8),(602,8)]
set_option maxRecDepth 100000 in
lemma mZ_18 : mirZOkRange 18 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_18_0 : chkB B10 [] q_18 18 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_18_1 : chkB B10 [] q_18 18 11 1 (mkH [4,84,118,167,215,236,309,358,420,461,533,581,626,674,694,724]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_18_2 : chkB B10 [] q_18 18 11 1 (mkH [32,95,166,175,223,238,327,381,429,510,554,603,645,693,717]) 0=false:=by decide +kernel
lemma hb_18 : ImpB2 B10 1 18 12:=sym2 inv_I10 (by decide +kernel) mZ_18 (by decide +kernel) (by decide) (fromT (by decide) hT4) lb_18_0 (by decide +kernel) lb_18_1 lb_18_2
def q_20 : LP:=[(212,9),(340,9),(284,8),(2196,8),(2324,8),(412,7),(796,7),(2708,7),(2836,7),(2261,6),(2389,6),(2460,6),(2716,6),(2844,6),(1046,8),(1174,7),(1302,7),(1558,7),(470,6),(726,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_20 : okEB2 B10 1 q_20 (20,11)=true:=by decide +kernel
lemma hb_20 : ImpB2 B10 1 20 11:=impB2_okE hS10 lb_20 (fromT (by decide) hT4)
lemma hb_24 : ImpB2 B10 1 24 11:=s23 (by decide +kernel) hb_20
def q_80 : LP:=[(82,11),(81,10),(208,10),(592,10),(338,10),(212,9),(340,9),(344,9),(600,9),(2129,9),(1104,9),(2130,9),(209,8),(337,8),(593,8),(2384,8),(2257,7),(2385,7),(2641,7),(2261,6)]
set_option maxRecDepth 100000 in
lemma mZ_80 : mirZOkRange 80 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_80_0 : chkB B10 [] q_80 80 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_80_1 : chkB B10 [] q_80 80 11 1 (mkH [37,139,155,219,295,359,403,483,550,614,630,656]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_80_2 : chkB B10 [] q_80 80 11 1 (mkH [63,145,171,221,318,375,467,491,576,623,640,664]) 0=false:=by decide +kernel
lemma hb_80 : ImpB2 B10 1 80 12:=sym2 inv_I10 (by decide +kernel) mZ_80 (by decide +kernel) (by decide) (fromT (by decide) hT4) lb_80_0 (by decide +kernel) lb_80_1 lb_80_2
def q_144 : LP:=[(208,10),(2192,10),(212,9),(146,10),(400,9),(1170,9),(209,8),(2193,8),(2196,8),(2448,8),(412,7),(2257,7),(2456,7),(2708,7),(2712,7),(2261,6),(2460,6),(2716,6),(466,7),(1174,7)]
set_option maxRecDepth 20000000 in
lemma lb_144_0 : chkB B10 [] q_144 144 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_144_1 : chkB B10 [] q_144 144 11 1 HLo 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_144_2 : chkB B10 [] q_144 144 11 1 HHi 0=false:=by decide +kernel
lemma hb_144 : ImpB2 B10 1 144 12:=t2 hS10 (by decide +kernel) (by decide) (fromT (by decide) hT4) lb_144_0 lb_144_1 lb_144_2
lemma hb_528 : ImpB2 B10 1 528 12:=s23 (by decide +kernel) hb_144
def q_272 : LP:=[(274,11),(338,10),(2322,10),(340,9),(344,9),(273,9),(400,9),(784,9),(1298,9),(284,8),(337,8),(2324,8),(2328,8),(2384,8),(2448,8),(2832,8),(412,7),(796,7),(2385,7),(2456,7)]
set_option maxRecDepth 100000 in
lemma mZ_272 : mirZOkRange 272 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_272_0 : chkB B10 [] q_272 272 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_272_1 : chkB B10 [] q_272 272 11 1 (mkH [1,49,169,202,217,323,368,430,521,581,690,720]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_272_2 : chkB B10 [] q_272 272 11 1 (mkH [19,155,172,215,250,353,370,519,524,689,692,722]) 0=false:=by decide +kernel
lemma hb_272 : ImpB2 B10 1 272 12:=sym2 inv_I10 (by decide +kernel) mZ_272 (by decide +kernel) (by decide) (fromT (by decide) hT4) lb_272_0 (by decide +kernel) lb_272_1 lb_272_2
def q_2064 : LP:=[(2066,11),(2065,10),(2192,10),(2576,10),(2322,10),(2129,9),(2130,9),(2193,8),(2196,8),(2324,8),(2328,8),(2384,8),(2448,8),(2577,8),(2584,8),(2832,8),(2257,7),(2385,7),(2456,7),(2641,7)]
set_option maxRecDepth 100000 in
lemma mZ_2064 : mirZOkRange 2064 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lb_2064_0 : chkB B10 [] q_2064 2064 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_2064_1 : chkB B10 [] q_2064 2064 11 1 (mkH [21,96,145,220,241,359,465,578,684]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lb_2064_2 : chkB B10 [] q_2064 2064 11 1 (mkH [49,122,188,235,341,439,512,676,731]) 0=false:=by decide +kernel
lemma hb_2064 : ImpB2 B10 1 2064 12:=sym2 inv_I10 (by decide +kernel) mZ_2064 (by decide +kernel) (by decide) (fromT (by decide) hT4) lb_2064_0 (by decide +kernel) lb_2064_1 lb_2064_2
def T10 : LP:=[(17,11),(18,12),(20,11),(24,11),(80,12),(144,12),(528,12),(272,12),(2064,12)]++T4
lemma hT10 : ∀ e∈T10,ImpB2 B10 1 e.1 e.2:=consIB2 hb_17 (consIB2 hb_18 (consIB2 hb_20 (consIB2 hb_24 (consIB2 hb_80 (consIB2 hb_144 (consIB2 hb_528 (consIB2 hb_272 (consIB2 hb_2064 (hT4)))))))))
def Tc1_0 : LP:=T10
lemma hTc1_0 : ∀ e∈Tc1_0,ImpB2 B_c1 1 e.1 e.2:=subT (subSel (by decide)) hT10
def qc1_788 : LP:=[(796,7),(2836,7),(2844,6),(854,6),(1814,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc1_788 : okEB2 B_c1 1 qc1_788 (788,10)=true:=by decide +kernel
lemma hc1_788 : ImpB2 B_c1 1 788 10:=impB2_okE hSc1 lc1_788 (fromT (by decide) hTc1_0)
def Tc1_1 : LP:=[(788,10)]++Tc1_0
lemma hTc1_1 : ∀ e∈Tc1_1,ImpB2 B_c1 1 e.1 e.2:=consIB2 hc1_788 (hTc1_0)
def qc1_276 : LP:=[(788,10),(340,9),(284,8),(2324,8),(796,7),(2836,7),(2389,6),(2844,6),(1302,7),(854,6),(1366,6),(1814,6),(2390,6),(2460,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc1_276 : okEB2 B_c1 1 qc1_276 (276,11)=true:=by decide +kernel
lemma hc1_276 : ImpB2 B_c1 1 276 11:=impB2_okE hSc1 lc1_276 (fromT (by decide) hTc1_1)
def qc1_336 : LP:=[(338,10),(340,9),(344,9),(337,8),(2384,8),(2385,7),(2389,6),(2393,6),(850,7),(1362,7),(854,6),(858,6),(1366,6),(1370,6),(2390,6),(2394,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc1_336 : okEB2 B_c1 1 qc1_336 (336,11)=true:=by decide +kernel
lemma hc1_336 : ImpB2 B_c1 1 336 11:=impB2_okE hSc1 lc1_336 (fromT (by decide) hTc1_1)
def qc1_1296 : LP:=[(1298,9),(1302,7),(1306,7),(1362,7),(1810,7),(1366,6),(1370,6),(1814,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc1_1296 : okEB2 B_c1 1 qc1_1296 (1296,11)=true:=by decide +kernel
lemma hc1_1296 : ImpB2 B_c1 1 1296 11:=impB2_okE hSc1 lc1_1296 (fromT (by decide) hTc1_1)
def qc1_2320 : LP:=[(2322,10),(2324,8),(2328,8),(2384,8),(2832,8),(2385,7),(2836,7),(2389,6),(2393,6),(2844,6),(2323,7),(2390,6),(2394,6),(2460,6),(2835,6),(2842,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc1_2320 : okEB2 B_c1 1 qc1_2320 (2320,11)=true:=by decide +kernel
lemma hc1_2320 : ImpB2 B_c1 1 2320 11:=impB2_okE hSc1 lc1_2320 (fromT (by decide) hTc1_1)
def Tc1_2 : LP:=[(276,11),(336,11),(1296,11),(2320,11)]++Tc1_1
lemma hTc1_2 : ∀ e∈Tc1_2,ImpB2 B_c1 1 e.1 e.2:=consIB2 hc1_276 (consIB2 hc1_336 (consIB2 hc1_1296 (consIB2 hc1_2320 (hTc1_1))))
def qd_c1 : LP:=[(276,11),(336,11),(1296,11),(2320,11),(788,10),(274,11),(340,9),(344,9),(273,9),(784,9),(284,8),(337,8),(2324,8),(2328,8),(2384,8),(2832,8),(796,7),(2385,7),(2836,7),(2389,6),(2393,6),(2844,6),(850,7),(1302,7)]
set_option maxRecDepth 20000000 in
lemma ld_c1_0 : chkB B_c1 [] qd_c1 272 12 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c1_1 : chkB B_c1 [] qd_c1 272 12 1 HLo 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c1_2 : chkB B_c1 [] qd_c1 272 12 1 HHi 0=false:=by decide +kernel
lemma hs_c1 : ImpB2 B_c1 1 272 13:=t2 hSc1 (by decide +kernel) (by decide) (fromT (by decide) hTc1_2) ld_c1_0 ld_c1_1 ld_c1_2
lemma hd_c1 : ImpB2 B_c1 1 16 14:=ImpB2_cut (w:=rawP.getD 8 0) (Z':=272) (by decide +kernel) (ImpB2_clash (i:=13) (j:=14) (by decide +kernel)) hs_c1
def Tc2_0 : LP:=T10
lemma hTc2_0 : ∀ e∈Tc2_0,ImpB2 B_c2 1 e.1 e.2:=subT (subSel (by decide)) hT10
def qc2_660 : LP:=[(2708,7),(2716,6),(726,6),(1686,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc2_660 : okEB2 B_c2 1 qc2_660 (660,10)=true:=by decide +kernel
lemma hc2_660 : ImpB2 B_c2 1 660 10:=impB2_okE hSc2 lc2_660 (fromT (by decide) hTc2_0)
lemma hc2_664 : ImpB2 B_c2 1 664 10:=s23 (by decide +kernel) hc2_660
def Tc2_1 : LP:=[(660,10),(664,10)]++Tc2_0
lemma hTc2_1 : ∀ e∈Tc2_1,ImpB2 B_c2 1 e.1 e.2:=consIB2 hc2_660 (consIB2 hc2_664 (hTc2_0))
def qc2_656 : LP:=[(660,10),(664,10),(2708,7),(2712,7),(2716,6),(726,6),(730,6),(1686,6),(1690,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc2_656 : okEB2 B_c2 1 qc2_656 (656,11)=true:=by decide +kernel
lemma hc2_656 : ImpB2 B_c2 1 656 11:=impB2_okE hSc2 lc2_656 (fromT (by decide) hTc2_1)
def qc2_1168 : LP:=[(1170,9),(1174,7),(1178,7),(1202,7),(3218,7),(1238,6),(1266,6),(1686,6),(1690,6),(3250,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc2_1168 : okEB2 B_c2 1 qc2_1168 (1168,11)=true:=by decide +kernel
lemma hc2_1168 : ImpB2 B_c2 1 1168 11:=impB2_okE hSc2 lc2_1168 (fromT (by decide) hTc2_1)
lemma hc2_1552 : ImpB2 B_c2 1 1552 11:=s23 (by decide +kernel) hc2_1168
def qc2_2192 : LP:=[(2194,9),(2193,8),(2196,8),(2257,7),(2708,7),(2712,7),(2261,6),(2716,6),(2226,7),(2258,7),(2456,7),(3218,7),(2262,6),(2460,6),(3250,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc2_2192 : okEB2 B_c2 1 qc2_2192 (2192,11)=true:=by decide +kernel
lemma hc2_2192 : ImpB2 B_c2 1 2192 11:=impB2_okE hSc2 lc2_2192 (fromT (by decide) hTc2_1)
lemma hc2_2576 : ImpB2 B_c2 1 2576 11:=s23 (by decide +kernel) hc2_2192
def Tc2_2 : LP:=[(656,11),(1168,11),(1552,11),(2192,11),(2576,11)]++Tc2_1
lemma hTc2_2 : ∀ e∈Tc2_2,ImpB2 B_c2 1 e.1 e.2:=consIB2 hc2_656 (consIB2 hc2_1168 (consIB2 hc2_1552 (consIB2 hc2_2192 (consIB2 hc2_2576 (hTc2_1)))))
def qd_c2 : LP:=[(656,11),(1552,11),(2576,11),(660,10),(664,10),(592,10),(600,9),(530,10),(593,8),(2577,8),(2584,8),(2641,7),(2708,7),(2712,7),(2649,6),(2716,6),(796,7),(1558,7),(1562,7),(1586,7),(2610,7),(2642,7),(2836,7),(3602,7)]
set_option maxRecDepth 20000000 in
lemma ld_c2_0 : chkB B_c2 [] qd_c2 528 12 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c2_1 : chkB B_c2 [] qd_c2 528 12 1 HLo 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c2_2 : chkB B_c2 [] qd_c2 528 12 1 HHi 0=false:=by decide +kernel
lemma hs_c2 : ImpB2 B_c2 1 528 13:=t2 hSc2 (by decide +kernel) (by decide) (fromT (by decide) hTc2_2) ld_c2_0 ld_c2_1 ld_c2_2
lemma hd_c2 : ImpB2 B_c2 1 16 14:=ImpB2_cut (w:=rawP.getD 9 0) (Z':=528) (by decide +kernel) (ImpB2_clash (i:=20) (j:=21) (by decide +kernel)) hs_c2
def Tc5_0 : LP:=T10
lemma hTc5_0 : ∀ e∈Tc5_0,ImpB2 B_c5 1 e.1 e.2:=subT (subSel (by decide)) hT10
def qc5_336 : LP:=[(338,10),(340,9),(344,9),(337,8),(466,7),(850,7),(1362,7),(470,6),(474,6),(854,6),(858,6),(1366,6),(1370,6),(2389,6),(2393,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc5_336 : okEB2 B_c5 1 qc5_336 (336,11)=true:=by decide +kernel
lemma hc5_336 : ImpB2 B_c5 1 336 11:=impB2_okE hSc5 lc5_336 (fromT (by decide) hTc5_0)
def qc5_1104 : LP:=[(1106,8),(1138,7),(1362,7),(1238,6),(1266,6),(1366,6),(1370,6),(1626,6),(1650,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc5_1104 : okEB2 B_c5 1 qc5_1104 (1104,11)=true:=by decide +kernel
lemma hc5_1104 : ImpB2 B_c5 1 1104 11:=impB2_okE hSc5 lc5_1104 (fromT (by decide) hTc5_0)
def Tc5_1 : LP:=[(336,11),(1104,11)]++Tc5_0
lemma hTc5_1 : ∀ e∈Tc5_1,ImpB2 B_c5 1 e.1 e.2:=consIB2 hc5_336 (consIB2 hc5_1104 (hTc5_0))
def qd_c5 : LP:=[(336,11),(1104,11),(82,11),(81,10),(208,10),(592,10),(212,9),(340,9),(344,9),(600,9),(209,8),(337,8),(593,8),(466,7),(850,7),(1138,7),(1362,7),(470,6),(474,6),(726,6),(730,6),(854,6),(858,6),(1238,6)]
lemma inv_I_c5 : invI I_c5=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma ld_c5_0 : chkB B_c5 [] qd_c5 80 12 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c5_1 : chkB B_c5 [] qd_c5 80 12 1 (mkH [37,145,171,295,375,483,550,623,656]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c5_2 : chkB B_c5 [] qd_c5 80 12 1 (mkH [63,155,221,318,403,491,576,630,664]) 0=false:=by decide +kernel
lemma hs_c5 : ImpB2 B_c5 1 80 13:=sym2 inv_I_c5 (by decide +kernel) mZ_80 (by decide +kernel) (by decide) (fromT (by decide) hTc5_1) ld_c5_0 (by decide +kernel) ld_c5_1 ld_c5_2
lemma hd_c5 : ImpB2 B_c5 1 16 14:=ImpB2_cut (w:=rawP.getD 6 0) (Z':=80) (by decide +kernel) (ImpB2_clash (i:=30) (j:=35) (by decide +kernel)) hs_c5
def Tc4_0 : LP:=T10
lemma hTc4_0 : ∀ e∈Tc4_0,ImpB2 B_c4 1 e.1 e.2:=subT (subSel (by decide)) hT10
def qc4_2129 : LP:=[(2257,7),(2385,7),(2641,7),(2261,6),(2389,6),(2393,6),(2649,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2129 : okEB2 B_c4 1 qc4_2129 (2129,11)=true:=by decide +kernel
lemma hc4_2129 : ImpB2 B_c4 1 2129 11:=impB2_okE hSc4 lc4_2129 (fromT (by decide) hTc4_0)
def Tc4_1 : LP:=[(2129,11)]++Tc4_0
lemma hTc4_1 : ∀ e∈Tc4_1,ImpB2 B_c4 1 e.1 e.2:=consIB2 hc4_2129 (hTc4_0)
def qc4_2065 : LP:=[(2129,11),(2193,8),(2577,8),(2257,7),(2385,7),(2641,7),(2261,6),(2389,6),(2393,6),(2649,6),(2067,8),(2323,7),(2451,6),(2835,6)]
lemma inv_I_c4 : invI I_c4=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma mZ_2065 : mirZOkRange 2065 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lc4_2065_0 : chkB B_c4 [] qc4_2065 2065 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2065_1 : chkB B_c4 [] qc4_2065 2065 11 1 (mkH [42,89,185,321,451,620,715]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2065_2 : chkB B_c4 [] qc4_2065 2065 11 1 (mkH [59,166,261,344,546,623]) 0=false:=by decide +kernel
lemma hc4_2065 : ImpB2 B_c4 1 2065 12:=sym2 inv_I_c4 (by decide +kernel) mZ_2065 (by decide +kernel) (by decide) (fromT (by decide) hTc4_1) lc4_2065_0 (by decide +kernel) lc4_2065_1 lc4_2065_2
def qc4_2192 : LP:=[(2194,9),(2193,8),(2196,8),(2448,8),(2257,7),(2456,7),(2708,7),(2712,7),(2261,6),(2460,6),(2716,6),(2226,7),(2258,7),(2262,6),(2451,6),(2454,6)]
set_option maxRecDepth 20000000 in
lemma lc4_2192_0 : chkB B_c4 [] qc4_2192 2192 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2192_1 : chkB B_c4 [] qc4_2192 2192 11 1 HLo 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2192_2 : chkB B_c4 [] qc4_2192 2192 11 1 HHi 0=false:=by decide +kernel
lemma hc4_2192 : ImpB2 B_c4 1 2192 12:=t2 hSc4 (by decide +kernel) (by decide) (fromT (by decide) hTc4_1) lc4_2192_0 lc4_2192_1 lc4_2192_2
lemma hc4_2576 : ImpB2 B_c4 1 2576 12:=s23 (by decide +kernel) hc4_2192
def qc4_2320 : LP:=[(2322,10),(2324,8),(2328,8),(2384,8),(2448,8),(2832,8),(2385,7),(2456,7),(2836,7),(2389,6),(2393,6),(2460,6),(2844,6),(2323,7),(2390,6),(2394,6),(2451,6),(2454,6)]
set_option maxRecDepth 100000 in
lemma mZ_2320 : mirZOkRange 2320 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lc4_2320_0 : chkB B_c4 [] qc4_2320 2320 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2320_1 : chkB B_c4 [] qc4_2320 2320 11 1 (mkH [99,274,347,458,465,586,711]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc4_2320_2 : chkB B_c4 [] qc4_2320 2320 11 1 (mkH [212,279,352,463,527,638]) 0=false:=by decide +kernel
lemma hc4_2320 : ImpB2 B_c4 1 2320 12:=sym2 inv_I_c4 (by decide +kernel) mZ_2320 (by decide +kernel) (by decide) (fromT (by decide) hTc4_1) lc4_2320_0 (by decide +kernel) lc4_2320_1 lc4_2320_2
def Tc4_2 : LP:=[(2065,12),(2192,12),(2576,12),(2320,12)]++Tc4_1
lemma hTc4_2 : ∀ e∈Tc4_2,ImpB2 B_c4 1 e.1 e.2:=consIB2 hc4_2065 (consIB2 hc4_2192 (consIB2 hc4_2576 (consIB2 hc4_2320 (hTc4_1))))
def qd_c4 : LP:=[(2065,12),(2192,12),(2320,12),(2576,12),(2129,11),(2066,11),(2130,9),(2193,8),(2196,8),(2324,8),(2328,8),(2384,8),(2448,8),(2577,8),(2584,8),(2832,8),(2257,7),(2385,7),(2456,7),(2641,7),(2708,7),(2712,7),(2836,7),(2261,6)]
set_option maxRecDepth 20000000 in
lemma ld_c4_0 : chkB B_c4 [] qd_c4 2064 12 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c4_1 : chkB B_c4 [] qd_c4 2064 12 1 (mkH [21,96,122,145,220,235,241,341,359,439,512,578,676,731]) 1=false:=by decide +kernel
lemma hs_c4 : ImpB2 B_c4 1 2064 13:=sym1 inv_I_c4 (by decide +kernel) mZ_2064 (by decide +kernel) (by decide) (fromT (by decide) hTc4_2) ld_c4_0 (by decide +kernel) ld_c4_1
lemma hd_c4 : ImpB2 B_c4 1 16 14:=ImpB2_cut (w:=rawP.getD 11 0) (Z':=2064) (by decide +kernel) (ImpB2_clash (i:=10) (j:=11) (by decide +kernel)) hs_c4
def Tc0_0 : LP:=T10
lemma hTc0_0 : ∀ e∈Tc0_0,ImpB2 B_c0 1 e.1 e.2:=subT (subSel (by decide)) hT10
def qc0_1168 : LP:=[(1170,9),(1174,7),(1178,7),(1202,7),(1426,7),(3218,7),(1434,6),(1686,6),(1690,6),(3250,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc0_1168 : okEB2 B_c0 1 qc0_1168 (1168,11)=true:=by decide +kernel
lemma hc0_1168 : ImpB2 B_c0 1 1168 11:=impB2_okE hSc0 lc0_1168 (fromT (by decide) hTc0_0)
lemma hc0_1552 : ImpB2 B_c0 1 1552 11:=s23 (by decide +kernel) hc0_1168
def qc0_1296 : LP:=[(1298,9),(1302,7),(1306,7),(1426,7),(1810,7),(1434,6),(1814,6)]
lemma inv_I_c0 : invI I_c0=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma mZ_1296 : mirZOkRange 1296 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lc0_1296_0 : chkB B_c0 [] qc0_1296 1296 10 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc0_1296_1 : chkB B_c0 [] qc0_1296 1296 10 1 (mkH [41,111,112,123,193,235,246,269,317,329,392,463,474]) 1=false:=by decide +kernel
lemma hc0_1296 : ImpB2 B_c0 1 1296 11:=sym1 inv_I_c0 (by decide +kernel) mZ_1296 (by decide +kernel) (by decide) (fromT (by decide) hTc0_0) lc0_1296_0 (by decide +kernel) lc0_1296_1
def qc0_2192 : LP:=[(2194,9),(2193,8),(2196,8),(2448,8),(2456,7),(2708,7),(2712,7),(2460,6),(2716,6),(2226,7),(3218,7),(2261,6),(2451,6),(2454,6),(3250,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc0_2192 : okEB2 B_c0 1 qc0_2192 (2192,11)=true:=by decide +kernel
lemma hc0_2192 : ImpB2 B_c0 1 2192 11:=impB2_okE hSc0 lc0_2192 (fromT (by decide) hTc0_0)
lemma hc0_2576 : ImpB2 B_c0 1 2576 11:=s23 (by decide +kernel) hc0_2192
def qc0_2320 : LP:=[(2322,10),(2324,8),(2328,8),(2448,8),(2832,8),(2456,7),(2836,7),(2460,6),(2844,6),(2323,7),(2389,6),(2393,6),(2451,6),(2454,6),(2835,6),(2842,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc0_2320 : okEB2 B_c0 1 qc0_2320 (2320,11)=true:=by decide +kernel
lemma hc0_2320 : ImpB2 B_c0 1 2320 11:=impB2_okE hSc0 lc0_2320 (fromT (by decide) hTc0_0)
def Tc0_1 : LP:=[(1168,11),(1552,11),(1296,11),(2192,11),(2576,11),(2320,11)]++Tc0_0
lemma hTc0_1 : ∀ e∈Tc0_1,ImpB2 B_c0 1 e.1 e.2:=consIB2 hc0_1168 (consIB2 hc0_1552 (consIB2 hc0_1296 (consIB2 hc0_2192 (consIB2 hc0_2576 (consIB2 hc0_2320 (hTc0_0))))))
def qc0_1040 : LP:=[(1168,11),(1296,11),(1552,11),(1042,11),(1046,8),(1050,8),(1074,8),(3090,8),(1174,7),(1178,7),(1202,7),(1302,7),(1306,7),(1426,7),(1558,7),(1562,7),(1586,7),(1810,7)]
set_option maxRecDepth 100000 in
lemma mZ_1040 : mirZOkRange 1040 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma lc0_1040_0 : chkB B_c0 [] qc0_1040 1040 11 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma lc0_1040_1 : chkB B_c0 [] qc0_1040 1040 11 1 (mkH [98,113,148,172,363,378,400,413,437,596,600,609,635,650,659,674,709,718]) 1=false:=by decide +kernel
lemma hc0_1040 : ImpB2 B_c0 1 1040 12:=sym1 inv_I_c0 (by decide +kernel) mZ_1040 (by decide +kernel) (by decide) (fromT (by decide) hTc0_1) lc0_1040_0 (by decide +kernel) lc0_1040_1
def Tc0_2 : LP:=[(1040,12)]++Tc0_1
lemma hTc0_2 : ∀ e∈Tc0_2,ImpB2 B_c0 1 e.1 e.2:=consIB2 hc0_1040 (hTc0_1)
def qd_c0 : LP:=[(144,12),(272,12),(528,12),(1040,12),(2064,12),(1168,11),(1296,11),(1552,11),(2192,11),(2320,11),(2576,11),(18,12),(17,11),(20,11),(24,11),(2065,10),(273,9),(400,9),(784,9),(212,9),(340,9),(344,9),(600,9),(284,8)]
set_option maxRecDepth 100000 in
lemma mZ_16 : mirZOkRange 16 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
lemma ld_c0_0 : chkB B_c0 [] qd_c0 16 13 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c0_1 : chkB B_c0 [] qd_c0 16 13 1 (mkH [2,183,245,336,532,706]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c0_2 : chkB B_c0 [] qd_c0 16 13 1 (mkH [17,218,293,337,534,708]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c0_3 : chkB B_c0 [] qd_c0 16 13 1 (mkH [119,220,300,490,538,713]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma ld_c0_4 : chkB B_c0 [] qd_c0 16 13 1 (mkH [176,238,335,497,671,715]) 0=false:=by decide +kernel
lemma hd_c0 : ImpB2 B_c0 1 16 14:=sym4 inv_I_c0 (by decide +kernel) mZ_16 (by decide +kernel) (by decide) (fromT (by decide) hTc0_2) ld_c0_0 (by decide +kernel) ld_c0_1 ld_c0_2 ld_c0_3 ld_c0_4
lemma hd_c3 : ImpB2 B_c3 1 16 14:=ImpB2_symm (I1:=I_c1) (I2:=I_c3) symm2313_ok (by decide +kernel) hd_c1
def q_m0 : LP:=[(80,12),(144,12),(272,12),(528,12),(2064,12),(18,12),(17,11),(20,11),(24,11),(1042,11),(81,10),(208,10),(592,10),(2065,10),(2192,10),(2576,10),(338,10),(2322,10),(212,9),(340,9),(344,9),(600,9),(2129,9),(273,9)]
def req10 : Y ℕ:=B10.map (·&&&mz 16)
lemma deq_c0 : dropW B10 (rawP.getD 6 0)=B_c0:=by decide +kernel
lemma deq_c1 : dropW B10 (rawP.getD 7 0)=B_c1:=by decide +kernel
lemma deq_c2 : dropW B10 (rawP.getD 8 0)=B_c2:=by decide +kernel
lemma deq_c3 : dropW B10 (rawP.getD 9 0)=B_c3:=by decide +kernel
lemma deq_c4 : dropW B10 (rawP.getD 10 0)=B_c4:=by decide +kernel
lemma deq_c5 : dropW B10 (rawP.getD 11 0)=B_c5:=by decide +kernel
lemma hDrop10 : ∀ w∈B10,ImpB2 (dropW B10 w) 1 16 14:=by
 intro w hw;simp only[B10,I10,rawSel,List.map_cons,List.map_nil,B2,F2,E8] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact ImpB2_clash (i:=0) (j:=6) (by decide +kernel)
 · exact ImpB2_clash (i:=8) (j:=14) (by decide +kernel)
 · exact ImpB2_clash (i:=7) (j:=19) (by decide +kernel)
 · exact ImpB2_clash (i:=6) (j:=30) (by decide +kernel)
 · rw[deq_c0];exact hd_c0
 · rw[deq_c1];exact hd_c1
 · rw[deq_c2];exact hd_c2
 · rw[deq_c3];exact hd_c3
 · rw[deq_c4];exact hd_c4
 · rw[deq_c5];exact hd_c5
set_option maxRecDepth 20000000 in
lemma m0_0 : chkB B10 req10 q_m0 16 13 0 FF 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b0 : chkB B10 req10 q_m0 16 13 1 (mkH [302,335,17,183,218,245,265,503,713]) 1=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b1 : chkB B10 req10 q_m0 16 13 1 (mkH [220]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b2 : chkB B10 req10 q_m0 16 13 1 (mkH [337]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b3 : chkB B10 req10 q_m0 16 13 1 (mkH [119,176,238,84]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b4 : chkB B10 req10 q_m0 16 13 1 (mkH [708,490]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b5 : chkB B10 req10 q_m0 16 13 1 (mkH [534,497,715]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b6 : chkB B10 req10 q_m0 16 13 1 (mkH [706,336,620]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b7 : chkB B10 req10 q_m0 16 13 1 (mkH [293,2]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b8 : chkB B10 req10 q_m0 16 13 1 (mkH [671]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b9 : chkB B10 req10 q_m0 16 13 1 (mkH [258]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b10 : chkB B10 req10 q_m0 16 13 1 (mkH [532]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b11 : chkB B10 req10 q_m0 16 13 1 (mkH [538]) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 0 in
lemma m0_b12 : chkB B10 req10 q_m0 16 13 1 (mkH [300]) 0=false:=by decide +kernel
def M_m0 : LP:=[((mkH [302,335,17,183,218,245,265,503,713]),1),((mkH [220]),0),((mkH [337]),0),((mkH [119,176,238,84]),0),((mkH [708,490]),0),((mkH [534,497,715]),0),((mkH [706,336,620]),0),((mkH [293,2]),0),((mkH [671]),0),((mkH [258]),0),((mkH [532]),0),((mkH [538]),0),((mkH [300]),0)]
lemma h_M0_all10 : ImpB2 B10 1 16 14:=
 impB2_sym2313 (Is:=I10) (reqAll:=true) inv_I10 (by decide +kernel) mZ_16 (λ _=>hDrop10) (by decide +kernel) (by decide) (fromT (by decide) hT10) m0_0 (M:=M_m0) (by decide +kernel) (by
  intro p hp;simp only[M_m0,B2,F2,E8] at hp;rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact m0_b0
  · exact m0_b1
  · exact m0_b2
  · exact m0_b3
  · exact m0_b4
  · exact m0_b5
  · exact m0_b6
  · exact m0_b7
  · exact m0_b8
  · exact m0_b9
  · exact m0_b10
  · exact m0_b11
  · exact m0_b12)
lemma d41 : dropW (dropW B12 (rawP.getD 4 0)) (rawP.getD 1 0)=B10:=by decide +kernel
lemma d14 : dropW (dropW B12 (rawP.getD 1 0)) (rawP.getD 4 0)=B10:=by decide +kernel
lemma h12_18 : ImpB2 B12 1 18 12:=ImpB2_dropFlat (w:=rawP.getD 4 0) (by decide +kernel) (ImpB2_dropFlat (w:=rawP.getD 1 0) (by decide +kernel) (by rw[d41];exact hb_18))
lemma h_sub185 : ImpB2 B12 1 16 13:=ImpB2_cut (w:=rawP.getD 1 0) (Z':=18) (by decide +kernel) (ImpB2_dropFlat (w:=rawP.getD 4 0) (by decide +kernel) (by rw[d14];exact ImpB2_leL (by decide) h_M0_all10)) h12_18
lemma h_sub186 : ImpB2 B12 1 2 13:=ImpB2_symm (I1:=I12) (I2:=I12) symm14_ok (by decide +kernel) h_sub185
lemma h_root : ImpB2 B12 1 0 14:=ImpB2_cut (w:=rawP.getD 4 0) (Z':=16) (by decide +kernel) (ImpB2_cut (w:=rawP.getD 1 0) (Z':=2) (by decide +kernel) (by rw[d41];exact ImpB2_lift (by decide +kernel) h_M0_all10) (h_sub186.subB dropW_sub)) h_sub185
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
lemma ad {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma zj {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>ad (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[F3,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[w7 (J2 m),rd]
 · simp
lemma yn {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[D4,C1] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact zj m hw g
lemma iz (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma zi {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[iz];simp only[D8,Set.mem_singleton_iff] at e;simp only at d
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
lemma ym {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-zi m hb w g (hg g J8)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (C9 _ hx));rw[J1] at this;exact this
def isN : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>isN g.op).length
lemma af7 (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (ad hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (C9 _ hx);have rd:=λ i=>ad hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>isN g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[D4,C1] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl H8
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[D4,C1] at hx
    rcases hx with hx|rfl
    · exact A7 (hw x hx)
    · exact A5 rfl) (A7 h0) (A7 hm) n hu2 hT
  obtain⟨t,z⟩:=hg g J8;obtain⟨o,l⟩:=g;simp only[D8,Set.mem_singleton_iff] at t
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
     have h1:nN f+1≤ u:=by simpa[nN,D3,isN] using hu
     obtain⟨v,rfl⟩:∃ v,u=v+1:=⟨u - 1,by omega⟩;exact .un (rd i) (go v (by omega))
end circuit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af6 : mz 0< 2 ^ (2*NN):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xq : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.finRange 6).any λ i=>(List.finRange 6).any λ j => (rawP.map (λ x=>x.testBit k) == PEqualNP.Represents.oneEach i j) && (TG.testBit k == Nat.testBit 16380445745 (6*i.val+j.val)))=true:=by decide +kernel
theorem zt (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ i j:Fin 6,Circuit.eval ⟨gates,o⟩ (PEqualNP.Represents.oneEach i j)=Nat.testBit 16380445745 (6*i.val+j.val)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D6] at hx;obtain⟨w,_,rfl⟩:=hx;rw[F3,J2]
 have t:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=yn (mz 0) d;have h:=ad (S:={x|x&&&mz 0=x}) t (by simp) o;apply A8;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A1] at e1;rw[<-e1];have v:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A1]
 rw[v]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[F4]
  have f:k< 2*NN:=by
   by_contra hge
   have z:(mz 0).testBit k=false :=K4 (lt_of_lt_of_le af6 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[z] at hk;exact Bool.noConfusion hk
  have hm:=E3.1 xq k (K5.2 f);simp only[hk,H9,Bool.false_or,K2,A3,beq_iff_eq] at hm;obtain⟨i,_,j,_,n,h0⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=PEqualNP.Represents.oneEach i j:=by rw[<-n];simp only[List.map_map,Function.comp_def,A1,hk,F4]
  rw[<-iz,ym (mz 0) hk gates _ hD,e,h0];exact hf i j
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ i j:Fin 6,D.eval (PEqualNP.Represents.oneEach i j)=Nat.testBit 16380445745 (6*i.val+j.val)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D6] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A5 ⟨w,by simp[ak,hw],rfl⟩)
  (A7 (Set.mem_insert _ _)) (A7 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from af7 ⟨gates,o⟩];exact f) ⟨o,zt gates o d e⟩
def witness : PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,11]⟩,⟨.or,[8,7]⟩,⟨.or,[12,6]⟩,⟨.or,[8,0]⟩,⟨.or,[9,15]⟩,⟨.and,[16,14]⟩,⟨.or,[11,10]⟩,⟨.and,[13,3]⟩,⟨.or,[19,17]⟩,⟨.or,[10,20]⟩,⟨.and,[5,18]⟩,⟨.or,[21,5]⟩,⟨.not,[22]⟩,⟨.and,[24,23]⟩],25⟩
def wOp (m:Bool):PEqualNP.CircuitLowerBounds.GateOp->Bool|.and=>true|.or=>true|.not=>!m|_=>false
lemma w_chk : witness.gates.all (λ g=>wOp false g.op&&Nat.ble g.inputs.length 2)=true:=by decide +kernel
lemma w_ok : PEqualNP.MetaComplexity.FanInTwo witness:=by intro g hg;have h:=E3.1 w_chk g hg;simp only[A3,Nat.ble_eq] at h;obtain⟨op,l⟩:=g;cases op<;>simp_all[wOp]
lemma w_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness:=by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack;decide +kernel
lemma w_nc : PEqualNP.NotBracket.notCount witness≤ 1:=by decide +kernel
lemma w_size : witness.size≤ 14:=by decide +kernel
lemma w_rep : PEqualNP.Represents.Represents (λ(i j:Fin 6)=>Nat.testBit 16380445745 (6*i.val+j.val)) witness:=by unfold PEqualNP.Represents.Represents;decide +kernel
theorem lower : (∀ C:PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C -> PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C -> PEqualNP.NotBracket.notCount C≤ 1 -> PEqualNP.Represents.Represents (λ(i j:Fin 6)=>Nat.testBit 16380445745 (6*i.val+j.val)) C -> 14≤ C.size) :=
 λ D hD _ hn hf=>by
  by_contra hlt
  have hB12:B12=rawP:=rawSel_all
  have h0:ImpB [] 1 0 14:=ImpB2_rawP.1 (by rw[←hB12];exact h_root)
  exact h0 D.size (by omega) (bridgeB D hD 1 hn hf)
end PEqualNP.Outside.V_meta_124935__k14
open PEqualNP.Outside.V_meta_124935__k14 in
theorem PEqualNP.Outside.V_meta_124935__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16380445745 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16380445745 (6 * i.val + j.val)) C →
  14 ≤ C.size)) :=
  ⟨⟨witness,w_ok,w_rb,w_nc,w_size,w_rep⟩, lower⟩
