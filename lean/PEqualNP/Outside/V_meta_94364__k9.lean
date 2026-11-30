import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94364__k9

-- Gate restriction and input relabeling from lean/PEqualNP/Outside/V_meta_9978__k11.lean at
-- 8885ea76a8aaf8d6407a1727878b59dc58c1ddb5, restricted to the two used interfaces.
-- Adapted from L-meta-9349, L-meta-9129, TableSearch and ExactMaj3.
lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this

private def target (x : Fin 7 → Bool) : Bool :=
  (116096339484797855795957261814300891135 : ℕ).testBit (tableIndex x)

private def projected (x : Fin 6 → Bool) : Bool :=
  (1230908898283950879 : ℕ).testBit (tableIndex x)

private def witness : Circuit := ⟨[
  ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 8]⟩,
  ⟨.and, [1, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 11]⟩,
  ⟨.or, [10, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.not, [14]⟩], 15⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem upper : HasCircuitSize 7 target 9 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  have hv : ∀ a b c d e f g : Bool,
      witness.eval (List.ofFn ![a, b, c, d, e, f, g]) = target ![a, b, c, d, e, f, g] := by decide +kernel
  intro x
  have hvec : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] = x := by
    funext i
    fin_cases i <;> rfl
  simpa only [hvec] using hv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private def rotateInputs : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]

private def relocated (x : Fin 7 → Bool) : Bool := target (x ∘ rotateInputs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem transfer (t : ℕ) (h : HasCircuitSize 7 target t) :
    ∃ s : ℕ, s + 1 ≤ t ∧ HasCircuitSize 6 projected s := by
  have hdep : ∃ x : Fin 7 → Bool, relocated (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ relocated x :=
    ⟨![true, false, true, false, false, false, false], by decide +kernel⟩
  have hnc : ∃ x y : Fin 6 → Bool, relocated (Fin.snoc x true) ≠ relocated (Fin.snoc y true) :=
    ⟨![false, false, false, false, false, false], ![true, false, true, false, false, false], by decide +kernel⟩
  obtain ⟨s, hs, hsize⟩ := q115 6 relocated true t hdep hnc (yn rotateInputs target t h)
  have heq : (fun y : Fin 6 → Bool => relocated (Fin.snoc y true)) = projected := by
    have hv : ∀ a b c d e f : Bool,
        relocated (Fin.snoc ![a, b, c, d, e, f] true) = projected ![a, b, c, d, e, f] := by decide +kernel
    funext x
    have hvec : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
      funext i
      fin_cases i <;> rfl
    simpa only [hvec] using hv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  exact ⟨s, hs, heq ▸ hsize⟩

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

private abbrev ValidTarget (M : Model) := Valid 6 7 (rowFun 6 projected) (fun _ => True) M

private def active (M : Model) (k : ℕ) : List ℕ :=
  (List.range k).filter fun j => !decide (M.pad 6 j)

private def nots (M : Model) (k : ℕ) : List ℕ :=
  (active M k).filter fun j => M.op j == 3

private def sources (M : Model) (j : ℕ) : List ℕ :=
  if M.pad 6 j then [] else if M.op j = 3 then [M.s1 j] else [M.s1 j, M.s2 j]

private def references (M : Model) (k : ℕ) : List ℕ :=
  (List.range k).flatMap (sources M)

private theorem references_length (M : Model) (k : ℕ) :
    (references M k).length + (nots M k).length = 2 * (active M k).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hp : M.pad 6 k <;> by_cases hn : M.op k = 3 <;>
      simp [references, nots, active, sources, List.range_succ, hp, hn, List.filter_append,
        List.flatMap_append] at ih ⊢ <;> omega

private theorem notPad_of_not {M : Model} {j : ℕ} (h : M.op j = 3) : ¬M.pad 6 j := by
  intro hp
  unfold Model.pad at hp
  omega

private theorem sources_lt {M : Model} {s : ℕ} {g : ℕ → Bool}
    (hv : Valid 6 s g (fun _ => True) M) (hn : NF 6 s M)
    {j k : ℕ} (hj : j < s) (hk : k ∈ sources M j) : k < 6 + j := by
  unfold sources at hk
  split at hk
  · simp at hk
  · rename_i hp
    have h1 := hv.s1_le j hj
    have h2 := hv.s2_le j hj
    have hne := hn.noF j hj hp
    split at hk <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    · omega
    · omega

private theorem row_zero : rowFun 6 projected 0 = true := by decide +kernel
private theorem row_ones : rowFun 6 projected 63 = false := by decide +kernel

private theorem output_last {M : Model} (hv : ValidTarget M) (hn : NF 6 7 M) :
    M.so = 12 ∧ ¬M.pad 6 6 := by
  have hlast : ¬M.pad 6 6 := by
    intro h6
    have hall : ∀ j < 7, M.pad 6 j := by
      intro j hj
      interval_cases j
      all_goals repeat' first | exact h6 | apply hn.pre _ (by omega)
    by_cases hlow : M.so < 6
    · have h := hv.out_eq 0 trivial
      simp [Model.sv, hlow, row_zero] at h
    by_cases hvalid : M.so < 13
    · have h := hv.out_eq 63 trivial
      have hj : M.so - 6 < 7 := by omega
      have e := hv.w_eq (M.so - 6) hj 63 trivial
      have hop : M.op (M.so - 6) = 2 := (hall _ hj).1
      simp [Model.sv, hlow, show M.so < 6 + 7 by omega, row_ones, e, hop, gfun] at h
    · have h := hv.out_eq 0 trivial
      simp [Model.sv, hlow, show ¬M.so < 6 + 7 by omega, row_zero] at h
  exact ⟨(hn.out (by omega)).resolve_right hlast, hlast⟩

-- If all changes are isolated in the designated wires, equality propagates.
private theorem agree_wires {M : Model} {s : ℕ} {g : ℕ → Bool}
    (hv : Valid 6 s g (fun _ => True) M) (hn : NF 6 s M)
    (r t : ℕ) (except : ℕ → Prop)
    (hp : ∀ k < 6, ¬except k → r.testBit k = t.testBit k)
    (hg : ∀ j < s, ¬except (6 + j) → (∃ k ∈ sources M j, except k) → M.w j r = M.w j t) :
    ∀ k i : ℕ, k < 6 + i → i ≤ s → ¬except k → M.sv 6 i k r = M.sv 6 i k t := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik hi hk
    by_cases hb : k < 6
    · simp only [Model.sv, if_pos hb]
      exact hp k hb hk
    simp only [Model.sv, if_neg hb, if_pos hik]
    set j := k - 6 with hj
    have hj7 : j < s := by omega
    have hjk : k = 6 + j := by omega
    by_cases hreads : ∃ q ∈ sources M j, except q
    · exact hg j hj7 (hjk ▸ hk) hreads
    push Not at hreads
    by_cases hpad : M.pad 6 j
    · rw [hv.w_eq j hj7 r trivial, hv.w_eq j hj7 t trivial, hpad.1]
      rfl
    by_cases hnot : M.op j = 3
    · have hm : M.s1 j ∈ sources M j := by simp [sources, hpad, hnot]
      have h1 := sources_lt hv hn hj7 hm
      have he := ih (M.s1 j) (by omega) j h1 (by omega)
        (hreads _ (by simp [sources, hpad, hnot]))
      rw [hv.w_eq j hj7 r trivial, hv.w_eq j hj7 t trivial, hnot]
      simpa [gfun] using congrArg Bool.not he
    · have hm1 : M.s1 j ∈ sources M j := by simp [sources, hpad, hnot]
      have hm2 : M.s2 j ∈ sources M j := by simp [sources, hpad, hnot]
      have h1 := sources_lt hv hn hj7 hm1
      have h2 := sources_lt hv hn hj7 hm2
      rw [hv.w_eq j hj7 r trivial, hv.w_eq j hj7 t trivial,
        ih _ (by omega) j h1 (by omega) (hreads _ hm1),
        ih _ (by omega) j h2 (by omega) (hreads _ hm2)]

private def essentialRows (i : Fin 6) : ℕ × ℕ :=
  (![ (4, 5), (4, 6), (1, 5), (2, 10), (1, 17), (9, 41) ] : Fin 6 → ℕ × ℕ) i

private theorem essentialRows_ok : ∀ i : Fin 6,
    (∀ k : Fin 6, k ≠ i → (essentialRows i).1.testBit k = (essentialRows i).2.testBit k) ∧
    rowFun 6 projected (essentialRows i).1 ≠ rowFun 6 projected (essentialRows i).2 := by
  decide +kernel

private theorem input_covered {M : Model} {s : ℕ} {g : ℕ → Bool}
    (hv : Valid 6 s g (fun _ => True) M) (hn : NF 6 s M)
    (hg : ∀ r t, rowFun 6 projected r ≠ rowFun 6 projected t → g r ≠ g t)
    (ho : M.so = 6 + s - 1) (hs : 0 < s)
    (i : ℕ) (hi : i < 6) : i ∈ references M s := by
  by_contra hh
  let v : Fin 6 := ⟨i, hi⟩
  obtain ⟨hag, hsep⟩ := essentialRows_ok v
  have hhj : ∀ j < s, i ∉ sources M j := by
    intro j hj hi'
    apply hh
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hi'⟩
  apply hg _ _ hsep
  rw [← hv.out_eq _ trivial, ← hv.out_eq _ trivial]
  refine agree_wires hv hn _ _ (· = i) ?_ ?_ _ _ (by omega) (by omega) (by omega)
  · intro k hk hki
    exact hag ⟨k, hk⟩ (fun e => hki (congrArg Fin.val e))
  · rintro j hj _ ⟨k, hkm, rfl⟩
    exact (hhj j hj hkm).elim

private theorem gate_covered {M : Model} {s : ℕ} {g : ℕ → Bool}
    (hv : Valid 6 s g (fun _ => True) M) (hn : NF 6 s M)
    {i : ℕ} (hi : i + 1 < s) (hp : ¬M.pad 6 i) : (6 + i) ∈ references M s := by
  obtain ⟨j, hij, hj, hsrc⟩ := hn.used i (by omega) hp
  have hpadj : ¬M.pad 6 j := by
    intro h
    unfold Model.pad at h
    rcases hsrc with hsrc | hsrc <;> omega
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  by_cases hnot : M.op j = 3
  · have hs := hv.not_eq j hj hnot
    rcases hsrc with hs' | hs' <;> simp [sources, hpadj, hnot, show 6 + i = M.s1 j by omega]
  · rcases hsrc with hs' | hs' <;> simp [sources, hpadj, hnot, ← hs']

private def required (M : Model) : List ℕ :=
  List.range 6 ++ (active M 6).map (fun i => 6 + i)

private theorem required_nodup (M : Model) : (required M).Nodup := by
  unfold required
  rw [List.nodup_append]
  refine ⟨List.nodup_range, ?_, ?_⟩
  · exact ((List.nodup_range (n := 6)).filter _).map (fun _ _ h => Nat.add_left_cancel h)
  · intro a ha b hb hab
    simp only [List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    omega

private theorem references_nodup {M : Model} (hv : ValidTarget M) (hn : NF 6 7 M)
    (a b : ℕ) (ha : a < 7) (hb : b < 7) (hab : a ≠ b)
    (hoa : M.op a = 3) (hob : M.op b = 3) : (references M 7).Nodup := by
  classical
  have hlast := (output_last hv hn).2
  have hcover : (required M).toFinset ⊆ (references M 7).toFinset := by
    intro w hw
    simp only [List.mem_toFinset, required, List.mem_append, List.mem_range, List.mem_map] at hw ⊢
    rcases hw with h | ⟨j, hj, rfl⟩
    · exact input_covered hv hn (fun _ _ x => x) (output_last hv hn).1 (by omega) w h
    · have hh : j < 6 ∧ ¬M.pad 6 j := by simpa [active] using hj
      exact gate_covered hv hn (by omega) hh.2
  have hsz : (active M 7).length ≤ 7 := by
    simpa [active] using List.length_filter_le (fun j => !decide (M.pad 6 j)) (List.range 7)
  have hneg : 2 ≤ (nots M 7).length := by
    have hs : ({a, b} : Finset ℕ) ⊆ (nots M 7).toFinset := by
      intro j hj
      rcases (by simpa using hj : j = a ∨ j = b) with rfl | rfl
      · simp [nots, active, ha, hoa, notPad_of_not hoa]
      · simp [nots, active, hb, hob, notPad_of_not hob]
    have hs' := Finset.card_le_card hs
    have hc := List.toFinset_card_le (nots M 7)
    simp [hab] at hs'
    omega
  have hrlen : (required M).length = (active M 7).length + 5 := by
    have eq : (active M 7).length = (active M 6).length + 1 := by
      simp [active, show List.range 7 = List.range 6 ++ [6] from List.range_succ, List.filter_append, hlast]
    simp [required, eq]
    omega
  have hcard := Finset.card_le_card hcover
  rw [List.toFinset_card_of_nodup (required_nodup M), hrlen] at hcard
  have hupper := List.toFinset_card_le (references M 7)
  have hlength := references_length M 7
  have he : (references M 7).toFinset.card = (references M 7).length := by omega
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show ((references M 7 : List ℕ) : Multiset ℕ).toFinset.card =
    ((references M 7 : List ℕ) : Multiset ℕ).card from he)

private theorem one_reader {M : Model} (hnd : (references M 7).Nodup)
    {i j w : ℕ} (hi : i < 7) (hj : j < 7) (hwi : w ∈ sources M i) (hwj : w ∈ sources M j) :
    i = j := by
  rw [references, List.nodup_flatMap] at hnd
  have h := List.pairwise_iff_getElem.mp hnd.2
  rcases lt_trichotomy i j with hij | e | hji
  · have hd : (sources M i).Disjoint (sources M j) := by
      have hh := h i j (by simpa using hi) (by simpa using hj) hij
      simpa only [Function.onFun, List.getElem_range] using hh
    exact False.elim (hd hwi hwj)
  · exact e
  · have hd : (sources M j).Disjoint (sources M i) := by
      have hh := h j i (by simpa using hj) (by simpa using hi) hji
      simpa only [Function.onFun, List.getElem_range] using hh
    exact False.elim (hd hwj hwi)

private def separatingPairs : List (ℕ × ℕ) := [
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (4, 5), (4, 6), (4, 5), (9, 10), (9, 10), (4, 5), (4, 6), (4, 5),
  (2, 6), (0, 5), (0, 5), (1, 5), (1, 5), (0, 5), (0, 5), (2, 6),
  (2, 10), (2, 10), (2, 11), (3, 10), (3, 10), (2, 11), (2, 10), (2, 10),
  (4, 5), (0, 17), (0, 17), (1, 17), (1, 17), (0, 17), (0, 17), (4, 5),
  (4, 5), (4, 37), (4, 5), (5, 36), (5, 36), (4, 5), (4, 37), (4, 5),
  (4, 5), (4, 5), (4, 6), (9, 10), (9, 10), (4, 6), (4, 5), (4, 5),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (1, 5), (0, 6), (0, 6), (2, 6), (2, 6), (0, 6), (0, 6), (1, 5),
  (4, 6), (0, 10), (0, 10), (2, 10), (2, 10), (0, 10), (0, 10), (4, 6),
  (1, 17), (1, 17), (1, 19), (3, 17), (3, 17), (1, 19), (1, 17), (1, 17),
  (4, 6), (4, 38), (4, 6), (6, 36), (6, 36), (4, 6), (4, 38), (4, 6),
  (2, 6), (0, 5), (0, 5), (1, 5), (1, 5), (0, 5), (0, 5), (2, 6),
  (1, 5), (0, 6), (0, 6), (2, 6), (2, 6), (0, 6), (0, 6), (1, 5),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (1, 5), (1, 13), (1, 5), (5, 9), (5, 9), (1, 5), (1, 13), (1, 5),
  (1, 5), (1, 17), (1, 5), (6, 18), (6, 18), (1, 5), (1, 17), (1, 5),
  (1, 5), (1, 37), (1, 5), (5, 33), (5, 33), (1, 5), (1, 37), (1, 5),
  (2, 10), (2, 11), (2, 10), (3, 10), (3, 10), (2, 10), (2, 11), (2, 10),
  (4, 6), (0, 10), (0, 10), (2, 10), (2, 10), (0, 10), (0, 10), (4, 6),
  (1, 5), (1, 5), (1, 13), (5, 9), (5, 9), (1, 13), (1, 5), (1, 5),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (1, 17), (1, 17), (1, 25), (9, 17), (9, 17), (1, 25), (1, 17), (1, 17),
  (2, 10), (1, 41), (1, 41), (9, 41), (9, 41), (1, 41), (1, 41), (2, 10),
  (4, 5), (0, 17), (0, 17), (1, 17), (1, 17), (0, 17), (0, 17), (4, 5),
  (1, 17), (1, 19), (1, 17), (3, 17), (3, 17), (1, 17), (1, 19), (1, 17),
  (1, 5), (1, 5), (1, 17), (6, 18), (6, 18), (1, 17), (1, 5), (1, 5),
  (1, 17), (1, 25), (1, 17), (9, 17), (9, 17), (1, 17), (1, 25), (1, 17),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (1, 17), (1, 49), (1, 17), (17, 33), (17, 33), (1, 17), (1, 49), (1, 17),
  (4, 5), (4, 5), (4, 37), (5, 36), (5, 36), (4, 37), (4, 5), (4, 5),
  (4, 6), (4, 6), (4, 38), (6, 36), (6, 36), (4, 38), (4, 6), (4, 6),
  (1, 5), (1, 5), (1, 37), (5, 33), (5, 33), (1, 37), (1, 5), (1, 5),
  (2, 10), (1, 41), (1, 41), (9, 41), (9, 41), (1, 41), (1, 41), (2, 10),
  (1, 17), (1, 17), (1, 49), (17, 33), (17, 33), (1, 49), (1, 17), (1, 17),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

private def pairedRows (a b : Fin 6) (op c d : Bool) : ℕ × ℕ :=
  separatingPairs.getD ((a.val * 6 + b.val) * 8 + op.toNat * 4 + c.toNat * 2 + d.toNat) (0, 0)

private def literalGate (op c d : Bool) (a b r : ℕ) : Bool :=
  gfun (if op then 1 else 0) (xor (r.testBit a) c) (xor (r.testBit b) d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem pairedRows_ok : ∀ (a b : Fin 6) (op c d : Bool), a ≠ b →
    let p := pairedRows a b op c d
    (∀ k : Fin 6, k ≠ a → k ≠ b → p.1.testBit k = p.2.testBit k) ∧
    literalGate op c d a b p.1 = literalGate op c d a b p.2 ∧
    rowFun 6 projected p.1 ≠ rowFun 6 projected p.2 := by
  decide +kernel


private def LiteralSource (M : Model) (t w u : ℕ) (negated : Bool) : Prop :=
  u < 6 ∧ ((negated = false ∧ w = u) ∨ ∃ j, j < t ∧ negated = true ∧ w = 6 + j ∧
    M.op j = 3 ∧ M.s1 j = u)

private theorem pre_literal {M : Model} (hv : ValidTarget M) (hn : NF 6 7 M) {t w : ℕ}
    (ht : t ≤ 7) (hprev : ∀ j < t, ¬M.pad 6 j → M.op j = 3)
    (hw : w < 6 + t) (hwp : 6 ≤ w → ¬M.pad 6 (w - 6)) :
    ∃ (u : ℕ) (c : Bool), LiteralSource M t w u c := by
  by_cases hu : w < 6
  · exact ⟨w, false, hu, Or.inl ⟨rfl, rfl⟩⟩
  have he : w = 6 + (w - 6) := by omega
  let j := w - 6
  have hjt : j < t := by omega
  have hj7 : j < 7 := by omega
  have hjp : ¬M.pad 6 j := hwp (by omega)
  have hno := hprev j hjt hjp
  have hs₁ : M.s1 j ∈ sources M j := by simp [sources, hjp, hno]
  have hs := sources_lt hv hn hj7 hs₁
  by_cases ha : M.s1 j < 6
  · exact ⟨M.s1 j, true, ha, Or.inr ⟨j, hjt, rfl, he, hno, rfl⟩⟩
  exfalso
  let i := M.s1 j - 6
  have hi : i < j := by omega
  have hsi : M.s1 j = 6 + i := by omega
  have hip : ¬M.pad 6 i := fun p => (hn.noPadRd j hj7 i hi p).1 hsi
  exact hn.notNot j hj7 i hi hno (hprev i (by omega) hip) hsi

private theorem source_lit {M : Model} (hv : ValidTarget M) (hn : NF 6 7 M) {t w : ℕ}
    (ht : t < 7) (hprev : ∀ j < t, ¬M.pad 6 j → M.op j = 3)
    (hm : w ∈ sources M t) : ∃ (u : ℕ) (c : Bool), LiteralSource M t w u c := by
  have hlt := sources_lt hv hn ht hm
  apply pre_literal hv hn (by omega) hprev hlt
  intro hw hp
  have hi : w - 6 < t := by omega
  obtain ⟨h1, h2⟩ := hn.noPadRd t ht (w - 6) hi hp
  have he : 6 + (w - 6) = w := by omega
  rw [he] at h1 h2
  unfold sources at hm
  split at hm
  · simp at hm
  · split at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    · exact h1 hm.symm
    · exact hm.elim (fun e => h1 e.symm) (fun e => h2 e.symm)

private theorem lit_val {M : Model} (hv : ValidTarget M) {t w u : ℕ} {c : Bool}
    (h : LiteralSource M t w u c) (ht : t ≤ 7) (hwt : w < 6 + t) (r : ℕ) :
    M.sv 6 t w r = xor (r.testBit u) c := by
  rcases h with ⟨hu, ⟨rfl, rfl⟩ | ⟨j, hlt, rfl, rfl, hno, hs⟩⟩
  · simp [Model.sv, hu]
  · simp only [Model.sv, show ¬6 + j < 6 by omega, if_neg, hwt, if_pos, Nat.add_sub_cancel_left]
    rw [hv.w_eq j (by omega) r trivial, hno, hs]
    simp [gfun, Model.sv, hu]

private theorem exclusive_lit {M : Model} (hnd : (references M 7).Nodup) {t w u g k : ℕ} {c : Bool}
    (hl : LiteralSource M t w u c) (ht : t < 7) (hg : g < 7)
    (hwt : w ∈ sources M t) (hkg : k ∈ sources M g) (hk : k = u ∨ k = w) :
    g = t ∨ 6 + g = w := by
  rcases hl.2 with ⟨_, rfl⟩ | ⟨j, hj, _, hw, hop, hs⟩
  · rcases hk with rfl | rfl <;> exact Or.inl (one_reader hnd hg ht hkg hwt)
  · rcases hk with rfl | rfl
    · have hsource : k ∈ sources M j := by simp [sources, notPad_of_not hop, hop, hs]
      have e := one_reader hnd hg (by omega) hkg hsource
      exact Or.inr (by omega)
    · exact Or.inl (one_reader hnd hg ht hkg hwt)

private theorem lits_distinct {M : Model} (hnd : (references M 7).Nodup) {t a b u v : ℕ} {c d : Bool}
    (ht : t < 7) (ha : a ∈ sources M t) (hb : b ∈ sources M t) (hab : a ≠ b)
    (hA : LiteralSource M t a u c) (hB : LiteralSource M t b v d) : u ≠ v := by
  intro heq
  subst v
  rcases hA.2 with ⟨_, rfl⟩ | ⟨i, hi, _, ea, hiN, hiS⟩ <;>
    rcases hB.2 with ⟨_, rfl⟩ | ⟨j, hj, _, eb, hjN, hjS⟩
  · exact hab rfl
  · have hs : a ∈ sources M j := by simp [sources, notPad_of_not hjN, hjN, hjS]
    have hjt := one_reader hnd (by omega) ht hs ha
    omega
  · have hs : b ∈ sources M i := by simp [sources, notPad_of_not hiN, hiN, hiS]
    have hit := one_reader hnd (by omega) ht hs hb
    omega
  · have hsi : u ∈ sources M i := by simp [sources, notPad_of_not hiN, hiN, hiS]
    have hsj : u ∈ sources M j := by simp [sources, notPad_of_not hjN, hjN, hjS]
    have e := one_reader hnd (by omega) (by omega) hsi hsj
    omega

private theorem rowLiteralIncompatible (u : Fin 6) : rowFun 6 projected (2 ^ (u : ℕ)) = true ∧
    (2 ^ (u : ℕ)).testBit u = true := by
  revert u
  decide +kernel

private theorem exists_binary {M : Model} (hv : ValidTarget M) (hn : NF 6 7 M) :
    ∃ t, t < 7 ∧ ¬M.pad 6 t ∧ M.op t ≠ 3 := by
  by_contra h
  push Not at h
  obtain ⟨ho, hlast⟩ := output_last hv hn
  obtain ⟨u, c, hl⟩ := pre_literal hv hn (t := 7) (w := 12) (by omega) h (by omega) (by simpa using hlast)
  have hv' (r : ℕ) : rowFun 6 projected r = xor (r.testBit u) c := by
    rw [← hv.out_eq r trivial, ho]
    exact lit_val hv hl (by omega) (by omega) r
  have hc : c = true := by simpa [row_zero] using (hv' 0).symm
  obtain ⟨h1, h2⟩ := rowLiteralIncompatible ⟨u, hl.1⟩
  have e := hv' (2 ^ u)
  change rowFun 6 projected (2 ^ u) = true at h1
  change (2 ^ u).testBit u = true at h2
  rw [h1, h2, hc] at e
  contradiction

private theorem not_two_negations {M : Model} (hv : ValidTarget M) (hn : NF 6 7 M) :
    ∀ a < 7, ∀ b < 7, M.op a = 3 → M.op b = 3 → a = b := by
  intro a ha b hb hA hB
  by_contra hab
  have hnd := references_nodup hv hn a b ha hb hab hA hB
  have hex := exists_binary hv hn
  let t := Nat.find hex
  obtain ⟨ht, hp, hnt⟩ := Nat.find_spec hex
  change t < 7 at ht
  change ¬M.pad 6 t at hp
  change M.op t ≠ 3 at hnt
  have hprev : ∀ j < t, ¬M.pad 6 j → M.op j = 3 := by
    intro j hj hpad
    by_contra hc
    exact Nat.find_min hex hj ⟨by omega, hpad, hc⟩
  let w := M.s1 t
  let w' := M.s2 t
  have hw : w ∈ sources M t := by simp [w, sources, hp, hnt]
  have hw' : w' ∈ sources M t := by simp [w', sources, hp, hnt]
  have hab' : w < w' := (hn.ord t ht hp).resolve_right (fun h => hnt h.1)
  obtain ⟨u, c, hl⟩ := source_lit hv hn ht hprev hw
  obtain ⟨v, d, hl'⟩ := source_lit hv hn ht hprev hw'
  have huv : u ≠ v := lits_distinct hnd ht hw hw' (by omega) hl hl'
  let i : Fin 6 := ⟨u, hl.1⟩
  let j : Fin 6 := ⟨v, hl'.1⟩
  let op : Bool := M.op t == 1
  have hop : M.op t = (if op then 1 else 0) := by
    have ht₂ : M.op t ≠ 2 := fun h => hp (hn.padOp t ht h)
    have hsmall := hv.op_lt t ht
    have casesOp : M.op t = 0 ∨ M.op t = 1 := by omega
    rcases casesOp with h | h <;> simp [op, h]
  let p := pairedRows i j op c d
  obtain ⟨ha', hg', hsep⟩ := pairedRows_ok i j op c d (fun h => huv (congrArg Fin.val h))
  have gate_eval (r : ℕ) : M.w t r = literalGate op c d u v r := by
    rw [hv.w_eq t ht r trivial, hop]
    change gfun _ (M.sv 6 t w r) (M.sv 6 t w' r) = _
    rw [lit_val hv hl (by omega) (sources_lt hv hn ht hw) r,
        lit_val hv hl' (by omega) (sources_lt hv hn ht hw') r]
    rfl
  let excl := fun k : ℕ => k = u ∨ k = w ∨ k = v ∨ k = w'
  have ho := (output_last hv hn).1
  have hwl := sources_lt hv hn ht hw
  have hw'l := sources_lt hv hn ht hw'
  have hu := hl.1
  have hv' := hl'.1
  apply hsep
  rw [← hv.out_eq _ trivial, ← hv.out_eq _ trivial]
  refine agree_wires hv hn p.1 p.2 excl ?_ ?_ _ _ (by omega) (by omega) ?_
  · intro k hk he
    exact ha' ⟨k, hk⟩
      (fun e => he (Or.inl (congrArg Fin.val e)))
      (fun e => he (Or.inr (Or.inr (Or.inl (congrArg Fin.val e)))))
  · rintro g hg heg ⟨k, hkg, he⟩
    have hgt : g = t := by
      have first (h : k = u ∨ k = w) : g = t :=
        (exclusive_lit hnd hl ht hg hw hkg h).resolve_right (fun e => heg (Or.inr (Or.inl e)))
      have second (h : k = v ∨ k = w') : g = t :=
        (exclusive_lit hnd hl' ht hg hw' hkg h).resolve_right (fun e => heg (Or.inr (Or.inr (Or.inr e))))
      rcases he with h | h | h | h
      · exact first (Or.inl h)
      · exact first (Or.inr h)
      · exact second (Or.inl h)
      · exact second (Or.inr h)
    rw [hgt, gate_eval, gate_eval]
    exact hg'
  · unfold excl
    push Not
    omega
/- `polarity_cut` takes a valid normalized seven-slot model of `projected` with
at most one NOT. It produces a valid six-slot model of its complement, with
no NOT (opcode 2 is allowed as padding). `polarity_cut_source` also exposes
the cut wire and its equality to the complement on every natural-number row. -/
section PolarityCut

open PEqualNP.Library.LRAT.LinkN

private theorem polarity_sv_le (M : Model) (a b i k : ℕ)
    (hinputs : ∀ l < 6, a.testBit l ≤ b.testBit l)
    (hgates : ∀ l < i, M.w l a ≤ M.w l b) :
    M.sv 6 i k a ≤ M.sv 6 i k b := by
  unfold Model.sv
  split
  · exact hinputs k (by assumption)
  · split
    · exact hgates (k - 6) (by omega)
    · decide

private theorem polarity_gfun_le (op : ℕ) (hop : op ≠ 3)
    (a a' b b' : Bool) (ha : a ≤ a') (hb : b ≤ b') :
    gfun op a b ≤ gfun op a' b' := by
  by_cases h0 : op = 0
  · subst op
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      first | decide | exact ((by decide : ¬ (true ≤ false)) ha).elim |
        exact ((by decide : ¬ (true ≤ false)) hb).elim
  · by_cases h1 : op = 1
    · subst op
      cases a <;> cases a' <;> cases b <;> cases b' <;>
        first | decide | exact ((by decide : ¬ (true ≤ false)) ha).elim |
          exact ((by decide : ¬ (true ≤ false)) hb).elim
    · simp [gfun, h0, h1, hop]

private theorem polarity_out_le {M : Model} {g : ℕ → Bool}
    (hv : Valid 6 7 g (fun _ => True) M) (a b : ℕ)
    (hinputs : ∀ l < 6, a.testBit l ≤ b.testBit l)
    (hnots : ∀ i < 7, M.op i = 3 → M.w i a ≤ M.w i b) : g a ≤ g b := by
  have hw (i : ℕ) : i < 7 → M.w i a ≤ M.w i b := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_cases hn : M.op i = 3
      · exact hnots i hi hn
      · rw [hv.w_eq i hi a trivial, hv.w_eq i hi b trivial]
        apply polarity_gfun_le _ hn
        · exact polarity_sv_le M a b i _ hinputs (fun l hl => ih l hl (by omega))
        · exact polarity_sv_le M a b i _ hinputs (fun l hl => ih l hl (by omega))
  rw [← hv.out_eq a trivial, ← hv.out_eq b trivial]
  exact polarity_sv_le M a b 7 M.so hinputs hw

private theorem polarity_zero_bits (r : ℕ) :
    ∀ l < 6, (0 : ℕ).testBit l ≤ r.testBit l := by
  intro l hl
  simpa using Bool.false_le (r.testBit l)

private theorem polarity_ones_bits (r : ℕ) :
    ∀ l < 6, r.testBit l ≤ (63 : ℕ).testBit l := by
  intro l hl
  interval_cases l <;> exact Bool.le_true _

private theorem polarity_base_zero : rowFun 6 projected 0 = true := by decide +kernel
private theorem polarity_base_ones : rowFun 6 projected 63 = false := by decide +kernel

private theorem polarity_cut_source {M : Model}
    (hv : Valid 6 7 (rowFun 6 projected) (fun _ => True) M)
    (hatMost : ∀ i < 7, ∀ j < 7, M.op i = 3 → M.op j = 3 → i = j) :
    ∃ j < 7, M.op j = 3 ∧ (∀ i < j, M.op i ≠ 3) ∧
      ∀ r, M.sv 6 j (M.s1 j) r = !(rowFun 6 projected r) := by
  classical
  have hex : ∃ j < 7, M.op j = 3 := by
    by_contra h
    have hle := polarity_out_le hv 0 63 (polarity_zero_bits 63)
      (fun i hi hn => (h ⟨i, hi, hn⟩).elim)
    rw [polarity_base_zero, polarity_base_ones] at hle
    exact (by decide : ¬ (true ≤ false)) hle
  obtain ⟨j, hj, hn⟩ := hex
  have honly : ∀ i < 7, M.op i = 3 → i = j := fun i hi hni => hatMost i hi j hj hni hn
  refine ⟨j, hj, hn, fun i hi hni => (Nat.ne_of_lt hi (honly i (by omega) hni)).elim, ?_⟩
  intro r
  have hgate := hv.w_eq j hj r trivial
  simp only [gfun, hn, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    if_false, if_true] at hgate
  have heq : rowFun 6 projected r = M.w j r := by
    cases hb : M.w j r
    · have hl := polarity_out_le hv r 63 (polarity_ones_bits r) (by
        intro i hi hni
        simpa only [honly i hi hni, hb] using Bool.false_le (M.w j 63))
      rw [polarity_base_ones] at hl
      cases hg : rowFun 6 projected r
      · rfl
      · exact ((by decide : ¬ (true ≤ false)) (by simpa only [hg] using hl)).elim
    · have hl := polarity_out_le hv 0 r (polarity_zero_bits r) (by
        intro i hi hni
        simpa only [honly i hi hni, hb] using Bool.le_true (M.w j 0))
      rw [polarity_base_zero] at hl
      cases hg : rowFun 6 projected r
      · exact ((by decide : ¬ (true ≤ false)) (by simpa only [hg] using hl)).elim
      · rfl
  rw [heq, hgate]
  cases M.sv 6 j (M.s1 j) r <;> rfl

private theorem polarity_cut {M : Model}
    (hv : Valid 6 7 (rowFun 6 projected) (fun _ => True) M) (hf : NF 6 7 M)
    (hatMost : ∀ i < 7, ∀ j < 7, M.op i = 3 → M.op j = 3 → i = j) :
    ∃ N, Valid 6 6 (rowFun 6 (fun x => !projected x)) (fun _ => True) N ∧
      ∀ i < 6, N.op i ≠ 3 := by
  obtain ⟨j, hj, hn, hprefix, hcut⟩ := polarity_cut_source hv hatMost
  have hs : M.s1 j < 6 + j := by
    have hnp : ¬ M.pad 6 j := by simp [Model.pad, hn]
    have := (hf.noF j hj hnp).1
    have := hv.s1_le j hj
    omega
  let N : Model :=
    { op := fun i => if i < j then M.op i else 2
      s1 := fun i => if i < j then M.s1 i else 6 + i
      s2 := fun i => if i < j then M.s2 i else 6 + i
      so := M.s1 j
      w := fun i r => if i < j then M.w i r else true }
  have hsv (i k r : ℕ) (h : i ≤ j) : N.sv 6 i k r = M.sv 6 i k r := by
    unfold Model.sv
    split
    · rfl
    · split
      · have hk : k - 6 < j := by omega
        simp [N, hk]
      · rfl
  refine ⟨N, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i < j
      · simpa [N, h] using hv.op_lt i (by omega)
      · simp [N, h]
    · intro i hi hnot
      by_cases h : i < j
      · exact (hprefix i h (by simpa [N, h] using hnot)).elim
      · simp [N, h] at hnot
    · intro i hi
      by_cases h : i < j
      · simpa [N, h] using hv.s1_le i (by omega)
      · simp [N, h]
    · intro i hi
      by_cases h : i < j
      · simpa [N, h] using hv.s2_le i (by omega)
      · simp [N, h]
    · change M.s1 j ≤ 6 + 6
      omega
    · intro i hi r hr
      by_cases h : i < j
      · change (if i < j then M.w i r else true) =
          gfun (if i < j then M.op i else 2)
            (N.sv 6 i (if i < j then M.s1 i else 6 + i) r)
            (N.sv 6 i (if i < j then M.s2 i else 6 + i) r)
        simp only [if_pos h]
        rw [hsv i _ r (by omega), hsv i _ r (by omega)]
        exact hv.w_eq i (by omega) r trivial
      · change (if i < j then M.w i r else true) =
          gfun (if i < j then M.op i else 2) (N.sv 6 i (N.s1 i) r) (N.sv 6 i (N.s2 i) r)
        simp [h, gfun]
    · intro r hr
      change N.sv 6 6 (M.s1 j) r = !(rowFun 6 projected r)
      have hout : N.sv 6 6 (M.s1 j) r = M.sv 6 j (M.s1 j) r := by
        have hk : M.s1 j < 6 + 6 := by omega
        unfold Model.sv
        by_cases h : M.s1 j < 6
        · simp [h]
        · have hd : M.s1 j - 6 < j := by omega
          simp [N, h, hk, hs, hd]
      exact hout.trans (hcut r)
  · intro i hi
    by_cases h : i < j
    · simpa [N, h] using hprefix i h
    · simp [N, h]

end PolarityCut

private abbrev PositiveRow := rowFun 6 (fun x => !projected x)
private abbrev ValidPositive (M : Model) := Valid 6 6 PositiveRow (fun _ => True) M

private theorem positive_sep (r t : ℕ) (h : rowFun 6 projected r ≠ rowFun 6 projected t) :
    PositiveRow r ≠ PositiveRow t := by
  change Bool.not (rowFun 6 projected r) ≠ Bool.not (rowFun 6 projected t)
  intro e
  apply h
  cases rowFun 6 projected r <;> cases rowFun 6 projected t <;> simp_all

private def nonProjectionRows (i : Fin 6) : ℕ := (![6, 5, 10, 5, 5, 5] : Fin 6 → ℕ) i

private theorem nonProjectionRows_ok : ∀ i : Fin 6,
    (nonProjectionRows i).testBit i = false ∧ PositiveRow (nonProjectionRows i) = true := by
  decide +kernel

private theorem positive_last {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M) :
    M.so = 11 ∧ ¬M.pad 6 5 := by
  have hzero : PositiveRow 0 = false := by decide +kernel
  have hones : PositiveRow 63 = true := by decide +kernel
  have hlast : ¬M.pad 6 5 := by
    intro h5
    have hall : ∀ j < 6, M.pad 6 j := by
      intro j hj
      interval_cases j
      all_goals repeat' first | exact h5 | apply hn.pre _ (by omega)
    by_cases hlow : M.so < 6
    · let i : Fin 6 := ⟨M.so, hlow⟩
      obtain ⟨hei, hef⟩ := nonProjectionRows_ok i
      have h := hv.out_eq (nonProjectionRows i) trivial
      change (nonProjectionRows i).testBit M.so = false at hei
      simp [Model.sv, hlow, hef, hei] at h
    by_cases hvalid : M.so < 12
    · have h := hv.out_eq 0 trivial
      have hj : M.so - 6 < 6 := by omega
      have e := hv.w_eq (M.so - 6) hj 0 trivial
      have hop : M.op (M.so - 6) = 2 := (hall _ hj).1
      simp [Model.sv, hlow, show M.so < 6 + 6 by omega, hzero, e, hop, gfun] at h
    · have h := hv.out_eq 63 trivial
      simp [Model.sv, hlow, show ¬M.so < 6 + 6 by omega, hones] at h
  exact ⟨(hn.out (by omega)).resolve_right hlast, hlast⟩

private theorem mono_count_two {M : Model} {i j w : ℕ} (hi : i < 6) (hj : j < 6) (hij : i ≠ j)
    (hwi : w ∈ sources M i) (hwj : w ∈ sources M j) : 2 ≤ (references M 6).count w := by
  have h1 := List.count_pos_iff.mpr hwi
  have h2 := List.count_pos_iff.mpr hwj
  simp only [references, show List.range 6 = [0, 1, 2, 3, 4, 5] by decide, List.flatMap_cons,
    List.flatMap_nil, List.count_append, List.count_nil] 
  interval_cases i <;> interval_cases j <;> omega

private theorem positive_agree {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    (j r t : ℕ) (bad : ℕ → Prop) (hbad : ∀ k, bad k → k < 6)
    (hp : ∀ k < 6, ¬ bad k → r.testBit k = t.testBit k)
    (hsrc : ∀ i < 6, ∀ w ∈ sources M i, bad w → i = j)
    (hgate : M.w j r = M.w j t) : PositiveRow r = PositiveRow t := by
  have ho := (positive_last hv hn).1
  rw [← hv.out_eq r trivial, ← hv.out_eq t trivial]
  refine agree_wires hv hn r t bad hp ?_ _ _ (by omega) (by omega) ?_
  · rintro i hi _ ⟨w, hw, hb⟩
    rwa [hsrc i hi w hw hb]
  · intro hh
    have := hbad _ hh
    omega

private theorem mono_binary_op {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    {j : ℕ} (hj : j < 6) (hp : ¬M.pad 6 j) (hno : M.op j ≠ 3) : M.op j = 0 ∨ M.op j = 1 := by
  have hsmall := hv.op_lt j hj
  have h2 : M.op j ≠ 2 := fun h => hp (hn.padOp j hj h)
  omega

private theorem mono_pair_repeats {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    {j : ℕ} (hj : j < 6) (hp : ¬M.pad 6 j) (hno : M.op j ≠ 3)
    (hu : M.s1 j < 6) (hv' : M.s2 j < 6) :
    2 ≤ (references M 6).count (M.s1 j) ∨ 2 ≤ (references M 6).count (M.s2 j) := by
  by_contra h
  push Not at h
  let u := M.s1 j
  let v := M.s2 j
  have huv : u < v := (hn.ord j hj hp).resolve_right (fun hh => hno hh.1)
  have hsu : u ∈ sources M j := by simp [u, sources, hp, hno]
  have hsv : v ∈ sources M j := by simp [v, sources, hp, hno]
  let i : Fin 6 := ⟨u, hu⟩
  let i' : Fin 6 := ⟨v, hv'⟩
  let op : Bool := M.op j == 1
  let p := pairedRows i i' op false false
  have hop : M.op j = (if op then 1 else 0) := by
    rcases mono_binary_op hv hn hj hp hno with e | e <;> simp [op, e]
  obtain ⟨ha, hg, hsep⟩ := pairedRows_ok i i' op false false (fun e => by
    have e' : u = v := congrArg Fin.val e
    omega)
  have heval (r : ℕ) : M.w j r = literalGate op false false u v r := by
    rw [hv.w_eq j hj r trivial, hop]
    simpa [literalGate, Model.sv, u, v, hu, hv']
  apply positive_sep _ _ hsep
  apply positive_agree hv hn j p.1 p.2 (fun k => k = u ∨ k = v)
  · rintro k (rfl | rfl) <;> assumption
  · intro k hk hne
    exact ha ⟨k, hk⟩ (fun e => hne (Or.inl (congrArg Fin.val e)))
      (fun e => hne (Or.inr (congrArg Fin.val e)))
  · rintro k hk w hw (rfl | rfl)
    · by_contra e
      have hc := mono_count_two hk hj e hw hsu
      change 2 ≤ (references M 6).count (M.s1 j) at hc
      omega
    · by_contra e
      have hc := mono_count_two hk hj e hw hsv
      change 2 ≤ (references M 6).count (M.s2 j) at hc
      omega
  · rw [heval, heval]
    exact hg

private theorem mono_repeat_primary {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    (hno : ∀ j < 6, M.op j ≠ 3) : ∃ d < 6, 2 ≤ (references M 6).count d := by
  have he : ∃ j, j < 6 ∧ ¬M.pad 6 j := ⟨5, by omega, (positive_last hv hn).2⟩
  let j := Nat.find he
  obtain ⟨hj, hp⟩ := Nat.find_spec he
  change j < 6 at hj
  change ¬M.pad 6 j at hp
  have hl : ∀ w ∈ sources M j, w < 6 := by
    intro w hw
    have hs := sources_lt hv hn hj hw
    by_contra h
    have hi : w - 6 < j := by omega
    have e : 6 + (w - 6) = w := by omega
    have hwpad : M.pad 6 (w - 6) := by
      by_contra hnop
      exact Nat.find_min he hi ⟨by omega, hnop⟩
    obtain ⟨h1,h2⟩ := hn.noPadRd j hj _ hi hwpad
    rw [e] at h1 h2
    simp [sources, hp, hno j hj] at hw
    rcases hw with hs1 | hs2 <;> omega
  have h1 := hl _ (by simp [sources, hp, hno j hj] : M.s1 j ∈ sources M j)
  have h2 := hl _ (by simp [sources, hp, hno j hj] : M.s2 j ∈ sources M j)
  rcases mono_pair_repeats hv hn hj hp (hno j hj) h1 h2 with h | h
  · exact ⟨M.s1 j, h1, h⟩
  · exact ⟨M.s2 j, h2, h⟩

private theorem mono_erase_preserves (l : List ℕ) (d : ℕ) (hd : 2 ≤ l.count d) :
    (l.erase d).toFinset = l.toFinset := by
  ext k
  simp only [List.mem_toFinset]
  by_cases h : k = d
  · subst k
    simp only [← List.count_pos_iff, List.count_erase_self]
    omega
  · exact List.mem_erase_of_ne h

private theorem mono_fanout {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    (hno : ∀ j < 6, M.op j ≠ 3) :
    (∀ j < 6, ¬M.pad 6 j) ∧ (∀ w < 11, w ∈ references M 6) ∧
    ∃ d < 6, ∀ w, w ≠ d → (references M 6).count w ≤ 1 := by
  classical
  obtain ⟨d, hdl, hd⟩ := mono_repeat_primary hv hn hno
  obtain ⟨ho, hp⟩ := positive_last hv hn
  let demanded := List.range 6 ++ (active M 5).map (fun i => 6 + i)
  have hdemand : demanded.Nodup := by
    rw [show demanded = List.range 6 ++ (active M 5).map (fun i => 6 + i) from rfl, List.nodup_append]
    refine ⟨List.nodup_range, List.Nodup.map (fun _ _ h => Nat.add_left_cancel h)
      ((List.nodup_range (n := 5)).filter _), ?_⟩
    intro a ha b hb he
    have ha' := List.mem_range.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    omega
  have hcover : demanded.toFinset ⊆ (references M 6).toFinset := by
    intro w hw
    simp only [demanded, List.mem_toFinset, List.mem_append, List.mem_range, List.mem_map] at hw ⊢
    rcases hw with h | ⟨j, hj, rfl⟩
    · exact input_covered hv hn positive_sep ho (by omega) w h
    · have h' : j < 5 ∧ ¬M.pad 6 j := by simpa [active] using hj
      exact gate_covered hv hn (by omega) h'.2
  have hsz : (active M 6).length ≤ 6 := by
    simpa [active] using List.length_filter_le (fun j => !decide (M.pad 6 j)) (List.range 6)
  have hdemandlen : demanded.length = (active M 6).length + 5 := by
    have e : (active M 6).length = (active M 5).length + 1 := by
      simp [active, show List.range 6 = List.range 5 ++ [5] from List.range_succ, List.filter_append, hp]
    simp [demanded, e]
    omega
  have hcards := Finset.card_le_card hcover
  rw [List.toFinset_card_of_nodup hdemand, hdemandlen] at hcards
  have hd' : d ∈ references M 6 := List.count_pos_iff.mp (by omega)
  have hlen := references_length M 6
  have hdel := List.length_erase_add_one hd'
  have hkeep := mono_erase_preserves (references M 6) d hd
  have hcard := List.toFinset_card_le ((references M 6).erase d)
  rw [hkeep] at hcard
  have hf : (active M 6).length = 6 := by omega
  have hfin : ∀ j < 6, ¬M.pad 6 j := by
    intro j hj hpad
    have hh : (active M 6).toFinset ⊆ (Finset.range 6).erase j := by
      intro k hk
      have h' : k < 6 ∧ ¬M.pad 6 k := by simpa [active] using hk
      exact Finset.mem_erase.mpr ⟨fun e => h'.2 (e.symm ▸ hpad), Finset.mem_range.mpr h'.1⟩
    have hc := Finset.card_le_card hh
    have hnodup : (active M 6).Nodup := (List.nodup_range).filter _
    rw [List.toFinset_card_of_nodup hnodup, hf,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at hc
    omega
  refine ⟨hfin, ?_, d, hdl, ?_⟩
  · intro w hw
    by_cases hh : w < 6
    · exact input_covered hv hn positive_sep ho (by omega) w hh
    · have e : w = 6 + (w - 6) := by omega
      rw [e]
      exact gate_covered hv hn (by omega) (hfin _ (by omega))
  · intro w hw
    have he : ((references M 6).erase d).toFinset.card = ((references M 6).erase d).length := by
      rw [hkeep]
      omega
    have hnd : ((references M 6).erase d).Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp (show
        (((references M 6).erase d : List ℕ) : Multiset ℕ).toFinset.card =
        (((references M 6).erase d : List ℕ) : Multiset ℕ).card from he)
    have hh := List.nodup_iff_count_le_one.mp hnd w
    simpa [List.count_erase_of_ne hw] using hh

private theorem mono_pair_contains {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    (hno : ∀ j < 6, M.op j ≠ 3) (hpad : ∀ j < 6, ¬M.pad 6 j)
    {d : ℕ} (hcount : ∀ w, w ≠ d → (references M 6).count w ≤ 1)
    {j : ℕ} (hj : j < 6) (h1 : M.s1 j < 6) (h2 : M.s2 j < 6) : M.s1 j = d ∨ M.s2 j = d := by
  rcases mono_pair_repeats hv hn hj (hpad j hj) (hno j hj) h1 h2 with hh | hh
  · left
    by_contra he
    have := hcount _ he
    omega
  · right
    by_contra he
    have := hcount _ he
    omega

private theorem mono_direction {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    (hno : ∀ j < 6, M.op j ≠ 3) (hpad : ∀ j < 6, ¬M.pad 6 j)
    {d : ℕ} (hcount : ∀ w, w ≠ d → (references M 6).count w ≤ 1) (hd : d < 6)
    {j y : ℕ} (hj : j < 6) (hy : y < 6) (hyd : y ≠ d) (p : Bool)
    (hs : (M.s1 j = d ∧ M.s2 j = y) ∨ (M.s1 j = y ∧ M.s2 j = d))
    (hex : ∃ r t : ℕ, (∀ k < 6, k ≠ y → r.testBit k = t.testBit k) ∧
      r.testBit d = p ∧ PositiveRow r ≠ PositiveRow t) :
    M.op j = (if p then 0 else 1) := by
  obtain ⟨r, t, hag, hr, hsep⟩ := hex
  have ht : t.testBit d = p := (hag d hd (Ne.symm hyd)).symm.trans hr
  by_contra hfalse
  have hother : M.op j = if p then 1 else 0 := by
    rcases mono_binary_op hv hn hj (hpad j hj) (hno j hj) with hop | hop <;>
      cases p <;> simp_all
  have hsy : y ∈ sources M j := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [sources, hpad j hj, hno j hj, h1, h2]
  apply hsep
  refine positive_agree hv hn j r t (· = y) (fun _ h => h ▸ hy) hag ?_ ?_
  · rintro q hq w hw rfl
    by_contra he
    have hct := mono_count_two hq hj he hw hsy
    have hle := hcount _ hyd
    omega
  · rw [hv.w_eq j hj r trivial, hv.w_eq j hj t trivial, hother]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> simp [Model.sv, hd, hy, hr, ht] <;> cases p <;> simp [gfun]
namespace MonoWorker
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

/-- Normalization by deletion, movement and source-swapping never inserts a NOT. -/
theorem exists_nf_no_not {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop}
    (h : ∃ M, Valid n s g R M ∧ ∀ j < s, M.op j ≠ 3) :
    ∃ M, Valid n s g R M ∧ NF n s M ∧ ∀ j < s, M.op j ≠ 3 := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ (∀ j < s, M.op j ≠ 3) ∧ meas n s M = m := by
    obtain ⟨M, hv, hno⟩ := h
    exact ⟨_, M, hv, hno, rfl⟩
  obtain ⟨M, hv, hno, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → (∀ j < s, M'.op j ≠ 3) →
      meas n s M' < meas n s M → False := by
    intro M' hv' hno' hlt
    exact Nat.find_min hex (hm ▸ hlt) ⟨M', hv', hno', rfl⟩
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    have hno' : ∀ j < s, (mv n s M d t).op j ≠ 3 := by
      intro j hj
      simp only [mv]
      split_ifs
      · decide
      · exact hno _ (by omega)
      · exact hno _ hj
    exact hmin _ hv' hno' (meas_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (hno j hj) he)
    · exact hmin _ (valid_sw hv j) hno (meas_sw hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine ⟨M, hv, {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := fun j hj _ _ h3 => (hno j hj h3).elim
    used := ?_
    out := ?_ }, hno⟩
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by
          have := hall (s - 1 - j) (by omega)
          rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

end MonoWorker
namespace MonoWorker
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def monoTable (r : ℕ) : Bool := (17215835175425600736 : ℕ).testBit r

def monoRows : List ℕ := [5, 6, 10, 17, 41, 9, 35, 50, 60]

/-- An influence of primary input `y` while primary input `d` is fixed at `p`. -/
def monoWitness (d y p : ℕ) : Bool := decide (∃ r : Fin 64,
  r.val.testBit d = (p == 1) ∧ r.val.testBit y = false ∧
  monoTable r.val ≠ monoTable (r.val ||| (1 <<< y)))

def monoOther (d x y : ℕ) : ℕ := if y = d then x else y

private abbrev pos (e j k : ℕ) := P (ix 6 6 e j k)
private abbrev negLit (e j k : ℕ) := Q (ix 6 6 e j k)

private def sites (k : ℕ) : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun j => if k < 6 + j then [(j, 1), (j, 2)] else []

private def pairAt (d j x y : ℕ) : List (List ℕ) :=
  if x = d ∨ y = d then
    ((List.range 2).filter (monoWitness d (monoOther d x y))).map fun p =>
      [negLit 1 j x, negLit 2 j y, negLit 0 j p]
  else [[negLit 1 j x, negLit 2 j y]]

private def monoUnits : List (List ℕ) :=
  (List.range 6).flatMap fun j => [[negLit 7 j 0], [negLit 0 j 3]]

private def monoCover : List (List ℕ) :=
  (List.range 6).map fun k => (sites k).map fun q => pos q.2 q.1 k
private def monoUnique (d : ℕ) : List (List ℕ) :=
  ((List.range 11).filter fun k => decide (k ≠ d)).flatMap fun k =>
    (sites k).flatMap fun j =>
      ((sites k).filter fun i => decide (j.1 * 2 + j.2 < i.1 * 2 + i.2)).map fun i =>
        [negLit j.2 j.1 k, negLit i.2 i.1 k]

private def monoPair (d : ℕ) : List (List ℕ) :=
  (List.range 6).flatMap fun j => (List.range 6).flatMap fun x =>
    ((List.range 6).filter fun y => decide (x < y)).flatMap fun y => pairAt d j x y

private def monoAmo : List (List ℕ) :=
  (List.range 6).flatMap fun j => [1, 2].flatMap fun e =>
    (List.range (6 + j + 1)).flatMap fun k =>
      ((List.range (6 + j + 1)).filter fun l => decide (k < l)).map fun l =>
        [negLit e j k, negLit e j l]

/-- The exact no-order formula, specialized to the unique repeated source `d`. -/
def monoFormula (d : ℕ) : List (List ℕ) :=
  enc 6 6 monoTable monoRows ++ monoUnits ++ monoCover ++ monoUnique d ++ monoPair d ++ monoAmo

private theorem sites_spec {k j e : ℕ} :
    (j, e) ∈ sites k ↔ j < 6 ∧ k < 6 + j ∧ (e = 1 ∨ e = 2) := by
  simp only [sites, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hc⟩
    split_ifs at hc with hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hi, hk]
    · simp at hc
  · rintro ⟨hj, hk, h⟩
    rcases h with rfl | rfl <;> exact ⟨j, hj, by simp [hk]⟩

private theorem sp (M : Model) {e j k : ℕ} (he : e = 1 ∨ e = 2) (hj : j < 6) (hk : k < 12) :
    litVal (val 6 6 M) (pos e j k) = true ↔ M.src e j = k := by
  have hJ : j ≤ 6 := by omega
  have hK : k < wd 6 6 := wd_lt1 (by omega)
  simp only [litVal_P, v_src M he hJ hK, beq_iff_eq]

private theorem sn (M : Model) {e j k : ℕ} (he : e = 1 ∨ e = 2) (hj : j < 6) (hk : k < 12) :
    litVal (val 6 6 M) (negLit e j k) = true ↔ M.src e j ≠ k := by
  have hJ : j ≤ 6 := by omega
  have hK : k < wd 6 6 := wd_lt1 (by omega)
  simp only [litVal_Q, v_src M he hJ hK, Bool.not_eq_true', beq_eq_false_iff_ne]

private theorem opn (M : Model) {j p : ℕ} (hj : j < 6) (hp : p < 4) :
    litVal (val 6 6 M) (negLit 0 j p) = true ↔ M.op j ≠ p := by
  have hJ : j ≤ 6 := by omega
  have hP : p < wd 6 6 := wd_lt1 (by omega)
  simp only [litVal_Q, v_op M hJ hP, Bool.not_eq_true', beq_eq_false_iff_ne]

/-- Only the wiring assertions explicitly stated here are used to strengthen `enc`. -/
theorem mono_sat {M : Model} {d : ℕ} {g : ℕ → Bool} {R : ℕ → Prop}
    (hv : Valid 6 6 g R M) (hn : NF 6 6 M) (hr : ∀ r ∈ monoRows, R r)
    (hg : ∀ r ∈ monoRows, g r = monoTable r)
    (active : ∀ j < 6, ¬ M.pad 6 j) (noNot : ∀ j < 6, M.op j ≠ 3)
    (cover : ∀ k < 6, ∃ j < 6, ∃ e, (e = 1 ∨ e = 2) ∧ M.src e j = k)
    (unique : ∀ k < 11, k ≠ d → ∀ j < 6, ∀ i < 6, ∀ e f : ℕ,
      (e = 1 ∨ e = 2) → (f = 1 ∨ f = 2) → (j, e) ≠ (i, f) →
      M.src e j = k → M.src f i ≠ k)
    (pair : ∀ j < 6, M.s1 j < 6 → M.s2 j < 6 → M.s1 j = d ∨ M.s2 j = d)
    (direction : ∀ j < 6, ∀ x y : ℕ, x < y → y < 6 →
      M.s1 j = x → M.s2 j = y → (x = d ∨ y = d) →
      ∀ p < 2, monoWitness d (monoOther d x y) p = true → M.op j ≠ p) :
    FormulaSat (monoFormula d) := by
  have hv' : Valid 6 6 monoTable (· ∈ monoRows) M :=
    { hv with
      w_eq := fun j hj r h => hv.w_eq j hj r (hr r h)
      out_eq := fun r h => (hv.out_eq r (hr r h)).trans (hg r h) }
  refine ⟨val 6 6 M, fun c hc => ?_⟩
  simp only [monoFormula, List.mem_append, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · refine enc_sat ?_ hv' hn c hc
    intro r hr'
    simp only [monoRows, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [monoUnits, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    obtain ⟨j, hj, rfl | rfl⟩ := hc
    · simp [cs_cons, cs_nil, litVal_Q, v_pad (n := 6) M (show j ≤ 6 by omega), active j hj]
    · exact cs_of_mem (by simp) ((opn M hj (by decide : 3 < 4)).mpr (noNot j hj))
  · simp only [monoCover, List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    obtain ⟨j, hj, e, he, heq⟩ := cover k hk
    exact ⟨pos e j k, List.mem_map.mpr ⟨(j, e), sites_spec.mpr ⟨hj, by omega, he⟩, rfl⟩,
      (sp M he hj (by omega)).mpr heq⟩
  · simp only [monoUnique, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hc
    obtain ⟨k, ⟨hk, hkd⟩, ⟨j, e⟩, hje, ⟨i, f⟩, ⟨hif, hlt⟩, rfl⟩ := hc
    obtain ⟨hj, _, he⟩ := sites_spec.mp hje
    obtain ⟨hi, _, hf⟩ := sites_spec.mp hif
    have hne : (j, e) ≠ (i, f) := by
      intro h
      cases h
      exact (lt_irrefl _) hlt
    by_cases h : M.src e j = k
    · exact cs_of_mem (by simp) ((sn M hf hi (by omega)).mpr (unique k hk hkd j hj i hi e f he hf hne h))
    · exact cs_of_mem (by simp) ((sn M he hj (by omega)).mpr h)
  · simp only [monoPair, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hc
    obtain ⟨j, hj, x, _, y, ⟨hy, hxy⟩, hc⟩ := hc
    by_cases hd : x = d ∨ y = d
    · simp only [pairAt, if_pos hd, List.mem_map, List.mem_filter, List.mem_range] at hc
      obtain ⟨p, ⟨hp, hw⟩, rfl⟩ := hc
      by_cases h1 : M.s1 j = x
      · by_cases h2 : M.s2 j = y
        · have hon := direction j hj x y hxy hy h1 h2 hd p hp hw
          exact cs_of_mem (by simp) ((opn M hj (by omega)).mpr hon)
        · exact cs_of_mem (by simp) ((sn M (Or.inr rfl) hj (by omega)).mpr h2)
      · exact cs_of_mem (by simp) ((sn M (Or.inl rfl) hj (by omega)).mpr h1)
    · simp only [pairAt, if_neg hd, List.mem_singleton] at hc
      subst c
      by_cases h1 : M.s1 j = x
      · have h2 : M.s2 j ≠ y := by
          intro h2
          exact hd (by simpa only [h1, h2] using pair j hj (by omega) (by omega))
        exact cs_of_mem (by simp) ((sn M (Or.inr rfl) hj (by omega)).mpr h2)
      · exact cs_of_mem (by simp) ((sn M (Or.inl rfl) hj (by omega)).mpr h1)
  · simp only [monoAmo, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hc
    obtain ⟨j, hj, e, he, k, hk, l, ⟨hl, hkl⟩, rfl⟩ := hc
    by_cases h : M.src e j = k
    · exact cs_of_mem (by simp) ((sn M (k := l) he hj (by omega)).mpr (by omega))
    · exact cs_of_mem (by simp) ((sn M he hj (by omega)).mpr h)

end MonoWorker
namespace MonoWorker
open PEqualNP.Library.LRAT
noncomputable section PackedReplay

private def monoK0 := unpack 11 [
50181021016522059550594660497819897310256199538085170524380543948078437272967367038999944165356669994629072821078375929670341635543522446522795503681357479095943576491069264024680502307292694309897848426321741774751387737266289036596988449179908849859218168962892537136302474005108326622445625376504527194073667062624459297852767690010062491109386113164111139614061883679971869945986181210781871360933516977335069714593519424252922972719070240055327754644283711133032666696717775785480687474975470737297132942910077470488283326868891974952418402923348789732300097719914343629715767390715436117536912998456266079463938615204686596564987150025923563002213454659704094734845230843393984739048843755302617831130479615510769334673771233162518708326410582016628864307096196771877335737313025557945734707819494781025022806448573593379135851776364018723076,
50172736614702193476010968746566771491067035036979258699180859130542616046215530180819616973838959361013360668389743092634943905688660953541210817826770860464309203924498519604527095833773888204226772105617397775001382472397779035863513061496443191077630316339964188214462277808073324111494963665275738826420139304928302607039231041456436512619843870109938963855473976676555865213299101800103190557573849403303255828522084755932056150755694571758769475923593943225668828228985641959229405569401241677158000852282958242435227569596588458567518671653036636572592644987495967091538290196818268067214016906538461803414096823806539644415671030354892447358183109699010405871945647769237635851450509326255763898757654322775664249168470104726724537295692504586229739728928335732170253573912003824982025560062571613409777226011519821702784521676152910118912,
50172736614702193476428643957652371499566973443457807817705368717770065269747059741682813746342817861081022958363526502849042215346567783635858813371623777606036181844454071351849713395210303219427411595501054489903170265886714575050888419868187539751321507983650054768610903149633123186868044032355022514575171005220746594294886193560908237220434243177288129502225729307256371374626649666353254740273838864953866133426481880895966726861751971635890224411845622891799148332240919137009927255929978587767659348049263048743655070609858965608245586645400082570848249190159868070356795629455074296984273490126875420267522942554111273162824315104629622142909362826104201420256044386318728120910676908183413104782077964123161445368063612258777447461016983240496244885822672052664246149720231674008632452119279402012464670915223962471426529371467188011008,
51250666506490785206747039256424929931759129564507878772791393122101132056965051161643472539015061642225626024971291067998983684027251332833600448112205290364403241651053443085556214525864472387772278184207707716669212040833298167031747764664150833512680887280636421021911668757084339287452042635907598935476973084348877059803221671704481794570233617347904092582294991832684859617949964729040647175147523507601615723003816647539401338993383166289313607958611893225759103390669458989044709314292822085335027099920607062255878305247120286645177223436376097471034710174748042000000727383429143711538484157170745096842756954731801597939686591764433044648522427433008367760549363697909637877113382559420607281672085262853688902397582732116055420509427143456454283608617042635916888445853171263725747319995509678573813964166379174299979472146053112913920,
50176432907487347574947070452883416793350491834670119357408594260504672217479333535113612389475659427956162457394755192661645722604169956777648047373954628204479263452379848459542225276827961651958098833715201620247849408268895886731892541517194143618633272989596153656383773570241134482136232807213119758293735557112693364981761721043456782130390857661372360961129998173439296454480778449287823622263998066945357215721707079730723702724855991100925319086330512961176572563129796770122434712890026401204932123643609178805858245288432511878478985210832521345334337568408217178009851353217397714981541917121833973578379363229469748681592945516435781727704537476476416436329187698293585153422520895154056726295803353289623259296996738527422592075019330212545696216971791804791715973646079560707041355077401804266466719659066778274509254641041312580281,
50182479318513939717108008267912233539936499124550082424844564539650200255394193038821590102584400388316024194104714125166084637269897299055328186314337320521159676698868085073516759014186911888278775463668710015634984446784704814031160012174366322271160306990877169406359903381645934360545488643435170790912971455152064876929358118875994177561954112635618133186395533718292385184994248514849698591896682897298463470684674795046524271453994869737913246248626584419295414751401806689854131091836978422053830659239559904803724419513476964383339977589592998862521202681595734393333276572530327401666958268213378388387265968073632449676445734645132823185965760834461453275072131973189922268593838193366342903283619866904848980297939458340811744852348215839282097059696495562024289597836940236701508395836935805261181763465816936516746621451192196136960,
50172736614702194127057308472636338185492715689180816918239731831972201640302609551989427575245404926836662073775789500686566683714524874376909716211061535681860202258647048553007984889082971267038243463945738915977386693686725971200018158956924235539814336985005893139342627495723130637957433267827313265100807047348463633397644711861634382176838513155955948257809338972460662048059072843920685712080832521507533545664390903044618884118697245998118774629686947816976089927496710908454915295061666835393371338527659458418051029450367491012110539690639971861826423026048869832356877114868715855982968645874092232182606771123371014113757863818981259094552254031883978990454661740734198695582785140486692296820844842409275117529196360342569401993925568240605939272565844826165705917988780906451382223443544226942788068669831372840560414888253246668800,
54274319354662736792638039562109336107652062335029365536752885492285039914596872735076340246152177202028159101024044512360907252598176774139296066577014281639572900527967169129417316684470183732398408553874411172325486422987343647694869434510679774652441948862823162908379889189376894814983800434429026463237727850808117451430181926744649324959915883771630317286312648357191819428289029301001466212611887986303622539089715052565726321793479183585755583373741202180346195738782580922741497279387218350106723581844289769743989265515949149514760712133723593612766748335956705082271817667544177004804468107342213445278516296265358742493983817582847362982319631308759043520385026038272669206526883044389108007116937826770517369474533760952126729532357811207748218648368193066216601517911604622554949559818404674718488922567621341609349580142057715296256,
50172736614702193476010968685027850385725009984025754056752351897843540836727791310381960450655634466506882979861717732833830803812298983120859773589877070372332841181989752076098283553029980500493642241924716900413335984946389527355971157241538079677576812460375976562611071047174943850301307431350395085520327844675663082591529044853690076315208824495859886483882123342322271205010457570016729267239954364494205925594597729179861144690615127798174521599303537939430054794572537010770741092585413919738869079537557262106182412349342503640252146554905153640049791913665842381742724193640021416712965936443247065352580402231358172747724971216826974185613145371312358076576060718719982232162738466805322271789942129237669595531890877183039895499936814903406231949918652204812767895077830084524416547861065426473166521693136303489493338141174360043581,
50172736614702194108380627980370404812755564349941225979700410269385750746891005389797159442436930375688812517336792582712191829588403943893590836014641296005172253358264616463259599836226167253539475511656462192845700125886542118222683650944535510635557673569096589961591821252625903905803210254610317778039453747054922783443670324198690558022467948071684746283607327883279337433274760615053359281730658795573326961344301817614017853305364514873664576317681532290347433770485795999956932142886298756309725425483959381683520906851790460067401636663467638662729848321478422469584302767304818999935009024072855500082415446360966230076588601447570107815147850558205709865395398879395272967191571456872607438353750722907239619668170743816672562872695117149654976572780863119618771919639497886826299127664321175287288844911440091738876556593241593479168,
52893424369146221651382216181616236259996961398867840017322604820160952929916455885086534954601440944457637607214364204318166360651551122651771953093614703331437731051351141563007131032297165596328169821458612372485254748322119807415387141923778914142922250243934238093131531667619927942187263058203509492670737050125978367644636575066441002206696629240786615664543133717940718931264781882265585101602012407028148178191843424684623355540070484377991191892752860244438500329822348729473167097178677807332892714595463831460584867467498366628815837648941779940811827846544859974297930421135626852096296786086474274143378325136168511165237322303906041192215627133451436813880677796934931371623137737994880440034619637264604212601015944609255543337408207518118175268073934582357447612167176996997153950614265990816690983510748352119325620785421490323456,
50183998441374695614001807822619181150340147663907276874959724851773126677470686610831361833764699277468418182130749764773349436217862409517234291996964715736195763182142974776118035639603895295479598445629270046388751382154301321991615104050677418075073244654225720828616182293073865863089782174909711437030387357858588323117457025806509917014438142364499092658838597288115629638201745755204873642245237714739788455972326047956609519881504897791093827466177715349532560181586631368791329657742505112737055811995659923677414555653304545552803244145091163091354676978750973334123821256541761183765877811003057864416398768739145345022411414788654793225287730892149902696951803577788273343944304385479281250351216681960229808635475195463769166969066157656717339048044139631201274538451074002534016317724169204964926715884312743325393372148661907333254,
50180117238159929250840331030870360067132311967939095275471618649188309170948189512217982623826992163169425675248109732796649774380407136712765422723579651540178257975696065531373154609452479426030391995231167742525296854386587329584305560621937848621353678117081095135922796015788332056695009941031039213626082909062293096375549643364427652090509241048208956853601915091805302682957752847220382911107832218043535720359973849874395713756477609683382408186558215110340692176356538981193051698636489630510652921737821518578008772235450720105079468054876503965328572158371647413600074374204748387035387684506234872278821578130048339084770905081638199117216106936850057618816216403696732541725900319395195543496952292990086867378691019478488854272328067621175417937948611737645224258087404503455581601961700105917423907047244006905483869204127697338368,
53344117543413572394863392816113243336981481571356607997686269657061917965542540352414681299850040865254351156923341895633446705324208318409316185590101628675184801547032489380455428695818992230007378115390969752678006647450761824565334611968]
private def monoT0 : List Nat := [
90526211299438087871987435522636058540733705373568531752319897604572882147635159738183840211544805735786982689720548118605885359349432254731112344956884844161614367558985934672458518356059188085263925906491950639587632320600327834165767655099179871350524724745597880622649980991232587680814233641685834305108722279394251146339400461805332008339585473046815869237448639595317823564774429147239767711582999825763430382238498089808407438300822943890049237291783698687937142612110139660460394145872049079094441473946710161997717340644309904625001887316878030799546505825223736763719877434018304454504897427322381412030480930955693453353749195110409301664432189646718755814548432273743494425419423134752856791409390643555871116349912516369486828819497575117829053424993114719132843527521876539924707653082348718543396823943471628702669653474493513661781807363216840363670577643369551016427136887064586597770780792357860188849408831269236969639474324156755937826788729662247606298562369956229887360114571485008012638499117001295572782283057341705197228598401840984199061351374344274177,
78660202501417422134521777767323739042569044846640985784838410490320741024321556636782949814390905453243225784388187590637843980129619252677823891389220037199949454431627976889318983383911021963251194355581018464087595952603616628573212911840599680020686647521969884850015757151563784688373976704987386708403196325992513685386329887824801061644265625173919123393216776037743610091365202874959496006416321535263947688507067823904678483152658043746137901505295509496952888943140005057228877595439607480669983473731716219291520496570802631825794366111967811973787794629957593811230811295295558577536085732726276845947234495415413239857151010815181277901556366862793868250014289886174215938582625164972376631326659277961956368197573016359568554274019037248995850343279156144899402559218029517694711258114352419459810768095116081013431203935878171364329807616717943640926997662734953761466735571270069919904561735880311200744564577052905338635239481141598383179881452640548329200496339727991433916078655857105846543776047572832692373674597279657265977404990235262546077540155663515697,
77941624133966670643104564064691758827677345070610870683636015271307216353737157553798898980510981461018634571057702430601940262199538317521811744794853825125190610070220973185703057400499351311743465758137174811948034207737161201814302769068884617051101076359044817697260522043601119798307438297441101783436238104035084213817529326711690682073108019129547588941179784519868071608862555053798207395572063964035276957233938657999663949419652092548285878099924415306909047430748379463248968948468421593098528746097874820004956912779825483314261333232027654038597324102059510281498202104657152339639494824279496758726883271159649699238938959227502475507974064066449309446933335565873939203777830255071876239525684288046626189347446696818006213726148208904188257249539497805968857353103378101592406439602179527641232762079326741960679933245979101251186111492085028295291380162208562147618818621027398503602954534396717774734271394164076669786519328933382196974945065866297112270742215914090513061890972778982612602378989675672193374928627740664825163871599669527156911700822205434150,
94273567369382939780160444390153370608172363526355415939167428645472328302506584200545057120100085354084017985623531388452443650886349038162971526873207722821705874394499234019028518560875366597218701606964571486864344184045994811556584370887150378517817926280532962064798616968931675565324028116280135422486677352243645081797618533885404202345018895362318195094040869171311738452762562890916855943815179673311777814047737865513484419603254300216743639858206439331092602980025148281213981078038697800923944302630223660603397546745789152148782857621481702418598879907105145128394051966995023158445625772154903360298855935510593155628118794206648888654932784267078255140514743504463957735189138285190004332565638728834213002751388048578799551726390302610147074278496513180240331991940340687257045403120574466272711167084358573707745758072067869472496286551361113505887969854537560370092436044210504063914942836106642937408072259440801570243356012019315746204631705835824681157641454375173128818413747250469860652320391811923047242386579271590230612339221067683230958849762727386903,
79059199374449906482417678117445091076210115240816528206584615646248659129808949508296323883200966589946390479707866983231412796201942280655413995089495743140905046682166489562615828488184303676070288201172343871416227432221393160012318175612196868950292406867651515313429030040109627283897609118133383064659924471134443494230301718881287762535565168593933670318075116324907170995373356493637799085263026711920405186952657364701037436900301713177471524299964575004029732505544277214466500966291609856115376042373907822340607824113106384979550001428164486949996067163932403792317685074970040509160956051087258427677081989047977916448652246495103835120705248085822411049439442222983463433446307426261005072417602078413660566794207830662250288014622815830634771345501784394519848753193588572930213416378802477111658143328229718059387208510694205291922189495686393932872787999735790677595629165126812474004828060619466673555593597425163503837407162882936758310003269896889779066217317911135870468319278787989777847658923171984232616429092167034751387898424299867068208625703292962030,
83143123407630712181959065304010508431433101023829034547988935737932368835346776156719343815472487682147669645140282413749019868210712572159759097287738944259520242153418692913133046215925303447490489868370333220931462096467746880909470416284987942150155960240789505529683141506043349045140276669503908392184886674572070183630317679273741449261082653995683688302585768155938520414750189506653583922726015966884520562821036489822951204802952338352792320726946668561023014636742341992287209443251390263161264892065426639126931421800260654920126197342313267905328860306274700325811253864614001258377248790347077358513459527087770767664397782885503399614451689249405094727914714739200021553837264373435392527635571001304866176252509288820222317676125496735590161967607977839774856727641548250554880538002653589610478966321628815813008984111035732502217009762487906747274828869479449213020687171855022785297443338881018268490759672100177152336771274997454639572781420144607931467661722530411212529972257969998707927647693337888300671708909304206151431546467065667523070896917563934867,
96041261056307384512060496546400022698538164300877375167209254145628558164097305285080667241935882449986485325117845246355204079663113545543910027531546189309824669471460400066244288559452082085582202697444800690838633326104118573713993055698197853464890001657756731338775817567295787478037439070717809244361166242233411085640465142782467857209861598322677980066151056214983949668411101516886633847920380867794457414461875408394912469227862766716803832381326668190339500588896750853066723265557256081941757545060186140944843734166763252090841198863058707862545963291862636446768187555086716788851283824180860925132020838161763455236452731770481314596845954838347871227718039669812474047540967033802048514594869851819047005044759119198907649500254855584206881065801274451915733780257879710468331376219420197489948036108090491576503680410650547255833257753719969651103488209554613423002415380426052753694646379580077957425002225548319851105761051178123144165155635629129486410492278184945373124895278185060167887638289631485442481179919788246847078827272301761000124769542333906944,
78194150707066738147360239923721262549121524545721926540298183889418610768367947923612360291727910372373207655507961056882929943361919562915100120315064403086293846217296269187594179964649587288040672972130630560322887910032849577961300761472741979775840821527447362720238048346189083716725292356437877711474017253367409504650414214958249209710014047062079605514155670901058979178064071004299949656367581188227093998746967523581214908751122340822401579474198264108009712089732207662881510650981478040635259286302171723330570569545297748857006291005140499533309930791604901989318556414852965745783996370225841157901093733151488638589033434108910364629356775576435462542389849609854108539070614203791810316835387876877326438445125135724971189785999773044130218136097341686690288325899755225370919375595091917793408048098646641115646113374628219429837607083606824476370524020822406283034593949417213815783307040803802276781682298532641231174394594544485868630259389610709288948088070159573357047334385720929483430941796642643276753044616427930599940826809085899984284608945381228899,
79320682891822117745860346986478825522539355230044260822915887664641042165406705621320505573194826493609162231885389410923151709138304617429610915681836811024528697778866790949968730920490043816569679843384655260535273829414334995531945020403026855914284871315477507727206220114419431652105639671273587520170505446054471596080297261048572555369794192848536808476662073058510631005909471096013953628619667278496092247557689450511936258774532921739108687691220051839119651542859533706837354377416731080698619486825979104000301209278457634461738986379813136990091298897948540876826440562958008959374233461508463095158492365781586250937581393384653096698595456927789726579813362225616111749263563821923094746362303936601688834881972837304256678010242539418726168127658182893015238128485036509579712683620219024575480586010291660994857174595022678043576741375590047641737393698860249857854910997348099125837178620735865252418024700006391791817214337123389018210126400351262622748324626423631693703397061704486029908830996864613777720299525187688256426311553582793594772397704711015183,
80244011219407770300272917153957279860386161540727358966149437374255595231269838927935110102653243497748402206118975880627276790990018391518893314148374119728259129442262552188165043055933223013367631106103127862755453914700601769624478773196014742799435195053068872487403913373838569180688319439892216448080852221676941084847978110014703927527693866655899453597325184945950405652714620864690528473962383115864649601872401137443390222684983979821872214641085551189300813113362992673771002624206877612728976333434429929836734991144241159447356967588372240654616574016875503851213421422165902084024567815691728018719058229182468668754927090051040739727519421303233947923200940605538747983781372302438579352594133423811397977115029482705802887203696953860611039050894726251199119620135130433377541358279340781624541688904290528725793404215669655320444440242510186480561357619888076332439313909952011914827242487291195009283249284561920697471551028265710908856087644873672380091823521557038485644531135685266862951335213657842244382030659112456929952723897592238352379852464913253457,
96540483366778577672776729686260553703143481474888160194507654014456845030802775914281190362949038302944598329908472963459254049996917286470726201011641941723872475843545280516135373580721883162017857097820806456053003987550025880776189842782897365445784277845850978982992120323500280733448125176675246308231884712456172395809962576354171818444005472256368892758592767501383213275790174711479068772401094388939252856996106488043939652450472386956896836565480026661863197713811864388099146699433475004576709464961008509580415229098573398868002515990513869137028307740038363551778277113194779780062755064213781320808157968039848956883495129074721376852580466014464923342961622564044985819952895663329635448810834921702897016750400618238931163973132875379550832770196074538101978108948636842976820665513084238203752733331513043532662349007357165139983566130618663921457839568753356406445711171768397291531190428057206593940321026358423687827998086929525617600214987593907500385333149737010503168527349351844243535946953440718338981927703647137253660583692263489433593062443883925954,
86076351519941978449564017982225467966093316977561732534590104416940022625858033797874712510784027023725541993029908808112241048023219921545651045613676502672485548391471267707857723959404079244782914635731753160041192625487796202758957670115063503094892145238840198523054586793297280134990646967903384017429269557989809869400752517313179201612279921752210879756172168311037256113945090668046959094646712114764153421973715186175962403072625097514985613798662182950160530735186550306062841038395492264622516250629207983200906352672951927113562909381313030848046945471937467621781878103780327255236343236096093845435110455242063150308127942535527393442237773246398616162834907290852503527414013437885485519990331630333458877541372008996748775292325433421939584433031131350055923456883293996367417312910400885102412790422851616730788514844824203759942567288336547058717533119410955180628875058913433934943784334993650985322857385459052880628687232616195602931655111429483516885465377890673250684327957005924347022349573044306761751193495064753837097131423912325554929334143187157445,
91268017576127825514226278661697097402949710669541307469873584820872062897604476513854764857447515574273523971681124622150311131352845467291983096367795324450066749680721188576593868293251224902637880268999490851036715515624227678602583731506368148106180354874003574366090101801759515518226161601384978491238803671947598941169645779116682242550796522660419440042346167038756073981810352149847317551514429713663412727631170480820735471328249348909612601029490706323003567354266607573375914458226611036832473991241674626784818288416337026464872629698068799894391481878548377233589215777335509732420115432875454845268319872274831572192356994826628738966775047251556408578577959903143893136259479322994270363774719173391726923613581735173544263548382988146060945794839853479484521998751952567135256055380847427011326487898088278955159881407074653712540605618056915822202806509661801798671118259963363112137158088512838455789918062112016634765273053669179314107770448389311398510579215234873272205315716238802807640512083695573600384623756957789308168941796906750190890849485101154777,
79401237292484623802076332183240604497954565345549420746618326848161040304444271952123984448905627955715905802070222857158138620127238986384251053696302454361845795141954533168562322727891842878456668845818089302648442521965397321112406799803847740457806493664795129789562051249865503997956728688088809857247800742893476384544428131857257652003219631460561433758274017288607359819280901372505100440972025351172755561621866555104086187732994409025618327653581757623111557707985218170001554063811931378279450861016592626295371888274873690334832957634043242514638151733540328722385091916232126246743151872095436116566650894173113677139138046846462849480430963089277645851757313249405694664672814954186293561059791501122414668635495496028834945860090938788970511626085474183857314038904661765937131202366972805396095486219935445407898663177235663360364005048182849901536703221202891812034586938812197092573380128847009101829101956664048440103614574882204311559805172272827355129143047124871384567523645284483117449495598442346308692127469087156412666835761868217890730055097206686241,
80662522857263083878620752203601576092278007027340195364028006809786522857532537962237729812069993764288597077385920507128628735788098056358130643519608394780038181674760340329480818775177365732258732273414714398538128001109020559302285899934913886346644283077026653833753519303636274680492089048959883765111980688893000066879940795882233085301445183965296363841536985496356317730594340897206822192347687468931152479190202646564681398187092896031821269901929703982873261394384131897786910790179156404143410754036871478403515086801321488021742041844018260569872801266247088601213195071317941759643363401233522914212863768291905560418390607879444204681005499821857312544511803542581699379047626416366302446771323457105193374588029162937082233230071664463196126095023358890372643583486385171305533102417356756747596693872522222915151161437165793515703903173927951585553261322729204464539864998463166465115227354670731693137513735781961268682486150463898894809256151720508045199235713278368479459274572544392783982173357952509808391836741210661279156100524320237059093812832325501099,
77894809424857278991658298035890962779341175525192378233574461143286688335668187889557237740580467655914421173372456789459336339625839954285125042695651411573349830349472940775271614949193648998596946421401095672104047673143410598122867411886408022917310141909348598514188161048709597468831776514309579354879473530516240652529935860477850279253995817849649062660394463593470563032473549735753715521012822749894512216088988695481745942839556679699214809426729382907036423103073996889580432845166859229194657655167442560959900746748739895440278967771269787017641314760604299033869874138573443580044104158835101989615505220177899018223168379352401545997948572502506873308318415933495489226685218513921529668211045033640457608559369618926046610904810003100993778969161963222194807194119431137870824993919524082499636035808037785147836843432814320216826188205137827666337692191224457613110872732158339373858021361829413894236131209640788860243749708543914467266630711833132989942668879797725773999712913304477578013243416311974343419542588036324245695201708740210682424909613208029953,
80846850928013438799800691995156680072410132278936093542420680438458257946240208786069364561577120643573013291008246388912218741617799904771712533618546203273708824813536091872772078175076876879281277828604129188562750845707157146837862071654596642047012851811647303166289697725192271307798280049967807375299012849073149466015191222196642103912862121087571568551625435138767206095089570992103215623971466691320877226671743518915136497528005295803631386180265675366534049588713201843101606644194693803973381636478292059766443563756818887535717532058610987889909288743656496224423705146431100410952470048455604076510718139826490298011638516713778590771690746310840998998679803095952142761203616351063493406123335288459635738590191397494706794605424948651388991779626106388058936165027043119397368972752273077539840718283554092705187358842853035269642305765774819704254570823910557401962232908535047338987203619613093779803310012019794467186947932335912684318251782600879731732030804340525789107744898871838657251959343594900681454322422279958049806345959279797681428634426996539402,
79360230683609274642916275048741435226040793953038374784118298526032006736093155963549253197103339328245952184586868312906667688581334956693662748026961741672028417691547085674130875915001140966146866560809992757002006327803699488849407274477971945598037910510581964618029025305254855364801815619078003240350752515163736958349276651632272532478606906008932078224542462878931145558321265967569488885495384896820207613345557373686581950333600845434956833425479519897889145284008176873928962724931897156897550034106839215860290395924074154648680498469063881023223307581537755409881092079106466217897554152739633700443396026149256987083782121433688943799842192624787435444907206903900572575086664111048804206495498956603832508989001802737607281797996496373749563010263448225527126230933648047212813508279655015220044064378765228483034384010582353174287594230565618865827607157049796433991728193364203416468569156969496032237159416586031864657265946770413058456967588336165324654949630352522818399837451272832530421784873470301662183910218139347426439120849415789545401407316439041257,
80956017657164590339316459950128744702434422217413226676054457331996449580497161695893326920881443354914262875272480214855105974506108819461881569552965785903352433766174905425250008744459090134128755059167295409428503689173693806921280950494492778178181325578959130597084971459815615511857927605912942396738445894533517057022181734940627005739802777055765277476113217493174101502804385818814975571454390156219479849875919767870370094848348052412257008263963905827360017123358220435134847984409051392571106294466364305535923281608013338413697106947910262185446004457695404777840693083427528322534093728422302413122428576086584279060079118510738904645022575928400370380729123066594173336543245315614700854215879075097081627808564083050432659896955626037421561344492714086603801044306027813801285728325667428446030797561599604868675950510897850290365815197758037189148915826610192132051305666690610091565326478997935791363069689243697749145569091451475246187730528766310878493020287373306262008221431953287129261983504808119897802692832528716703908186102876091148730721663186800517,
81065866597604905470201693826238013966137344661934490244063248796534117841261035078079429053646879190661574511699800780946105416444254450462635356211374867198199680202951944952480654120737965266086619860783341158509427923705120357310025977628682440070606110634817238392689098663846020575835264511727270761939740652179875395761211368857009699474752736686914907289752846034989713991695141881521283170800230548578728346877535464531226300620541807058541254028460694883344347291116980178450284667268532778346961764537415515701437003887651881314009036068731955612915385156319396890738230104381556298580242743316340161300175037391427378330056157655165249442421601900560619617931645393721414155453007657512980744740520334822014090409030300298553500803013944692730750955725756545957616335112578886253882072716306669536874493358073233613180459504797079999462190478671581421420734483012673201708353608833411259501085868168165464716581117074224240373640277000949021136377883037433267027722373510642686434865566924630879265353964151218494039411025101857028359624982239778878599756898225869560,
77894491969895752839272100625195356056894707566060036895057596454857073882016259298044022016880983400936709037239599785704334402820337529679167907856056686806579383582832612030278645415278396323866702452095334070304816940266941608932039996254098919901670942556869962125779490911774893357106840169372205991142161203513166895044199088439694173580504307128787365562095640453445710493463186726518301222560991194874075634757104193261177466996399463575636649051191823288052356119820183546873705342435584247383236267634765057459947756457754328641808226868480411118318600037035350191672416606905475442151195397510277519290731008852771363846844644217302147307313940286795080450337815389483638765084403012902940216901737875455507183983373236064055198621198483933348349853911660946025272822434379329213439570128357521437000149117766601308182808671792293006060639024490103690856571792858907017691241172049192453588856464720997958625683760824245638626340829500880662189434402201767312307850072008364313233306919679848827555916132019709157405316471057682409117054727626920437020730433984055601,
79410743428091914818344171430757157233707413733086802771388120057297434487130918246726405553151540236279776578973816263594196504814521513790004088899280834313575098607749903866805569581247065467890021100721430660187966516426894331600066027164811493869251205282141659785238981189479566263203291984607388759267084748198754268226723977152564008159341759742348228423502003926724803684846455912070092005945347606382156293995858933637654733781593063657356473931155695216709126582170409467455550214775508125357762238392829198016341344191720352364419388239986168612793082706660348235156282950126620672486300036087271134248783510666748323136025866306933158425461418558382139673045711670240768034083707942313981972462857522768744554889221347827569405432549327755642055430246757599412920109386947259548774908681160910845386415401568046403760813654723660937431002320386190469763243571114853965891991098711025567112959662266895287164940336195401250634430516944240469713279645781016899906111499345461122575685667924726942319285893729258979847195006566648534896548016887731282383645040996040907,
80994417213055851687023439461689165020075600499981379639403205801580037041977076398479261768690563167920288416649856555498991166425740628870826711379758918563372077810091313002364993652313052718898245476706592256227160034594400018317966179885905193623237432195933557557253455768522930234303222401684658954575040839864831808901809145923579368097407102637605528323705835361276228470981602603175446539813520302021550404305961199803508117949189015343018004422356417122109195305542309314745227147967476452930614380735847887718158266128571870064499128172725820411417190236079875669861747039632900424900190822592703583535498491400759048791040087041036353052289198386185789416716449646455878571334014686261559742109869385117255590653190198429630852068526370342532750690058527328444827086031902896806941005996276888839296874772202241347334313027446600912868771294394076848253838151224175504090920611594378770671269405000818151196073727642902486623956867351090795309263084567577574202242894355977602620425172631673669252399250256608662499799123306543518560708897997543886833543179947032673,
81393999951702369776506626945100920376729862104255630817258735233664877241377979907057105234536609517795734963510166681755122216705505447704931752943845602707982811099111650542082557839314075841484768867137388191623235954483461913001101007821747853267653279643201084452425623188410300338572494285329855586638720208639178840766961860819631013950241267452854660738456288010681186649904981875112418746453351926915572879589915799556598986610469183661826204233512891777325466179650361424917057685760394703508619545559051892953401610692184854080329771506753966615572278739634736642233331427454612275845984402624134864660481461854683125498439565129634827256553177234321995535447557859384880175188058976888166772123273918958550991771051234409789219732018182001440528130639916690156543024299223512081340485344347520162745504999800511938320525690702446491803102465728285798089541135507347756275546341639085463911264828503146272453378563683561841858489363671531255212734777961158117526836608753721574922615967200948222028636745899126299020273735813382127614771282015901166901189556218808163,
77894081359625460143741735246638315495389656966896577713412708472004574817806152942344843451836090171676904807786769844917312018477855673313470810253884000131926804512969223196703261618339993874083733622775494411926480524095427025510556025865713119903674499477339483782207177250128690897260790307647096641237270495767038011820125397456275866113226842865385301970661403173697818143474127790762471156939958137301001698292403039247028892685775730411525976840853193818962927068251744642966722134218136200229126044631965108357694597911262178859611136028331155556451630400151263791123058509449673754124150084717307775360074368631847070865805674214599474031732808734515319591445278051332105745512656225288886467260116580589809017272893309328797638106026313520484238564755763351565531805589806530222739138931605442066634071427551653486073969059987373093154669664220373148720910432424343737202375283551110783042991880675480952470162823829676797299389534777765654003614117200742651006774280417839681907801773196855856147716070494207398562631680855450690708431935726855180228464183001860717,
81555102750824942864358863670056661066642870953010106795343770804609564037171459522615470177883125946039255787994933073866819974047999520245337197195892877088543430296132820107836314184453509185983679333438824655388241881322336139789605808861976936168611990814332315942528227793321284886365530606528965928499431651182251249400816602273718315050440548951608416500734916879319897652041184753994443296234266398286677653070764950884063717706905658770411972086133173815005927856079906321987063857763218107615065797613427305774639013114017163357002868530541727719659832602624015694306129414951241877193700227026969364188910033187574506698370487540373480181916236428730372494064406269911021127134726702864703258390297348357586730776205460822023299660844318623667732307796586384746392669091905606998904814405546043289399421138068474798410543086503694266987031849766968040912031129071146828872457661358624753991339003257842217883849958424333660547110566141066507809883753412275748585250030948989402777461223092850374939310714122877728143367767745523663027809315895381053246126647959641567,
79510674077419840582373691520665740463673385907796724355792347673486721786116484187152910589339509201258955005561034753152582857868631243271908617656220157193889083903766060317770814594453842326059469335309675151821266431497572679233176374209833015678004148730281994853471718965323108536825389078750368287965338946657225015857989937789792567225319685761844024294310654255657991260803030368656802181906382794464459344261588632513473502517365941048587085593314737917038867297145858718240643458074880460534973799312958379596918025399612290987804843421241706491044828321631202667643244757483534758305443368887422369413222359545138809057620198333501833226825148050981005843351448644330720313055764509144749657147197059626934386730341691473284235521981222792707820896514930084637852715325839900966879527739098538746149443474389233707914765388602032704250007516913436844568720101916065014807525568537259310048002361710332922257328962105948076934815616386957319722455136820688988540202214307462844020983151853301179880937364602697079288020941861686854771313275008259472588397065634955579,
81635786536703061289061155010684398807383681370725088486801653948625073525583971073422582844294355091944659022686869718746075938277174067704845581868836718159499812718426405258056325248327842512510211060997957188052508396301893243091327058676362669955661354018996459308148189175426020693775533090500578219948693186219187710822081418752559652031166964493317062529699664758821292099757175735602570799059341653822032176199711266683445672455053593247899601481236412034301815795544829195308070064645075663005836171862050129922029101028215750555509150971002648222614913069014543246057742433451159781478651329550909550124706661679817871777294899894116734453018307292868899478630674069549059308167416916679170153656597971236020837610227580593324079004361789635949017916290709124219730625087758997226313169306106369850720594848532608941812168463145105803805060099073421076234925581312182414490892974120126503639566904849523930454996656660810601084208290897369612880610925185607681903876355744184332902728649712655620839188127442993133292969872767590271789565853547171735667539609606128091,
89813281222917322086128893500817172604623943409615276851524033876075970171795603991162040389469500551701379262851791812203806133126366317491050366021456312154920933862568383097515369154969099361209675646603478299995974606485916162104949458681138195870289477093129428293848369829062421257739382712051069927494404330059211884396875572104874319835270146672079954946050732724068490917804313916915637799540743371412455057294605536063654573287371288491371710933943619491515265609148108020459657581198256449419632437176573765788047958054829942518206926514175775558693541584259072287096143508098379882358925604494122981170411512056344312041211503613183740268312327977159703896461732642589736352487880750728230664284415982111099578365142432278290567771641536879345106783990460615680012817800133639762483242102542191896416242630434417738881163178284544959870212142795506812390516413543999644948445707016216389942186045725398699720351520048791337967005023194107166682229355762516218692657478598110985756855031741738206977239838705148624911041712281419527770341024666310749690146245287690545,
86913064616747569382655623465794546370804122858974178343449204074624777600820841055932003389018116316069751012570324499139856778803501367212490479272214747821477347341612792462155175341804766652760674122315880632249173429830776393641439145266913577993137126853901719752965339847941325718562868411187855786301302521924680663631565946731427856507111888585898539849958764121660976488120397197460353345747657874869891422379421354714861841336819837688747065513788782357035447878264934214519426477067287261625907383412909459081236268310624609076878444586231060459197762205823231463541914649437908314144678606091297459718145569985440495688257746067694305730920145477745594458204769523775050266846550312726572289378961226778293524033906245040314809338152574602501193783026306734483118579290337453609958280432953532573804447628680582667560174473812971270846627090698208574534002174596962387076715613669225633263989475765512944891263038242943668573458320749920498367682956503032532832325329592971054229659232860507985880402016003501523722046586160366467235983134200376642302558679489266192,
79563650733068735058578819487532017868659193786491691549805641773057821107439690523218072394954963536969483966613173235592553048436429101014225666556789246657584669122355411528065099547581456845941627414324480786794073163069954506036267535202202969571802481670069563871747850549840127819488497270299850502155098820198388111365154303406399838967205412210761651686885474455216857262862121346392467905629601828545699106278041685402422363147938323119963821076730558688541276085299080181234303213794654448828697555872135708506242421363204863024842835220104130835565858053490688887236930459920778153427827356874422317709321447754471623610580235985615708893143817160094467768270712291868693452081967536946349565631302719739367439400523678771041069286752842769861894796228539438629703224831434845937633950720149267724327351861710276418755996498393828381505687237236620117338393218504301832736916021236136704056013356194561618577723280079201237715545368185095304894048773584843418235047930502862782084303544633249712488143078914166336545441837986334160247460322680756356011207916143739217,
77989579229412063128206308700773032288209630014252112275147193676962902446572362852538855362087506477971261775611916775493555647410984096988737010066086042910956145625991113931426337336985186547244302328349372183294162383009811135252818618293014912461423660431405838696006346927722356088104851707135993990808388278925846927480139103616293966949925924677158396552840802164746262298336994606150096055316374666168501918362652875307317995658553216482428052422251278758672216562054361181158579718621866150037093406105868427300378983011270758295465160431373938802722475097850724983257736969262727246538007145958369926683731846825574201983009942460750024467341998544678014029631800171550561415716669280311584332609549110284417606993511213961205994167071366468885004757003251679474357811399677724080983243176416246179219131567642491944751454892299246292719347442637506951945116847892675255909255830831586163159646184371828625055172911538251999109833454484289843733689687063662501826841154572615891621260105336041322640618778706894746386311751829543666501029511069715301275378771977589801,
85325099098341225753735675709630362056214928704796587916469707309410837064326481492794129272527393745170678422598882238893127608279509593825891712863936553223241530982047715514142577597164566733542870554528136107788943710052857510319833531619469332325046697818926255836302009139216999887714576087973109792530097889051994815280548545443588034466809547232087075877178704108896908497420233838790688804492129763805413745767584699046715684438322903768583722910790675394065579147171319074808351535782433181418055958079070397488832750864816622263053160728635266921828289764831249095502166301137934162840254563960490358494639611605239808182435610822569239897788571734602686376714122926522515885643021313397027209537841361494069146159312852458346006941237323351305560406859979854080977183724464025220587110373591488242362505954149878104124521609418190630961490496918149008553759519069175268920004033928446958353919738103763276053371093946727036449677020171229885165167751612598613932896218172897803285389434363174450873722491970640079906787314414456616031729438898440213067732169868157007,
79615266449480953164860803754228516008265836342057315402439876058180092048850372001747730172949609260315665709389782803211316882566665882419543679768058204442705145517012343673375365785964919903366736814769536832184005470106803049716951010175281904660885240369657624581994423242650395955399810929888258900104238984824192182848869777855407127578378081354062368837779956297114724694389217667387496140091697572351597365681593214739717162427880469585978383811056619719838142043643905561703232632655266842465382428276164635769377141272207972884045249523541665131372732265048068202457182786355280460790047568465878549647025512422009448536073589025711678722847029277450540480183649124985721287174648819637927965429995315465565247824925798860608979346363465576357748700219605398499853120607245291351271570763764888115452889710578734756002260573518706663580801377111899885945775757308872343743638414166763321148107577300951756666604584391183324128974124045766886757080520077749053868533978523256469082561664267904472478376725259025025665810862396334720426213228117603403788702890517364933,
80401083154193181822765093037075588293968919212087322912934135280298158499139605269533421824201305153023629990758294255482216469207414322545947316133423019441517652273867621694347590758270984634211093407037320060518012002748674618092655191548233077450818687966527086562932821153550578543121868703781719866033286452747773510016047670447261738858200486780586783738589813686133467120415285967432948559433134109406558665436904829649688959054362704630676014465582757729383150431384983851506902282218802271837218649201438633049188745948563755136037136936975926016806095794795096884803246379923729340277077694308966405709846609393496225252076574632979367860236039665636226209862777899441621072620643096711453161083902113657368072779495339090476264341982410648459520060810527379346885291309813549001817885396005796405868279537859215058075787702840047489881099596460474378152677095311983669229437600650873672318013875612745953538526890580895307773988080113982546531908246836529117895016239915486821946771901630524687724874564398543345298314212033128599967990691945090078690417873841112114,
92090448034101974037425264115743700871594427389975241394378040699890047255264107785721544368572817309696514530214306387829468960535574740383036504302799923296993907628829623394355842497952083899139134645073485388217161818758151667745694561984467931290203414209658532539420082936898263021329076927666739261388168094744550958701904688968028169730969782170726989354062070826232688378782022062063367747839851625076538537100612157325733999482300617716113352260346342026767670449482385417291340092977325653917991590146457825773467585860512784603587225075804020074846955147402443375394723614186192547758821876350969251669224573298524298580303520707180998675824872747074335730083934454153545801756388750005605091926558048982462002774570966557168358590071533992296612075297936355729040290272406026932341638497317160731703241310206636216523846087194850759006422106034827928059701390525063375804908106102073155810491065500463064644160341896004201775008958662639646222774915756149533876233033989183855263981139836013744005669307093633036463268195732148425502266344391047894964894155807261457,
77894718875345105431349600790483845690591998896562283695224813435782599529602475244899074224465590309252172380362158553744297111046065497744230391924216664046259346193766185463902701030735577455372629564029450355047563011253824960873202887542450903883185677823796709047597449871914796605361694734911825737083434875785355254373421720949044979469689054474626904390300519815907741619147444479096102116400702466200758174265031256112559258732613525561025371757603276192319829678312815700498569096959835445446698406594110974091530229953431918138698916686942085687209608944097777371481870503667552161592663253713076270656055223539101778926213346123105114467713634675494885990132366977204515173229186538733722715553835828512433684208446816181190530437213512837649916385755366778376960383082042998383295446867918936269541017790178910281573197725650198373324914383041810725504048268567199131687129702314256735375073467587806763830187405456416604345573448524582045664903755132027040158519217528553770279353467952893269929371379689401812055896129880394174037909269254747537851439222105342903,
77894852365650435653210045734040623426487472468248961954335472193405184112478644543869687287523353341721239922302664839811695934356019571078129266473707593048857801328131410369885880308383122280673198787419891853224988410000223190821335205967914823597003268543905006984734970790942427947689505445460143728664735611562253652793268048372277489676365819518260537382027424102843536799952299975642695926045944991738078062778461041542938400149608721612186306874244264556933482308976542246109158729539126532800290280434151777195752819769458473238323333617839767439247822685112326105088811910384947053391844294879469307992424583491304318607235181834488583990704171345650442757740123253890306438468795712641425673065580173343471037920187874114712939816339510852769703313354904979518729533786196183345703001767395715813445183533298635873787179713684693288904578689875614093101601357798229906883361682975842283052593856021045047599201810470901192589673067405371894692555045101472020324561034811240045558545709468639989239859549774650341291780132046584612485534053758018450368909575408041984,
85096921467546373175188049110140879663680955105146912174658455744827503377498859581388920437908264238564249321024773832789058205106202641147349266880761431699090478147426671159402017950505869234527679157693902707060804391183025752714305216393111924043175181135794559213587807253221772071831183583496767675099089698802602109687520163945744389839145242276246083328904251317647998093890986651173910736596716857744946949239163080839278257981847443802304215613199460012071301673930099464598969993894397188717779298786569030844002906709438393062987879273305039887792722336986214360756194668755050106292485094746802156476839507426556113612414218765042437121172617548847612311656441007195587324339482932214726847729394819258865724011605074773596783260845857433128562683938305655206444159111570990884431261510658626964364957775016284316684928538435012687613838402536125381100621295830922043501792782746539424797550369881951723075433945949909104168140350016560816788743720558672370683488425886733870343375017393210410247858223927286595154560290127466194874661404451888179171029226688921615,
77894492851482323275040338353612271696151620729503523253915186981623315262378326297399872912092317715071896388846092456085249792179874870202360335729543809080140014759407056685260984484311160133906195281948805289218948256982332134594397526120996493347381805831892048250766348260986701493674894357283670159527044869621450380344216917223040743436494577500188800380898986050079845180323318163651173753357996089089383900952856097237889400533047213705694003108505778500803395985129690571283146288325809224229325626258366284834993994661242836701738761777900998421271504682896887830354917591216554542207598756717781457065869332999215730292835684513899952873688537521681198682829304814806698846420701241481165076395253820571875988849137520646913870915289401277960717003259735894350276330528648369681089005210156860732210799532853269914608632371989927204774445432604331588727823003815718440360251473834486887172058212397380494511027842385184475921214641681998475617282319715351598777455971097528055241418873597931547505804267061472824302910371619703372372645295591221609008507524214638277,
89071458693706212742527992437012988104618944186778046119450564025584557949271011668683086098106275563994137822856183771511252346943860861652217570660213007867372325888834069056109637347002119518000332255192179058713010856306767801957514175697061209031240625969840276024079203516111619483245924087543724287186333583601033154677366118613862281808210158402056713935250961017140038865651660465261724188532744465259445941471277261150962036607196007609849064861279684957555624579638659107638684006888702611532991213145912764904106088260435168392762883243207509919913618882685012473797374279598735729296937245189569657398803762258491126716573325405156211252069539810395508929023246118803389752681322620553957756832504995966332627357276898185556669915251226710781647196574533844671201601771367340992341761966231322933495837684202516088765882719654722541792877256357439004452144614323518150784586157373752044272667346964585219815724194500143823724737325663547291776545378808718158600329215835903515625426415792877374999543321060017814451068614892849647354465571062650527762238984520057689,
80081551840703000396330433507139220824751031742093205101695474929996330042903111200366101563473153562813613156313636021751839828431723100646189666646487034939947737939532169644552379371511133216462743688681703720522224194762136107460674018588531589535437717727697708643509442535559362599260380765403564047707216225292731513539792955902406493097514143158954464374449411112782014987330705958537228080666541962144824193245238724676405705507758194581846288181709032237961036664648443223531574497442216123942054800959736777637512612152359156601420706111684044048461298921659974952232124686959301277066272976210686065738059564688162756309634528422345902374428771535002278669254285068946305835993116023608988220512284230365239056573183598616123172488346430636137698313070691014526453256411644602115525177025651355835398045103235131381699539921915639091711574155329089100591072389751473113592726358581846983863482387380361204877396850651399487053587761321474746672904337320306661438535293500749293657542341156570970759580084450439171655981765533509084747174996295654359553958876690514291,
85353782343432437408910167125218681281179504149837615145213896128497865931683612167911906885038677219726017636059310213359934058584824404863604580996902254585945630630970555857027311614286960984485031674282055724471192322132452477487161788348325080086371783397851025051549585863598007157391458449779655044412576726139965149632105002035529898146870887859412890077638483859524001528710606562012496678407433049228279397373107564765965623243135052191263389058802257575048861527549411623696360008779557544380256711427071022743416532646620020064234843168968466413812521294098791208710945082175046958439686709118745101602172127449235308671801265684418805999729023450511370136708567797414344430282887993402635369207364107156353080922779716453724212520026521270951228557825689750990279086824875203339311902288081604438830561988572503743287134276723140865979469087162498199443817948201744532708991354465828385681771205959460165778820099886138386438321803211622391482095740508026687654959037625146004627922717185731156000634823519482621856215137476360452936925196491630606129350485995328397,
81784444989497828498006157048581932625217410924516545599458295591537532372665762671298310555696578114067500208394140639265111713638946256478985685189713451035165085697727653942298187466144233231174517732888668928709759332330928098660918647742384104289764011562415543389203418559114304313500687819280868945983735923925876189393314970341359956338670602060411168800139674361541806561152225455368165790386875368766023930115578115935314563050558270538983727062634375366140719976481770889738940919545831094506296945065386351625505534746200230308265849785179108085457185519605291764251028707702049054921221624313981045480779370582367349497420044872338031124469202005969123139703076995830291903301765821891610543521085252578671799917051367501657264964894713299280319909359410783841033862537965223037154909222571570314505411923492644769226896861909801570445692810965378581025499139564560251200589983191192501736725344371487974814475927023750541439070230334256104734823512938757804170244813885700308651477763209371773994282516516963028145078329233945428672541931821542532900573362713707273,
80994328420956098792478394206128571495775482153539976679124514752389617446877090565718308737366116107647680923802027637647535420839502756057094516372229759756576374851611643166025939517920646774149768034047145825214497746464019850053560273049832180175337114291658185917667336783775815144142880446558601030345403427415214963303615974505988052675276621545902378393942162326935270849315675337869627024569081373145891209161818579638968078290429722929553853198871112776192978261880609764620303096637973748586282620912280622009447729417901292803160778516734483925071388814122623709452062914527417212632723856390660678508933056504224044661946614439526682505297873147306265894267322307265827153056624901082555831433885931557820478804765403801787908389312317966411636742946347684553867069981827774953603653717220077405435077832261591734756084488790291092800759921970394271783532904704005263245780197821618405828333729088561927710435440742750105551048471895761660187523064262430152348860567194912505564005131330865810066345310279837211849783417475958370832178631101809827173021386017624685,
82833775598765711544958881579056696074732918114196023394574985923945004038677478086989226202838853898027367419973222015922196696043606205023696294483254750144565053184286208337618873888463980759730064964831669186289703885506442060693537727887599745460139427151063385366032369202993499892193693567666752782046788776061651333306721713182614039530529943302856966790536373630793164351263259337580700492704646138424957568053140395117021246810466602817337430727340054434867281450839445273520909257563870153089375591129265546773033542442415447237398785258416477885164976070263459133314376667920462685027374106078632614997365277723717506402366318731249575541770315380384219176630430373757978139201005243174563910107874070303834584799930761293944879509759165829045165434551419523739367458573362827498336201980751192158816658150145327489791020851788507486756760440179610024272354933715510555307325887836451253021220426512892547603592489396932940915675692159714900814808717943082641102083571599570322960862136033082433090818670979859588473099948673968433935182588828150851350786986355460719,
81246484168202527556327297409672899879264368274471975815535823004454356978493833639235086454457306690404304851953845758630053532598057333997660733625694312633332036233703441990176782450842593940108517639410367668522052463159949226536314679130859653953433816275720721086925274502650430790862275876030677235156607343029350171468594892518717512295827968961667037424906401400707556281203308364290267505212265777069333917574898824827584777340679908893260207979172667247133981506148055358735538649596587116996118371535142699308430784308543511721091831882669787642059408860212748028108052934796593375850587575476948624976621560079562603347961858639294228848691464388492992292934868904715841900773407934373075286117437912859025016298542048222319198054961855428069213288768243087693965410816590673609109809490981139995879508229783957039413836852195865240897916461314133146370642062950561325508079940145813609174935384833987663675024070581099265829243165350829704270316052814451474918935632295221627914582229579571496213104914799208879165609728326887946954377078821953820978432453269898317,
82682091978765782765971506502693440277833545797751157494005823280109306610263786142462990551573277820634940770394040010901217489237875749849344216608685719135346834704174596635034702021240614345343349445898552631679699722562411470424118970355131774006175151057967580856922410346576553428914788279633672032198461500032213025687108213313576332668655600223827657697773822246757169610337882147615349115716060005674362220599691529133996062837730230037343930280101761447349800051954474935384797811514498757671610461963104923452626510553019090474809658703101524727226606691297584322222844656977730946923319622171247488945334525216628481387667530555164975565162561299173977765462303489863796462528341365717349140111399705821819571325552324129551379237377504603941802454605428604460498617456274192388443137849426343489341368197867636117789781075904601264888268343392888602161739989348286800777718892865312803533836350400311244808241242624118306113719723421679064630881814194250128228564554333071994000190820111047922084934975201030177497541589880309074743320407297854916692579242032038987,
79159268161977049998131917195801716107239758031302840859983700692591058667478676442312771773138064702408883089291488555482530374497575027193283835925270829101202908465985894281815421976712034862505203158855184068406281285554167080701853778254021174395828674325061699029663065518861146876573216364603385171806888144411060597071401500996017512835616994660205568203999449095651242213628457242826560532934182921863008282359845980667414676573638020899102835972746590400265346407738127820224491912669892829492391719757099401270395119525544468109824948474713015321058829356909658324701550317729420307043360329759283482826217955584390639619214574533357076372079452600486052691082159134910597797430262942447345089539285831571073220026072983011203075565153234615625219246665799283443595822971110580327214116887427127299643979094879437829789242347625938610151563223618168807595354863774542828110280861960854794428855961764463421397117979391439774960877801254670381687339193289082471376656451910622698546317765106701146994620275927071911230846615650109265634881544827243889867717382173804692,
91339677890892663654781625718915279179537519450711476753117898857461615525217553342527565557208723303027318306467689660703150640556334620163400114814262024696978319493623109854619716791219498987356510638182787190430322034496854780818094442661883819706513298863133812210404798577080807255310697442325645323100040371554588598088813234556876468184813310844350878143350972260418923508305455198984652085740200572491161460454356160795877623931327448095506193805163582277676478366139731216541412060352718653191998514031055585175812185179507249011756113280850621237752560576519429528270666835373195466618754830801531254157411233276637595049559580261282291859910810408626701996835501923777197415346847003695175236811840172947124019971553229721396298213035237634704099813244722206468494023558487752658876362766138375277963619614216181937347497838218579955893388244861120195917087469735347933651960195584233665389286651035153185936353773007872428854927116104583844492177632113137018210912928809361232495842797865817160727497697592414905951896170503594073957406425564838495714408503613460151,
91306088338501595284193300570674529711738704460843028795458727807801739773885591856764411210046324386154614318290227626902937099488032796373287187472252519078070087888020028002327610369445031726898053785224656848291635440026036316497481007716585566896869119735407726021168583911999283646592641797471896595761621085622423525221602211579254581808475539039091291444219058165579929088217482836956948013985606228975470934990009977344217278966206088324371615041642575258809262229804956538510629952571220929593363238225805541285393521483142087905166259196219189365424192403109438486238961670843095913454660590802560604385382184959414859763810173796486124592869289013422814303207999409920307202943578479041674331258400586206327566419141894912093601038389769171533221865343458510815571810168398259002906568256662283574249663253501002002149894603117159202135143646807277640489759171705944630552337515891977748824690726852038251744701549367530287898360322900137501392190606513786397156141941143459531497922019858381675877180823861670126183321182111642011624954711755174693751771156596296452,
82800995922514679979039748737702416463751156145615638150989921953466194146154637335990944394746120387758763334702147285781698077290296985466916863346879770682839526628489770203580341812393585892386332994803847645653931931248736380576594812747108149205471041315533938466029042706625602162783570169490182180797590517621355488640708403355014516526305009942312653475988702993799082399117977442617104381883862307178620498566038467124686080822394348729775750666928764257083705240082210707782978397713785005805079731715604268958681473870552196025111248232221437817432318382275169652601670659181398344135385206861419484048212115277529718028746526353984842340039117912391118918329785562860133284635364895206067858627914040456221925522724278420550666759293109690779030927496629330353260188315774537334310459277911876766900600735887428193965783793039447056592770273071195272753743372765025666558056146189588454001218351130238258012847958014216345573573131397233772443864190722651279422183261608844673822733265836241968900989563361710433238693907063251331892665299185738715451608691247628943,
91344085705431259057763810009777640355021424628505456112152406102933125157701288806421214553460169822053690210721220219660566863455827651399552806169174499967661400354302493553237183865578943741010902696831894093080635344229755561015789465178564676711930517918270946545720003637013969268364895924326462899165115456461474901613274251834296716457410085948856362912609914404394215928849630236958699139587515042630389242856588808168658930046707449080218379493706702683241907284315384286258903428643867264866489068685954106008493600356487178457661014519725279673833273559238472294065352618614484634485199430145913007765885876930862002711788121887299356786098260353366765253345887445340746358953489865241278925540253084018809639854797970976259103559223618166172596329896221204996331357062463952343975336464283533013710015443015673604273606589006100839892789069694934825107023734151710553594793528409326278531994733810797029342227864864870700771550546422414963740222786746629653892214725640773719525846505226073607364029944211680669866839229613230044606112844540809652724078338483815026,
95052599477820617094984839192072024354957658568553198408873084998033751058064964287036896924931229761168783327001514318185662459811295222138548768291175005501661927653333293335536907780068642449181782063195694485627971363926210076429823322879247544044701013496297724629429024529039690567582114876823363163899785377005618506247053822938253776078494975280625441267981273038646262249190269947197790550162094657907574978006577175336545200983892425003269806451456158279393485108965185740617680572424829490124344409666987851809968605848681194299797046866460353739919846169269057408364764861022868760922821871905153071061416586639331399927969022801692533761551223911648101874763186835735198781694922480060177131846385804562693907721627531651003638574844529109299550567963964218171443896108262744347749372458060424671850592082900330689091315333935482792248401326982937499503238944568403792732590325686552102487911465478896076217907391523789941377061461926256250434061633593277549756438363593766087485445586879116560986240021510101890622779341218359945067866473669341291169648318132847604,
95123958030916421205957205323906801487061628696078042901046323357464109863972761993734821881036012652296061483035583146418780458825716056596533835517268468519470331652315541909882269366690035336812960013213516304305466066474873966686925335048288482271583603353657624732475497778743554326858785407711824839093244752629702682098814342805873932559597531124175481816649252367551171363807687365804771024137989243151580530029643203010094583959406754960413135746467699647319503333533625755700508713967811788476365519009631176269471747797011765261472890247377632866658196523408338353380853579453373044659913141318553929871932698500795491547606718492391718839249426617083608492000832679941725747317388462473792172511206669881626149802864719054540176060008234107429220048011550201889381505927478979743058950220707605302442923337314036331941188600571141477996262043484589128737385838277710906581633899247277055515662991378305102540398298794997361606699553513147257718185724870102907503648227635138634082067475141128129519909886175064761715614585823248114598229056077228633224339957608203330,
86152391852274180725726905880344548047575589075606574043833866463375543777186774920612007585478363131461815086690535273093838575406151527329339649450401434041158632330636275284743157974240473208961981376363349770987599544583902075066620998318836949453031044639982141246980625071531171580283045327707637573034313622174828087558601551298595930065020615165945094292143787803363604426723788109123415621655140419131249281163213321381575045212166471487915560619688637297365055344748240851474369050567349079615918350525485412703789557731988856532485965663216149250691402993603945486508156568497911812026765213870782628340932664661862639860684692031223497518937519097197423644163296448223420832181638357562268755873504078550806238418449583705581867915940578376450216545712689094740680897527791077234328766930183920507475739896015970532725981836856442616121847827360424841729989534130081030999024574039631615614568750668819557098786271145726039783848180888691747093815115135519408346259204494673082735094924829527506559345437898505640247882022519295409118866797632990031392391389360669368,
82764094837196446439036372186606535760049513571416004945448783438093574121689456224836513703834453025220193699375856603667206948790431736226102930449692457936780007290330814296048970812163358121994983165334823351599844592338224208674557021630102477880125248680234554357400589301574901766822927275528137080501438776657244167206526292980783308320394271802603254581049188891266501038621557097192104161531089558582353511576925786221130800219158861382726989087880900806767693487100834088601254137706239691350156956140525065488141506189766316427550015411667566292410860605683030432808904732829020550969789147862351787364326307518398469207765363609813291780908356352278973569753954488835300142909879172130678799584525295855025774747940479242662476827536474260792716568146238480559668969975733592924703760876320941343881669613985482195995046182229673704802839687071354387503678064840379031939114009753357617800549055789709833711985013316951572533294414362152740167422959507783408365561325922637228912615445270160193008585251351945022078572408805531192284590352633511283250884244948993309,
86851956026081338355318414488515734466702847055723989143111462663690885822519903055281588525293645749580806876149078468293926461916068764307146648860241937591558330693392036667745577854352503346162877547671171329198323445261149974843678861338772392735189354489258062614766185398892942312122333019772139334811622194382760785642615650728616767631115032579982987533537964718752669303279265497561026261354513333233380272489275148534329102624273222253398369566018668509254950046769559339138763582406179924975707005238722805467389610278774191663488943940296467670316394847169985531627503278318432797790988014445604791061625029594032322584120548527617523426985161944245297557245661273955016731760178059005615977574166857637521646427044951069186531768231808371274558579555181529918990156864276187369924899144038916366386117505389540128837287809188230628640383885279871275482660748746248990225743302367931344895912340902335947243479887970176858702006359836988927282833117826802479385001211595023906829297665334365602591416776118690636106828297282022337816591115115912673881528027810546916,
80913596534395316672264717461170783385884423983243500709596514316705708298970924122192497596591547962627382978752978958355159850699144133654147377695568316220471396151433845560454771228391242602058109695717436673426694615152563165731020097427979471499268692403680258589216362603052698145168862069296186215525562925984636383311557570250008140689674340655387668855271208208029011698289031783177823756870778993069064991978753161588224009528839784998746024613061421022952274940780815359170841663833195110560473494810894620416682960216522282853432215748176323602134919588333143180110280216704878657008048011637498758144322753133269106661847321329043917716876353572459329757964159560067856724777405803112616685285496268241904510049092315751799533723312360218705254970620366079480837052489127392262099506989969438068079342163235347427975943666018109439283367720270009196643893707496549238264867322843810005729554959211022216987083036463321277869280257143611342334787860686157405137366468916488763214886986455719233515858458128324903971010616200472063017608988602974952809454840785750163,
80571239226393548521114402028592121431633948602864364257263932496830926503326668573467556047153087523037688225557048990285536631060385620502379808211960447053077825749998092591158440172544527755403245998935237453314486889182821513328028950030041158260446912964118028395613194001967631118419738150413769113705550045874902204907041429405953192202075293025748772569188626584313749539968365107161533677223306939457745057608276328039340590134695637719116155389162327970648376903366991134857644455751744246769682393188594264504332479461829599377322167481459267509530322351269664135847103543384182387540835045578568358484161903635411202032899845406287823499304617444352778357284668917255480047506913042157840288493647641083263943296107184797289489127897910926065807432996969596975856829342157372315012116912630123703479129445323138571274273644940047681737235904672681578108201603345282625858939905196477306768840197360606813342485580670987868263989043646491483029771628339545090347078359550557404434545192091444791113541437786541569077031647733487638602398098793650580537096886998271831,
88334766808503403025083196624278795054019718605171298587140707340115950591943443493942619473988254134132884120709341403289693511704700511200077676250231268585333059660735324747306341679588760520528329143837844193053710655669717123724063206753556671400689898354955608427284205355138834332549667806502359935437742687904944990934293037232413304490353202735843742777342985959655728392918826908825746854517614021927378113077035579609557426020897560799167126330935145798207767151656479963652477080011357928346144364949717241040493818339855766562485361142332056490486464579948529087715528359740161131061222404528619092795513262311245014467095858515914281598344295378414646526274714853501614867634357855369853492748595588537109509338527801954722114005436556079689213190860346327913623863554274045658165806404417366939637026562304145070130453063225771643709278069908744629179028052220786071326793293629566028754339535781490298361572959010946731859397002005683338846716994543712839836502920601475831489836237857221058304618034679666367187428631196775680091009454174673923272175415448130555,
82906228119061456966394630804250950108094276883077529409036976400013288852198272153412879740053232134132135680626636215099518632925079424100131422207478349177546958458034884185317128939145077143189621880898389645806680570124060902143475883576408396203928751110180372098297403027071657903672586209843100662764835262310304550121580908446255648068437831904223455414935571276939638433819624820330193274805593973224229857556778394586486680498865964965312614979600560845148085378766104309432722452189784705874515095823269508171477983936312575966204256734818271381403736415866021939920867654720609843865071449439100610298243340907110994191763430504540386471245831609536911977157995670339533081656946297923564646706355445494348638740939411325338243555894032623465428183961267470857621397410734329857632074292625386141718420870633749639863048788101565172491158959452116888796896245733139169621595556013104139794003721103083937028511485647461413931568384402640124355874667802978953332487471453509411810538879553066821842981439786506509436289880419451563477172498680082400389778777105286484,
83695797130339641207220525718019535609873148774951469142271966018768183945736461841969732183210237100663902243637537677385910988593281208935555404570850050340125602091075490697967575960688562470236858790542989140647419732008446592090820217171971731967499878096923021929478923398554901058007313027876640807081894927446322909071929424597974667332060476727591857017793583178092243572067296062157005550497131748392602688327692930657984647214333410492986771179653399507185023539411712562582823084109557043903764946509720702220756043636819186035607838762832556799115930935833994212344394856354438097006615319362419304771660786076139301094836207032445904372696266866291502467100075071433825081816634792789648004213513350979882495208270327985629490010085462568431408844904156445546512793453754387407275330460608016389573144415908982805521179777108690516972024467758736448894997029991499683988122874306071316101057439946365818319825409038502928712750137429216396751747449615175489708544492715523454129504745302470229346953989789620127228760763476365600891796225190383853784779944197867038,
89076915478200858543227283330967199794023021002816163912687259923784225623854337350826581472877314675850356602117664871730644064368397694579028866857999962990608583378623391737030954753805665849206513127716930880291220153216986906236242877150570162882950290238166856407076735665751783794702032932049873248259238917118832277487820077107616501038607876806353228467425479934397475443399549090545355885152508547057338091865392296633433042749020576412920997561535814469578792968563707004759780465868454159654314912463339984990308451108793248528478001507317574725840389467597813230135614590882421794836434342594372262151575927381598983378043245324249713950024607738090305257602860540091292530468254448685100459822367731004399020159623075847721643386598003616176684011294561909806186824779701567580833183977336696768599080075084126911877048967820498654276596312880738563124671952538699634745910605653935619338057062667235668735422819909193591138409753663355336932048382332815604819717206144491440511140658218121782301389634315379986123959392232375611743917030061539202825897426984866858,
86895335369767767366878158225138005585161003202524615449534127901375780654193347367317818858639140236732250031782068925345043065646716426540377141696430160319018000060765528900624300659863104847938372484132298044696793052893356339260485526883292143647430516724663034575185412694086006469113011607916224065217377432753693515611051587885382313442893357044888113762691125092071677489516494570722191953572988029018324422974338362459377964670073477193598586213747549894250390354111412207442390337636019742889222892233563709187630730948280103058515394969789307257914929729818814188006083391826329110103100337246744557813788563033466300042143517861726735312205174478849487341097212841049626638450646000378631297436963272644922420806112317788851394503709216992967865058819478582060115470364259581897524806233743005419694841159737015381033715430750182480166884072667849368708751426440420539496101295095774551780725821258729323248180867619298021333588210783478530194536677190298424423271531458603837619982584341261805059634706045723101694091527596252067839891199476572781516572516526099054,
84637234884693913593422947763509298658663584861593634523758028918751723035727402489556231307391342148460406758678593045951797785892842799282598745391239392134156648292119768945383751610461069415178694970832797714152732063146615644553306122031590621096991414313076728045124213645001690382699402614406761434782602040074852515689827824804303577266584378660009878444547309144804199307983190817801105387573592604031838109243466978021356190102418088663954921641781140244117518985970574881953925975323464351050907150038622038346749318616108076359237988602365917870996607453458105435553192595185270914201951529531774932348394012177166888236291623956101113090335309144287069604863764845480197539006513403537226532166413668349770239235678365753154452615195989490095883822285799467943877591970147794849077796752493241649279401612525019728054156344472423401602882832336404081664479974002826424666276727851434897174288395119581221685266305364075396457235301837796915959643400706436986001599373591248527503492154639216402944439399542897856262538694889364603473141249566099768829644342956099270,
82705957380113337385845833452682314824593833023490123425093948528985724192562131912018170219939001312985668294685688528496059450567915887797209544644771541816362306182358771090140639831064328940062498248592397898326174036831321723609134299873876452026644062151351902944091183666817817787247119454783128515781392092116247063064174774271627555714485221443689622209694862854734981418777290990705246541090679475198494671972587297325133911627670584689980361566085910177035933492372549496718903236440456302415035908164327738076922788581027730177971102505753230863882549361750554397874157287843729954038248522314695881577401439871287620030079748773555921552956949912957560683666460229150220414422997237187470612988843675780397093110153546536999003528470320932577939901836037985376903325286702519327081367158244080951974761276124921931344573654450213391163008795541961436464024471717779906881030455408751486545409325493475891801147465808893048048279184627697758646899950093646498830489933332447056205741992324372881336150944223156490847074346137295682987276510030048090254366072660317561,
85334897870167936680598338712525232402334723259289590907971890045062433984094789168351109820767443723333547635722679961278724298457769603246963816438352113257172276262751005366266064366557065377599717804196605892012262872987722543229322607485204072560422071360165502144760631237466651187766278075196615372912653488657653473819182412303119219181917066208088718745282845408728005530305917827157858971464394978269400324199677685316726192003962680105958874282386910949724273977017267451268589608223836682066728438164459270061256817627975068304780437685527346260229995540848084805570133984120089690932487171257828244000943886329868853856665985030112089856664723017236692840339708257101371194985662001903262005882975087924331734818941774053960858522875606074114539507395543852186472926780805178510087935046493971602122488246487523640528362761345335860197435565020441890938438294355124896538671850961992470605676088112015419210555833935670251197509882418465816280807630129484349840638118383079268661686247118782221026853849671657589912985256396152130010389422085947541176431893246315276,
84789555744224033799623496764968343581173785429419129096134202991841907721726975418283633068297652956783694980577314023190998858191683761038028508349575332667245757090209538986496752977456025527031338671576357066023131341811259958459639716125765359683103209034496577486650566057198202440077824909205366888372666879583054758081952280342605183540330316305448923207431352497137422544256291985586355813519503876223446081672408966412732501664578254543986075610162943845390387127381013179465739278709778942248852995000558819462315739158863018211789215406593163883031801049144867422339761876785539563618967003904346557095156870030638322858849311756456542706059162203048925201488307677829286341201120512296740930069832118397345680810645174417988214310045911987381289308924153769681468711090284279031186556076190752471203308628881348310247119345816298099870899500155787621647192827642864298112890437656454484871620633269638439009453903186955198488458229326942229145849044703357806294131033701959714574985609235714704327361467738111350784035044279152645392288433276551035358980953533432232,
84835826363471310752513094451380942389157183821554066239813553738417670919512615961281012085565715157146958685745641011198263429340203482141639106723294683795257611863629385853777830727971920297956624278744348760233660918997766626215005530849256542350652111562961091668046086897307391761305568573387483077366809886987711979136173103548737442185268470020090891121694584082408806903818771580725836170117357578405499430536932785566655439683977820250377880490160065769215180237045182319759774115410791259507109716887491544087937147611484102298063388352575505130406491428408624591323937905269034700771621185033744067511142461098242976334260394107198987117022234645222923089651223988336842068668713044716200216382155305182350561546438876485145470682207305771200212657757016456939558388693351334069038567313104219814827386860310384617307385379240155369703580716365025614823756791739662317800960017111593342347503338437225344227151506766917332004962555448524084992354220504232202317631970528248430494043906693341092069078304053643858585366981554476580422761749421106033113875103441164313,
84617312119190941355337093173579399050461491315960156526431421349408568328583723936697021403969761906704239493443558790337525121887138884022646419693971461374032815326610766559116835580568882573200992156212427244195436246280172266707557387827711815920675300018105281284841566313675481206906914858545994554912222170080104500258845268901945425761300139048291982743891468828404280029364375699172455848183017946696830105805951428481529053252870377650811740538007644909341355304521755870515653342175109902254137086210643806607221997981192561168724748817654340095055934435483507068202569619484066989305130274381349981080308350286331947724673518798257204788844297838467838667003772254597229340352452245047628571389174461511936857123599764782013724682263668826504412178233812824770798543996864922884656629790732181693578536747409113463765770610919438375163385937672320399665629762079607318511135389723278925521144560330479325980384084762188750953135119659244060355727278838298412322877949849234380893069206129257827571523184694531145843990750432604065070103769377309245279657089500202853,
83737591775068314226890274212702604664584302935647323504385861175110909389418745972825481070587119927736796525106807862079383362968630041620653641238507471954661423289867099162110703854389598400044965478524745095072073560878390776238105018804570790945315969606038015713127277753047055304243047349042296664613344558014335042155151877839063253949515040891094412556929175125864940533145482174334855554961150120359211133437763978803946134059951257528014161850075951108746457338484006555896948455386813975514366420001312862074922554207409661822640799316655129986177998812820516792964367368217102566799552326361745264048719520075818903616292108091759904115630660511327624047333111420827006350637478045414920695484736429434663934693763321917639070346156243924418872599442286437774566391552310118664049929951793981229869810338748748699688627188280439442570081897268530681125113576400372003108183153227020956891208627166453013627293773854333019636412011754489627341994378456900646171770958998573735068218693624326254896426877890861743308177198014920345698191337863774657497621618495538876,
79783029713341829583454588051905175442489478298475791250429581891077743868789866675165933684304206238432078097832845340854336012921573392055988693497744629473621229360240754877552009440620596995275288492534729001381372948484690026532777457660902702190524237499388545226904303707165889531928739622820171616628725879621289090458689946553751023732271859316577354086146216873084747427892373852066777021197478445930866835555396463848809882002941492729704679003901120089879814412460529985983819590486362058527513485572257840764019216813706347155791838468266436963306922276244361146529713169115048593743077965064579539806149866098602818004671177173899470173597473589169310544955967107983270827422402571296653642504767115529025990185284637537102420408405705011089825909477425986974455774838508456601806608625754454895252248027300748677574710597631756069762987093730391583523233531985309481241360346670562668317332268445571365122353022946421078338945106377603132407077440974645423938132106713956336779137215061113937819586819465452214433908359622872418880933411576025372781046386138793440,
89822670509021517285415730297885919709699750370962377477495434928024350644327032883480866641425921443053073826098209154624803353855852169124085516443636167320925702590251408200741452857073714004849296237399549325129869694765856802886825555885610134222861194027635633021498381972059596162388832117980178370480835695742801267588241242222266929141045522772046301221403290226145149260489188869502773269503957110902032033696515406533649747181580458144217392808113211040989149872286641296187889944192080853695946642955078277054272645770456510468044512637136301948129859887525798992899458986156759244813177014510305713188677878589893513074399251761921666608959520778642802354449541246040346406822326630343419509178498220525115465362004795070459827252587982375011182747160645344873654530640372281114635586985788444748467486223189876106483165910275844332788842541353441522083511562562754162651224538903320812682805668609879434996465703171032621664849749839727132653686653867073527975862814305780768301855189906620999716120100966075968913998636685253118688129706556761945678529088647843188,
80053068541440225880481824681630199570243718767926335075476717731001818391447871822868229216675442338683593708997069544683293053633089090995095786311223344731083432630157855839263958683115392602061448983382474845873937821907936314324967929307977447066999010082620829533067844094934575876603556436824839425411333661092618591838489037670811517067139333703142100971039554644608329233056247509509521357722167484686006606532996276846312267431780598425888879538390185679879363619972213859811049084770321381623799110293400908302350677435627031584802888636844391982438762671640560403500562298676311600499066636389601710293992795007947284145339805935040506668118288854614327131653616239359265129308557226403934534662968253219995410820008973548774226726564046635385719430302450883940072692858270547187319653144488483248644292641778331591310707399413275186878523460918103534197432992907541023812905464519708341553855261036149603393558528752190044084861836170225373549791910571079314500647701441922808003527613399150169480380875370470855698137281718921889862767626116141430524957871662842940,
79663355642780215693989951254099379948131991272681961431223361910975468552943866084825265488130308252887814806514526696076373289498754937255443676122682627030602753782807768675725660207599806453607346618459798255500446902347133223815005127279621100058180323802012043446029584871140514046254088881987940907437284944307334045685796527767174113150221629707904621015983645665292108454448281275808412773039212108358759582577580491572540111773250365759488349403887572110793374580364347937142459165256890227390496361908106875552474641711597995563048301956384877540721336000558422499668929000096228031402906162648536549660666514456991807543432923644064622516751792892506407990906777218378144321481491965400472561778723965909059036366929577443620207913300674622265550872341930508519919011286126171522545277720283597203706052269585817297935352877774206957933366684838597704170059197631782120171475305362496777399083506962905179115195978721221090386999126748023935471510642256828275712349082340980609348278706165771001718703076321806782324004703969389179682957185776236207346966891222387469,
91287145232425920079953436908748499234210086028310396568826096294142399275266477114165440248260938111761132278128730157987833727692973602742836285581510622257714146755792156877429153679642839899398443170925553726712794957280959017151634270659854993993655280096137097566182458299416438087296454910175927660900400133875809784441557055832810316222864416345547590352016214682602477204525714443006845426784764695342688291029730784951363616431956494695247273804892704724156102539679443525879820009877951185893685048400204705421892884929290924573721016756319936582871146396252563097505975678160896046439255593400968615765878116384210169643680392476793201419815041939191817868933077698777205856060833399407967816555156286740569077693248361648323662081517868049815104943779621478088485505248631186092488947195926413927788223309686948328315949559577349316302844998701773103261448050902352344531076103748478792764246542106972396611114756558849826164206435363376302516703624133738370499053422005988582282908931817321529117731522165133050638994836892415454420169604387745146886503506796742339,
90564443981473373365132375829958746412324979158628853508769146943521700363005407392569190713053912779890990466861004324284460865535908940097798359793114936011440915818977549812592987992897944870415715106124831602857311101253712112785465560094009877387978089728892714260883953017284919951565271681062494503588528496101308067036792230710209089483015293955900080380202827451834111171121606834809841936833606741808623826789157227177467324218836407665499952030647631554197613367834817305731407519571593898967876870553828140536513480744028904456995759132849663234918878674195287001438403990923585077964230089121165241129761110215374072744199186657549730526040948448856427752371971198108426267644756718163493614523932948027702769668477584459863300310946036629485078432522273694992509526794017237593025216398733383065426230069645130083556794254816126614019408069454642154299551775592991881328080954786650564822113627602472036893167971604323917613234511165973358407641295211696084857038997936997704754226755106487593478656140606040045940228411176871684826542487528599970138352653544636873,
80962119821360536789634686658465786860659317355424885310979859330204261429425476295501910143376438085626683037531864395343599018170403771291812347038797620021684810410725744387994580197410447301423343914749985497976411213828233404846772910780640075254930582275119357246489096100201395298315008151185158624601712339192534582111141472046666828322265581846226946762072973762935604799529135803002370578417527640726917829013481869494665131081206725056291475515410845799511818251552700484958128600627743588781897846738597339291794863654653039671020842437486681759202359288053795316219023457124927091043999314331245924620323984902413179219654410695440491203333577917500574113721833263595616380522203839028853674475596586752869084925928071889807077311555303194167411110552973385809220089880001691906104138334851548869309874204239747679522765046487009369800072498848074052525496988986522129827450798200549514791344220388199895773706801483587050705478710678278889672778591129552703939666949819108872983148600381436373940602883129771576886395176155978884849508968330453488392086825445410267,
80524332813715678401705875253581281507673691422300014603077303128555019327083355369088234008820312551228446077675001329853737860642012240848125914939514630608481533904409563194106606499315969976365016343204797855045066329939386625303139985857723380684978087102737372624203513814185802295020800385247474412997243986145806657140248121642429018729356765198851835095586977208264381668838432847982969655589896596556148459264226997159927845938590099398812747405241315677849543942679824615076146237893815016026789573102537089529100850729730727408777383373312510318410777370294039442774369785209201891429305840607962082971767619548637750849531821029547915064309862911842561446214202638638348604858073867211828259884262426786720764080397759908517187294927195208342658678033409515186401846162746828052537455786898792361797593866131662700080022743221583491452767308067329923315093805797258462395665402456638706477404494990987562379938239395004036226012400510996728114773852426688114430949182811496282680698903496357183412796698154840982050691321674838305866705665422056311516098084516433589,
81617144003386987332935155915518048479061036718137361234504146199809434399484817881065443232099394427477343436618742743106356612968710620975386671052290967075553115698231335663239493647052532070833286969096595089690414420592059911111403782124581495189859483488397421127623294244051060238942006647377410331473585226857326814238101760490234432796053044034851907694155767020401499318902727256341214575912770810497815339819353680019235846550297186215076953142710032780950188425447754507724376204628946664339726788133562885102373716120907221807350660613159681830464330179752493609466108936831655745166360597483093847310279741066245047537759870793339345663767265507440622088905463427013800950071268116256760919460315242699825095337054103856998615370240146488608430776439124328909190073421305219601101464171067212484542771929794829873350177254153723164802238871364613178561971721958459910043116069054308900264431733062828813778180872121097838224477225488380789507873431675228029780931770387057971434591947221012455291984054675986140548763523692388815822530385405198663866388874799550281,
86104847311857085410797269258071251646661075417653384997039557263246358671236232376699655789458257293539647838700032812647661524872773591733521087441277044173487114563631857329858303334265583565806522126237818687242686198644530484391395989208126853195829945040402073184613924050925900104255132616378529208187511569515970581587578594258155749767798821441868661341525075630631006111276281607753888381717360010400776561754586184731823069754845879709112995452778736458512944028232289203056224117204226385690940628774896806006704083951078896643907669867906491320909037633120804282198048509644470341635743593374541887231769791160072251299233647423074154101292755430366867908028572364820843959376972348078038294828039774972212845773790010735523073254176095666102407814563372321854112305001833626715099472294525367688358920380566621350092660133465642320953261345482993901710520497564445647532884259402320418854730967967403872876814846987981447194531460956668787985062282349105425023630181670925614940492933439498876123774802947761139922074434131487725000321771740015216963897061739332613,
85639038126859336212862638934397837791368775595327099787413672148909081325347503491209710541434839793622801121552878108184193828753852978704462341489586289844988961295341811875781205029636354095667019697489499496336715211663578955677433888053983864278908016795804320243035343866855171173171380705617165720780385218279050363805741354837815801157881020345217352496456670371112565056264299124107316282557017358361103048766850272794023005080284863011743027922960207696235513369030712808654736011609134164480539735007965840929560981755318389641094072458444920388961329157283674653814239843259554808742164088779513016791532911682033104136846650727255519005649601164548964844775267525936984871762874703604527260453294890243534958394068844452489915244831797606419346642797800851538541536403951590700564390498172247835038247258295700917063517173115273394346583682840137208538855459071530432972638163736725923833396304503024495165993566648009534566362501274582570475270567786216126576484258400435603466142129949609632037836857126069097315836501971144669072336236037413946631359845846827557,
79739727297716266741566951969151803717668382869340772209845265137219874271849338115172033267760796750227320145817053752839951149195688959528482050310927876892147259336535953696200867798079328908677755789152361635849390566334427409500197513450101688788364118243785766688189294286387081515519148768905673202109320931373806666266046972511311924643887411315412232015862001375670704351474128652998714900542043201483320713717757023766194470345725881469177464710373478118297780102805149311895493995076048598584354723868962614437622353164477956563631992288897939832919109186568136216309895575120472481521463913250495534983258077751593896971644472902407906672411324596885307072748385017858473146470766451157445699269542025598593362302985812634456600848946703303347607836002937311965304444254862287746940569525799201313280964834876047874780583155102656714637867934657590119700355765103038439196328707929480270433109636932264314399173623327437529655083556992923208134966987087269439140802947398769549978071192798382396965859171586404954011989206630968978295869027871151546558230376031437273,
91287352121310907560996440610523505340252735916553445454237851741889682345348530991583563829307911940721552797372639741198094561774947452379893363548586730674757278024936426601264350954447452089932151587962319784403338108367261426588002068255758172235546204596576816961668560823422283797147138545835376322553771680467408725524009484014462684808452404455422179417663260292142061684220078089719891976819287227900658693703631911585882057106396805874113026930557808965165564480013021868704239519359114975058775613304208655887264481428085262593623433760680549259378872701794986724471186351900016154846804924529827120890850358168523158208242493730585992144631016006697132705546895651106360612882191288402103046719809326674078099044295178399242834629566201823437049840521751356409795683422586083313578639349431268423817911653772399570612889005837312259301744562987545174876680957479331038301089455056566811045906988112777111442705349963949193529661673893961860243322310763381406207803791047202044163197588163559154755469359455133876920027654658185856385455289351387427408540174789119193,
83794547915758206572601083978262790711536740278647155881991160597437772739482809155367914981246463437786915240189717582405290769177099773455026033159370122568304718524315720666966453569973128795802923880767901408768138183770649378817095555119985516480025348105178490047924249312098299145702857012857517335218729146696448536933260579282142191958943884927355727194751339890202612329845301128540273245925540281000984657840042919888318102788771680417374061417676475989136447810197280281962845698858982908591309980630947791122493620290943321070824673228504971524643024685829443846396016502568516044203807627010623391907584418360429505383136120606731049957119377986614214217164175102589257395865116325155292414342315506758476338521166458296031811520492215206758204076972419847489412829092276352875467897162738774850012342516899334803493022140626579112122532083537830430203898528718259992516081522491449414040065928371500974332988250028381488158814781157597961650815860571012391887769193577843680729490052233228302252573642199649834275671566207314010670699513750918205425355117571556367,
161106726523509165360333521728287540830732934773459891511158915057261408605919955410579035878425666665758281492722989273370572673453833127448470071762696241900761060033607374201587602834430640175107662944462178832955037407591284773807348039420155006150565611555367139403796655747043106070261226487719004242907338228932308057451560952455525218471206619029999787289139505763483239268124105246006737484955694889369173741286144136050991964019269908419928463997645388124010625685608227206947201793213978417633514094768727907116449010155361768877817482259783972703506178924123238070310967719911347148816622574670848844155354051267433097418703881969691149580478741446393138883035533968186622264739278388925920848213273200643198078239890656480026901365534314989905716332636031805037934825533381824826676304568307517050]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem monoUnsat0 : ¬ FormulaSat (monoFormula 0) :=
  checkW_sound (monoFormula 0) monoK0 14 monoT0 (by decide +kernel)

private def monoK1 := unpack 10 [
433300210274926779301235722995130529126851924312253566276831366547097655953268310392354439744089359154647426667547588489231371873650016486821740045545937805087412984243159642547510784243139961478614759955632119739312438109779442068551136913539075383792735986113738692116319919644756026226184615066624542224968498905324599592154514349721584275282983717998786908817237098096722137151814419756725715431422880652333947554194012342767164383514775256554312724946897380858195475157138661568126172458139453499156812232725359104172879472651293969015302678993921249190902593393548522005794506750321587833711164115635849729125157207570899080791634398195345921941478058561884079068287484876487046660904872183368637310859304503724244799002464987700776003892241575586776965843235570085,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702218767662872949109999460596999125719155768466778443229719919179735890978537026576050107500869340314188887101095263339865901080787145771915722368720844521851040375582291274824574444462419841916186875058374404329003250698574832235855871168399140082282900718430116575617097058691735266917705341386171618452673063526784039252631042036988932549246976,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571197619043307064337293270808182157855444921258324304478796451820634756073552605391527021516389878849654425181421735894416362662773395331617671233238302070370407408544578912815704989606754589298385144885549306476259818385016847666650269459113750019522156455840613840794771046966116743732908028908615235900698643476893381932284059837489650128361368542923157426152840977839612119919708585517291406022328805577433384040153481216,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702220257444717663470931714954042336439212724308275180167144564744972232316395595435908888849903540391461162526608197501767196763551060954049756556895016304243795880293381023642864243982113941637552017612519195524637888588477235253137873006758309732857954821043024704499885567418712372408321884058489483744692409879136549264905945869049934068580352,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702218767662872949109999460596999125719155768466778443229719919179735890978537026576050107500869340314188887101095263339865901080787145771915722368720844521851040375582291274824574444462419841916186875058374404329003250698574832235855871168399140082282900718430116575617097058691735266917705341386171618452673063526784039252631042036988932549246976,
433338696504570880962593097092619977428904554964675921830095202308329364123112898876966623400801606314558461397148555741741041878133623220830731737298217092019782792529739101419550794071396915010545538044738309410526667408328748375796003942563931518423022873595634873878000520152557958968650228912968630769154436845632166724296550056935784839900849245689564824954285494408533347588393765519413322828817367771587334452880601282366711270379649625975779561512298168303742739536933696657031449595108724919021148996547848370922825822168667843016398243326238647051581174307674271302187581778132297653485436486822035730872889748747120066727488901363932761927021242564155165398081953680130487763452794831708029541228387787317804687091680131312600376879472106730878054623088738304,
433300210274926779401799080833622257456189134157287131522307716675787682706082867576992285967432191774685906617454005203969315072593753725479690905475293053923983904823170251141666397889941657315271826834137491180430218948142894145337919385662270835702747143850215898162773904470499837060280729909175667654637337342030575688420321201523837253230734594502707678720597313552486534113241580580636484598036472620283031375370833890204076248951308133165780573763920504056359303964070255728651408581362336217571159376732417753101734581017639321915371710644956858460007495073576222714732211097640612554826912286133095661911781825933374056336329354407191536347321066185927038542211302911253061178785688409390077785772182241211405081180210488334445465055284030744598814084525195264,
476944915861428953171921581642427580013915946523552721071238331391359237923888118813997915028120751587869663224870863200690379845381487823963099791192985976513278705092028894776160663710407622176336983721557373649384929895160860381695317965755551478650958792887584031388997106931332222572693472798992246526272926355057923393718392994446835471252137492039398793884328110150512597398455417775070599223360524621796081746818310783406368640935383042736393195616584688354542146130809786810844916702379979247704896402972380239771949602393861461370294925593220456781691597728504601147355372236544168049416211205901828767102843338194175131563940447269569019993688398383487702289861130076045447156139650729240564685418059600711916183203711658281534870857666280192342273829465227264,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873636869503600172576764401137985289331792091174232683950229767988115759265672622977267860753501254201182309439245079571494772051702618369157584119499969283236246288403016209535036240184567312767917808554838274207227953280349057508009017778567289238324385236747703960653026161243506617188894411674000195034548326046325280760021480158552186749360856731989894390379932925397703218977346556249873888278678293616463465599419227575845364055768086563674695980522832939354145044511517045335718473258804332896753200585467088266429492527072135962692571250139683164510292830039011506841087846944572440178254416260753484141264012276062456300009614298028300266190491981133923498567268824399966556695599,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702218767662872949109999460596999130954038177185842366537456634757375915274085989256046847303153303627364409285699371655605257622827700482710033803210448422439227933018803179238698685289627123995158601717698521383184559584157369466225027458369275967506344097890364635879320684759708897691786068191369151540538437444208721302975153372456457504555008,
433455665729684305270348651242425045131667355945294682330069447252604192993849813597115803300402084455118206065886783071379976883072049754555605173652506909488929062526609058233199249846521733067131897376135995112979280285954803896989023576477811528986011132946155345999043710214525673032296687338525765026004995303960501367763493705559025071452156322891380087941708362560856835786439355436973715715767615269004019305162994420938675018362273562124547202263932697377419953809949318340559061775146948385368409854531686386928738589399302067085988457552788879672018885175196933273884190785052124498067835295170591138402785814404290926763684584291246803848625745267316659463785980203190319393884108449182756706042256285013779135933815599294566667881809380135115001972708605952,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900966575305259651509339633120260648428825034250505588277610928367846330518769710903757756435432191122279486613616939352583910954567035295043545129813414761469092648508499762856965558606225914439352101013289300946124085331417965395231471015894990273191284960420071393468927008688361150156137316516201579161585700492608153560884415423629708940228124499441291459,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702218767662872949109999460596999125719155768466778443229719919179735890978537026576050107500869340314188887101095263339865901080787145771915722368720844521851040375582291274824574444462419841916186875058374404329003250698574832235855871168399140082282900718430116575617097058691735266917705341386171618452673063526784039252631042036988932549246976,
6511732844609232689531105264376228317524178049136629062886970519300817615056281319845148633663627237053642490813899648872938282865350942461292339894854326216889802323744154842249099888585755883524379898570201759747744871130348106729652224]
private def monoT1 : List Nat := [
91286898882263436046895995139712898348719560807932566409627276959947903815336638152570621374537877402829294220326690648952677444126283528599021232944059520015359573306081998374050374408425394707019816280970399101787547066277429033769736457186800508491814731021446421466163009321857355428178558210730799094931230507709083146649355418361641907881307565128547480924384515478995478334530109146057733523880977497487020722750618106012236019881182881866603886408463295163571879966202618333334604283889965876220570743087707640232813528349268937796120036850065368694780377738128762523128223878789763885945517474888814030787948588705593370200704190639359993204343348270567011976237151687149670755448312247788847092786833415468471542340823601727484193224669602934334587709717967152026793525253630421071678327530233909359221000563719765973894162059614752707628973890445143221919063019426233423776611797788668322056462969353140471576655242108380258616166668635497064300840146471546890064572373632559361033619172476117527234389070293324315478869879152747729192291982248688598296656913115496861,
89822599111473010646961385650755361313828671023561508100342957384539366239190896429075043568952521080330116533790839531531119810629854980239523040604903469626350409806133789511975086754399804649550250124467004660861364875603348271216669902739222534019741336983424657281715159638823745913711226690839831695334579867318409139594502853283231827210364186222264146515108043033699188826621090092030970751049336881842083105214929884210397603833954210360612885553710860501966734198776534497608605252602636623612921781645523824951734260671833927753779701040305358587913409159636117530757307229567048241768149294544966827059889848293009709964339737904520241776254316149599220483526985333968223532590053841082700597017355473550742794360665941201396493415646666122450441543289656784333079111735207218206577143998988022918160634636172352791096804748741846677433221583498059326624852925995097770757098940442095703723516413361850795895497016797716170913994210794479496196745903072646512188165692614251981948123003595663317472800731445996340588141836462612856728390014809910298913699049592897599,
114991709537253033094887626806705781476368406562990755442087488456716696733600494897432743251365059968832481693436914112729160274794410223311181319970333631960172097600617019046401900030218956011107551409551010275519397688711976936941625705564677440574812192266912354075398003134838210741427112201164873896617004926984484459778187429012566122981739723713038681126445025894511895629011288236839581331936251586097506517316170903836117069111860978592246854331696344225067779270736642021514342347678065686993660969583812327467583505463961349189560771588018920285198632283298420518848400702266949490053661883507720866129110333088741589147031942771688051135463686908271058972108878372728431570554645214152494202213674304118832633494285097135367876379265640114449183686980691427009069267292245663112733230588727966535829541184058024878438438695259026327451607624548492124315413876094930265054951273185249696823206112368763792188754979667585395013652772238812916108810643353250787026650879565032479152907793311543964048723152584330068883342978110211929825852948673681619386327266705358972,
117958384504105417941404097333492046367985416443817636989546287676165710643745800409696199887447461129097483115532553097380785690633423572588053555783375690767868731937673805715689288191687428008015155707295041404468457972928907050226423345710951147201497097405809487235177373047267449803755688237298303282160681821365406513961109052013435302947896959206828621254352884183597437829129086714040669892333796907501146320003664187199541516998686010163064374694604637936490740509968148115248316469080682641946196421910538538670199238292035741204051163701577347519244778173921018272465814951959876843332300285103477543142663262331539158702879338229741250645147272041795788615189339818110114316978731374061080031151571930615468574270813059576085653524025599791511044318559437878840626820384184670040307117821425190754334309689743646656187528379456421059224334895551614309163381768432364069916593335450214847597523311423701180075672109218603857297921757474622357640320260677660897901867352716597925031157294993834083253544781977279887788967292142262492790092606428204030380528938550902944,
86870704422658450170266509641646713458904009610751030848688339474807275299721286832826700556630272092150330679600841958262770418933678372417223455635894224441793163887532902991265553843340668625224471652467456031312638001542470491593555533401390556059094953133275471213589975458040574622272858887656525610372772093925934930063718467376000933495063052734129011190535286462732895765280510446053717489439742328950943759686091202818132129632661919215588926070665975656695880848352001043486854006888968065496992648921386307460319861608028593223232855424504991506756876157100995938795539252513090634939492745913901413437645216079438888181841134359077034196679033292557378751289969872638684025949755424727359825632674445221521587635628417637463816085540439709950891732435412727124168616336421438582288815240045551991217182513841030731830529474928896315298413073093035213149335233646064125558319113741853000281875813106414155010342294414925392553136365239480335911811372124524337277110033780900825822113990489716799082604505958542000736424493285463520433336912666070680712529924025827546,
80875108759961807518183678264006128446912504813409772776033285893681585190445209680371423994156296290411914224330525761629507205890654078310745671613617426474015457260178141464387956108000432055799756863916425174783662479761574536678729652613030913087601305382596324942238618546525159907644448929733187707005309893491650516962739710703192282029876830457585345342947175206433624130935205810544520349117861151928167546510526774884891870796795190955098737599295427082863555281784418648701966699647452058296603655447259595812292832956510395788547791803331310603053717692564872517318673219970025637855749599751807254124474545169533903032611604423757320621431108670104429939747014075918091358018313016977240136582230124985564473119953216307985716140608617216938868186449713024691517673969012573035255808032008355796058107056145296246285487234307843063212749432253132290090255519360632155426103757166531876557450647985111724555789904193493862779023712762226162052585194116086810314235306055937677627418049147788637556822578378574771682865338919440669515464801007254779153106428590294876,
79744266843319172424208455318862852122595971469737475069720415373269274061358840291300802871221344022802094379524232023927589994979691077544477982910132825665031878777892410920268074215093206415593042492261825981470375773635339360313413172939501737720781073256335095346705666904657023164759047246000658904951118520661605509894288140064987607444615666770873428949666612281387856770295203171782430989116192340714513793282682878337259608687376148843115187284467987988223283366375672423903719004802453120382831460447080034863359571592709796061455617407133110181697596377882917917552720101579642862044011582055862475279598050595121176397806252839121090401633008021447847124067468238962629830006734999598676102914193841068023874562203282345269960229522688244309772666078331855997940606509147207236023172516137850435245386369188863207389780470762344970506873212402124199966871489744719174899777767795494978619751927525387728610412870698954175985790314681456131663651386716900338016428053585944093262376042531634167859970552209912035201502345615482890760470663437962579722786441250292042,
79953319247472330306540609347039590079648980534157586643556360650515874787719425583961209234088725504372561391519589927475935662089230368857475098389892018781788653530029866743756070656315841513393057572958114188361077973826592036495795715087021725455812302046734083537944975541822221722813257386380823732663641672567657568985038211927824512042807304722177814562066073679506366959936209710624830580088242566915874711539060502396128443383937429179504990779824792972896564749285749380673635078098233582708378670087104659324706017442179032402803311674091061971877271188092325303686040391786923217050053670644116457428663508047629897229719055592586140369832232424735627640542340343540345698989813151717393301395567074824606678771495183346350782746623635401502972266560705557292754473968643962181669137778860048043409324406557466727515435106218933550362050652057549694857677917840744513501113809931741520342512302200889582718907526268239169776805823317936978091976976332933687322673511426447416472690206032272286131776362294854934088381836840435160403399436947278741891132895822711397,
79805618612909289923512354652469757879583328164696763369580988199747364027804885093940834754458950087345833666137612168456691889637132044494787558924021372756000583394567119677785352645069192963373919452338799125984729509894375615127144380031927400960704177805565198169394099860439197953568814518966646469710330105882987738543338976086632448330378191430850348169066187736318345269166877233464518117869381755520692459061289703420899960469598644118695241298909486933092731476077510494775425178791251765797069656179355949782684244312482570722798071129870348795882260797911856615865702497181749203720537104848102554170955747136184988688405741729112436512102923311767842377456314431263745922727433650000139390254107192045710115736605271751338655180921208197892191680876478849389597244526856926924728216129144154510132031525936569084616333480397285688043736832963451203157804318357816868086242160005115788212571055051747145559751624794580301978391368103625074712908459849059388562212167639481605472511939739630432536272918799462368347522139163220793964620511792709877756756242331371665,
86066832249963070597175959765596475374936860258526545081417377888512509460343334309992019551367364075162704022835584422949932112928379155016188507683392367961140394494094392678048591379384212295593672099410588179899014591480021378621346502522613301500863885145887360304883713184036634048661787402975244094044895099484012406396656059741009297610684752886753801531504161480432818691427576253559437144490687531567790398640614160634995596282326382601038220207267509360732557384552782917115284848949518435033937834925270976505449391591193490953186922701591149826024329324775795004866232547639436437931913507579381215419858306973215213029380655933975094364563116974534757868669321320974349930227940254021512147612484572881672499711600052051936834030250497631391096569722906911791964650194718110339571178672760024456513494541509811967593652715496993337656810320582140251920066722201323609008953900073097120533329183536117058716678127970770541549082148794594956555961466595133159533059766449103391327797034731132676728720984017064674058747750060085471505476429683411797334573405333668936,
89776193492561250093627959452016780235069404177885007529517185137174556483745989202330133799120174470702240806494706632651377928410956460543484035945668817673379398790411211946679627982019236753639816492479846846729807520816037548326826063395427132010630721935559613038094370690236882662393016093427576018396013204817513436496812984652379071766895403729039194624203245110377143904420502716927]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem monoUnsat1 : ¬ FormulaSat (monoFormula 1) :=
  checkW_sound (monoFormula 1) monoK1 14 monoT1 (by decide +kernel)

private def monoK2 := unpack 12 [
6602662961063841912685083247632297800175854064878956002276127320770889125927031354773388977604783881866229114661687609117505145427111073693065536679697605588728302404101565018875273922814565102067826544329461845442263291383279629269317552156801951142697839411930465605461209706941673099936912910572954643367933648369199564020036156961544151573073478815326564768515616927362512916336652263867052170193958345364411847870205978079620557154129372674224685137690271962240631919580033417468704990244449305712572123809475643128929112977075091798907964120837478424976168146185320229306067354970494425529087198902795134018964480864312924726267933979122346987409897225655047405100246513544009340857744100646624734379451850178912128385811230905990163444553251313971655892260270633907627391411888316151820513108487694042275779469611184367601683244385071829434503868017957454782144912322403704934312308819123344052689849605817020618035998,
5809606168932413352136690999395818282743206315036801770745579473902155841315661910542236656374486849460722680168957696842901092211970886590114033865018727071601098691819216688309771537119228186692668268015217434089211375475980363545652354000671938202412354882791637229343770609640562479695850047761749683278248987688028842176765164285251424360767705110983776744215665809219512178649267048288118013766160063758251687136534915808616275255804701819153767423273087472176099822038870228068839683345799226341659688308104455153807366049215132418893158618578027688867960425956246801782123449790068839665491032461322386802431695005269876929288002897788302668121596692689738395892068122319126369081355599964297154410492967963998846415650000725353156784973460512680890357597338002941552081792206443495379699845634880446646864525572529518876845172815315629083606249776279366722973250095913419166834176025840638062763002171699628357976064,
5809605995369958065350838790086079499355537691790417940303937081824118507925701342981288955190363474954900535582995419747827181100324940208596851072612613080150170819122081060230456174732566114011994269388867848373404016798306237413629060504420995243616069779568480636566461812539811765662371821796477933229602077598577150684993275646670375108882891810470387256594729712644040974277415396217647483966226601716847968682010986689522255681080339777018830325981336190717094577890667899114575878660620305983799415743028932112296199894347691309859499380981169902677699085464860565989768164407972682137586339103441040762692179084112412880104659187084336581517301292219004793508405942244677302468836087532086031822189925698850125561689244506131974688187284895208542994491982766556468386085771163563246142148115303007570420726849436374818816659245711124217146702037262815636551481378921729714407745258418547022552425100261061809930240,
5809933575778508563698613603581592855025767067578735210093350376888672697008015292241266079556818242569113400580178186337082908154076168293092055823567090702087792758945103758585626820880612915638032334036034612369749708328578667526099796020407825011346423248017713939764579765100093832066286722807679440839678949556153988974500027950553925248449015106601755400233646797746962625984436138154963431987573004225317252870668311543398777223546254409577588146716451029767149058299485016442561279281960198838506651345070210028356594138335836906791053325739632914643351608802428071629671476802292506881240240184510179620574128871647887584882709439730245248822656200690172826453781733103898769291483078436097562711790341358620210954155417871588407034687857987892919074405614310924281494284733009078779326739971272494108891201666272388719974091455938605226478060774862308456449396662505461473489205525041750631091399721805306876116992,
5809697066878889121443389874873417443522151803669319821136481406023905031483047432078194270683169275645961633797248491202202486757262630426357594217666758412222780630147164201894131279787031279847842123000147543890381194432696997694241599239145418149043497185808473823019039874972081833227194179279998139289553919698874297347829733240908319745720809650865998554549847408019817755864201048567008736018481154939491327214983564405820777761028844067306316605966944697535403497736332104570282906792911931936756249202668782094698267877801702782580166527702589755754477648498411210946531749302538611198516081328689995536342906945010907449776431656286386159253723539895669726495413947745881354759911997624628948166772946749695902495749737204222458394309277280090845906032540768140261779486487881833122349905882446172017193106944475361913699604559100454652603055738099304150271948735924968292566382049708608457586377116165604552737401,
8699082036826795231313438224597745918544548701242872745396628817819725991267492987780815587006537365722063247234968342079317191593674480733127174869625581354013150042476776823304571054924929726557505630341575591843289141057455487492796605993373134359002889619506875517243685927198160927263903525664402628614589390099649466544783940370420317960139096617423659162337363869909341250189519249172570080450562812457866914922853687846544170876942694689726281794978911965218921067741546871851663779239786140830767623427910381220624607728246028426627736390396700728338922543243406928203079577706333214204371736830482801762436051171708836803871436434948631513726555680998607878491626552837496134665576115543374098506335927995113296865495257378795018892465648931035027957312327976590855404508790076036805297244238865370736468701262488271115514081523241499361326253698500379033513630205066925012094115297758875805156045689944698234339328,
5809605995369958063322116034163903793556652524954340089756254601889348874898972266050394872425379518300326254028143012414333393152754321656953797608240712392943938383226298406588795153878296365481828743728857970398037569145642306066292676306706213326510188125601794847535354744792909267921786954821908993805382390831449838692704009046609043079702230778544118905180754385988459267601285832991236822560029105624752359359156257919929291356541667275878137195633048829426721615761004117295597856959786884899839109278944259287064745700757009744194702149386892456321507237541125518259905118471998304287340289464457147839445810789710264586515248656879619796950987558898672064788223637904965260807255369898781278026240300777767618640407252945704782023399194863917484233549698122700610979454592361006091003588799886038376854280437621439366532228017415656112100239988115264213956858967095922182232634214000829627823417474508558205714432,
6789729407254255875037031714345684314368054101353726081438698330734384647942915055043671237294845587933535147386955502201187318607939141679681866369265073796952738128759041722577364488948159285181541616560526427838671685067033800954949196298518037010892509879077095904158958875074459198917683526673249195209402633936939130190294724045111784164079466845020982308326331458581903178519893062123136531581723170019692578055475624095584470067266642542145353182372639103170781956489783514403399180867152267366884574956160083735081981303200693815938071066883750548896877401231047983697839903285453663198528512137663092647904370920010185004931804057442620652170060790173692607455276257084654912547665246109260312079913704884381769764922854270091890990924672664583144937495591023867323432584761131163802406460944237490050918861638858246203623776504409363665827828881440582046066731466633270054499881631819240537974728984852865580830720,
5809605995369958062859502533304574370686975176362895236661486152287203730997110225737336044533118407252603560315018201301845394879347699621645206334253026791342115772057726898136321285070854947467985666840912991884536610912210152303178309411934064589930518404345827420035464619505195421964886138370973916529309603723140991883118238057260177327762032087203560306358194667041124751249878820426961261119939714179252247649372243598149020514326127649608773406151651892078657965029576684097624902500616012701582944731042366817264708236139436981253612925744978351523739712506278941839503667341915014283748028057984979620222096422130558361064702043723240505727125185933140096020726752099354592116936834011586163940203511748590486834039731911849048315779879081904199103774341184151804169587785264613851066718411018881087594634441554773050126039943765493204714213997332906694045350203515758623880424827911735332162549844511529596325944,
5809605995369958065068999065525407140493096315861548751366063964339517161311803683552613633270488102136946020733090657246742100632079073605737371900571321745363749337292277920766986816825018564160951603750860371508142155736241469581166558954303204436013478914870393652395162944247083361026997436785256349614724024167006609275195864329500460706113781808991270486064747289091210439590889336178836682704983821355987582556678518244784648027785044362678907295373460315153127861381969482610665982164336067776918502636911609145042626820730524186657489018946149013613976146300067058108441483271133605121482949625238688575579814091534613439734633324047459949904324483398374569555608182023917508547557629295427174392288319337183144959154437017306544546293455140541327116163284034202888403520746870702251624072651847261222765263592640013144304675088759620257450886145707317996398073057536489906202995742844659560563324351547295727091712,
6407230456402360262034703099288444626256714778950682355650851110906396788391835254752473463354822847737808829169031183698198786774460787347983284237535869695346114404295533274600226033347029888698661873405310832613307443275703881716408837808742109966953403262653551413424723793234460405428627929474254092069119611119216044296011237401978054722601419897345785862510996145139580455168547228531386063975980522170057565897512045622942586794825639148874242585266467374113895647734940753323610915299403898895460278447138867710768525992078867320036028728349564893077918820944317001645613699654228361977432761243288332316903753468497643230069274465834674696505086057385216134777351540076349502510351755723443933797282677350490203953654216554001303362140116862822476695090011494033504046617900901819017676794165419896035839512424046336387872291879784706360137536170115995325421819067750468020190573562108520902772823845073822330912768,
5809758154899722354346642168069337432977315096441964833629822433438796816623423239623322284340392052757604170868893777075234821315420386281340026987620462132156477669777837352354629117658003039121810054327289019631177814504869674478983076933043321473120067342752962695664207008212162127112855366574540001944942598596494739841400613810806465565586835313068806836446857343202108629374545747438920119306776995273087354522007279105258743472534239193446706671361583431643864688713692256511194695544912430503548122594073514675390505418382468800823836666111945837766354136011898417609781433976216717520711941837144526436844525346099475053285653857224406980678152163848540273354540250439566112520403272884110563636055214006254312222684869920092303090938742041940227000374042757774971484509005221883047031112907061690676513527998194959707029459821377351209643856958465500329854001594086884678347351120312229748798881696084553704826105,
5809605995369960269954622068458131036056833141180023017031422860286692361549699470810253033252639053593098911237522590531622973221989884060587148594594613129790737982228394407278378845151983668813665437743332022835767755362797726781689883837980025806658860582877937251936240588581214727095588904435932906449804047321139120516426126298076909263837706496636339937304616544858364371871517602816526704252794470845194919449528111210633753564998468022154401205318599194993472305552187831920174273827423737849897253339343519181495260151629509273978009486227364471116821203137326625970648326815993713211196808067022464357174001652359927714938323716498876669300462726418213779279363158611515244733875868849870617644740233310398855455240765727975047604387071767541867936843661992370661172757425714435798793311291157361908703826837248409100669358342348262658476071048603452762615440583535828318237907031295377983690241392245497577119744,
106688231373202917370856903096547900933007057346531548510373572579227588410489766860335987063105774463225541667601082442215964135153560526422940517445442303602430222095074332660111380841205580503546209181034442162105397743031891632836665409536]
private def monoT2 : List Nat := [
78165486911475452307111229314529828897030808728763869158674650512799536158664371142554259970012766414078936771736706641226497100814176400711289177844007634064396120787387150643826561238390748614767812862202526769049369593911462977456766400015893570281859487116766664758119097440141279379779434997416492093059479947682540650913067321444160516593920627429470157338725921988852509772262490645101598742155976666292585359943648535229611061151845565225653499252128828786483310530369270102232337175964101874919172502362800786450340078702042024260017706148157915812083642279939841379687166963268864144575890446701336825918096526047109208555878197097589411689346863854274554214483979534345794673108390493078102646939207337504041886043662021586650777041242220611160767944098807489844747075372686947782635188709107143671756051634410124530355415930038263967210726294685369170851643489921688390534402894500193373698465987536707941693873965485078048963922022328063697285477878340933771453965642144533055631440116883486434064608193972387676994453763823703594076098783485931728114119150418379521,
77894629224156140708752027714971840774654330003221299292621931190089123237590912078752237921681053866836091827998439842886043643916683933420127407104239859343616237945917279437742064861999256807844555441993572139735520761523246189558325725652569327680046997094397593575836092774393513430401837800328726353594747474812343281308243000264351843297596877280929920347339831484461393743613900015699009037366812362414570696129104490264556153982062916613736624593425384522585166829009276107378141424621490106207605981012528291869471686662823252003218044512097912497517187315556819407406877699464304753705720057478703988766544935921001685360272336953951084188247786050796547051161790864127787104342445321106599770685353111176302262702029153078512117453093609647521981842841777072423009270053349992127757463450903867563062720243725311777145222872517281006469287299670588501020674223477500300129198047966523963986364796209626999705040213459245600884669597441612017010107324331039501967807605553246581355423179239380611219595171916865052460535560567142758749791893659889396891034393016123774,
79030367592760546885887001437512312852335684823699359728569453172783849131788051498016259237542278488466225343465497449689877356676902488680155572926715499725873903453324411470935039428978961247909952925775650433101958173942920085284233510960040091872674005271083407087211704052828100931249619747168358738437018972744542773132968391117109252089980638631745823186385517477970816152326255480684154639760918023818951318793382872789488640256819029282253371968082295553594575274251918030725727374038735725427676463958271128793280150151169567120275179355091539008230233222793346978889858335870328279066155194323073295059047347558340382350383069900483127105203617892246904631161630918782978829773335037710701720433560967493052897423947645748118905570678847323064043150833071758111563331964908607309602124379704208934750909307950121649527540740425066163129143522996131170101174278571151223968441143834209952545675830279825349803885851404073471385693572295114330662244233703686561852600802665083645141024148792830966419585803952965223650064725949420343667551081202035197196034431581225092,
86138865162857698488014955840693862615538849079449131560062692472301773634787246316482918760431417023669159667661291649718086578218674192235037870104007702103754658483610888529731744922710463048473944352799256164746690997527505187327852391612454740308359365579293667719232819497323665035895251965217954183737149937047190075176684898707023496095260300640800168036800031888477207004252076958104269234422772422965707417745640129931558126703889006922491642421758111789102209145824055121560641821492417018665779137048949693175616390600073184591180727539580418915768053211608134698065451413374186301154125269906539909928499452635784131876319613485824231726288558698030287466977500113674549900821908505732430077612147480524595517353062194894773463955453311568407223230908340476049635236761707426380212018517850895736360495428306065073538672819786477788954628809935222466206770212218280624168620304258577070909715922632341806219394757354351700239363187203387550323985851180071317653233621818203807918893330134476905393772102942645954814582752273689180985115289865806425978151690695444153,
79246112642498215570711132975467548920292425346767357973933482548377150294263482016813348015957790907393708306419736781978840715317047010197376958812759099789018389278354559628758689933357904441987692395692867897248362377980709084160912249830103925833741475428733393097789311684806603762913638012201484060540871776816707007902268862029864256394944371182920326527372729253220065194955755414652606282523137890059534152447275878764993941478380294403681479661588961136733389002478946018236478939080894152662846811573479316220477405682871380405658901638649757893760036908313157963642831746788941878672281804126361961964664224131521919383067440893956549093483577682965429973603392875607137008851448599224289146325424869068510803811484939117677646887020297229684230884703458872487554842575102265311707760170012252250194328984068805384813375833457773412304932511271750650106153138240934214519745953863741496023655839172996438601647079081196917805544728674113034786596215487936105206366269260492258233468168142557435201666542227706903988329481374992519373711723680911145601461132408899254,
92095518130887748792639405873298541132741490461589635858332164230483724269391231306655625920628909477454303679745583004731542197993479087771491614421095483738218207790224855044692116039156755437351417847264150319855055643730617500891961022105731872355312066131194619005657148289985600562612424881657261387908171934947484360293017208348534802299991104635806310749865682234425522707332177039241859422901201514802607554006060020800994294923391779439176867970183473823511106364606833552154092817993490963267105948240710960325706626825036721841090189926790478260311282513348318053134607194578327003585000546846044625558006174175203500154751067335638962855095519984194883688106092283910301959325600576362601274295843352476637608417107096444073985933053974501159158288886161631234468239473472127938186029705573833168083287924992979098892334370181137302462151609777836479077919356342973757800879738652014621322988806723753218255102225020856516435607758946863993615418587857266527532015111577138101120458970012706379290973335637471401398817025816194776809965476784245768078780337860985137,
80152418318497472666145474254336650955147679897180610002429765576426160798262654658565090179140243431370668147703446581588387387711812394140694338100535764062434680586979006095623585335174349642467376861744310033962618607287729021957550751254859754652078735674589033697122064306695690180613940528341976476648166872990670856550082559089140733289250770159209435558939576698831338555185260635373836040775549064465821831808455894945881190460042869080334248428723895196963421139186833699860702526389293917808273937615935274385270350931881483526472025093429951385386514215691168537843925302490316531942269871666992156232981713289861212147347049082768174229998723492766113221457978489684953487808217456065271310054332415857331430276337267003794098990780619793196682607578419880305778110720708781800629843833334454714697888997750628402332866858040487892751683497546353700660977979420249495112015475422109850811942144249488164099503542384026194919411661255294394464827564691052033995312538358131734875047681911742347971604119559433845689853158288816312587787782010680001986567804657600350,
79487312421332672133816003215883470156913432923953808150584367978828478519057119408912751654644889587387164098942738629763215798306960857339669764883628746408271578402096148328818750646504053598553325716406622502485347353810677901695956363956216624712100226433271475837804603010747313181302870324555831728628280950103011953679913585898550592493157211018424898889706581851022457498802296305207156444067596722429637270773587446539524909688812101324680072109592247048999535928842553815379160565435804785092471276894041334251026478993540379745239622770273131282925884010254329230479965540196067004286640349858342599148854921792691600822512767184183822989843503110127219130822970977001221981006760653153898380241858310917976200248443251976319475204515234058271671057731473800049250872586695985617188591859547345837117907753823168685997654310795214712120003792457367306443097141518066528747747811397750458491294667558775482292096672519898842496147421093176512494548997301943419988402049952087660468598144721277641531355927113857545361322126610824461850439813717790863700363727909372013,
79216453254880965971966996888165963674543908170723170519126289245160484799834739961517356086579388577187981430862163345894206992647687021714771001015919369906397097145841916439179740652282698503854823574196562560177001941299648980308045177131129130878598524394148170709014680513668755381407781521782516652517610510770608315449395893089735050903378635673745338144472162723201981526102117588153702784778178298833798979983661405842782949782677962342331900101700985201142060075215616170319060205198069648353460063576916583734760277600584506893006301414824563676609549161848328201178756375243420289210794883787500644199864398167741566219374155864471393601571546221750674860637980705414676553205024422100750925490499541473596595871247526035658108118144198463372002043038597338352526566626324585992461681687607063395712334749173167626092448545616367866578635942477105080704883184974472291446930116696053332375876441499261141432300171147996361642808456461661973104610213929404674200318563942952918442506234745437424291910556040756650889262083756511256312765756247900853045894032197732037,
115733378263554581711054167355107867875473888645619305263392520969774300346198927392689905101994146873338667723417926676901030269937791777748550286362603496745034993285294099223120702925137872106064124793305691476036991792747942957400827710446998502930766709150988616217076557154644261468417985464075538744580961653088885245218331885354755482996742034793580540565734240923984990916811239531011479695706549538794771437250240733181786326995135184577751187380165797557051300519733216019691432379369183869795370006862069513335863893113290490104167145213783689425318188625765554313590909082920872717297625439667302975055484445661552700901934519288107054797499408685060315257921287064538705473809070160057152951593938812056006803454379050682934109029924547937441346639540955255444193954899066271291484650968782307703188717922679520157055501406012627257004335491910789453826155612017322064211185689122525213428175100337854367052302734922747928927214747625518033874175230885135068399900512591145364319566114820042999352865033895406728872835990818653716982759151480403824422413917444850242,
85391712375128709042214844245078279978434286975056768755533762543501435006702279326115410422404366409400448284829529631644765553619668744839120081535846021664846211570215143965202808637981139826468032004165726545524298977229477683405124550018101865235890225794951657271005208169863934807554475140377861486767732761604099187867120038719071034019830048176690761225187458161454068244535772312365814137367679735681664896758373828685829654126600389507325110452591848237494940166323784884152391736573738602058530968257454142536720207604302760734937053139674070156014350715879819925933750480176590440255897536514660703607551135114996593860837323352124486341254223562077698894198611042141596027196018187432250695531611216726833688743370792228804592300941694216152388342086829967259048041717654495194795873922058519166088900649279857815290458664463513955870081336534107969058753967579955415459675192066331819071360596529324491896571693906256548136883527953673168110593101139673357069620224938459514320184841111114255593040537927325776061520454848346012194832077613418691879745670146015668,
80216523513330782546992326867177074551576602125745201439236375064754403543908788222091426945478001355095705930439382887814998259738778516630996713793033619624073333618345714666426074993750465116067382709729231688048077006551583936223468067031309213772988147608044160776793451922376545735653148459884933917753778751156338804968528338627471979351051472249102810247356424550801344253053477177311935662476343917473468655728991933623328582533482008117271325024129317184873725989463457561657599609801533771621917323756675103181557816908350753442109212499674433682519067011655721369899134013354272580991390467024120169426838611699019141617641109025637147302626314610162783468546912629140520987386106103598354356782782034143509984663010673748102005237805368759411156009366970800949230829540967372227861343749696887685215400914905596586167408371737138154810339661639589962380515601231473241214249572590792091612475375126335884297828499634595316647001421946326676469582769089566557051494172601469761867846215383972558054728000495794022737390560097902221929957258306839908570402664063877547,
80894118034854861107146770504560278824225945424554738631122355478127718137310607655527151026069144793244590673172641549319823297200272593841066874566967405812347123765075934771677369751634570870511854227764225248348189534448580052866642414011586060452780430920483888203215283880161064703148085031134292614418682478966424232783204740514635476213841701457878138375353630409964447906903996615271833140101637777208760157989953424477934149334257044669131197771409299153282792383278141086381524417252832822075260553855267002877769281302104000906491666133649338456142007105308336193774391705109357847850080765572790851563683953222836677032294115293086732652822832489025635216358837960510034190793619633647200836984410877592513273964531500712040633798884051484932729728877234830135741981494882657667634603166663265300655495490735231670564775194392156955662081173757248691170937230953872465212063157664170986015233930743376615715858439762588881672756616182554466671914638133148274367727908819938234606257298215439010325440091040299513390390847007968713947229468563164835217579720585135649,
80718289889731745839489163727372930144633426334199681588001575396267718961842607394710829231807771935722305094393898800296908200956810728533781242583063385969484351729119525178389672710670732844211032913912611451265499037770624404910828963473560588758078693259699174909307181834329925412868915685517049766930375001619149496164164834541966510581024807852263853734500273874659779102068866191961686690194920051340278705892546808769743964989170363055311527573426284184715756536094997297394772305325038672872091434413901292389949599989501534730070916836545384063230791801343695503752707591617928276505792907378085009409676596884980350585282527441287801106233260363537170100339918989243825277702143964200369845219980431776152758253332865185833753035563535398614290766768324033702406555458456040594855949262842580637936271826141586070211631224092418703613489234631580287493396476206593941315737852386555494490203471564473634866560885594672402531570717269055346724133297416638201031022920406842228292797144917658593923045717693104499210926064977191078806611958015187611610563223009640986,
117216715772137680684485680258526310093015405696421994982241004272999191427919833937115237170146316643360254938632788576820119798974603349104658366136202168627108417655680665282816336951780287632566627270157802417638052313029738884772044507231954674513834178037712078121813311449792816007897611845483894477351998579780236512378463079223818509481590695909668514345456507385181370133595340214305638774330515986299740414837569053891580511889229079374235348032727097488278279778774903851332667595666793346171996376686470357263755906922301862763526165793440944525216915471323551053532805901660234733932010553801692338446424868048062306661021853357195898231135369735615158906132505069150421859145621315643089678916429812149015793681961666722896433600970503562067424275680717983994695510792522466389527598881160934032205448576542885706055121218965687175177791490958587535299979947005546159986298946613313248629270215738736054276281236692126958257045698457132512644050744001379695679485498384065510463835297013564794845177180064533454097869552921815949049025545558448603884544911867479275,
89813085062403323079153274572542228184229350485212050785112156396153486793443452114518099732291509630320873891678786636249737904034700112429389612381965469203904150769375294357007165420994953132667387439637525239028886858612653023143676248667454033671829725675156970251691816949475456521271148399655590394937601319705460630878206702144479454684289176320412897700984069198309957314429401360616316615352953920641748689560227933480395000113364909969618210711136506864972229255474467697168606675244446493613763127755723600848731777145547109561792454379146465032767519221742991094598019139227442878558830443967265416296453260190157561383316719332532776740914619754256292056615028014642603079034956238139941780379275348107563839314200346877778155263499212480003824768381992857386878234585849951726277601702890290522351578613573226349018772716141549184348982149109316068508962948174526042531948937800078808836630878663467001986860079623398971986828414773903288788327799284729449167607590581984590791034932941097181615839659689856797363308089982363603782652033492497730353223272903917573,
79349389916653742247371874046690398647390560090009302495336343329360392747919327867730171891969011145463557160384249881670803034321556287006631449051925019004246501072888180081906322952039562090563858105828753585537339685087406441872416210640162346746612364939151288906775806914817017998834514727995606131364980058189496099160612649805816481448022066526840309362121308711586062783402761089535904367196507364374686195878008302836029414562276707221357859501933377044227374167605807543440004730829324528856106154243745058748238809390752927773939342833289086567929154947297581146497640848563248309902265702543421252277453190255533961696535113192222306099945505310592319891569845007574977342577637882972183768505700390040279558788471899779433278588502365116698641599450968032950514149858035599991762971688130984003229126660960089868387676048845938736728165664076031652685925636354261315933452946421340146437569669718223398998121260269781276015413179431109286931284905050765813905376087709460805816953929728123610460625220477008507811754805117801659055797376340881352091980640585728641,
78312550895848913111469132438347637198965388863037051337528888934286472470866231386279501604984818130219772437538393420986666809674949741176644811767368214194680867618030688111020039439741097664629963180730439062280791986574701637035699808819527576289651845053136722321016596152859400401988903891370778250918472681299759227075503646118448035921211484482764811905484337609570754402770826690724494684381472980941427605386219714028310165816751307977864814389081351605631995566956668407934430821324485164579707682548398343732369206165958380124966293444699350289944492558987019579977187327315823918223339569994547533062534000600735185297072544810093962601143181621333791052734040100210360576911434155513323555185622528737884878574883836387809451998460132224567630747306455803691274509903364708954729506296992801379409334709781104762735114532804717439889024240123957986910749182062104192093702039682064473848371337186142250512913797594990817810592833812392333893796194309572545884072681418092770676111028124852291101644841443895986829410665428007729081283014584309677395340144354247284,
81417023004575224911634681486376003347913950466648235459126914565406827181891322202432537547235385309709077724051454442747890638525124009220426677151262818466894267874302285851858572855522575168394153494124813681005805602614182788840006117130673704320463829231902448173676696224220106022276581617312073365168139301808499018183297848222449367053098159995968338230812483188543419990585459133261174903168368574754560692355268025530450060813634774884068415369114321182149174064679911333512807831994848543009660357569968002697722665273842992728942565416003171630954860453283622349905492526369158830100052580232937844117950415812716473444684893208261608667341087562254042839897629163613873686078481200706906739231409159260281238368484601804371760830625464034069027699689177179110305338283214514573799515420763273236051747222742373785510981143893656003760348164684830873913403332033458667141315819477598985017721764440047907360387877768923579966379742603510728961638827703931468585561256082726469294525660951621675286159889285077272032221088924176423831528335394512947100374007265509695,
89809028934027918734891029992441182381535762475836182237717362098471101822005323904837957579109442617673589017323251005411223766837405364500998007945367541096500974287890626498363215735720183172079779510469664439161836334121649506092237065407088706592687576464391791466698184857650717312983578093850282052548807334990373557006492521882914946203786013280402725111352839974929482584549284550403290610646473202171484880447148268785863793907784978631025768813061756732668013509481032779730551969736866769624839208170970239614490873325298866008900647415850012615551647341663281168670160423683123823725369089252699587033233931849064156589643445649050845249917945256195352895967662156949422939987835613223956108799820051025693278220344473263675996921009267615688866606467744032315293690137388505926072346790346864055047512757971784770056211513423640079313732642459655416075882919455016598943957836345730157642658896134603695851253308248857766395048010301332986760654785960437808123227817164256570716970964568949565267723080637044212253071911066370473856883425013418875386738212873848349,
100315324210268921703217086757640632143304466365126981590470388333360922633450216032868632859646839611275656545368789983075125618186672298939233372476518895386640102233722242925159820560465590063383911818047777604432852581093526769634633196382782219348506883413710582438959649905279570703306056311503300856213524129184931665328012695220410904346760725170802756280370793813544422648355890151964049131850052805815880060976162002077467299015814274106047001362120461410110678995555403288158599750126760615064308025266379155740133218184368688890199857584883716421483818504404410439599916195090442481195225855860910747161241751198140329494140506506299660293209985564800879709903729656670641832150028202247202531188160525291184989929381925453599551566340139558099714718736464924202695538395971575658866164754514188017313329933705196653043918885403219096431706140617607466930854689751056693640538152314956021199191509244986332936062617571270190628716861332515553150454068085412936942837669910777709103377339429081578434662570949193353113927492330100894381904058347738627507143947115825616,
78849828353277811391076038356831465920383729056946668616255845091231396156567860537786539868903771952691444789386727357877237034547343102808581142332832459934863785761813491109844924697456557142786476377874193233124561350654393528076089390432731479108085725285530765292029391284843246124948690067203693810953335096663624344463684641622857278759557012300810545435767873458802570035881647629985994379911647591440806730745237918435860907846702045608909778760072712495276750913957864762418164653533692087264412549275966867757280855054787202988139786393915428617198883963853086502898989860586200745576043173387014979672220480568776674739152589952841039287491723825072126324671508589438899166674085561260274426319207159486138369620230922475873626573296148246878402885970508827135177755232529089780346777847674485840611939394424715733749798029603046314908879492108557876599025434819444536544776820674137572741610875643542057471444207866537892515752903656325447964666340611729108788797249741987667754610816925664770625176192588443654661155259233462710931021598157178794965763064289624271,
77894399389100263042810390731988701394045334790687030207556577191339087620801514926828718999130675581630183596147967589837902310950228587429052203568669246459224566493225239551723647491239108006958951857672360461049883629023149824601305892824278224208091544957645289736136091703984027841932898033904259442451682543363615461011224392621084619192891363560402474182012286267024411148225868208127763037494411166506303453057306794404384729541830775866836375577586107824665279586897682099671559923220720450428976432453700929398488402944839782377694923539703918137794767219745193629773930094973755820482749929677022572624558565976783781618873275583341111555625710854083521239048498583245443155561533737449955831837057738848130154132831745618409332028637173399053348096404599680298059880093840525773110087370237514247138447324572577993966032444189010396845730756254542613177977001966765838105787336593474786492827359553133039809643316693312198451380158008948299070838669397702202817401651984468591187830003908151959313929236034969167386908147016485255218017923560667730600392900814733782,
79558126318842298606382592828274922382476790162704902399146119472280555052635262723962473937748671102670396111520911692645782769175022443634726708205279813742911119326859089031896317291898157340051682867831608524828786253953367913560156532749737181061367933560523783759116034144448212425052566879314554517754705548813491154278710673342826079845574292856552937206333178715219013378387357036665940450926881253142846429196011299087977260103456132589553810175397460990460495292843500374980412604351591178255633312601349022189151000959789811654996856916863651904659209040762177206102402919159964391442236888195991579356527729892690176994268860191025869404671475426666107212421574014118655078465066131219950790967521940779871984813682334422271776289188161346009621849579740551176258936117818583918235171530340018829891519089845265047695816770563189616326207313535084077257160702785131262085244216342460107463534229391430527529727465900678085670104399643275678991594318956723186522278181891213388542535830383805838128377498277173388061438715228906383767246391872766934401840751852012288,
80575902673247658575985366299586144873771590658717392215645587518444255687353603276355083473114614992411019574100560944345840753917356413711822618405097693738278152560960226885272065974581096288151353251482651548611449741153820556117237617398448735627312520025969903176940076299593612902763954687801216429357469338055224968746820024427498399014041250939886206916011539318531800917479229413304862592194780756405549021257773388364190531332659142153721777598420102586549736226978107052696247215641154656227888670260425894342994323947245579009892724873035338939519004442894178798917994754349652656925051666595852792522366463524352727535126492550762347450197621059166120703245583920552314213270826100361007461908908425677138573757985487148035557595846643618503077279706140110649189118446588045527968742289926280815108657638188006743684977804742627245680277549550829751902673264587654886467692245724652967371438345973126359722295485290994346543761971124588067678427635781347737125481061091525548894989186757532579167444064673632036562015808696967684013132864084456193220050282303127715,
80133447862713515667014893327318528518286905714157774994135185423410011860553318838127428145747801252191122840985909367431057899187842500751086438832965784088924337062151062540634971148473615464069227485898426916860687643276388304194154886058160865110812174399052050679033669595297936289203828138853892768120195295091804732412442449217721473148567297111950009987907934796823803059592097635852061278214456490885761901874184158229849621665584471384392802184500433844427126200939067160207617807138048756998599809952325074546787301956665878564050975346939414991579253723263700779492674828217872134306077235515774851526883042216198501852603592148696221439507393667147048059712468986768920099218711891649184236351481081625465013992296342877891584278880842951467633936599261380561678997430135581763464953753913142331574238797316959310593605353944861916559959840395915541577006522559840998022864195328200930682054044140446443969726523264800907454044857828640373059126658526251703426005459382292387304268547893455071082366979178638795093690791529959354906185338618752571821016279334406441,
83879889020378266357978338009928523866661582811322486495336898122999166265306561685525183082331191324249499642577424406597416183296330911312560068817808867264994048255093665545228739663452607640828201519764593389575142646047211963303794951158908236515415647961967551959375676414259728066717733696125002501592161984610647548887207153480111386515147630384319120184401011961551753596442793162867677497829556584741259383378176472943849454092278425355388558217548962660650106540257795303233122967053999174750096021087732389887560384334043157033027106917445122981635220468805897596552421024611194353035236383431221323433394613471118846502968855233398019982570540874152484764809324771732252391570433802709616724820411927933528017707279648191354144903016723333130976186433885715681274504024854033444191392612047375744280581148152282177011664921486493656258102969891346804257056058850549826074016385449296396130353136293458101267012029306247774323310272934783397851181167563586288803409426085115447175663839554905157382385656154376129319692218236943700908945453333556001044596667038302409,
77966261684961654661393455795520639544782547844406499983883629931783524248358904046981785375238142542776492580672033740647123559546972178325859506488178000992591696446399909631913265647083446694561860733951539556715806999010084519248807665768082269163439800830549465655117487648283097669061044642532786776728172780051823396303915701749439459222375352229376604549786009258791352577717748317839284716501945378999869031258632712902187857087105053609718221683973585231275593645275960168616490674954715506077326308592464025619523999198586892530137134472271190930562851083381070825064597405099491997380461925362018098074958534207971717126571589924924235895982642062716717889115430603594740648743207383746261205835296267638676576167859009236007564421563978128137368028202324011110650479764660842835835330609428656910832894212528356649829650166484557546917534877050005686709580402724779778980871345279055458919974302331488157875841820210467955493415142531961150685730903431954474454122477083908795075710997640073729912554423169605150896172878089688045882083973456425037405085088303776643,
82316063962780578437605820451961190818179581667242583685028167298029965760276122694928654815134058781417830502952966492323175109618392198198536709554680324926929001019379030647228528629701900853187371805500092676660501628495900237783545639982344028831149151912058536342099832560583904611093964448286293363712167393291147871022731317315916310248287328865060107626531096112875040037357278197762302435602364515656052670148818665433865118609359639525134739313418763586933970240086915197899800630553683940206426466299531315992241701208601157154107088921306259565068865404011475011822313765176711090407310935305596486245748778702669499239324097927105739366473721992866914252187392116662120045193246344443570431934090394433152640364352413432508824236831231573246434269680748197539631391682727093323871333590756970788598350127759283858062147324408993881056009176919709562089546562477395322867595351853500769114191501142011919164803145131713665551945631939484177174204490187995856205286409824062741928197623836312420871051340370228594326900337520686930775029743864767846043894780151357363,
80613573876367000416862859979015724620585865760767676146323682758822667764609148234559215236910642656127183043069086489532691197103404650714827685981454161766396010171611131045702268256200847548322665370173848410479378244842689460898910337633190996361984146256136093191187397895646519178176986492360775076264774057112311559685486122886515717451136883187187779446350596124513562732281836106021096662582932640786349412666438991664585257908482840530864500650810627526159416948444227802045055006417214528228603423181431565705997703813381787546502003673077698916319450024369721133125551095645752498335591736605773966184545937349227074002657628558444601342786724087653306561339914431623962533455820627646027424892468687753830642502236141265112165253356353160760015622846037749930531427210041179025653887354465330521576953986819212705784902158094195147994632161454617354107115889054166786407674766998343879927557803693453573436539470604414652677201617515305619045397970841631628043734113466613572953722155530384286809073141330047615798842334390090649762033957143335491892904569325881033,
77894263577476750798395629505361204232824647366658283111059751828606481031221673832744298192759902259453163655069315120417769511479182575373983519162420212527832513172564548513226208280320841404184002031045068406230409054580423390867468494540111416243922159526349136094540228086970081032330219475115643471031791862461209436121195712638433168059208569198587783879158574740115121576530715287759260767801862114173807873098397098302821044847053959283301891176676609520756340999854921617460067411876569032530243145847665249164913924765366845822838528312781958525223758168861071666180005074231981758063235797373896743510728643257657555137842474521084792923692406132024231896295614576170083882907833071078222337560315364311071670797129475230428141688399495440544484076391965023362699668069135507930402211128642163996494737579176721591738609500895412440346695855150970066496796180577041780458102308636170345891563372571880860928141797997668217540250684019950024320887814595894979734392008114650816365844209173357755683922485069022186042467697776087844094603702526197779242728666778944436,
102435888632026534521171915005348574303562412386370281534489220012697075514150038895106837942606702951092997964565766645874027957083828245636307454781814522873566019102509796616966367428314922206168592287167633603589094438173219679336915364455660212037586172577409568513293405079409740663465238073843940870355181385540479937475097715705065950017236431385633314110094912827908543519674505907525261865686336084728402602544178481069650257637786026745352746549364680476989225054398633294060400236640903569825027368949066092659362204682265882433063944190581886876661330959514168191522474400399499202638903597421948272825363814366359777690818180130532885031938614452311625089714480699680088658207138467815029772737724778636822850759859267670300846279248563487182582352654637602155193775484888072126286864531833189095102965715251833924643715510592509732798308611867133035396687330193716027721022545497095067782951179233581265302271981397957960596201151446327631766915465127576686783268235525456053902655609067754291534901754931077395150021246403269931583531419970304990362194374838567214,
81923173305379158122031388684912153787029149302514170339910957044197328974120621221062139792141181619139122543318557711787588281358910916326159996543185726248062009702470665174690231056939296840435556499059311986370313221622481795841304538709811122381306433225373305719419168797134009617834483105385042319172249254929470923613240443395183852167431999843880240732678772594904489514269581403544307073756085604272039542824621402581823975025372447136735153883967651177318515057440139288470211588817368574875138788715678845698940899309519291268657871056462639624553779589506772247111798037063679249191372211739875868369841435429299090517499442692180653302499440982866238209990629019408331910526402419967604065024596945856824450308087107365149437911578641045728967616291553292674183016131497346762289787545304348586506649746615474045063354529618597501176610072899272415556785472849712842299079968543056892705404249633750166135584519609039893950772768718797980021375493346904889843571862674439009618863113032553049386876303314939852359261698731682994149186852900730419424053545467854848,
77965395543072296535070020239660737236704716407839407110514908963079770238231667462099057818925046287653479821300278091674321132742839516712498348895215827545530729568576982822363423366332228857175763478418951641191905994516511277032686945043065362166533807517160283950305855135589101184874742637764419526595744573882132277336432137028307419758946893142471759666634206952157300365847751891821292795806646534473024273504380462282027138473432188954294868505122267143271928192371262113418415779389294629984662176230092482991971171182311470811777566191751949629209924498995782335285525319429133646635615087790279546540716922814914138853445027784188538108930093540356244660174325961587243222243738789203444802680089566727530913033838460838814492239351289976583457675872790587943809905583271674098360250053246023040988588968762000460646191390332725310708091896614906321549672015558359173402334836706914985402538359060333719544318105624866319120688361778010001836132061089268533931655123742582059288180413149922061702343100400923685531547892356038901266824376441049036636996447784650083,
91296891134461126464613699598014204914563362111579631470564941108098634845092296424542121067910875886387818966696890192663169922197276314927531247290138443117901107896483993006775393712782370017266279475621526656125661428631437487503258818846885495524580633115582049022140956475509125729942400363638370059047333383136934593946307570540584520836269904478109217990927818432454040115695894086533496296752512646041590527899535357764562875548267034190214673647851480568492269963544761450958703244311746363071931625887301681092827305721927266980850251754960977789571076086069707334917229911357184726225153014457003980753047360165454370833827056011418241897827907152518178219641692370933026027438659533441434298491592393678736372063932975297417053347578378016225489386021081753335634939806971869348462646257153275378605377882689584565244488972383646474054559265575637012839971690507884482270770762967008559077916369280190370285372349903457775434910283111064339725742271951828984303250529780821160891700064825644245421307046258342090589045895082822527147730489731243113980808021870944179,
84607440277073096646175633422318932271561757463005693385789219861778431153307657222294743714817213744851576116379214211382581920213298872452134040045900404543018929729188447235274634678197519949515029496530794800247413787017816958343094130894062510849252561601182420953396837892272688097888189359448991102755743196953072744792183699389961380068251112022036150357409482384616969975187122913605068601783207472373909279804471210116534729351958401674586404434021254369373547884388428459104097648341412922618079375751993652581937435698273319097229360711849758585879888622705909307542232031655990730076706617281803357737453432859643643649665826649791180338220477986498900215628000304191830967070372068869743586615626238329769129526673149798607137263588069195467979011556926133789100340861246161199092232426519848255950587948928635291722948362609188433752583779521280998643638005500850980573996402813157390706745929699417614636281925017529687374349032855147405879776709685724830409026673377044750517492477121337704047873770778601147161686933608511003609189069360191734093425819596947456,
101736839855182357919904000895690405425127020031198032640205042813564449381598608155238256857051370662256842382774720046684699001556665900761687039978494007043752979023497488931626590026544709598536132205635148031497318787577514210733815630639780870312077552981736906351473592692802444263990742836409286362400911094300845520657039564040478899251100188183950364776124567034771133542951841303495016158942076523116552287405352914210500148440347211782475712674297840177831541821834755203116007706681031127989256723146163939741400832093572295133059365741240361930141369340204501078971721430479264464103400825846254296962370383529944102139556883723418351229930020711895885935656304508050444720334497886154494691743183803178960228761131235725219010903864476737729776428941815297983725498690163654574917191513126669257892951743380931113745226896772332559826385517594833802943101673642556797889993160874374765083869206368470364695201832410322793146133746897972388454355686454024423396259694933028441562030327792315493179018342902455110453140498611478830345353435172747060042820949674362400,
91292455792237343866508699284665503053774385377796914738714252548950407396476019920699389540687368970669487660414608163504513527926238863140941002794228062311724141640564976910359230829436960715070926257401122919416161631774202233442750432834044614126041968837544194353368001258620057222010660073015921952978232135173025464396071700639776406108219981343520227314470409638311514592671925560923717587457693336300219571631620747653993377601318477491778283788081151892562748515871347880529859045071823591592145864867924297996195622009864456980494474595452209591488413769776617128682920405667133918103596723281945513406486312501806600670569067761560372458480774740532048146467190858831608130812273674427813627837431919786116592485325618784198303390798849977515826278567747529770177120062131114316910846855917813474862956793701172090913341625240887200982289835346162212997835901795490564467639896607986159490885357700869798442046436893918986771169170451002011993890096037287801979350088398326716074725574564685610709005002856995146352153582702948204528587622217606659476286873502368188,
82986277228605260399938902181056648562859611055977813399893689530287957723303947357242675464692881243484521237596944293762299256838725387406407149369754132996714440736964977182162161076083269864594036088700216944347274107324541209017664637131938425132026332650076488561029464732171828523359480033022522803427650386917009734172220449769906661889332839732899282330712202865782076155583344363854115199062009580240774397514875929587064193729317872385971641533501801993722460501846675101708452910031482909412287793781823998680885672182445186227615781413294655831554134294894236408698731787061059430188621102443063904730321047714599520930777532152890157661893322241451421748822276182679665795458661574632878254237723415063070716048314710422310473594725464086388791857600131504632515390412875117435962498273839643920858453318176533782329780461230129723025370208537391944404384406489214799238326986444268832545470966753769582714421523607748519118567956251414110063167250210793750404573041400950513133835545425641173469950114983958702012838794016091572722211803449972838439655080231635720,
100985639665850581034000949114186220912077399799456475709672552298259334804933432206284108915077671137014913969067231706521129453457483864954923971967838738312175091580442080074331659217154728808939633055622993462878529063799965399726843792725606682411438486719787034530512776434164738348163184583474768959038515767204025648095243454666436080435930505139053248639121750037239733837018040625520424281450750782466041068610029009107653902734342075059638976792963609068346546721672774708607765439169187849361295454171342475309802172637993590434966627104874478898504712163122736705490608911972898280027942127506964207470033690687526977327745331270824051347433122992404430551735485533614483620745864089870263395549993007791592168674097235806111067786985201010576940766905980725517354711793371801256179544467754180703970968898861621534482181016374561366309538134700135316736588922875620024049819959975214263854002751201531152220992264152058152379355558546256028486242840815228038836259384868059439341585843276167241752878293740271192312159678784198905322844607435072987333719783701252391,
89841829795029426908579708329513504263700460526322953285286896736020480200178816818836129198180202187744141734755957285912049784545852289652791862901843883902351436113240000897854414821255505603301345560774281021977503997800603169810298145829194967085166448116705006270316899408233319482073871060901634256177595089621245984746045349440859561422126999498750628730368721311310767348583949951587135505195327709425190740313583579746701915169457882620288895897139345149692079732855886946780813516243192434340758761923487281917478701991532478974038360006162155372050108744797907574690417437946310421460406282395914622604009408507016054980897532330701847725909004852658480457107460278625383007814357603443562859075978202200828366622761609949722113628896057228486652116942980332046669252510336026165798475321548423519260165617624502720689450209251048334723419340859989746219418661648863468183622795929967358124179308430952807447433361089470752769015627949656954683025050094487785616494004766498950829030317445074950761625351646070338858920434890160325912121245383537348384410472884077050,
79511353399822513680323599079476181837733102298907876776438649475957096493275959109567887469968324328351669055330190731018508051609960538381876480574044871435045323662054482151437296564790818698694695682314364757275707795431769631347994871759952816056544139327956769739304770725916446810154252529276386106280122401985822569069994152581010806387918248228328539801842177502198681825000025583628876523799120708260219168602594343902660953805918116277788331048476554103614632375403987394444980387928707179204471214064328362862977615768340978310037688137967233808718663267416208537557010310082363439082212062599529064143085424371184789677777408024939129635560555000828505797688655089342753458712083971055979019650108852894040908594982993721694474262154185396698692380211535996645635950201162637584148541783599939296983771347580996428591558031154301194773976377789011278412582346297212419614179789365773488033802039872533252345520870744424870552310597724173916134026217839746286078282534440562089099161146750878239860381342682515243276557665987566411177028490246082751596431966618763437,
80909745567736005778325502909505109929847426433970374476828900133566393465646983830414981279602035160087906429238666829778917404209715256566990740866139990551349639154446615872833569428239098324508516163221321076629935605468818105100860459364414694703941124883737027787456313750696296841542738417283966048810010949674972267710582574256026190365216921926634943189574767428923842603750150917318416766508713209703574642757963580685975107661218829825468138176890005497220313014029540686172648714804945565020832864718449186159493844925841298708268573723955202683738743051683004154458490040757320962831616554180425830094062408579229439115790607521405060474570432354926757540809057781495888360906454649975225514261644044511389698389752210715692083945412311899735174239664583917082038740078580597999683205063866133968760448681969226810484090297866152696059270938498394813241951315572717361916847182867171412267589229208230725002336688531181482931551267066094608809828934946632968815402075735146588541017142356845439270070813112152025667101223969824768163300363747368900763459625135445979,
90588551388158609042591160867449633589670195050025658723770344805964423733018013488276131566239434932445912014836765894069825895431037455541268131117190796496944818690289597402226916160290908809226614685685992259944329096952428684292723245023216431069331864681176169765822649636260972138779352774266101541317457505188097753457492132367249747763527456229386896178196150710448687280184193245034814246261465135151443059094665937698372707570555737529132506552281461944998615170118902041703645981725099109362349244869622489438116835220265697719173206589995973928424310399491694378504573009862209067044585906562105969539643518968978939809345578643382983988053750972609754129472243221709573013068714722458468363788280900243723690217818634300439738520584227180509433379450391259898902409124570557345452767320692017238296654819951735613168767168688572544994454635344713336882265734636552565269182101702483182670773807860438636744264811293758393152410211870930684263496488664616145935754005042442925668678606139278727115583465368954721339457227591272034985995033897345720529168195653145594,
81071272609632165445019734455926564322426214831581757810610029821596599024797033195862381053405348833871558070591996868085227795487790751865276943152166923232561976581517846740552902791285096252235284960376793327577816360975064866872126288479958849525864610683549815829099052396010747208429590279329746029906989584241650413946288884842960827944446560184694123714013800391950382632580810486396710668508518677970859957097240186663736259936322759564091291946204689929112621383489217513750060144796899991504800971084793607685764774868439823406996612809810098358355429500126056319818870103465138197043119237590719768008757889894642729411513195043011893573990113652711023016629608374472272704677897600521408258313941003775651514175792604547370199191769343518325117250086526708846973774836431867879147462919311530343184854455713215688230710306138655658308782423000959984773705602993099868547951345103356191412683315937555534788754506315682673947763903500756592771760094853558314764974755191772114483506573346223462552811969149774379425274953043082839681170096987093014271391476385566248,
80861116964752464973164803473279286477104934001380964574033512999096410154437940602759250288978742676899936632980153927011189263442652676490218149127257489467352325511303475785676172253300080731328942437583521004672669975714109231949221492160234839421999512413644623761385342750163279958300510964982120614465383639494900367774042580346700024819036478428265079171914279796459954393371258493419967583274570276561516014420447281479875695676299884126078342392013766590487411615166076379845512942909721311498596249405160420982336165984867794424194494935502915013237579513367369473411561223816811677152486067445512683878193967842803662384955671671125176386477625360185555060848063337799539464369638580282171554735408821041637856473292028301912006286774758670353997157278929920569134631836259762796498711815508512657707810510882891668582801785585906562579355260555748995037781145351981119579851910936102234647728554520717515687639406285485581189952371168056702813953047744790993005775731424669424841531261301280544587775121969875639637593217777485246752211353580712996616111514958418451,
78466027543650558546578579235937002794776094333716420006778463570007077967654941168094909960376900833112421558541469609430294012892944757671121553644397454227784916896236504037685488226912709131534859539388078507345037815635350675264482399727381877368597992011295724613518571486654189113673473139743779399253386470830851675133038998834873808751841926877964450647257754020412242862542820332397024203249462327652923566984363765906839081809135629203329199220367998689401523548235862980822640801778883906935292918047774117110569436590396772711822862103198009173498201713634109831893290682280778285053606275491379429616431421731554495868391920882468091137946638062309823970857895792490266109525498435408447683880024091623007261190446877162367331001748927248397855048180413112517960025297834922776608270132627204241892533146755354422496360100006500549632963189214462884436304762621232553187131330927703115013120229601500805375066790848511510247767093786097195617696690849397352451168795136810785293000251861478825118090993681138115694410760601665094198263819016391038352208032257902437,
99573667443418943159696485637432690747720510449302148975472440604825823619301462967349361123063158357432854006526603238569722522634997683259917661031717813864716923865530379597745626454935276435419181876274704715385391037509375416267352946793963027086787045030885445931040623654825232249457540030015167416582387996228906918121367528322949847160012852786415494752570045037131504969036597786586296370192523911287430949446904983067607597496204792279243262002572426118475729249484534669517079357975337505081189492145162867025322297355238855530142163312575801146404610595268176755791239650042081268913872198600242729708784461370073761590765206918841336060540108092816610795963948057486739579787179208755980041259604299524063621664119116132505438889389130710650376505192155440601550121365849041124401714478363705337642217090075913990344964543165506785525027887936562761395962016174372681416614743755810565367872796526680957920194904413128491043850053567672313328194878075349868807050994289638989329613898923437064986691975921065242793594656528552157264546626454208714148755416992502572,
107309252322553051692052924467893887539635841561616424919568257876610155342397089680659574073654692411367489175841709100712942744188284101477494083410875449919075095989795209154295008240576135796322828395514975649895954292058707708141589612219074793152539043768160903030421666737949770566093032421797127928965290115402524074232151525677331095223343589442680927298970860923448246143633885141653788227757427463693353213127525377383976888146369187318327839584245426852136885419623860472366243676092829210499005622254834457208169712945051792924660417126083252472075189037729937914266958958925094931767249248002256509531389127435770757136171621080868111359379281771787985363667501725263680061137489429877874281304932570994105164278624746297839977854018516687955313754268535676056292904853546280553748098190483721689005226036696807507762866792429930981564567539552289680458341708134319214170563895388417187343459308757990790891524410799896901772101013723515166452702583174327911122748430297928659283839613546499042716863061494853537942988744070874229126894621885835563595658266725909197,
78883380211244690310832731760392469100013825861003450951785470211417914306206595406972066552901739386121466267428319049299015148911680736330783029670434507455424271368980575244259805789228942765782489209487248386464651141476084558217767931015206536922547389400194254440038165433152180134507284715488266479720017026810984699592478446650814997429378196633862488825886532082892979096946682618543058730696613171365911581218770523680425570377823263824902595379729099850442867892356667131937825057764002492511784382482501372211214257167729373689009021064529276514503699687425068727467265360220311251125819911866247452918713796174542329472299072604154049600184657954423988083978292284785486186071439055835000209415108745713742612583801133941069488312635020912760791671014114908338116573702095891056160392980871005369092268486814317521084480849432794268978625071111635136701120881886410858599458543204116285318290360179900503604252003668881357759779374726656416130251924742102025734130000273513265877776962636252538395236395151350729783726027601471554360412103330425023874002693023553599,
82921198996899794501920166461946267307225577233647126652239688634523879738863637252687474152901390716324053331227288368304146900011036997551779339462366299179422925332522381435745014802574947874448468916763758545402781726909647624742951994958658418977647964396749516638280465018665988564125671643065865212703024646259619373289491086543026668954846018916515978631703393354636051845923363950494862550143325685800888123416541941408341797940234040923257451427418504322891963256342232315397460134426944649192693377715368138535096848287450000722065997844482149222270632943886853874059438854172392990519077455866999397306649811653511103351411125629441414025702697176658772379897907947827376935527542047758253629376577514521248902002646043609343156878619551573017980014071899876313664276291512981156724700797065376606249265972529687533120847385373502363252501109866878073110083626030550162891418829974793988208544096464299235575999591452140528702217117603550854025100446267227614093945489430061969580128193094863511201795522390250398318564245665038334500738210352287096637431975000527455,
84113134418938063950443199165231393611278094817945544573473625949183963547331637990700433359049523250780113496617025728229024653218960387618448112080135270886446004866232008637644416678053820378378035855347093927204610851965616353121007187344389517059802879272091731834419670659599568257143501862055151591592223990450472061440061772721825753104979168495395699003658378627769826783951437990508149929204290088663531953462647558762176391697005800415714854925598958820093319929866308608295199217073990958145952433878665065115220174078806149526640007449158816214475997643846578780154617835804423482947449148829839847574920537226775779979921827922614819987404861762822455425287875785252438690475635339191061261374798836492978772356079827816458538276328530998433603813942587119386046140445462163628740050622544411684543752774896889645792365407397329868964545364739457020102097046066457023102234842779258504095403049773352447196044801059104322032035865927278862901661951762965342359725052792353029375438120306930779799811361969192780011491621549742544278769163246390866623097191269191607,
82739825807231740610065299049183673443931468297652349333110749034078857855553869785043412922500481516765839571907363011907482781888768729694120224565549423356237729255115050248263024567300518649597663181760277292432553686103553871634666296722861730624060640827210733887992326498098685853706983405186621836608822184120690721491125809639957281649997404584205582389752146012870127271500666288087896931662562160762157272521033941054559638620258726097255809088874559492184242874765062996976143914131950673962296572811625131864542978009700694519559692327003742042726278287052109474964542815545471822099318650613112268428334248415805113145558256712962366364017739543383531798714000626477381921711628181326501461384707239249290236025785826297810750126761144271962412822357876175854366099694171286548164292396945490681541444466135980076030505698119847929249765396729481287155625606276722746485938621538979006166757843132773837533361581862459121756583170626439653398422627914863826033685771747083561258014619285159144849863486329431855575242545654264100281797831478278636059815159879534437,
101694133499238873730368642725636593982892976487049031911652768692376072605386912376413383787400523341636460421296663840066384306536445837085498449195968225276357965874007127502605960998472472357080597832988242898248709824884727171859296034315079096121724028064179215187557015065651882117163432370158410549365296642045163285675927466127146714170874341317439523155762958195821504503113797926751299184094215495497479936111807405002404525595947825453315003476430820071810190954593763928934171416009333213611946076730685448391911346813318254760877546113979456813375482028609507605866842997252514926017364219551341749771047857638009924879428515546792517454626546178846871520317916572685294796026177598288526879659188750491108754523340781818076712339725802922701788115958308272452737015528503685981233882056738525651870110887829454651965562421638063747222296731085374847144131920048763702298012498781318775625353506327984579274108143786351865215237270724355156305061721036962012032205572923754682399451738051183043223035038249020004472461570578177649256099251030115472740957165589616748,
77894582792973425013674529059274283851876847459197763440039017615377059867580740940019502116744458159845296233377288101901831829964987730031384699774978111584181690503357864597740096298405027250283418946538668235518665439533919276537868922291395931885366427816744286825393589585059496130965143421283801222451710629441327085119869998310303424041276528450378788791369238936935932997637030536130909182521271690810452563882729121158558447855698442477620062370226957697164749675875321209850197839206080434880634639251432486414035679017643973567026648259374597285423156901615559160337260494256915946687564785553579918359939285693667962727002133712534512654450299517597528435720750910503484748841997223701810127701235336831558386709716608354057799285708438446729930193740457161075269984692105600974290563523259060190318951397884178111186824918606111721842979068270822353626254898611358622004154098769338956316285620466243009055525349556096893019841613021472176514852218816672641675232623117693605184687328287087598608383062602030374299358277757586235537485156059055554512777501993173187,
78935766930636610050229460701103467807860291246056777053630610118877583903572386819756210513493762436571105034792202024235206876185929120686535024785003693517581549068392836446990899976371574722025907879319563519905981791938601435101298761608358413042231877218291805060088985417117633119378314410735524477757209301703546054928495647704898621092235084279446004776506403216022841014368191768329216270124182348536886281104488330444289256958637025829723103562470786040516779096056754099711536399807975905996939319674140500971219331880532784952136336217566608888821805886896152754388477680220674776736178780998737008398008905705057944613219164319673035169318277970182942890435290252469792203160930853386174300025790895439669428193785397933099792271945589548051949691865207447955179463286820594971516444561750317950780253074427250074958334409514003193561695608002556732074152847368942300119709625582891340697788909514112111585111995580670715046260690204133410454121816094544739604544484115374511950682277238253141143794162312428994176023486943697294867480794605775823708805921544520735,
103952675865696550835773351683809931235761970456627475026607156358975174280550896017394674304794805573599128839270333733247599162097933247595447083251382940169343178528158832511155891217426015165910478449002711618088408490915195686433873673298962537428043253211764669737332282803041942918761789170704376815191853200957498614949049022066698860634415018253791313396374345274408696203705329012581755449825619484797595750696624305078727749447129583380317799671139824018045932570875948261457191323914186191167621509122905441925297434347291924819707405118829759407798971631548410139414371029769498757813046458763261426210569035123857843372013730744264718007405392013647369361931480791158358373983057978934797652176094970479564311781538540152013057277456370001413198631373900391539305958218980401487249040838346273885606564442863339180630605381186901367587023227316655330052230322355889181844241932310662454473810817561384063271411191416131575659537140384148421868226418175883843430500249308366304360325050678164411695245353535076659099462524752837625358211917552070498327226183565624705,
86133332357305072706748650684267684166108430742222361862554591701640280674606086292255244034734210045044259566793520168826039194897400352588191336660845124202753365750667284375723827706115753902277218213463421681882873779842828276314316660716878247426687809295940633804830628884798347995030185887284764206158906085005266681368629646024360934770684095423448758925564492851437923558634313991809962334038546303241817481824418516077904423215712917901834749535902467308483826394595692182041900190048618495989947211418969640627069562061930354647011312596307561425559669627018719110115821422313797640971801853090845423476088787522175134397094497746513563194109967921269205337172187747377973592954322970887506846770032818848923034384391757472747063917509526535930151737796252299998589494936203931189535331096252828900844803913233499752395689119656991145426206317620695906479312752367498541821396886079008873504005389015049043377811450830284405652654418375510196442467197439397678156478869483781836905045923269727435756024631816843895174812184340346708427847924837665342353316623068070638,
85373375440263992127181079920920021625076000365761143605804956086108760665274704028827444739878715210300024300439504150358829157271644714594172600303514055709982930904656429703993037145531090144251785051247510072141233692654271346648567478202040654113241778937424185183939686293265910705252420524928484836463734490557417844208338048034047744711977780758068864102598498107594262842362490787922654421927976760364826024020342742583598746920040680969106333386021868155972347555535232583063975030902627011532539020472967722734200887015239642053055762009509078141740844877481401579021268639483388088079473081589453601610377975442035892423441892753879958032706014150429730589058875911012794208114722407374365498386842918451413237236182048652897738367972267923556609119286702384123394697610735164271884116078737063727502492792976218170103664723390827683211776501905766968648238854471311377874451598442931210326523226104595170614399608262937210974970793568271517142676027666782259190041133722984934132032548323813723334783633579227342649469140255074883111153517756750118672038614638052686,
86889593844250801007822913390431041779171310257124257618498999582920797137958594358665951973099660798768896460760475599976229695631708794503297572215964729557966190543210322400929215197554898103012508108257653404693941718964865178469675466551903318482514014974715768051443694425970754429589016387834930734676440018858498490071802585482923598469508279947719650761892705122725765733865792832807238440149713599811054295909094548785389130459051054377558988463599663444489863364718340834608253681286023520923076132134600982148733065689996257016154403514341232067806966683415670865975857208224301263241204488162738828773614499252823469519103110827433408841170455037375570211974398049620023967830877946653536629079599842334312023214295236914129768584969095933530739185041708953177480323496907663677907218668487265601226005571010556042205926345117724065655162311318030498670788653856825370503351470358408936298819263027075873961627196559187314329904627268058281319556924238851566230695825759390079901021902786495964583658400142299661620884863917752470715206914710250609515077769558589440,
84792946765114459233022347006170026067536254905779086843826342600629515268621596457599463021009240893721223455682254850889702505169890529988092296119410013222893412904370364327891328905783647627682850558033273786850430896183639074883748977357049000937344642142569325458556139427659176718276143395145810373401619067980198376783765491705062225416832464537641908709945151869450315666124935307193761603959929170897757138066123383569532249520135221490054981595760688254912570997612842312894426844400741835733476306823809014759074028343505119828042598393393873541113497622429805754601619322899252147786473771350894812336841518292263309834337825250102270874578732804794551808236263936219959832041894785326672833048994227505847033568612861302612255589555765384766235298396714792833465687672376244284685665856537856551618552364188001276476004420499725371656177921231389362357628702997865506220301945140928898769014573516284979294728056894543969293288785542491768028999560728092086707203233108796779265747970204595260825304341841924021070699340227683503669899510438337297972520063737907038,
90573987360491025822441548287071932436800275113448912340802186172684651312389484024027889574096852907704271765985322223765382679187356159123272526733060924532946755251391026106409840956828186755848117972429880033104723481826807055042129887414674008526250487664944258098496407148092192265993620993404790109722146542279681218408757392879548122097128047632507312952944589194068322750154052539543978993496680815513812274903105517600196196439129773667849005610788166183553219179783342694232243894758226437362912839928629129118635007336317821179241434794613741862447795798340451325953784368082737140498739828181869916948381415489890593210966570966046043362831229535228479364490073015141011715717194183184405963072408179791043357613249095160009403023979862760597829730444482786122485333449998480762588941426097476742235120329990707753356181657249195490103909014278713367908197374914752693298923805117088099588940118566984442022930636548732279800103846754821289956254996672274863167623769239380850686690495019102190604273541507276028652586136976356155438459028856929045535985432991040740,
80880065641718320566433151434421957557117350736918787904970169603786759650444921574320299022067177249295183036802432522006993819612929263185906644322222753106773135111620682409763059938471139690008443107440359753807872566274913554743566185061173396599978085205120071493054627758211384446468213089678323030358507671888273583629024055071501031242271959444625825035369882537130294411002744386968411393057895885620561774123803687653506422630598744451715273630534840931346821433471716491184770971174508593384961939728763399952627582784373758737264657970009844003968478699424689851421062241811345495471030008531241881331371732536607263106434454191696626969874409775575854233745645217979657945491963674520042916348694474134686723063788896304333495603329866380014240320530329615710133592632747203209001724580785468455547296817782260539967369404971361523645655857159631583096854944426838543670543463622344678883588491901887679332904394099325537991252633453661849128656154186407264952115400658267448747709643806166145088669706433730261001202876251882112131274451934874959868419219236996545,
105431219484292097397353403401497302082424903458626589779910355583066623694400172356354864317152406055414253655376951029031306237705994429226411320347915017664798076432132748688727323894315230549951355729717585146058007367248001898545517801286703637808779264501366257838540236429017330966077962324380429962696665580533117669352107194245110528924293137719338143673891997542673656650566148600510471551060396503266877335472969695851105468650158762285669365901050725349447669437736673968414884736988729787863332507006804954349482238036211031537944605911614440009440627750454659665708138433270526272784182521172814004103371836276007822828832123321593429916792902811150448020812110151243637708226734499296865044489757705632339221102981524748624164372103740773715129672578844360898928320026257577937133571734151551197554180588196305140370799038138817985128545826307740652967915277878745142061718776783337983378863904901339669963198771741801435521866087430032350149376929068387193333731347760290875203130871216290116814264307232366183295007955646120125250717822822114264823366339217621372,
86133341372130196008262915213144274235727262880148345791593212603794819089875760414463316921248171349902026244940040235393504643906276943405129039912972870030977743460665634850008441973387778970433257814349219049465845093735454836872981668414448477300506630286928620891505890036921181958395194438252842949676917285009354962983623427720320334028847375796669157363996885429324781185490375294116120321037639211189578598248785544578487214162243528135115361083529100519824094760596458830075163499654459991835442980223713377940490927998492237824378775965828850968773816963283593366391309961083824458743663561012797479551214486158295783976968432210849799785687413553796621953581353208959408640128520646690576757922560408333935293564947128693012745254491822487163535571787084138845085540266994397887739522099752173718371537713182343962425319092615503269166806028266019986757222791485482907718136592751375451064185461016751702506611589231380031262870383309323750596204555404259628009697299944821786848745626867601314682008295230511131363359753998592678169893923358508348093862482146772441,
89081134385650191225269893623217234500668000304340476695183905390833917417587450649814716417630838390846411264933377720247644671703227805936664326573895061350852835322192463102439542804707459749566058964784177915816666558011916139644449279418612069060433970734423531792172505340856217933773711592671799180602367741021741948942389809476578303026460114033093105212801614441603537052835839786819422549459163891547102442359863066212460570078649700936775895012235381448387169238848269739155874589404003113015353744846141282988505505865655543423215572666754547378191005206803290571578146424593219928333740111088449747789958341117926117140569925530005642425498732360501994258180927985154438239179431467985986984355531173657679430271930792186318246710803554440654864923576094345694492451423238829622082881424251817270433936542962947859783719316351053473762125436929153021392017774320857527880866003273205447412329807243160186548066522485107781503426281887345876486991518189438905156077415606527595260977249719549479807830223553654678782650691883238785159059116406920995872287681988445207,
81612221696249430411386331894509714107706046428004335977800643122615947905104470815482717934388354509963036645560821789425504097144142097950084093904906673875210664051973251556728070933949883119022319297267300261529230606297595368112493349632077040042218239109567371900055787425384718259730073401695116594686066049924454319081728359711097270147167191422023390526809085608081852470538304854624106744608814520642593459999426761639275548853465818300777150665982948643571034035298961621244654380380671303708879359777818448193972594378297404179274942618971787292355036538452960464838874702938752198852334557813073216999672871070728128067306277505116842752981067166729499731828026067669794901924916900877092845302186206618748177121607051479012092545757467788819942395334332354501543343596395146110051897963810200693547507052021044851913496031941520234036786243574470527078553678112238127646924218582610561065544937517851026498850993492154498095645351868052208839209530795013205766329770173615103023598240384249703375619962716753689861990987084903359638541379267832883705848702484661424,
86062432631928927706899662314918908144516822389259219262443464692980747490270992348618902048557666852655989159381044586461808070216684507801785571501468678145832000202994370749071663691073501851245830330122548955678884233893086133126160690457059408814097919592522006106837290868462782941833890463606113335848400641028196441764482200417830312570467972025852483067575638538478569186065902979416832919184197856589005571945878351168259361211978082165541677933468337868146158547376876807731910397370121093719149340955775826343867002870959020424988553939368583017910976788436187079124149507462723215717681534616734410526998286762827880120170970236486408594580103508947410242341094794105367793490651272528553660594705119905724786898738355951690910234927234551080712249760679821549562227600792257607095595207162676468746921946810775427614737907550236307225213988235015375881938330206830463265220962740474652333842990588005646545800345226794426606962472028682980364484827951521436987372676298694189055849242283886009165082818447577137526429103681274831869752568331120145743237293526418427,
79391890636733464066849183688471767346810947376208256803413114533323237154300287115769755734209932174259094667266385831206038612615733115669548427112082635834722050333382124743616752589695813172191491170978827963439984644942009359762624256684705183381436799235994603355065741957210257148847914617274604747340963776637810378120996588522360640077388185775541562588956135889831033768394964390624758889646770848544346353840528646669056304237152874274687852582337698865899440954922681337467865214090691958390378566621227222777594250115548240253534677880959439483477985539896774455419231302248200644387589964680663662848189278771304167374292733115926396497162574821786724086946895574546484766573243977444011303263742479356567063730436969802240559848981462224450607416953953678881084056640825222753444598538453280169870634176677859695268155964934344375063579661389675628775078466362529532728895189538114672528884859567144174436763868573496571208782255781639830526824453242594546572619811699697887308136106127959697686590572564507733664840054883143599381132572826781779376061241279514304,
80182343161712264082085017156490593850143515043234815194014284002607524848635599811039557554676429911522839894513779368551792375153814885843575912238855445077100433713977940498400357227753572500822254517376513348957523571965199662652992797996919977465696112575259076099082933663820684190979867677519058144907872370599304449101413756173773187576108405048481300193708954830794523123734859351146792603953970548999253503509396487108692774486021319658652666428020762075058959058381329337662461524102992092164767446075777590084096520086695284864807829125387935475779272140583395878123498295162086490519984797506097190575194861326894251545950535241828151093830536124024329687854364383437238887429702912696009240589580831866929187557676829737956071849015770255424488616295309251197302003119537246729326864265253440028142660731089472960006663664524354944386747749672782963689634031612877164639647535764427369857084539829379744145677962774886961765543415786476160464239965434815761953814907509723528511720980700455393442178624059459604108269118734769925724824220450766676573430453554316299,
77894444098857698983232950581891435020441273129222325917051325880359786073521781454907524204896866149880415201745737866486074023970345917821509658937531166678619774278110850239207210538823925942342014224430433040918194779542820443854393583957492312528226937300582968843655098508294234531252026927535426072050199622886612871709874283204893954120332500340931793507807242064634522112115656646476905788325362824889028152298533362662732408870240744029084548484562730103800894141875937249471017888584880871575106021859363487414885046414848623496494553880543381779699701091799397335720781885482122035678751232055750819648266809696064003313471498648207413867076162677462330537938733189951579323765292996695332699063882945361785195324979492776102608267257000275060704567718219376436436278456035907368656657404280712826419972478116569206230858331739627422111272298793275398054894788038761023412709953430682724391570980573927868184208060271547810329477601760374708911105402539153719481248152596432156782174082755829145188851485618784968136551403540681313382695455989507163128536262590567311,
106923755656733841546335934246972250217775164719827264413975861730988376311869954594135553976713961049381823251811743787844397013465871673854700870262049351476991159591969557484529905729606091471092024059211973891173757341772742145111299995920902385977287424279897951360550292435621337045225869681233470708324577469879242119887845955515970951711806772858146880245151538199359195353222454222698773671267304518186444450711137284049934909519223022242278675550810669156055029138757403822619888986362514728112510921036083383834124430261870819390742805353244607436385931579847396615350204618055813987237584234788496799454572273938802847141997136757004356645143142445767267293657222432712663137806349026654195133120995014846649563871602269218938527095743336744396014844384260943193070822777580375810555270815621730279662421174552217588799156124404320255823101439058267393351742462224951250122943447296850024196028370105799177606252169243498416529674982502809292628738478998415210653140557492242246609219216881249118939382022466829010816032250712964646402559856239143884063072808374420919,
88292112354460813435290324560276184331797184848913579977779709571123829189244030310037122117240652650441538829187844481656240271901684388497358474927281055102306140571839657511666965090500519618812162567815645689220548051807099700023419013657138955238939902834595130152806582142530751441847711855778741664114190954093593567541953482348455255105252927385662343525264691982749088620927576810011916813773872414995121534419939408668297265986853277025182161535358367338024107915504806759628905160148952502035570522032880191065581674356966381785718255030808651098975653865955586540290195238456517559288729495019274302112976627852515056204001874744088233140767476933704137852749302571117751163431345288828446115997987317726539720242352301963655474181304671717228188821625501693232487566605944675824529312619882738405685474567308742255119424253168590323317716658045237878358827907286096121187777009666865101223992876967530268678960425736861582807646163355722609628591877993026695981333655397934599588225076530252458033421341476940771300884281920945547740795286490573551699297998982365432,
82776770411480414864820395636224414518860405692023926069757328944280504844700991259680422421338866202079175043741130591640022627216610385630591161252796768458489125343503214705452816138987475774038481294397845916578500475066555275191044085989143486713252794429794781300254761827053624186303355257128721275759423998694889392473604708921584179737276867304071328527628905937115282475728837219166611733498841674980550349491011754517664594089999053832899007374481737505361444726503804544988205204665751248776488419993202890424908512044892261701237928522006409344710232231494704249969544105911234054773292705615859899680509021185310771531296022937431784436681155616402562325567605362475402379467790764068265064000256531676749609862828662900350524123488016336933686821381582611298755492284939256274675887919857470792465516683191556830832754565883380331724324676948199723536778204949685147541746953191275835026896520692341544274137625288380140207378257890311265709165273851353073474581237956219336590114829490458471438699969080046057710654919802810147622745329158252703877547869779969515,
86128943391678962091659655931275023792850827520107364225587791265468773767931538854367407539196164975388412768440644912688588587656619590257615916501076287970950547233362556526509994335305998788387914250008309121566682107012935881524052311234345023026441917197391158245664955457880742795942292970417354657484457582398148159484835937240713614831059357631047960737165834402033526504035748558674736665271276944680956907406580239025224318069008555311724546133828259812318648626408478214108741586336011855235486014544622217640540307740125103429314990939024414776105486490251974203505934013599456856877691205655165208101624828367636337391856292952403758176221224687072835112268542174859597255718977971090054961168140407513583576176155839759230458512052643078210506189389016312431660322750477439006823044057937078736892867067536186574517390786172801479360166719054751986157837707205388829314259602935717837744564399309335507131463569942861791574943654770622747158861851656461718502291915518470821844630096067268354748604273430201058275777429473755598152719696767124428708547903547540084,
85377722619861022120771283886943848211553523669341665595105050037480900784919045111032526454210443203746183501485204253414417361992755707663376293843626202968044584686206672299007315529335775887948379342193533518980111482222560624377403512218335880495309682204499152766660236991615343135910631581996545527704938288888201287158701719731797306859068526621341569984382393644926749563787203631464788318382859106682927710789799115008134833133595226031607925696363360843339986599216443501557960185023520330123346500723581501717455302557357744435811057177101598615837664342365269284020626672631650735237953316814597971508378830008922722773571501048437532759970593053257632350626341211706687915167159585442349619287150265713392567950191769632329515573225786135541255740328548757209720132952017209453133827572164853605454600871028156851433426877037005695377625257237669272565304627672381609441091430657373845027599322292261137942094539384859784711585357963333857783653905134952589928094283707324513610303362206086828076786538424249085315298307830750746971779455972984203730135677153134262,
101722735454073170912413003668071050921577758989451537387979937365423907697017513275696493174053900276382680818174405710693527609090377820310685293134588871855081444380065538842000968507561943859529703098365671316421349555474451917240027891127752961657877153020639233415501682335019898784913709060540473384835273207114636589009480472413815047240553090773348109686279847746496422185636453860432937758270221577185651884003874259503035576239000964101617748242269835021710748544511744369677074298029755531461838166901318451052949420787861005364364558356255392958546476422002725159844542382891194521203929567130910490936245690779655429287051813051081825166171692062405233632414340847187496995973353179669276464749398653624332008434042529729983157665959499534565183176977701916405779153105435087935936398552864574301163307080317285131943256029081336987235695476459122335519693803026142116928188609863135108257324949178217427560154202312644305911732134198041328546981753177285766788594902015171598696066880883709908089942384500537236273830656448494288931757616150834701223352144375220686,
85372879226757962586711176710121909042212711884839999767563879936479472974008147679547402052890503660077892470858315992462434124400202481447892526980693456742899602761420253216096038904144002003477876166960476663551509893225422459991474189548604765261202615599321909506968841483205945800237533451138050463829049515179558025500997002553151202001074922457945778890811215587173440621223046579851516161279673634915817000083094301495105150341003051459939578712166377643569519867101087763093546560380668869027843671731605456146339973096182346021901025593463153119827098267754338138548370404749028225477030690479665249301197714404952098311331132541412086937495181920769550829391489106734120617932158760704738816647286857449758987395258138379268919999664227583818544053434788451073562205427214349965979967766381870894627680644260630273755592937283212162029607952139019130791941293867041643732802682483836436249153548101440128859360240263415082688357448233537965338506908729297550546968906093316275517306866032612741110981269356855513393996921571072664599830424408246682985042103815619041,
90578819712464739894966549822835617662281204725079575883011819118465343991001504745496555069220287617736642963738140787852502753698498870286274491821152172890861915530187428427359334686069024353331872311270201493733385933704437475950567321693340556791101621262746146116684736809892392967740704883349631469835274184077624471150379765515420800347050145102304611847893479204029978926955895916302857316096163774697571042871009062888085688682521768530679558852425770466567041843417279831036939149110562016525246023600686765202199397949933650961194622083240854054061679462700795529864492423387434219482042413993346647783341515618831270019144353374874774421052708510433934467208609297279037556593347840056200771860455038440826522683909232538039270535707893168166339600488079953169972222220601762561755326852398857241080415364941194485934017003067965686062934876579968286871907674586819783634677560263854502809620603781139648568451265876241561270277951446789150441005378482406706368818341903949279941501760148895254282041119610588427308459706081702075281241391968122710086854907600914026,
81907012142813189898953270953168179882301878395543962163831288677586187107994520167665814690479977147574525506954196552019274625228376898138091612620397981203350875110592808857956865172085230627284340880555305151497537188466983231361053544812215408725214533514471689338812699773871578795075382875660741663432675633701723032142315658358625060786427776986430965498015550880716738248511170300808302538918096057482278096885212536235407190572860805626676250664520216256551772472054453420913705285366895021115462316633646539146071864338601944901174103207156116563240132529602388160470076475984599454045088975678490384319006527674228582691219983559181911323692462185329777093021858263280237193545134780386670707525175698556418701768719102434942884409034465157413906906080902571813083388111519426402465885673790355997459604607580273789489122730383517867852822753396177528424085099506651286369613469619161714807425666510466166026425172282130181199328883574869528358619752005321595736864556732404160842432374446104512856192734837745602598706720174485271972183294966680213630228552590901583,
79391738854547760879961766807621261769088156115087360606261134568291501809460890066884757796828680594221528475834198709949090292070124121263138689327602926309926849845420794447041425099726920397817344215677333571358781657040697437366038385171786881730982257651425688573743385570913040839045411764885986705475441930687287620345225577097919222576662809132592479498780483978882206143915059573412927008422882186209771549948714798392216822245261827049462837775962288770880891474315064759893176863525868463185083283546853313762423259650813397255509296175943013660718021047115444997593426217969303845299479134547113550410644468455269112127718451914906201143380607040690737185404045035327064620294551288965430813636810642450631980322589735717002756003379294944579505563055867392610674409711853429348361137710307152032547523476292802769376530541764802137126588277690332078442352344222840989435192867513127189824077564341484838270707720964987481250514263323059057218923559736229067155911756458847163573608488560198550304217592735059593975493695806602164732587982651984763913008764960278671,
80990871813678738127293890724584430858337391347658072759390264105174482234368465829882866630905397747516794526715966874728028817926001575660379457634677634842737997157404521789596354645754806173367444984361877100432508740715944913897019338766935551723775322721490407259298319419734034316872208396744562059419345548020116271473245672067658925331139442864982203920271984824297863012286033499380703091847275496048450979534435447446608790789774944556754159423687461003096123615348692200343830899402235750946137320905964478539734064896917199253088901442134580153988794103812945913981660245962084618233870310314104391152403497332017891876147160950644716543112223103062578377315323051462100283230334142701421729096757489984280922501560177460127844137739937517817617501930225545779462326624382367077506260490889391781220068231377466374601155829203243349011525512630774351464123184465379855788072888874580270302454757527213130501583284035150929783649474747912282099815372324087171731496006399672654941651182015295117829798697955433216765737801599093569756355181596698308602090233856475829,
103947767212266233783442087984179711566271680531888927212727714756829516313744156485994790631415309358610067721048389288342575062948584983867242610099345323896553106269110628296602800592823823358766199237404553443120183667919575348849100650043561828629447692914689199976816856039127793098321149075312540912546294250980461627837572430976377009789520904897384722883188423446022854921961440334867369395855794551296405229730192331167227329611910293632250634150462335481131163073751869338296908001561905349217729639400207188750626216448229772235065892843243888661351273428220673569367050814777783541596367743949954249179679712927326370236696605514135500611487077732896135382433030544846209265926401988685615450379305616602528474811065705473544031038563963021576951623846484586074364551317088259198089468488015503409641502033337058915696920714273100008692539221758679606755834993548612345717820678518575056580943646013502535162858015169260573559514774314664859892956417387458107901057251042219848797320802798090119468310839888197806456348641660881506355761569079684136438920078861030448,
86875167941395891618339725018389922491123197402963990617544573292152816992576154485738748534716586710586944273550555490723597731767465639600503184504359241161882141755652573467332577661455714992736527879103667590770482278757517868893609123009743911292215538866627516282167128347684658586729285165783067171319873258271444895493915261541089783129774417880579697164348169698916950729761530329480156396827473833783526660083431018639803042920222067557926746214480791920664820151545478190663742640149515618931333964556451571384069617998667075524929975329217616255810956835097819924805891881420460923095342058245004347736000738632598014748346997999492836685192681957792263702954885992634504541486472557098642917710853353205588822735527601565575150089960143482524529154607825706372573837093468474618494352280555812358200799361863068661958463447748269914025832705493885153824518576110692308814915023064717936451980271825422257272502735311242943138592060611502142269747148909822154695911945703810565646279094625810598462829583223671894535932879382558435844450607094589569058574339160458018,
86851911905078365077939259490919121415219644104000374127755482505598589189288579667187605949669663660254539081733941766186404419995027390620272124349953989578157567715643619923785723531664471050453553614310533058452016043703391845338650294762702205249850474252693389178409788834753718128855256773074818761939464576270909525544024963729503764632879073537049976451765945154746708592130282016041519637781863032637108616803884141037125317420437702280146424806345248420279686052677383107620193311556643389901132395211977422360403313597037331683895940083577261880167135392058212377454122196945177531637521147480991045696896956739135028539239362336652921591246874715386438305621025836850602057828749649342828360076233595700658206904277636949701036284162807010173180899107278041727268343298134019319027520279059711250546121989304927784406014291198848085980395755120859609860877054399194583190103537056583585817983971649587663545263665125144464970738572640943320466560744936517689976571183568214135195679304397798330922672047411133635059867107804120466555210960576755010714770313203992238,
79701874161226379051196928260777492679623533334278258694627825525312544046685684108786444472794638512375974439345369739726704345181494288329668768873339433552295295658496240928335507943935678924458069988835340921357812316174090018011569831639312746307146547828067620414606195233339646663803609951390745540735127051836991783357377145330603257461044188893310465466647098737545916755015619289632574806690446773486160340774981882121690975195669430533161048796123941643444291103410475685829916033572457887394247697917272070913878781559636173546290985402089072378057463465087375087643868238127325335290340647860592617226728795418083645905242281127176118955892477548624509619848614649379664433950599479150203029955184939597090126277940802777795837012855330342299494451485192453297728809218168201658615732832315812380040862461705409359002957877236290474309729718461177741400174072273383930492905842129418371666336901717429814853426730416422186118290800428684079994887275858644925240340425905817841418079061917327913704693432154450556042436128518659241623092591210864941564545904502245210,
79083151569041906087613248088871217369373900293061076169442602964988797829683733085719362318024444338018908601245913245021366507670836677111319366742122386954433402492721539668102438924775971032730967192069327489142618751850052536177256835201104362360343947528139006787863875520232942309892180007110689336077622072715197906559689496550836820134590638459240011196613415370077693681912644748713845325026976245061341419203330358876055471412511352691648514676400027931684220612911266595127899897518390971649467311231461610706058990662477156696118704313731358026044292651194384157450553841596563661410882373812822096956777566068954764445276689705707231102622420307040601190351475094550536178073585190338309872596061440083808346430768775929674341571124150355476928886836992020848462719028308689466383603659971959448781940425942002037291488509688462823558261326531316460693256788386872815472175230975219208545837393542985998470846809288088189848842723488635507131765607056637510849708926690849490670096603447887798275162081070532661263604439037837790044942590291917047273399865624811583,
80177603968980902137996761570238609850249613680945482092141552270330177671932990481937255736294555951620249441220677656506998156091976841857542934491497025620725007408710268679410109509733928322033865782655553257187980035577766462266607762309773715794423711707388640175160412229997850200764509832348852809041523438329954492870559806616601383930124176091791200273941940870252086889078943985952530802695531313306052107873172619283540782350858177401328598717756933153097768610361062276967468599614927456473295144769929079199718026750084571563496178586978782643643593898855054438535757976169257671188276144285191619299305926057496550469521077289286713853653333126109223391066445986061276397603423733951808944664210763516259104430908081291632329381339342088618587285513190972393747089785288286444698227092280146880938761076146617996028138121097509579559730587973424748814455555644281452512783169811812090499110776754131581883096397224190274293948579964281501273281147475925093312393805498592718135596876787946534104222023794644614564002551143997474766176880688733555430375564394206093,
82848813205627610920441203681447981861706129862553731250817034354845219717083124570447166956791565199575909865815664578871933846347116283622442351582179919762893449779641614875554363289612319425909587980339750584937633910099928216257605290423909359946771490194592924435306650181707973638497827116427524784282755580990573933474809946601820607855766009039291780202102210669783531948312245470853922126429777418097405621155645877732391519898730059674959748572394068527245418508397432066737216075991803042464265006497044307592845591190403396203591270028847957888126358018745039502576986322766231078490028323825181219391976486586148156087468154401588679031677816962682399474887506050233818046706181555697862593462697382123060290681448790504824647750995676925762221836022029910155522453130495107770962449958494584933146919535801911768334604396955367908110081544790256679938836187807541662524832278450453811955041588820481540769173324087624957344927782934426281910266982885762407013850088317995465773084666002796101009453714302763390018582045679583313332985555135325436125081849272550003,
79744313861427836792449098773502701638690630005650230489383411739284209340557126330963792965407034190134353270863803761988766549179365447176516737879880706401830688024620736870758517827854614967292773744693070669304791733677786615279523032057695093500010214369025822710730888319757809518647485902142357867359278370401016047379349505092003258082158815100231219656021368401346456712628829283347411582814703991587892144733932566140379719183798910048246170241239532906522160948423074889832929511099916268148454711748802290541053067594499691099909389580230758354383020758031400720516702889827099899962810418256596186964179389704658803276876713300429516443905568915796350589732495493361934374775227660736879188147070840428805112529116397694628618950664924318728742870974437659244856848399225007753981418690734842254809174760638701421079935172110971105366993604998429014779363207819812794327514457738048733055036339364665016728033806715277202326214515956924054100411943313229323484956717271472360118525862699144733190849624270000967645518033858900969233655264783956902318272439642871924,
102540558483281431494411205102248291461891271518133669580973752701644861254127879133727948756382290912317264769433987305731073190275547190654879890093085443074301479293494103272570566690086005267139339964720150573077859510377564803834994516450490968809880678645536245244512547946427118754086648496644932170682683234160182115234297131544169762345397104436055378616432818467955042672068972071829252330596728784389838153232917520496751071150860951781632937964749262931360526744610002202143680094500602157327963370195059071146308245929327105062421756791992015895786767240722559113120054304855362255824871273414107814133855589046666305708982945310679330117327365518037800425875740343606479009517912196869526652473735679759009556468609258052804464592170733170467501800111513746231369929908042609660296136133900820654482378441526715670263992088435592473999875607175898551475339039555680536497173032961462879567050250661036590762167669479512702856432521974835334575080261865815362303721579978602454850912652730848788895653157894640820289698500260238314042155984669586727136886262004353803,
86285789288567298743558031993244772970715099747325138716637656192025813806856845625889579282736945081029869384885906690415256812401811174710090682726119813948215305260347598869352542467155550458339911566096924011847575388712059786683866228857387162294453930405380133782676194958785072372498391926942212915218158852333865229635567539442135155033392670323316297436728819809374310790948387290702830844991909947062310020902671807168368140973750301305491574215640067441623763552685106213778429091665842727650973903239288514342568258467898189926863680183052915234486487308300516207383941590114630730300020154149662913973573687605340343050440716676480909164864772057185027823413973428557819953933611778463988400381815047697628436573011208043128438132343750126442828576551525731568438414203846078802904136348968075402807402313100322135032429959755461393147124462764618053275501817245581352214964476130882123430290896841789505886766627271705642183244040652453837232763273871993423800216300623980767160987701655541548684427843517932929763297670832791032581847983840469412839212118959408878,
86808776037334641414669161395236160574248670571458533890530186167152689129111878450818434825425796502088255388702956334790633641311696933726939885526601348076834543558004230588908062606830585464032287722576432531620479909003294966318947206321669168586622838857650961848275823260298122561550925893458387107229282750974289568474146877029819292317121267804972045759543571213142543805650914722796171620137525193061432488413578251022057183286112621943857873107762125012012522247392917548184777580503897771082853739344019843911811692245921599795047398863971608053902524141602824752412824990830957658256112795960544305584955217970974093462699252810838279672381939697573956240670493052870769334719226909548243817274261208044240932480352449892977786447850615953676194485239852081770853632102247221386420040853818263930988866214254557871234621551374443283635253651394673083946547867991688228253466108677523681648125774568395577652329012912104992493593757121790639212602678447389868917815527547313186138144020663447140709006437465929361124269004065717762896978489863792177370608862483663313,
90583497056518208130838257576410873103118599384330505078494017138242528349609822917337616105352659834173095679278469166064556419023000895596162099940495274918123114107790328131537807286789470247571600512072366276574041232470539473944579353038145970406146880724028524584782983559580165352740478433062898959622106244934029901029754176832075360436356559115669805190141193637502808963786945160596303904282723031549134531831919512981704060809846451623985632248625779813971969434382753849435872558763424958063360048172657504913047089611150030705068128727387158005602988497929602707609720343021725633391892260688162963689322107575138384519917600240570317029912770100557128665933750195101084620909651341650796524524268868164573588145327826724583666725544347698406080706463799797734743893912275680628282359823560299433372735684435067842285072860927797866571355123234833998723144061442843659938898780757987902425505709093652222274112955350813644005704791849770463978717736111480918308472389585579538768506000421773428217211774089107363905386171598506783106731913090944863867810833096623596,
82754476301796650069237220493475734011071701382835260057684967117775113902805814460465997735868612468413011366376498552274749823096228594272602327577402900890356609617332697795117628123505061618342925109793724754419264738133479087950673008035027542103637548880393299767175993684101705655840397807301214725864139333090909685548257179874882685130655969554851671798033576019572116907596519087181315739983944104548235119782591890785338534604791004853029401750061490453317700021765322522543242310758995687517946149512032546173235993103916957911575778988053770682759745337768103552869032562881936244451447053762186280087439303822590362074113472144465794000136620646093071331506352064542420832786618612303307770683004297517246719170105163808738897769434141965635210328086141707763512053239769479568640206660364119842835390243572975964810528188589734903630713039192137549952904894136812352973311653297359259607321107651432266522551049547184965406853843598951918741395707473976204971191096848598420150087461254134578638618772364432382996585123153656167853417732431572153981521021905814667,
86114746161855076765172428818955511206746976915193028458455505041530963483312240456150837823134039422553411707944777691205678819347202977411696440386014880662752183892347399963513307033079226729976028664700840761585064872902699022746728925917482948851483671515965595245453724823504293924357105841953624805068701628300086858807485382773288146084302711756584388880988627880119734120885470384848779474011022097271821643449793332436244245268571633132799248990182563036973532699374208302881250099157699217829426302873988450827950262794383946626888584340364462049711709595464250482368031329466559279433531150703867062954158810597343431551241491890429494094371744156600664079086444124266983587638480196836204689409439473030208670743152232832254542764778470113182127637753322803090035989245614352980707812286727711077847478130948794664873323161936888678586977716832485027037856816371521757897474426490664905523429990809474989245942535405154235968034961529245996506004776202968384875537554766971837485228207958784832674939246156647108602604011334321532743630031527631733482594405867100359,
91334572214577466514974324185715505500337871267494600274439635941649483526967329641558567593127984616001960942574143360505037402038941759502847325901287703352940570454631125655424734657889682237633789541825689806238488342441146365041312199044027461169627996437728428243447725124831516679117074197112646904759363848514556890582350760542943505283842018628390758336913571156771525399154002400771912716002165786337113944380617823584051801623832534036388614509490654265947723366150690874718893824513042735257771475473313436716388814744010142531382776991148427616606934666646951594794544172954935962330883324344559633211169903008814397752596264404523539481909023558871394380456521460051951675864082172462623171925156484409355885478225018960293073021352251455103130960611552481770965068798775334358546258705821922432739578061760595604844162411922363220618629258268170927881151192270086711231099609344834697906008065562211639703016266690483521439744784289749237266768303159568242104561426244788866297841321010139629891368323263685837620800931254321004241728988788175190009465685456012175,
100206075650656817888455258754860319967073504400425851325552187123519040610585402553864686892905611928940503146821069201764780986445989392044697196516444469037299601013867136749230578311941576836517248440901959285226645549188614737948013595352327977722992177819423291895481776224079814214708429210537390175904877055620812924974106194082736085212915766070202840022354447464227413119618938079496286706522118598377791625077095331575405897821315544104068275919439738884766167696008580252904524180451565841999663866094124513257796975654011400196086964941041237881098414391879205259240263660319599574379498162660958090884110640225492949905873079735720002050275185910833675361905010147349347560827941192963993846922752145214715455385262059910455768992169516849186065537754946937922450497156023867174208585777284539212392409814291891528678670462105588112269953568459952419699510928496639226005998751104805921244210541205993790820886721914777400916416692751686130076197750370870971543738417893165041386113989977324979357192533731189514798557661954024140210056718257144068727452113512941254,
80476153383636360352793819082009281360557065329167804383427246412333192768912606766383431736799292187965851371628479770047546155217580004899455582945679536743477821050207475184548350405696153719558608942242413633429162925347401378549089682597572143475347940454806859230654761449002156513766018008665287824735474726744670472222422274003818026463320499826828705287177872548763809626836510099477289072589333802919993828186873450934522643881135671205835402947937309710736885648663999852641248957408942899510337845646455969509227876699987302567784574079851908364799545773422152125633718343167602590081016063684673061147499537640139548264092273285303939255288608138127608176320424980709275285292517542433673132863766373524457315126334481328960186726778605654399398753624981173330538239488258940761742163417164671921228017015770377363557766130478114984493922465870611064156164683397144902215269847204387543611769815913561483589717737369105639545266107373413166810517674598889687891188347649947591336635602613824014307011169292750227943063347385666213943597562481228288134750751907119898,
106424759880966372105464657138789482361526893061347653141720757195775805642620073477266283861924335958589923027040420030084816821514119849778237105700573235289115305161729268741662843005349923240441337594428487805490361444239849410469320062166539187397486453042122507617399155714822940332307147319373930533017957415415452609692442440687264769472255113514254297949498558375562410497396433078699139027853978957639683331646406825861474865472431500044948598953841238653679444861256095673186491578123937862625333438047650525662139211044255296800394293894764487915324372085437372792160762748591265258151454446091962775822769565957021934766709433685525062433527549579870951219739593829987854934218706347775747472354909154692164806119567784105392911669023271333032595180586924850727776827397453856397807638875599245527798633137448654777906514622891320451815033413216598198453340982601838122215210928143438139949203296541519316403466874839454975874706874545728072585025281906616816289605907378317437809165594388494756737415550974630948373203426098403688869193833240887323689228224606194437,
83586692786957102359141146341656003019682523396363641053355007342378872942742667754959959400416097110706349483333631486890503854234169347412066701629584629214958043864558391100084392971552044932490705618371708840994577029163308685268944604484772210885178406395600860314546217365099504185709369843910289389033142567094691873074930317110382326663021136469838017058948220223258273203681960945033634219094358419848211807754527029065264771502624559340411219880018992862942898619880750761442690875709757884792634740348617589951738721998543068397215331062399675532886238167844292270738159702846104960812400583763920776176340899285492438848682811198158208082708938909126578484690865787821048704163288080261127050642864777718468374188050151498820423542678558744967047386041704209578589982864586563605194938319992104125001188910407808668103510595750012666505976757313926458547884101992367160796423369406194185090292879188271060690030152363530453095531229601470656558270007752354421194848556545841480678113621734654040337892428738705052700950855055340624621742704665361794950053945204081837,
86808776056728371719655487180190861700493749427009049177031089963037345295161461081342846608707688106003992411420080353704853873050173726079074536238238127283644666912939097402674845752472432994659672308993822699142677616141331061763470801673037689839154519205293814599324278992167048531462897062833311031052723753898343812373709207033427502333280074581914605455763046763609827397959229746897559611894626235918048361599010283778442157010173532843992627928064189517571923592557419365504972493433494390232896078244624847207639081746275180601872019986170003947514761736805202898787975971186083071485611374412000126883788891961467417778193776505019178614686716397650677471419159728540917743643158377031311114167873759844258517663625883931854581828938414693110964566500848893292686685021862083182355835759156544648273870577954086535111390672901089345287677915337313829874331894936370591919281023429838928496646408622915888101180107976352325847998178368201819817945626905843120131382436880031215101557440887669627203891348566847926042136577873668732877976569745378146424264694941456516,
80870557074913499883981912767163687182167795563591048433928711105350721065571032716831282212633216483380985345070176630834848618801352338086228223507014195342137212780128021997355430423578448370590212753029483795645903676135445636193508939402317093397442087114633538070883702188549426134411809959419959090722737129408050754028276085097461494267575933864480435705422015833283595322427442709015315897525581080111653618776274656145642878882347990566954298694209789177348420826593707767237468746426180045572796809662710649130686113422993599391003539006782462432717109608766067271852962495213074570654302671710262856311489250820405101974846032042577760306817179521645497844970658459923031787828068048066387928024889776047467717646556894068613031229827426325466509298600234067712207869485376798190155602565177530007598357791326253511789439520315892123934540790550225507990393448231420417939822103648481164737524160177144307591086600055541770142129309742268289417364442376910830917415054653149121617908668327304095340158147172343429991446705965253347935986011411839517708937703268632002,
84398612769634372977531420617478956630636595915156096073476991680362232359125571395275838346802397383485983331304000598206325430146503817544281378994107349070129195103125203576973717412907420399265840817901517708572403131159374290241433361569342950565716574248048080799105229679932738308546468242218854913758711686023898328016929625500518531526772751982312372378237543917782991910595164504704612049655162158151220628851194230991345251014092501534154384459591045230048483221031027369902476276723719879746404363144243713015190462352777564077324040297030515465401461821955589815424559736918013525114455249914629257988767928888329718381903600632444781766875232954436587819616324755419643449545876825405149029068288550845687120587472758621856995564375740055687010341749596283603870505368421356988105719427567195382147431592951627891892416235980233984379488736136239661930579305550914809208091304884484228981514621449552269040151434841141524828237027889249753957298219622147274740869508147325478065003709487283944032003407558971982793674615737804971362203673610651124478942802630657665,
84332344804123993526478136429872827397962603186350828173619436350332860228552563590984816386963159570803084604568948791836837900587909201818656666330056741752019707143070636047565543486727167623704242042988417208065018279404780305357172756589207260633921566778452256108027078597879703144783049236078289991197156219790829196810523992476250809658092459337048087037752090682490408539060277670822562319880043470855842266981085767170780206597146379295975953305982795879442496679352630727415644710272854679409746164928407463842467491568319542800582177707097725735225707337709732442968279566045684022368363989411564204669739265753047281976803210349888623678112622045126237099939791372342718224050679950573060418533579710402240874855908273207132195454115978978342954957142043975058940861623407989138943077357407533453418817775233153846687626575233825829809789625223475175178010033405962847002827170727957760092754407223812078830551573038679340166702476883517856674698043704657505403565866461899859552960300955482281836175281468840500344659785063732705822631635613441861976231346572679348,
89822753795581334254452979545429917661817216112002672108280695654981784756118202622442069196827742048792449509970590438320347503425103992154219617133649885113292068184645742347911356462947425586300830149230679113020280534310413466399631447634136291665816861275814827040563335719230449294505723833955289685205060396000671782795785772222550663602304658458658770151295778215792211090040443085794735025333249117235332918835616112620413099771777359985507620662123752457058114658760979428223372248781010349324458634097947459757196028761213727122856924451881902133349302404153836190164251619966861882357075525659299279883246868093867089865790046166676437525200428092458551288020751042630020103048263225441408819574293754732575533240082294814116509778399383332926500322985918742319823368829827179630715585917208770510500975636275593846912412659848319740936466835111856004505131707753981706791602519874059566764207832343280226731993074535916335523550933878245572386526652681063122325805565259622684672205409514174091512171888016704340052049876913108002701975919478042135117345645291718804,
83856238037632840159563955041538233805035934738101177632493501592315422551250881472262126749698134252961592153866915544113473220028623547564509988640761687538620940507414444825537572485547493717498811291141824876862138866556772112482464776134607361469998140428011906387067164002309011491349192668807087228540471317261393843434685293517413541347596810704874116623909857624936471145503610313342849178515037634071628244798967999196758850406089737956683948495583866815126952023202000770431183570031044447940025750424950100140147492420435157224806960856586888242860026306258008692652792426217899606513383637000146771547421166905795424617886899102968940414632227943606240284387764388042481810758899531663892818579858320858154311182665113501548107986542483552847247852397979986762974258360562595003886640232619852768140139052434880244085645040489753849989592414236171307634354409382891068269129464768923241084284714426002554475617568080939591444133524777286740289622969333304775754949956049109910863472136081969169548740036488380865733868146001145148366022667131810704701993745266132515,
86851503629196532857269918752679477695244826456937059843846852197910402822330791003015144115676056743046894754126697072508150620012989772218291374429094461742353955224055661896397618495343615823810696646961953194580376697209560890934927718990305395283059517198996078382788508782936869510689016507234826067547505670473624123935080466493434780982012866794519077970554231102491384598169325765611988662991807522952196238724397441050834336940026167438598683251493408454313638170407699400014646344639166293646202323195508190449048182974692515966125704309603762716317704812353184992609161386541128589201410919953896821495359860555781594077933153157126038044936713614183967891858698990301145195327325567458033923987695007088063186166016222473196827268472241226743919719117674490610580680671500175565450973507196987783463728631981695451054338099168099145200487736309068658469040420627468786587257868197391554014340300051047740758547583869636709483305484928680661289958444927455316221422398793098298584978082531957899493564186117287639233332207670206673197051641756284192010343606547333776,
83879889000931635162421182633428131521548514665984042135967326280494766029557893412891319039862896608021355911804766469716638083382889285537758112450784548122819200660351429941857725983501835549648005301228048272883413008009716490556909446306917704887178404916905629091613735677980893879483763102949768683310581078407890916541367650682649780727754650725416158010487226134865159351507826472424846243418473823664257591855869578952125449123937286229854107659637671314807325922932342550777731359235246122795873018273829037653652494976846502859850481789356856886606731081628874933279549136853248293823234453004806813166818436069710113065587934517458362637928728704265692557593425661730108376725853481019958807031894862141863211484091579232165603085258248329830554140110440051385280614508439136030030001379860558817212026919514363282614397395628523214166965425043707641564001328176339601708579721168982158112810130261190117229003058805689370603109306333969337159581333416300466471140345365428419343890077340465453738841018682891025698405517392718532842924028395989112082857484371445277,
82259645817558356926165484822602133962448135203686332376927532687373470167199124463074866052386764120434051088358438844242068698571322065470242150359653134221322520725098803907905099353279248532195829381738263822073567509756548558222405580512688924788597821072680396803970515237123833399549328954158195082439449506785989120936829869999665064879049141902438240301308108162851577496914888340813623599438877861653655837489256103644319259744150511922765425320404206827892897837632199196788647400346846061712677850186266271594296002167687715546387113221614289721687452221706101310484557087775870177948880732892475080408376611159058860699626142034891417958457631655179887898539612698034766461679647571553862647524512943327782204205231433915748425031740526189749261132697508811954129454076681178426347635710914389740213505459143322723899637221579615209193065746586305034002314504096135962849568704734527912464398888815779815402931773101935230389479013607684827502492416738789561749050958367649553882619774541090502841929254499355662022211630504845724041916844570226037128872851595151143,
93959337543619111064463063652819403220206526249750256106897222611113600443604899166685813303862296292851461141251989529095675140141383349032372334671873868663816947435647566699316114872950225347804644230374867691781890887104189469609347071528227244792831030699424029023895032839389733682034933642164390357542219180196160928208938085682448500410017849374853099959841140714068578304001457687408115796798495670494060880412704846437672449051237547231980980863599084521954182660401630110775451048932338612156914115957920896640889210040452101445428547788622174499484180794461746861585441602465083546374666878922473344029932118748663050373733056633212650376952198331926427340469803459867452757132054231008220123075328583199026939951488910754091998328344241285265054200104812471260830660340659396088700304985161188545379755725716432631053691319064456444202379545442869661518075761250908977066897196247823557953924597963085312062529159399980282466562672828945884754218896208539934056414860762722043155241363736817933212893893357624017305410154505257174358549604576020538228138615030042189,
90578939843366804557771376886431781082292233379682585165227079323724901356731967303269210401512580438929298518167559241680432756465156166957999265164157149276236669273522960872421631938465500296317306932534873507722366582399827729398557767118064704536319759241851285688991485004162716938911272128903469319054115937501862942729883200353768103351085010203857333010859622661483700645798655322798422960072027622866222576076987063802970180573455323436008235102780489342780217537667755331751307258653603387549348570460366926021642211150724239159227578949124141024649736938372866281903567671379199327035934477252376197689827287576519915082146504875226030625357713870288989165625765852398952539400016071317782380888685034961593998636679816681563849100095749888996171733992272418351693893085919479253719839485592072984911513886708933135697446520807391183350509612935301490383370561142158875760668827728315604316192309566732256839606749747049701970546711988560361680579797776114066364454186003715937388784404891177176362395711826921547131155493147494114348813207955158425758945914719946105,
81583854487979457927785849429930798446791906814859524814693898911400692653286210384176174332616769270361501721455632757422770908009770532842822807592539531190854522328866644764070354723751857229534182240817911818886776655055104494523631749305075121547771858728443935700783972496470679455034405399181437499385418771307260366513343598659239168015296592614817692521013699689208175086533451825733637356746423839707267561649973994403008835343576580334428479031589661565923989222949253856736674454796006609435680506388393347459779141721658895623871764880682009515175725572769513566388803226302762181983475542557687545050955294912175408743708501063099882369471685270100294046848537246465964592549481774773627052507143899930434079525857286470419339350526253844508509563845010253387334234419674267419554013975533249170019054156865541132504766524374448838967846277592462246163307079163804961496757704631951038520213712213721052094610821874204609033937484352204312569520538052902692934782995057637134289935833323383099812617433692708110264015503395619476856892908271850999987629588838515547,
84575356145195403944515605757657779494524017820732226068923040186579153833473800425700083464575031436839733165313091678268459956924368050873689689220908877929924136245501981934089888513456328671997785708801702817118797490823060764320342166178911029825252500213391821439537889066094570637570238720119343327194464425262163173177855770847692134488209236762125759317219007668545306432512827399302454652612418059538783718320286187012387686333578891944997033488512989202067510958118213034512713852110758099126297579198507983879857043452619289357126002397247033790286955638659920822789006088013496226105929595348223145636481658245108199258025177241402837580674957246958727450509561640482246214733312942784706386281761194904091211212543778263360508930849425192211917180730492052441888848150598213952531762878677629959338510240601013044337581878040188682585800266025396100150813300042507502852338132258720728702470458613974256323924918456944945656810412753058543863798495075452243821375965871898051977632952465489389643694626367046849551933729749053369411981545536866337652798977521894473,
82739464522342319359709879484396319147961893977478312886739526089129317767758704257788642088058518418844455934727712158926910178219956006832615873904569915537366032256461678887893482822849775599045827292923355556367013086936666985766184306020616075762500577581404929180971918208679040369695614136171071551244231117873299849187648647783656512145900230486147463405208490464327329733913271534103132351071758433096596658768788125041210701354024386113940040357532808927555156354299759389870203515864015195571894768605576421110380177251433122639551943924161572888847071114653643771768306649084431090937549697564137351082012782958388623434484798898424217924019624934139122498244652130969519394770608363206385069517811348991860391757195168232453402278859038152069713158374470700163282083977797557596737269894589191263430871677839203818638583386939132233743126506673629593979965118955046511984576637051670026151879611340275096541390995997679128238340876995703532427798242629420297974932545397633750730352533845380048190099825365585890252212953590357161116936199671388863215535503019070504,
93564714255484848345304811127656429321974882742725957790952723154728778988223915571797377760202953129519696902847777457639409438003106942324519135672115285530865055389216596458656961573545882176457542300827577340461128680387417911705167771649478517471318153462891157647837346381516590255246130757551497546245385224300623063690975507662645262891135094312489294920286169262409342108999355165981320405168740097461699375457917663234659778597030538783378358525175677742591928364965327641956734836853487525388555506976448429830563996361240678248107553504499312500217357111034407959126985315507990447358200508513365149094122364185676647605638491527397314194001860455497937169751557427742973034338063278305193042620251898465685984977638021825875491682722104309667814516489267763902646696666144852763546889996183498800618830141414643925315164722654901894270077131970445829808433821744882567989956008356311358514919934767095125014930514857489721666008313183403776896993747443298751827107796225672171955076345404324022423401941459785486133908824261308729127516950264466574869758527225469036,
80133571827318207569067525446668060820243869021871986430237628721861133052132065935772095305466653440739147206838595293431539973122780767266238078631266607497188283833822394429066749825922459516679201986470377881115987522762979590575280561317662726825227352403225263607184620626157810751348684302110409117101202637205935051342261612935092359080160450337322979308051289728154544332294065550326687539504798312424774129808597857388649148771311683225141441910594219736664458376682202544137141397437579002375412508498150706714928031112375385247653442843001206340633868575991751649773550392691755483839093003146132059301167267197986886781009697656397216857608201052378173459780981756275375934032802619283261020879775986787997561236168832500159142967623232837478904050047808371456020181841480792799400815140302815483462788500658801460459577624816262033298398055331244156476326773597093271385108095538715965686877122659774913450232845060322923384164939638718516136697894246419572180882405031064302527674247441662500470356741622821277254100605154680708348170243025213619806779583010521852,
84217634211252365777337786807293612417254172842488228329426278337338803437287914726693187820865866419292450553027225082569116473013292099852360152194214873133563137003117630815052936077835017089100683575076600495023789459640292366926082426785537018037926123181524587037116039508031638763813594730570250643614187893417779540738646452719043994800951510824980244313545458640816724644681935115817041654640577764737444700663846319239011258051266069786636177501373677399089210339779686628898723762673911540630423567451046419162906551018505154529178009326140554109746608275736898421195582339331657727983791599270272049761509318726036661392332504747237164696567330620247420445177496707407465930666182065048654024248522120507720161094980546934519444793768662805243153010648588214801425718066961641909630804756359215526085915135524086746444550864320213844418417548097159080866684782935167450867762645835756601527709007585138560233018272652862112897174362269825303324385372842639405324067894741198279202904015138924829486320092766986502256788441484266623719412787249707737810839462061737196,
87174842085443139296030167273281434297464887324309292207878269428489937115382255761381316906968207270093104517175878207347691989298464407284805326308038827885595928613339454807631479061933168014045127057633868344114456379787865130116643562534893010430906754185475126111249465817377247864112501175486907927172189684239869992519149103742631412028602812429688506110265522498265273221142551283408467091715730333020303053128867029917052447973039629406143877998247472948711476099566109483989273026833727319431837898364795000822683893254526749715637681431410084008930315577278974311711667376216158864115959474598591243747408708398160648706451224375699059455229049175925975962121658751237631928401824405631698110941954627156497027300537234460117003914581187247086962039594223007739881604792893600425608216136769846220942228752030906527473707558908050181325557866412074854383047229777150270862455309171499376435166529081497746466211953241825743033359194485167418989302445707043806486675554210890603086807263252022201033940495396059298861549898654258568977227339455119780521760376865194143,
86894427924753912806464174399470151733465514845362610937556607305068945779193437915365053228792273445980289189852733477159698941951407845056425045007368551925256852456525168899526576205891085060709912296937713845713261195104653889943963788647329102346060099721051431972414923640777059103899239135647741428705742906102423066659628578322122802575315176282298382353418735095314037157720167812744465295815445963841750036867935951330215815080015974100718281361664419916360323039485271601480393055750752858742067173912980740887209797947372915255504109047104145350206909104210878296932353502295351576871635884393398528410763087067792945014958093389271691174638191238207188422770462917382247029018287085637382806149506939824448683629974285340746272170997493729339148600382093190151460376052217877931863686873195574569317009247432432616644748648331688398939745676452083905100539824062802958756448149217422576431732278725184607492261204484739550735977549042138119755654221297012455446693637499455816642090142793377504670651885033142452654268235438214122304970245507421339724115405351438797,
95009660330722250260361773944604955606362829710652275679669949203029907141841826950103602472053432897094553412059625254618839622082610972002269287662880877816470377034721101997711074457869768044878090611297415322536102579414531374320410671692946809738991481120789101080920921600757791018552637595086071636323620888340628358223877465775990685011914142028856171410550685275553093014597834545065747340140142922336511628511352222218837235464919962944373633876344272531069305755914547166277044600013807151825723152073655609872607856961450892500998370738425794382175479402073640991150829748326483695144638368092607894141876059551303999762408739935129583772096082505031537941435271860133438001008540552202732503635564669493396546698907023607737610264242951957146084294068488173081811883520197123700369791587242142588660741811283219238600337919231025930193477662582285133112092517866128031387887450932729417613746782750418905431746309998845661203582491553258789209950976216427661939803809154935371327666541650749016089285209229861587784236109709366799110073737081571274097145405336338432,
89033847855030415080729417945691077196469244308280689290990532254363806447674252276768974185435884076867903996725275211157330134219228351016903078236146678679695097505302041463025625940348878113249208777159599264321621186635529186647274580090739713379781167744317024354510226800985894669504423535570055895130628402973826480321067233754450628649594157474479548428724520944907738355032477698887774757090695898686082577263772797376724338925127754601024783418682259238651113728890342018910067375612255784292724919552992513931481921538318221953187602177819959784303666029384775658309882557054909862354505996653061853495792336220110372437157406662471308268363534293167410136567410136172815975863195513123615314616517576119899152159765621639166294269026910351862824459972318071519554698085266556042936804951946879438194623743776127329255244883725488055711584507396872147586699439584658044134534437369873317799734956553124793302489739248443240847151778698058308351417013260230047700200121289439029767329357353519769986357228879501899025114688466722850762174704323891072994140627345146187,
105507093838459401825801604403812976483588613452344449156801303336631582220855684847303842109457157340233183005202053815367348662136645380196802874240588971022474431719030649685770077378205800587934565566110133930726264680683184632119461824518571211153897693200258588411070851741141132225226382392099661198623500817254369124380435797972675164702196711139534564105543507993061234970639825293367508929970565493693226131336561174355440404336608512272267190130635980942286014046978025322315175918135594001746837299464770634856735662410916973748862758196625875545786654535365492588844531751405622093643311086047585632472039904811031860624975875093908061122731229047800359813405763593267418896791216799913702201805725309654238383711341977203262913608702310105034334045917661176489573190269226182098873548168611887223253796055829917736367491516711765067681750709114552117636104764956712640325592024137504110854026943820320545961732573566444272021775202231793784207275393599116142513352219586181144525265004393271862076894242843434238719325512709903644624087979680831575291872803678373303,
84878432644023003161125279674140017335387402963785189294014376608761053493786394085401308153678459133750682800171326059361600668761495485819355733009297397772048171071407902068119493060971962722684808066784451512622587720807451339863252954881406342030721122392901477148349766940203373589882591267501082497289008402850416811026332904355830385339552338073823068879285697380168678523171698365704053112863945392885483051404928839183210814903156420578895706677463769785445668300984205560709669487376790271339542316247112567603479587277464349099185380779555962932506921985061898481019389002232274976827118679683186043145560653932286524768717226598540795398007930640647416732804326774525378892533689967159145299051560183496817342060623357446139161402961271806827028837685066056526974702415600334829928868458920791107933905068083326931757714483699967071105308615008765749876915567006990564214368927638823570157371953580828813762468264300373198041139110443092654875386940624009268578275800983908454934508827799988371066765513019424473745446667413535529664771884025820280004042385286644301,
83138449528977355717153290729865127912555590441348918555508159679492625255278378611467480409966202506097789201680211047417782315984258430973765880515516565085594563022579102472303424683345455510216082319822825719756047060556889723588647042068756369125171690837837211585323732202787114226415226429665759909644686962019705752556900031113031309853650586158294873752474883518918560533520402690046559052869864058533239982394342841713362285629868360850067930696579470514128117699460952468694181839765897930249455296277135551716435089221916661416410773071242007185216369693244850742337100287514071666368082890370454868331971851823707435055056715344456730304879214829463358835964138847260772569100413839804560130508708539999142711810027826181514797703628195016326798786190136504005367460617004755989921145644852388901443850833740992829072891989281873515271918327479708819622180320105531840229167880073173267571581668227926489129799386936733389503910856504080008985280061257578744318968146621338020207851405714361845204229035372449575166401585925087050096359938645363819296059321645664395,
78655058805259879461817895702181570238353630996737434665759704919982252844157048071664795905431850245024999719210885198481328955212447199193076056986025137849306715550404560269304582412942164597946947308456424098970131559828335902607705154634717299460069762086166947590205846281310652256105937494867435019451735153474120404796978385085253558874368158634948228029757688762552541300998772289392043649497934378289409294079407136951935585292799677737066633064588320200486777307764982999249849930419693491496303032304150934763767010204400356439856247795089361697823604396604611835737734609456590831691486325545942087480172177268286313245259090942330516627780551019653430235951390034606249576483063588204362527323308440965009737054235656596154038607947505680558291551868435839961827263405695737298609547492927277544545590888647307339645728997727694874132633064570843069423418332534581022821650069921281544205834999702148121955359717504466374726458603372347076151642574802984408926234578168857839765810627629237495073376693553838533497619822560055204031515377869887744277567952018228714,
95751251893619624504171246663404087955150238897790383195232954222929421335392355813177672876985181399311695812619972434308277504877759474614358417618412328242392535831968257352359511336130892174103516231813784973061950572964997874459687066297274234703371937163102022072708915256683203726138862297907363503853334434833659512256403411828193742104779683606844714442612726935568517713032605096782447421693328827583571632291499709275799705130950755826848055435430868446764780614520987804255852492577557906009984308548980979040063934133289606860294322147446951203504110490703175780401732015328061014737202954882242437623928783727710739575502494393894222437391167238479256518583782659401984776396475515381094548643398409367057979010924156492434413454266645426557403928312152191158672460416407712881612303202543940031984391069485833402157509609380952026538760560815231451151742556187494246429668751925450352960919048217190620266591546964726735314241871826269826525413099960327456958113653532268601431842691140548657401876846532206616540263118472227558837221930196980998121632246622389145,
82825402219218683850703616851817209492179943529562397066367428006866992395151028658480316156755150456700702955147874525176538891604452579146400336688401995361531861169626646216109944084855785740861174873957941185411421873820265825585784259848324378030112769681976761231540512711936407513720662069438509928350561630766926663561986360418164735101785362992911684236789274920027378917198966504082990480557302780141923983300628888671225310797552048638480779195097627921603712568288276826880551864278410086773720197711189471525742183399898085321430760698518572228191705176834256440115438863341657075134172820840969264266296585276124109062394448132017023637803421895532341895665931856746779522453372919163961771971543318096595374324665824027982627114859378333241682859377101286264036431538377369630061533473911360430176157743003804715734031793519577161401087416316285737924366294529006721724891230038263410052171532210883609798789080224241358335784491038776801030113755016657968041824314333470210015639156320937525471215394360012643783168103064638259228324660247565227571232924094579429,
87493332245623301971856296554164739142592625720279569733209201208439938622592632964534426331499197149307831163849139128058588140597666132918211696094487558969578449989903903078059313181788960881577219354061308616402067677036508701217354680568710514201526280619279756085519291609497035403914133532660869508580718235732580947073096116350100222510836783620601344898283944436515160188025839965829818438012561546338929859730161349372678841967068380835098160026894768731430763070768268113880418478989204002785681791916216800678625337858819202725458474561014076273509070692085321850657904982329363622096473391244446985527848360027588808437623489894449685770840637927202783156491290951462715314358905364460737314781669011073194595491893600157919926223704189231090704433263141530858951140262898619061954465707380814902731307688354208228361779736165089163913495257058918361365673777590423641428879675091490322616218920209791602444155486940244078876555558175848849605566514837212614261236692567244701189681656703282752382903343801494757182465088187411163615886061258094065760237211480527912,
86133712200145054841447123255179691426388284924111407893178587665482100352640424402732237899921469948538190703859772033396180958406034548033681048892033938289759396629602876725338507783103804878786351986092845814268271045589694214187538674984569058204727951861508744097949784277257824334588146084182179442041308036070031960303611678504583195560338899176735803878489003315723568997754377989017636803492444351402594088557441590021196590704931986335327450625316072669103218332083889473878075500292694448962675254277296494370320583843203560536718573944508966040866653548414456554569282019135100650120742251989196625081368747064604855728725913985575445256619914302133921498496623288548786006786441415799633228077852776841579889330729975818132825295642490391191641285476505575247501794829125286044232129762830806421981431873841199695864191509300670680355213978794371189335185177051410920797190324440079971231029874514221158854802019646917628561952059183604262874817579280993099419496489988188071772821802440175675696220890737735206698908679757610554942711734592304869693831575182984265,
83062755990089702788990911293712830055436704023375182020278345993123549687683460794320602064643580361356306427281085907283700126087497963336294429860639349381005582322969790304457939450756194865012153723571740712212317208731212771107135991072763756280283481895222859126659248620064241715662848530289566556127803062016252880027397714158150478487927631674130807468045223553143473797341392579896380257566706715151609494285201260330037884502859400758212567802496099731578752105448266858491852426596340857830100589797370901877525412052274100008383352064567509244147316025664486925544735724188713481150010681277671312221956240323780134736520736412370486792191820276663973360639451905446328302135818012257325043184300346212867784531298756673958387681651020428805872416871797719264041049778614518982127424254048587855938892392183478286357195250243366433249394227480942971045287980400969085356786543817887731522986063892880949393438792536979718009085664222476401930082415343844758215028673646820287305766776391848360675862026493678836153537629496926625672453970201589302987893505690551336,
78818180684101012597304717033677659224396895355999383936537036470561615562674727098746924521321320428459766143571174043400372258376352041118718933058769064414262432512054036941131696959231619192998246720533397387683997518472889805440092614827267396949219201772721449901908391202735787167335989227992134746543045066640938177103126810994497232476958865280482766117849065282662140340142318140603017824264884908199633201289275723485772067742984397165319099121340758845682802122671288276915366569591442134535457372177208248570489582881381470028040116267085386343339350962217837787531591093367093844748116297335307312875058164622747344986270760786084246228707116246323103339333994331956413230648120834990599804768586437704924061734896855264250797211719781511197701578722552287049915953223400446181456056034251580203541335538161882811032672340368914879369549752194345483202194411243379969631482890533777646988955765990843887662994420883591189222981909745905956842140400679769177599148036164474980114139128700533401813104186842828778748634369124037106710059613479524900725648829045938293,
85396830250771626946938845185855349084483891190708417307631709854456523367613505185564445756233084888892734611247334959730967090333563628122427546077256412166660037328335983384219755174044878420515631437736695901203127414924465569793610345674761614320136673309126321099823313588972723475505989596055186609639946971850088896354349743080189730950910533176757919343491149619990289284752154643096384670165275071911346189283668705104476650082843862006967398428648019893974426154808293227973268068292240545027407967059354411868940158847440225847707071187407912275290419379118764483394466159463399419963086775559887406002150201539641099413942287511896195802287353785870908065560318672059693329603687856230871159930734424256449634405487312541205698952838125085700361956680603917546643934113703471262190932953440851672300921424880223693236949915463921665827588165743696017347724162195785366936175118725379492405295803902769949709933514359964678637948560216112594370966968215791206266326258196025678515439020922973363265995292396013784728355106487091783804996675071783188922364726060521434,
95760741799571307604491009768174761407321145105087951844858712338416377507762686039737271009776779131494998834897651563200249475041954094711080519777033878512771449798181532967752609784857453469372573331586128203316174182715866458438376281424426255456578789158380629916247758167505142339408065131721161717442262752925385113903754002032714084570641395582419607492960050668320148935519612240128370907079612300004055319133533878296215972444714895153040667518432173170438786680104251107303801579929376302907374070241206233640086546131481783728145260529399844742214587043884981488159492695804012755746914756226168454667727163672284479892282181829944832458484806175405773763462367093863321179551897344133603682247668670281913778012315157037838507962682876910420431068317156742875237462064711449386168175328660824494386942994431367551710171940026040795792497096925702047303325652285870770515049023173402293378643739777855207388873312104156808019411257407719786271518289789277915079371241113643811019087725871113425599680894153202580517400888843581596972098365542733836360174843852475141,
83100455058320293901691769536732213870004504742882084648443723670781735105131829019124910996629549042322229971156731859611038348111890751653840880989359432822776057441367995030009349271144236184948141768934975071605106628589030151954909790042047827092054923685580802461334082173314803997519321767777220146361953610185909283188111487967451695039107242713884088237244823140103250346301188414759489071558062544386502368738807790870142800456137201660923202710406790331656233805290104103426354603077561669202011742812547940815159624110615035195542893269299442508527601073272072004296500133509540859895980747165204823509861714769734774264476480524005803782196306980111634891986057903677562710730040100553318005151230935875640668039194288133702983547415772118939481865940946603841900822336378423828169402574459220383335876418654275335241358613130208278119921834709636695555852453087031957603400176439310148580440651287250422324034505628353692482888146381846276150115806398653039025055779626689476630056333682249552940481810677427580525048996146351981787704558433941983788160344457201118,
89062462596154316961645710314236886731899332090584723524355878095075817207899292205835996336204626552725032938996054677235718614167705976764314219392018546690445663134102006657791530748847785557457607423701356961169381051844728947118206391110407958592899758091427064047757388801084147067061203102609167360577041222980321323396441193810755766635849296277177091186226471649692539196066335046821188127051302509304068933049852272368388530281570677083979008350902539166292656314919239191545106123228508060115687856468998832208720580869753268040876928826634113463774760589696232343673325024764571558252321640698927186998587717893374624676489542399430917090128369938356548702930305576091077834132673608257824881876534513402042980977607322664470736898045994871758488835874902092837244706606211806858455204824294848821302039746041974186076302562089412894107867220376318175880212264381013388754410431607662218497280044668759279679204509495646878975218428366255520526855658843315030883909927219824669268318046203803488438982812911783243728870169721939626436662347220628153256768311337862589,
87389147292952856464018238757043379380300273305765056246534075336693627262179500432001940993202882530504996094079024336577835671328973734842883992957671700876474161871566203139929433578916226125475216402022721590756078348211598534889379832814992647277915604126153345063451215199437416682723268319877061945130023696898796608709311519967530721421326994555890070606145535572326293908832825854594595586509266795613740707063200608401561900553774575130517496237273309786078858786289097922246281807023050580610023979139007599730419326862426375520421269199089869433450550730907948171886962616181918825575453068486153967031039077337064630631389026315872164795120669078723796615294083833097611927822563601767540035823965699564800925604504540484972475717282323556041790630349907591666509182887595671320620408568116045227780463729755466968801249423778399268660860062037132333604716988968936165591080449898760341955919738534058283045487604951748741741010730005715035074089759421683423697347909315133189545402562508524467704385036843298038588176352198341778496553768385254762321485893715248695,
107618119502246716542546297949013037324413489316221048617195316042221067916587533984269996013184451763744058281649379642830853764237384304920248197953428818088396416915854672728527126015621006775628692133598046210503754141457478337865569332314156994554841038350424332655097152127041578733058600466584663092882820154350606175659858868088183105220198493900820262826123893238790580098507062584857281500227855011480623663252289177542861870191783402414906910561837176871750777192851441043988145940107223398324006926233030811926194457367207248863099550436891991580863404221075587971010333660838486165163962246542303704739511419167124408395692864526428122436201988250529908863399220672134691026663671371455782147892609938456860865188502444500049549746024021246893569880408867192752294313457339058620421745706203313977137358364472902843002018000200901989743201642507757252612561323551110511750462715549196156707995317551393264778071049319266377660561976402048333426092305231066413292455126177004252365566943210699136312909429689749003862073909680759891344001608043230489623201241870075743,
87940642310518104501674245782021869204607004332317974398396968784868373547191264226324548165762775380358868868422015669859992529119445040979991971398233509907541704480201656904186698042385857837346760360711283776139664431946097778728637800387548769023770196022241038430947320855295847628717436279283485001303691690994685040392727270357100242088635640787999680031826915100938856926450467507146938210075075015163297324171015500703339734135102351347777431066123243853124886009013482309560370366092464673066864454620427788828188974202338506337896876031181598343238790460611533934342633508587514409462911888511206509302375255028068178182182738641788731650748452605686653621176769215448808895004878092166798007860851162729702743018666192588742911639126720263472943070083168019279405768749116170354523436454460380667100410947037060054081931130113668398947461935130927545376815924437560117085486257998769967478452866483355510343031017140955421347989049184651120119893737131637988452752278441422048431822211843918890687618887537421477330587168153035365785739382102531521129002908895773692,
948101512143841396310741242218530189441712711531927664347663095581740455589609610007258082449906559420469053200661314948820652201568304374333916256800455847894269900097092772513365452820302770519964891700384671608798399623536353287864773716230630458957306479151555020371488674463468714441891521184489461016903059200002927517700462898219681262508537418185615688449636292134331209736740690533452318992312637054133399408545028278058910537558414063714312896576677821247127939261054873634085067210899042604849423885932937012603717088767941043433046356549146945013091937864607306507526156976100237320656437316569393893747848993215981336602905118350061525311722571760046985521787987602039179725]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem monoUnsat2 : ¬ FormulaSat (monoFormula 2) :=
  checkW_sound (monoFormula 2) monoK2 14 monoT2 (by decide +kernel)

private def monoK3 := unpack 10 [
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702218767662872949109999460596999125719155768466778443229719919179735890978537026576050107500869340314188887101097380974543799247774688979937985222206214914378387549759884941804441977961884059989142193208016678124927715963245719019709089203579312689112830726273272746690971935279028260723911720558893017181668504048800820231159657877137978067951831,
433300210274926779301235723116132542149768383201257315046063721084312961181363743882283678071144894328921181369285675177102861177281112342236792968886468283136054079583824612164522139807233276782236503713965868549432615645315584689519320877007497952037670405332133338286837100031222877274389077853115278676152149393646052760850347766296757307053927638480327100550998167844892666007055320593782419796731655270459949282112383294531812344444610360459823276713242805939939619034847785701425680450139634551962917195371033506931908808233177518314723747490351112645854092974950635775574995335802766474651749129542728799105236664071311345769355921828533515067696223289687003334912279821021477973382956330242074801423997366919275971206761531037486200768198136849254151851075436544,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169329954784736515873687541982457797031519789466566342023344591020552130111471143146932299916049438836875790645709372050928886008396160036551908481996930891434803598389513599620576406347490354226353423565128255627815362903834763060042333666444309080525481531217727875026393879655548958185264958243611018230173602425284310361366795288493348684383325543792751555797142923798101151438637965786192855620994031770768519452947015059179401807755814253421613408220100745418544993034851071921035436141453033775651460018112998611120504846487407910390577631742919292139147499270006459972047443656654765789022907276339339228618446684971917514690982316114166612492288,
433300210274926779301367620647405010750459061391665872331701330241715315706263579903789010609213979213247995202983282774921138861356913759188472554167285075644643446490715222635138226013513393867606217401971410332643023009521598554698155013443213029328811589477725566640351643166594175363563190540402137246129323940978331479523920523203809258352806037922762133283198351901997025961354684187268870582713440053933547052233736482554392980482203714912626731598211581387532132785996444875872111471551986620774413423743793403037681214518035245471288546463394341991237222452649878541629724095319357555987184605186371822062030779215217421641135910295035647918556438417079763350414549711495176413547851244716756718470667411027531462610414800751585374597607075172937833760230998016,
433504344552152096139476165697576126280886219251876686972426577154023884517739977734623306343978704824175025150818548308541169751330152961938861588252003378004605552359915943349144937310763661884372585379506591731142822576799562107203372978368781024589375946873036364458038050343945069642391346770335832771238364300164469031070602614269194499964469439208521567113531177808722820736670645245270478265217595594358863754551279943642044732020487779881873769323202335308470299916990505405430860802951213052274769770189480846911138701720211638956959324097027998791300811754418766236777295274237974265497611847646179197268647025706701485549899375252023746024508612677104777868526554954198039245639928099392733596473012042474298418233067008154808906812529832581814686170717618176,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958653541702218767662872949114429641117389540533655186615762105246420615129773433665132883500554502773333622466960115979552319120816555841081312151032222502364744769472705564880194159329736617844985326433732326735033340648280306733521243679916556388197099030311079347309313802746395269452406346375322001922177122209199635558624571469171115897581879227842560,
433300210274926921415244306937541544203459117763316712757537050298552037470888089782776179499771141205863927790173587882646610802067308717429696186822988586205370003972763623203416334746245467493869679516087422946820540907255785226850346997830699699670774124809673954599215095503867691938290123525415056337197015609626159869514521524101423624970032513173462902178031300254227988098063229115344944991095252029697398666748318920250940465342796572372453225744547680542869290834643939685859946612729492968992189988108552966248815753336392508307024024715283233024921238744852723588516940411604537115179284037682462108661878319397105499211594067536985427883587316631605677338689708267397404861739191355076143597192050157029272905667821850745018574026589545591940046806950346752,
433344052351399102758894444456808970032860986386662111454109509788914929781388027316129179667803339671599193631497643664211355670908647793809244487689329997619449019520445307817625666055782143785137639703224763777226283018580061481867404155009172375671069344727021210134869770780942114492842891338243241217398942622703769583354376536449808480316966258673268177127660386921741082340433247734150814098832768076131776909320537013617325291963070900488333518731442593443363612151667325896639974842928729743110125631593565814818431972726851478422333423541766654666001871477973032102526830207795862532096523593141867967893757890452330083321103156888222082051311561599068552128955776978434609864511493314174493207301770879206671959484108361400104857741327438305722101190738947072,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873601660920375052391609531226839699933466268863087438479707974655954674269424882721864684346279693124012617113606420309395303231092499309913840949481686791197152833172496844313340140781593909925974851986343736349005038799549744925275257214945801333706909354245011404516675153997107043986029792612866258564196042965858096161510280736152843045092640222713161882892117967247231858291296823319588603736681660100169773343527118565943928407903372165812175121463243035083913129031442605662602525552806005487256315242745906174248549991726856153186155759292340185688088086112510900595797733116904111472273647453288409993577647718585221260774960677826802023333796527531234740348125680851867191545923,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315670267335553209606545389900958659617827163977176589467143602801863431623561263276954466501038169843491478581200573213021671356855891527462392065833003571118081290560989543829362346354303099714799311391729961337843367513163118756499999155500517027651714760334244932293853129074449037645172316538591137665617146622542238581692036533543389048887129603901501830447539197810556600013815808,
433470950293840924831903736876420307068688403055620876217936900961794709194062644515732150568867191670830998128380048725622174576344705350831913891501521768019552816817633478770654547343572216845530805200072577539188732951801036602755872737876981099749314153059705051396995963467250828279184007064660232108919623822296962617720631257836650549165661907743634699616863093448361525272865527421031894797392894621118022499507881553499603447895034271053112488747832309278374895525526314458301997214669403077166946983289195139223286987932280255355428294362481288692942626954144832880222080432809287417911862128947748156761901343199417952823492699645768448564923947924887461952580910006844562303275770598340660091920771873716988143796296020130210028586988353030156830640546250752,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714417740434254315676322059901988601525223882090867222139836369516336189263666302838772354381641716174729794181905616352106152343505134304011408490230429130309260960266488610672979135300369254995395123744515337691588256724883072791021694943705724899720896649579265269064587318018103729819822697808818971974423320651293650966398170014187178875478653846063711007134386885905419175096433265172699927451819,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133758531532844694304737183093418571190053292997716413815714425630289316045366373627328294010588234638249181992356605053496342560517860907987958927092115826694466377592264978250976482600288772988420059141961191088737184000245096814673346566723603359269026343262291215033873410503982309775703948351085162663446426706588279143374331426661450960399597900128964587468758190233031559968302571007112025568336550193303506644008786961085809550906724476576934498664448,
6511734979321609603005891094223024953465191527354902598344810835497369900876341263613367338621439376442549672734529357428163941351273503119162128130749329398513868729869746870917720020200523626972241533306825651107889403608012530726731776]
private def monoT3 : List Nat := [
78184500539103266262683945407704176137245358576995503576529371032212679619279532275611867759857436104985214614859059672824139199386352970402199570064424220229694876264186521266882533020356989103722794292670742848491324024061568405566324423521231975542202847673979571647591786196123243701111714498322205940034229706653658273829523883360229814813659954414787700953787211357511660028746044302723435951372865088259205092527403695035050833963529224878097178602008836913329825855799391697584611364553703487192047408840764636071122841733019774172510962444355373197350382665886075920483269914610015410986291334165784347321029667497928259550872923302179140771364336226058803465000218395382470478042516070175739259411925971322796840261334785667715642369276159541762932827125226287687403537731764370557494347202145684292058535121629521865917280426535878141496041669512154889506060139720739125040535492863625621151837079678986847111879918189496275704420158973181434583022663801567032415242153787260947525559323307881065860133853860723885827347837067212893118526234391270052581051731898646739,
91996129479002852473498049676645083317400834617363299290762427383848254310953404183847161797725925551181953667374736587327519546860153107321374372414380406515226914863779128985083188711989620666930928902601941507587800453660673903092881272447075689057435286319120394389670492346575422668992442468712622055903873556622892846795409459839133781911689160119512747085964871263100179070608753338540536239624462651795102528774700439752127188585175448981688490732573145142426083535375390446099193707483965700792486459721977194665348871146859834875217474710991352104884396072607775598990524370385486645388494810498401187574872061657088851301515624365516853776387195867266498404382931909526669018981321269326204069549454383395459799181670905228407186108703131542407287902468367918938825453573010233752028868182633404363900499016552776915477526046085750206618291541023567052894812053091064582767213122528720401241745259400422190837212417643636122282250239364157821860484275029258540443458086318517595907661853423759351527790471500870815681781145673865431591992198904330954666564971922425217,
78669076144077121992672440406708661748181761625062768236638511658598725365979094909873089774238247143898426232494785245850169194678239545212547006462321162400578193866855908567755199985638714864330146516160617130596555831654173340217586468699130430346252511769192408855931461973882086669223822069090784029358157510337413373906257998029008062182407477536828521258552692508504958215075783527827542040871146986825252279308099261244913419837976397645708133464682261245638848712304104490967762248092836662891288547820233182114020458239672007724374196954603005801100706179520083523955690409199207226964509434661017078341689996193831374077456993743959387491120174311664920502783273905756943101043126521632629990023858605304709544315014557079321067324409861704245680681789218282142876920536234805375673482016287304732085089781720457918826122130647847886264331124296916073740010235855226935841507109348151209580105464959710229773011436694635188843554819508336631437212360482819318087139667128784614250623398281686739717914430972051946105305061170423086482407419408647692625195243956865954,
78716571351264075909358245566188136220728435626045370736869051200219318375344892041450848245543156576157978314317765252271876886668446098785363920707681580644706496563800368095149881941918069667838886422571885551162037268717710993327134263600052987675190900958304599087206746298090337334401776411197793039066316281521829860495443412091061610410496662079788849149203865732559728127724371094839094875553300286947947506725031413389350526707148274735271244158023206066041403248037324804158295362308817973557969216009234583408044666430103612357535901459859197048807492974728103558392816674603851674442970893878560989081038665707228920521929378894865290846747665251513961940496396981705689586201763969508852650251787544399403667317801570868148968203441561014474412656862175743726666685097659017617641034160667551720465978630303096270910938867549074509574357569185226241633715327748932778446431813962301273333265412770030203255928841463678817115475780097292491221603982090647415212127514537413649752414818846271928228334835084737871855721398525828137459897339674061768596876888438816891,
114250040805267799624515560939381439278137208999817741658126501182494611931471143974088748215951029662525431062701724111678450613387757555042603499165035685844998869838145674008721925232204466234814557509253172457958441064955699756019614470231209804391292151612333859555386472011621967666169871766698624916090822393041310965361469516071225914292937686896520582497788024077551715831877967806751220583864513400344971795593944076893629912058785460961243680545281380501986092049853266710734066671233512678806502520616645575056449673210398094766948582131580254070308955270710667632331427945821282932855400790993801465018651485030367066008590701058861490994870321873465040383961607858388207375980528812150131367890341718197259405263522846187551761447013865241450581116315252718685971257682029596651848367895296364207861128809288037890791889165100766943638625960760065627228754055006003323287914889828615054808305272940647845532954702215784462649139349640158246514400770307762630276455579433679514142935573480688488095109068744043396837881582021107036952159173098105771575259565183878385,
79473274188544258512079254634834128013523203668287907474034986341071933257256279126903605784686864097196946951124652244442507599683864198977249611752671353367153584856460617024998869511258085251030316515990744597559275619822870452561197703193957251271781140723753274992240295540719285103544971982586591176983912785936135717346386124052395161187346302220466664714024818927776639368888226610185715502411633236604704735171986261785784931323446653840799684763500796876943012034522104926565899603666223705689464865360008612917576291775628128294887314702556727912883649342473688145355715526436534008513794273294641607548126710507917906696990293634133402912656673782466580808312848993718601336216338951755491493490829756728767284445343339860499829564475659177793371430750581062059585681742130816926554992169623632500343090403708743385031707878739538363749189892309198658563271972936492399186158121468779015323066583539941798969057075426915402790202113728049238535794820774555631123344480555791133559742906541908041412380779285210920339343619991553298177166162715432913276468105372287250,
78978193848257018269267981746980609022457399307211461336894314302501961332367076164418761266966770027159125519238283520641925608687341990190625997839450047100186285233774840412818934976922458778189942391993544270514771271698564479518862565008811695723123823184334028591320613173228924488145359365299884986623141585098426107081577503033887193957778943832083975496910593956900776052486073398856048757653748933680029594060678164451508752839811749568768600672052382882534554238987072303315229443829580268792930866041212597874408896456661250118187136563868830601619872006230604125154949917488420663126864283574779523391556539450421640577940060303390615994218824594743830008005333498851736394831578334472554720288372419017103788012455524295721637073918896166807698671997547319716172335757408525590471137484876469166553416647928249142820615865673170418250476622161619254014759353870607583489355899124543405352796349255095744465774064668168921575995494787058032105306997842106085169777844737658863131222091298226664765840848392553247419146387003973629515801678369526462113080139534517321,
86855993845572954255552399628324913277460823927354731853850348406357779623463026679624131073223920215866970704660526197270039194383281892902213308852002251740796228814029049299012468819567226211088192363131379849271577096081551902010529723793515704578991947866496124055524954039227750968223834322004765810713711090638271257220060451970967295011034232177686632888746577393376159596699001370874642292926645118296559091365996453213249543383220510433524775010940842280904013044253999262937500491986034931276471748888541962833242576582210362493821193336371913458072465689395043387492933640518000435482086750727961681343829843470983579187734830426584868653511589323898801062204904402496520066913927227957372886524046122293217095125562972128630765225247921514800351786486546418804497987646287676421799101005077131782392610246455258652986583697846784187537360532953158536215923898440340374953960109750719817941910473481339135123256880103730642653425291492760843113050005710672977411526379800753741274867836701442617465060974953570011439951033745101472683621401330025017842487026981323222,
79895726748018219675707383176836333673768806216223411909525337778550634961755217299166592210271815731810412402387436225658212030419817643158682468970391673302888252725136967271521848935894812679197961244074349024794779831768308030366960123940907030878292234127691093987135257114953178112511649186815592413706844684936416032425372849408034974055147593902009673319729287601967749940110597186414248306870259242745522968933678320831401808952492230742592020624939575754617162817061907690889361716296977376330166667915172338744636301128041967685355419047981931188098469276394363771379657582571850188871148062346748784216340744633695390059579145531548024500189350402145683473234299892502539424304160539078398335478761611792791204514266054220372986308371739379570875429770401816544993684212466142542403680696941162982415470201478539873839370886105609822475351941688887611464931337717540282026056552080346245882856000137990380388274487860041832733831901309984887932497361254716675055025607504160958762990062308760812387382750126411257715296441190503003671837414846972465418051804360425827,
88334594984214416569019216391488006304238986700675550441245538980042695259578043297443544527759124403439906668153150203847999980754746285679021336648756059688885030049790838828895310465263624453419536609843140423855151795018610778572035791763246050554639103789635897810792047560997651691498706360150770904758065337136304388200649915687906621665940909487488183621564113227267906329327451216789485539531731222144733338308093416907705893001480593842337832381022268590608963616196318167861742837913912011851398920161746403528230820064731084720275706574654486393215803143504704525247749399147440427017146960151540978966698163409127086070924171785480379063858328723540399842815475923057822843419993291020583401700540214723873136855141170426518022958105571318193316897497409590028772545894222447096618632765638225723652530069851529866899230558148203895073739785573494683198829963628856182188917790850105435052548267937674822790175603111733400382251432747922589470290820273930622675231720018132653745025233468198783266519417072353840047861698546795226628531002522544444350412138236347473,
92047692051188323253021248303814513857382890754026718233192985464694459130046153719959855316528333495087454412728190322360430407426943357702692052075297509659066892505097654617856626956333968912173212814114544525987737892497262393150254402686804074035733312555491237721164235443442689807981066461029282422463592346073544083394913601282216131032954287758912611867266225294082986931109612169690211265635518366126340067850973013871544672421447710665215481749105747957446971817694184835180049049086793890370387139282979118988325355802728423353354845879307352203959958872682599793185128728361737797830765723356285514216902513862782407092786807725575760843828317989022909983636210691258941712865780984536895989521202623952075420624501833947428434821950158631740852769514594098528381499421066354448426588365288373061162431816166680239074689191295687585526083202398647151527532934376002502481496078770555590807354684566428540754522693008462144936969481595014027957269820278520247954223994371560550298699882360726136150133198947874496252950048737537649066534379120130676949574503873675619,
80261938994558759836021204783138837535821935855665381522158713851997697950790226225352672537714910950368292520187859403559714217494217316958465786539885316537452424364430301120493508146770459901146084949561014730208717745949989543021834390055670858527085162820964229788658623746347536497231109577764740987914195374667233169943313257913095760321104785432611355045248320331323906708636836688352809768531992765246922029555098571966178241546411654877080211201415617292604915108842005347968308252208832299690566119456676581632625518841265052259948785774292966761292633519534626303397681587694885066388079309983640813487301549939666818249697351851123364880348431847918616186106209220821139738813079819926524451867450651064574287853935024080133679136573838466567612442751670404107156725002890788869250829165317072877900920797797935025723224031246783901052811935335577788151027152575028834143367766803306206791049761991380670071971816109308528337713709377867547179248272055675515756917343639630748810970944342510548500322992906157081377609399738510229174021138676562651696552842766139828,
67304132667157161231255657471874322197697595993174844529512295387926553299188143455614042402446667748912578817770600731236130482957955235252870022136513210222222682503941850276432351851686766358809084871796318893639308359949197876253217290351133109018383720682004440946068968044272590891195856558078600962952397195016842889750795690873238080674215782997159888220117009476671476930748092246718456586918405362090230661822757998633998562423809693258811436387251623375309269296828663642073115485434074796397869169668150142147648008395718800488592006628617493524305408742940770802096684517180543507756491946654542702410837597818862456840032400953886460822951795768094609172885716996289749326121285632622717066138656772148758864748083175256295014504213176532967587087882479190346698942571992848097273517962688318947343678580125614207832413433280491983358159347346136372660449708196673633275972059541859078325990073619434420145689863730220709853367526664534819828843454098258967813197355080171944676155091791018711405759698522605200582889076763663349371239508154485]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem monoUnsat3 : ¬ FormulaSat (monoFormula 3) :=
  checkW_sound (monoFormula 3) monoK3 14 monoT3 (by decide +kernel)

private def monoK4 := unpack 10 [
433454344051050348492862615966815160176355551867879930584445939167224444498562629562545255799808695261971079485071582575799031152530310809451313828713020747313384183926453042277372086577640056549863557689239924623366566727782693232983739266821944016101305513068535675939379767365798613868811604829489566862714733444690168789655472393548882858162772322121016334238940129130564663635545812629919026674510694154786499723142655160346189527265394937605501451200394146615784907479048281454659362345412863622071166418223145808325437618596129842300342999221742512569714359573670704822009902641874322917217966437025907148119995560774007996466610866025432904642034352135693636044204133039696139957826223733699961362495480776324486198109476423168409200001185650169731834125580773650,
433300210274926779301235722995240350096695838493305170248585751270357343881936446666782587062417851826546032333813442919787354399479684309155142351694662141139176578409634213756895411732391970457867306188162177781813360039602385681328607697996312703313724176115766913275151221085199546611802233505950973944693389781700750132273539730636276538532705168279383115462343883195356813005008935605659023329008227881663166004008212551384826948894140956701674955250699875477917431554160375239694172133848886170157591730949841527456286185269822856768291402971425791842773049334658263379361944694362554303369889248771335548245369461754125816854240862768290216714092544568697823167082530767159354380406514310472543495261751916125684347348737996044881860280929792966830839233943437312,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564046616227161115801662152359395451958893835480905010246703239443701925453743683726938789767940577524555724362397039358587448248740993955708382317083531851133776279311872586433229470171775751249017492545217127999004612975003699343569553800669695642996672490862591152032113695360465095952656491877437181233091461474887411796173502212783415853562135391812551484872458876817165723259771033997820088535203805923407137127563401250181290786215066295301819144349082063156067656375391728704655626190475416470870396105892866250831975558249713390570862460782655707766086391050372152912249633722284821040784234125931909742592,
433300210274926908210247767991943392520161631840824735910468619972823886341035367345033345259069867837933402110808043092358178216688023019047040587508155194967162306965437972369079003772760200365420961535931165795544225899700602272091009617589021629225733733769114473030886233797396078699319740180193072481630864121344955982334612384516589200409395503904612820354828786984666665575718947450849851090639937554864733237347810597483395786964492053169189086691064906262059167624996376849908948138925069669366355001886717138581790331690113670673572714930930539436029340431983039506792653910696538064980284221929313611750620475828552305286463041701813100633183675874359853409498034608649629597420813262663470199935126659115081189061310355529803125064527463051576405365826256896,
433300210274926779301235722995130529126851924312253566409642596906677541808689131759110877677943760994905307270231924618471644662879841771443294883089421833185885241412610928440681930306558192827962143204130072084251943624369026400831653564487855178612127687607017362936001360433561786567242108704562403282576869358712688189071404048143507099490884578473955597479458226970991072878205913008341012876839732569587378913381939896931534908671518808390100947447300601310178667236888611493881144107522590267096591912176131149039251107838089584028492262531220111903564290974075942748154634686873827452596188867366517025550433724426194991169828031748951793537689842952936226577670993531911487374953026940845370871051798575609927000458225983208709762750384844094189035017862119807,
433456823414741344243934362234456199817902527110061587919152875992213079166851546731804557511841214337895239666638189983056819123998409236182014781870116638516336144295885017739943554862300547964778937902554560061509901039105455793552932494855429863278798152261160297668806765665363062907399181279648589688594147859323210762863596062300613530848940496642400488059031515620266507701367551849563158420675428196683587375123757591612455804408499448781049569536757538186803611187372699912528911857846404615508008099649371576242831943002958113876712603949840931629696425616986026707363283570592909164081927529436790601342015450118676781661033949626810160773812782465530648267996584409462481345959656538248296906059382409621854309635644253245531626065055071494208543886176944128,
433300210274926779367299242743044803211817974575312591813019268293655614772614891984735409886426044708105550720482040046916159877699480254436424978437800150299612111969163475822156505458340721510198603577540633358899337501407792222804050331003074798767260754499552755494303445188800228090168670365917275013005109551737110749314420374600217218595476162141136000679487942656197216680930186898099731591943726736490850931292784928339100774873831765086035247502716435826899794446676575102451101147475839451970376796139579883936845622754551959084275345553956708976617781033165190684443545463126209574980548279051965010195283788271393327725391745391142919634836743324604874477160474730266136958746991191149423851483236545769661537041760279317964515239166367376116744281690996736,
588214195454978181907171355159066050832750444340392295711706527521122234077419919115625729630026831428009272773981036079296367403515801737190993684964921554642336528211610479636954323164456474254724319668768256869887327455037291742925347558071743695996880125307774704574426086803339081554154661182396988307533625648027702716428145858796478512024105322651725889630498553746062051220200413121430625306752621709741738780456278992188779044100704414189516346266018639343940137147293069483663895878416619935572025205850323707515446495649985409680100274777108759913961003830065687502820902701059821282112186703936107992553231266435281497640269196548769141211970093224032308071891834676380907922643416546419637182578985458381217198580605347951578661706257938752216424243562808320,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873633021213312678215972756865063492246162204701204797771532202671730450724926074888932069665296791644889363517452874011001003978605625365282322843786530227558062241558599182631099940762004039279758986689980731409702768235022677187942215516108434548222527321465557219126932902097151423184484147491233099846031986668303764451258221822372217181664105519984171651647586824655953713717131965382431858410923518482522561849976785708708098123967692127045170737734963438709712837242564570698052958656494148358568822150478311173891783617588214981024211956677164087255276278009294072989164720087688324781327593643574462424833223943377853255235687237040947883506663527551768114218620306207011723336758,
433300210274926779301235926903689474911571228765070867228220971992178315861693555631752894876930981188630023630845370965117308256411257638134054352902065239278670372946690397996769554331141657506849849291904708536011029006691273364068042004562148009387281299764539261062573657945934835729791916511912744613153110769109434225194042318100566315844759432421047980903475057102453564149186104474783462105700268948492757275187573492834190687196133565504350588487430925504230488351012787875014158577972203684949623203863223093141381568076467638857942071414415051544740184310330562081754816094854077896051874360027679026065367442865183611768394677088788853409662767221733701512147827118048898281823661055989227048712208010192251234315749646575848012318227240280089517388816449536,
609922808408283754516658659915203604278311005860877515951393590777984801900094483452035784970414887007319207147998243348251148711120188541458622243824659386162703333161246138919399189587457697896712624903015841166562742255991892989687293872099113205366826663858029577187853036240135701607832222075152233442860929524970692494411081782024486750168835082062292317611525404514635633689622883467995125198970427122255516672715638455024672349193671908363016935462522703372881785339754889613534033362139634326516734821309564426867883672512199369636107536716995053721002529292548298745586525130785644315214005891576764573849156985781967754137790414877672253275608895990234391707331930193068500117284324407757795378066838447699749405170122959442160862035491592700653702494099079168,
433300210274926779301235722995130529126851924312253566276831366547097655953268278873591999368453759375352459120642109169274240110620843517970102311224458427564115840608946969862602265479534042080078331164795168197069062014550489798033765277356587001148196995068669615156533586358943228698155547207046620533900969894263711424156064412092734379856954538195677486381245194734282272062899969240734598851327860836974708571377878809931950300402187726363049599467162987560852490267605203677813550222999241413911925022728855007829210083617735271035970570585946118209777220381940544185112481657339057937659274343708113949918780097121182239673332359314013035349973960990708280095917552583008457306488630955541235176044523152492122716560306902088224969644766287955320501005807943831,
433300210274926779301235722995130529126851924312253727722273437582019858048996242541316020147269033585848203833686752886954235747534910086086840696762062650228411518615676737019180066902105335299727855665151406994275707887373166034880844928454324890465464362879413162001126456701922002579347948574415796664160843194715340308915230834251889833538102811445177605086225129103991499174945861482949911328698470065131421017538981158985707284458575170948845488064500626392284392098947406804295842912162203137644724250562596552215539197315159099421645948489290515295445404362762857724763225026613867059510647445874751664262974763587300819928564281688960008310973954240997264224145422784176725004875010585205016682746953505345613700039360409143476460845355708540739641192489156608,
6511734439580460606056758703911797618500131661105615677612368515002029914099284070169157120166493548741457819718402973665489999742645654287274370112800877675878589485879260700447142908361025853060437532173254586309085046288855831232380928]
private def monoT4 : List Nat := [
78170554581223227219925509145731739142849915044227041615661631684228352758369450639663603502662286258725327915851260068017301790928899470457129674297605113602069244363161239227613934307717882001990764294120773968234095961868380536029438747796534382671554754182615085075323181758509508928163645229249108842135945734399314394816551713321716217273741454929909253398255446502383545583560998541697301666607917530539359856864926530629055950352014966563108382750268693424963106798552913976915069156829635772871417835140720177487776202418172982935916858754859939434020195328249944529814269524490347527357606524652910807099226320918916024911496230413581581323304311091404668104772028292772583742287611708963475008510320756934677466760745324292903455927746593345534977554264001080478722782878486253830889801916561223265815308871903750946451637994879672186364905776290058980813980420855385752052949892979452016051218096724347936017453598751672639802054645575321529338898556101155986334269512346903783299588447339366594118522578733165646305873075254857157892169849334800027024078084583309581,
79558116468939334603609019349980774636601210776368005148062436099335718517667749304271419515094689673563192757099637979028871944319209048438214566430962149055658070319918828912576773476345260052213113896321072382279533734425732023464657581487794290080666329790665612982216859303547281909544715929736401997258600785243483358515585731378651079500554121158432788065240805551465125114642056201944213759552451245050569428868018226808874890930430389266566873978758449143282570507749102556310516775606473972183118874686548951397233196597786399710717765233266062403100115146953426492743416515716666037189404726289558800116917822091978064154586821238174599893724960737246353182379678880190744164233218472354288039079030201186183862156963676709493502219217221235734725352513769158866955753807746414900084782008471651638600912269080299946585556858443066798291642258597248836806182479126150304937973771953614515372467538377071764473713545636193813211023059326660806097051312773608704803520637554178698392593916796320746017619115772120037621406982452660416534067008368492198726516291077589445,
78746612016513274145798709427768968444576713678364675584102220310739098234243016265809245039475188935382098601328660796799830813305400166482484804596466314171651039855570343248449140077862726135719147515718808922217927024940828600324277898016777300108800291506891046339965471104206597608745486251747811151288362049175017958937190309502610386359122834078736408490592252856143671293524021352981763295270934949666554316499880122438557722024912959001614884065447878898413776338379243411456817233890487271801815485425484640576220540765429830887700085809383393713977297080588794358470780390344147571496299922140406174927169228223497565153320133347833981498723994130903545571936859597272065958292515938849369089361672435737881384830187777454635463463967836410599414564110548904880061947105701972510521938871950721257030204473406302631553241479669633689420025604747962442471170465256336492106607175361440814362413043461750154857515965832775237821327534084444257766577439416431646859270516051190864120757923272837549943323857891330193082519616010491787736440270035210774517033903196766369,
78436206799266374495812984019212178044669481619753143884607428438934746748934666407455198513079460176551902697644873071390045460929163189994823749617571387362886541130925476023060509459409508439724451583882267914445525170154964593554191614388578825142047414512402896031925875135078211508255762723168809078105931544699343732406365623769576005967741062183604922754263830750668664874828173112659199458495121647455241321774789140445416930989159522048116835305572657780629995249619262056638877181497063632928197323273632528591127278803859325952476701239302378640125093715633614544330965722655541422457998016299932257083686670386861158803666434328012158792624446111592134277235654365476648398368384850379334750000048362341727452662801941735129611986885547930533698502184370621819540557634650012217821877852630665734323532365800978535126793220048447434275975082018128854972767359308218181033275628044220595907900124285322808426745684864435301859347159564031626748262504235999250869063274535096050477486394631293557065836779443856293890700531554454347261950530491478025290480255270458499,
77894579910407992875353205455941565448956503195853883933005836961443792937687642247731703428943489538219590772624749913919911922782097325191856689384214931610124356145863267737384663961252451236417772626547860301531437399681970764373967078104105272655340069506704640986413190564176092924025769110438984200654247409290642336071695323024893738357397260657893281589672314705864749051332596905095903525302546906245328786151051229676734820205197877609083660204272367447815372559926947983434819968886432520083003118001960790207174538068452842965569217282153960949077972205497256582049017490407774105163665508170083371740659520067295478436881254202448448310659588066470268032698312036074363965699054369066370311838518091290330126214900799149680761450400887706936331375946082542692072774301778992797933773272658727158908002599650605560325785056182471580735380782142429089291589385018346859737287335236165809248901149567724364743451122167089982400198779824345735809371356981972216651933343248959085213907528142654679441880078290494450381434964433001719320534200211448289271366090114269661,
97234529793653492183412109834905529621289150981867173946318936168064903711357425080717219126711916765164709613930206163794667020126916465933573257883435740183025131205452046834369557686450587858876501599022166645229192017001170708990099624838895455968795314726533792962337689505080036399005854718746952209750541017706041779530144711107757548875930749740221111258039326542999603825916244719761838712750144152722285166758184898770519402740364257603324669741623840374217830400344810517521958479423465078354529583341308482856811434380028668353151450737730329428707779051564523771599683488932105664928807779997551238110074448210677354192286702818167459210916805007220121615314915121320764186328532176716487062487590235235842364670215385693280008133819248542550821788606374577884133264170944326036795196362740020820489018263646682654035912746878269507095185754551280741367799225690401927032895008048975955816199467529418293132951647152995726821451602190174827930210933946544942855267870512990238667533757179828619806545130572741576013269130339048931724944764118792650375185394560811077,
79810784935752075834103621235714085570613291264056528946654585171177995514316141047056052423595421591130875445955836589765948943833237435290591823723248133228699593356570018553470019382315992599762117156339764874305085928314769948968186782122177382109521236649630918326255202084575157931220738801248233582843219603045310499907522197089117204952597907086419881489921819070980224836931767372224765986640427465453718107200568395499943664752105059234656036799182946257834047210820494745874607937474223646438721240413376927042207270438179699036180593790668469199902309405605409954159333954999447548007197633113358532867738710898037521943646858336833157083633510247722973060513399628607131326200884583525610331359969726478351701433470758732327005640226196600419675308019743789312795502709567619222729101354898421858086210816930813038877203239431409596412107498009479661874791282917974142624729466333540960391033008939732642346195337492272040623854152955431222877701556255186557613634170987867787643683357192514646047146195495791358320308306648502128174074488023011136906026328232771698,
80009734822059324679505439423930205151256702187586618049521804548842702833878907616164716923127392377925332651430500834875751538964681436604367122594078653894215664215421144928211807367272694301362769130103729761738684439077445471441986566820630941634604185048642662100364248173813386820861310490961425447609705531940220222230162947840837048180041863979337193866171348560966762896859645456515213020846676957098077512327777608734384789481806445514733079381434625723920473300859066124862526331698712168795116171284473207742114206557683310534407107441491940021419464188113241251679994427277431832036634617497963495024483305658843270080250058433574771779959656256686169015209574016684758829969771710334167913368471367570737223445282944450573118460285713849619673241460290924583142460833374114274378625582283187973133691613525094191145387204702657380679354624766910232943827248333033474501147917633417279427483714722536439991251424760373141613528462742602402777629943717035467974977906089141697692555709005910049526445179659404008267341505593547158727683576153912302496147980494899655,
78227656402247759456152379050074308946744563649165124405636063526681471502233551535845544735710455815761345420328061705618807719196135309748474745782953169267612480147436192018438764429800316566868721793563947110716713374612127805214581781660434118655637111831406621002455278744202895798122974042778331079215031671954182387556333541585234978360281744073382499801111894419264749207214862688219815725986934029594323170627078548976878811703352845726092762064983719968602628815282617852800771431222967692341483710835545590719639211684462487906303977112500289716940798012468697310777523335647794853051205582830394214117053454003454969435846414919426101834439822511523189068636875534146591797588133741366051168586714858219772428651478342837683317411073019943376101042132810547811783670880505539456600927900944558180293247364643628889784028287052266303518940452319940585730837728523417278757420514510003057277092193232844290149878428481286066004040484005394281147499976220617755052527114506296997083566209167390240034734311813720570158488737558816324354036562962412288940742380188944231,
86855988622155365568745579139225474352185928150644106629811680763287962054681017544082125644550280933787949379569651310641562371344207608480083319506833514027778714888441888670634972237029940829643532740969154837624051461073115808810337013501636310997795613481534957595580594266181411707641189173406071611466417359619617501588884960142163603475956387437358134025677931476188891751563808835180725513163953835998156083564984520716984811690776303108397666009048876309359445116525538254166010587930156957703036635498250409947202419474508432494030033637092496596839189488414862225457280447928323372852204065401892853682440423737744808440446545532346772222841712347449873932127093169000691402221024161496568608633137483891883005265525437439739855125571819080444091350384914434653615246087812616293654296387284749443076807421661571062287822593017899677625654978379012874193334148025742640113158768671204416329697806751895330601141495704849267335339716008345054263358546460118513694084991201585928995372878199907336738277949281406109102459956263596392841488103244538141376030548798671631,
79834238292979669456776887991305750177467280760555272095603629618287335955313289515635158930720178883858867088537460631469759074979702743118549256109786056418864799200662030774571178965493498893160308093297034011301154168310582787985255249949425895348201380440260545771923925118804554279102190832238927639705344763920425061906785208618585196108915400924569730381024362569094624936084644545562569316820391776326778518521637910162710083486921818222694268888565367395910635245877211158430327280696131961947137578418056845857329539098776282426645384651787017197622594437256194010937195063383349267649366424934234143214030035155318734537998556291283839608728624862138468723961315177423918243968866717191949363910102965966804635343511440445567260342767731230423445759172303681201071976427801768749890406781269404078873820993620051039520969597424069368553158569455975901892701926700724633145850649464481620885342733457340382939963398104582099501709132401053671472698388780534212572407241642025409878620019471171445807976624397584190467841489156390857429881763115478968679747284773617991,
80419282543324376797716161262438190206629944462410662346914383539027884232399156768384845876951250055394851126093047463659020877022795740095209876253621669184538111979091442637820833037034000285217026645230642499954324331459865810090071123841595501988056767316465498784991394679389049867250713922200722103854898523837734677719686745586475094552137600770175157198266025469630488737343456534611735051501340283851459773501925376428381483206098242075458474242950001406457495935233791886565779401909972934379448751835437890895454508620837908958146178969770086891225481280957210143163539519809688617098951219208818722763081119895725369553233491408801512678899732383541512170223481803296448809879532629631570416257978774150810547079267466892062538545745733406252353400193825131935173482057133009558089359049104965979073149286011954403132199795889167747413339890368078641412590381596916385083799820175719326929383101519938276123633144940492033633684813136719284573552393017676363983387883018826178186822629247026167887018303163341987751721896810958315311893483487901952915098443786340811,
79344864877705468203957024246057136584934872626681773220688207839497637242101229129431489548064674658632163288867520329091882487115058188771137771600846194663258453488430031155490292100199439810932333303118824062065717124094780554241507899711067069256047153752162392319315712577125914660628126643908984212659409671178875560517088379741930641319827025161680680760538605201145899588254128446545530706540027873965510413125747751816923794215244133990681063264800445061927825900554880879413142718492754705153652129203352264617139729145240524359823223002843212578814199523031873209602552711438239674295319049172277912192249304924502135079995370430135819180868830800134943170115583970513197914303708575247147814103648953007551466576371710014789308745638927969551196428424307936182353060258996469693385660773967129636227665260546544922324787768231830050876699415288304927324077706431359494310796723627401871360755770379705982851213615517032742238047373781292434457438067560787030152579103181232158632433450319533231624242791517479780635199999403119504906769108639977086938598295755622549,
79834554589175812377506796518048013123402872111183803749899351954720227437109288488196704531227771841219010741539403536011416134765233580887250496189817408127840589585674938827852395994611423040570835908376825139234258099883961529434005037240176762104095609209699959492929193877332871250556922774377866733719611986544470478221370493686999771223749313526265658998526504092965852123425796851086579346662568350286198605140716983715495646175017182651043964248458047845075185808087323566155147892063590934529194434902371821577541321622200846273479252094071120127242547536813095696194777378472440960423141503107078897773068438310996179624602357932836429779787202154974276812996003511561900181853951573047467640631257399928022961585406496508953681484008425300201698698051468490878627297785675270048566959714933154195842130337131599496774157200867130164723358202561265013804833661871595317526064845041497089399650503706031041272351387396590164105829188044986035109053193286312403992786517985465431832545122287086566288140722342572846500872234708587877972826393796155601584967233124992553,
117216715733208773502916265278963516057238681328672072134156835459096902551817498468610138714626311754041125364003685484933852908031603327981382469263460707173428199574893762726112373155210822572268202409380282436405127898266957138894394448145662251515365378071831952276904219196749285666948213106086969410694875053735607440527370893118232342980054513258985178524173920699679334666679419131710660052892291506435650387185401201229931262120017931973047249271654306605298638191384662450973048357207167504923440196531225720895865446189783330575613124805101708010991850850477003243147698646679328575270469343829567681637836638487248549275081373205759085696930348373221179522686189013446552033859656363882430435819730765261285930283146991303896158178593939269825137062920693150647629147669979355333461168720159106036754223206661029186533873028268515261386102109412050032036178183686452851094614178036356510028087933652919960511984388236663416069148901116521313734991337062853589457761046901550981021444804780894305763614454974316976498719819147454291025178020599828281234070210664057291,
80856453206288435506120275480415740340116051622538124127138926492296349139278365670067850694325890222537196232216826217296391837285241138448260847221071382090462864352674484592121896206105348156389702857472117175142303185884791749902505125210537853719753117560285636035144230108656484837709921033873055265899585597086601670803108043814890056892162015725352616089637731535234236643625189642782198114973723199063091964223405159457826710567840851208724452123227601303797319184445576971182784950039139328426065854600760506707921979028437669428509221980321355521498764866288062474230671190510511625736498033136411843969687627557170375234028673170320964503193915316496249770105517708049976651865960249854506134484075156942860353879905954089584945123681824769396055695519014158722514914493855437333556067130450565420013247458459465122338131514987779718159272726572495621286972257391737226882921525074242877046216764480234918345311607216565717930861404566356132763251436719173240518029225292099439190123665717316710002298551776517957543613689927483621792515869937864491834879810264612934,
297888003278148775006518741796843860805300254184260262661571855778740492824779117210737264530089012780552606115547975950616259922226048621857242515987410671668683944581203284098468908721488206351224085902277682110380644473875558515823651138078983106588224827695469921774974192704552633398279136489482374590325027739884289407325744320517963354849159841217061725602233586362510302238350233562537747800376488240305839997074311189009998373915953142506334866207604245648855753411590161465744294971953800493542062783452262017025478604921023634717680794105898751270212232604334094485088366638234619394000686799924676169346177489321405350819481879612055094091062387467519130141429012333915893836906909377964267782808336568356315317722183133819916120902679073497945741101149760021545888836610089141535276384889257457952476309006667921003028224157084215248301342255877640701294589637275242610397722445344]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem monoUnsat4 : ¬ FormulaSat (monoFormula 4) :=
  checkW_sound (monoFormula 4) monoK4 14 monoT4 (by decide +kernel)

private def monoK5 := unpack 9 [
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614050799627402904169955617680686939217306230732743306013312855692685442723231659949822010462888578091073832552856131420378840703853686445535243055462767679945780563431553986820134725467051353840270015201262955847832589866641019681571016376279703475133297517542073557917754709550486937454822846451632280550418910946262563991699255138483660645421875033230809439265132157930929759568896,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768936147211665206332581073178027970488908171177325153245843008395095253830791436004636126246786670398477746620759824496423640285311617539963941667991488680122584279069798384341290666197817662150516009351253510731643666294461229833587358319968903200637597560987967416212065280717692304224599810726133897347548907261674672867609289268635302565848438697271710282950748623729840068403715232279858331380249615994175917113545300889305088,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614064408799062877448886981201290211513884124061361120231297684434352749076367198994715097818347000438462741559682749117691828511259730278934668274770412165533958516166892272743686781545774033844553956068789011917137039153421767620931044553993809356029960256929138574677607953000053134574717145544460117409974068933358565166193881061257050744662352896466652564778684830769992688730112,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614050799627402904169955617680686939217306230732743306013312855692685442723231659949822010462888578091073832552856131420378840703853686445535243055462767679945780563431553986820134725467051353840270015201262955847832589866641019681571016376279703475133297517542073557917754709550486937454822846451632280550418910946262563991699255138480187856382366661603621981981643212128456085078016,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614050799627402904169955617680686939217306230732743306013312855692685442723231659949822010462888578091073832552856131420378840703853686445535243055462767679945780563431553986820134725467051353840270015201262955847832589866641019681571016376279703475133297517542073557917754709550486937454822846451632280550418910946262563991699255138480187856382366661603621981981643212128456085078016,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614050799627402904169955617680686939217306230732743306013312855692685442723231659949822010462888578091073832552856131420378840703853686445535243055462767679945780563431553986820134725467051353840270015201262955847832589866641019681571016376279703475133297517542073557917754709550486937454822846451632280550418910946262563991699255138480187856382366661603621981981643212128456085078016,
3742053650892133563819423184026210473633084672358004141813517788818777035023872636237350544346261458423603456223710718024806805659114750061008332110076419805295540479429784119517391546742300832421558043984817528015666438835833470754648606541528687835706425147011910216446733483253024277466879607227299460743821865588177197697874537820148761248616618862165460135883758498887312319782387367085464819795902348492229113515715663933550837126686230643952683634083727495631323092469071906867150372266854145663356644124755558280398707760972497131849020939829251132510769238259068821912440328730473342929753684903892466247798679627283990779749144002046705308164675335414691523521846778710512308896923648,
4532694501979587000088711249677797655295893702473386431814587643363937057828393528570401237700157408619837555188858620307891241190994826261582400371133807680226120097360084295807677677329862404252965573538934269834705722020427074712087185058385247564599546891463961530126135047453272519467068928643418966789250097172389521623329268814247350161774730429078249184803945573881859396120961731222431785221242373449003866186118657261850619833540543741925361496832955142564353768475834406843611542131485854383864941695492672997949047274354850618610999680512818895451483963936905018929094836617136226909850933324310927506421115005312753962840778126267644737982907151876078386303549063191387404299927552,
3742053650892133432367999773538322459225928823527575869347258443714776254479443137399842990837373216345657608843426055546809927736405855907619699266513407304285518597818422233967517148680505097272520087106519859557934664036898118477694820880486316823983152874768875271257327488346412805239011300439968460584125427162571977725929608550687328880251867473261552310583558958911291950085507446641784365166258530325570390285872863913905975740842322865717114770235467502145344510796863483589141020738422710634426596761941146384805913627510998773298201286567674141513853424423141274752746664832915050313461060193607213936187294604046319277106260158071159025552799349459885096229642226069167771052173363,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614050799627402904169955617680686939217306230732743306013312855692685442723231659949822010462888578091073832552856131420378840703853686445535243055462767679945780563431553986820134725467051353840270015201262955847832589866641019681603443428133988436124616996587707815120612289505262704079368249460266202193236033229868605928301695919196550368380173234791606196779226828588035294101504,
5463187766026142440871360699647514919482591410955280985944587671394040942827310516455826544244573784052732297694491258408596828995405016692954095839107452282172181562507182860294666545872403273480693604003667283367834243413914362985167112100778433332554856637698304101471386192645566063298486089119645243350110276169008545768732477859423317987563550805958943184250569246436578939959800275144202022095309661818530513934787009478896742440108980589406520882719206007706689864964304646036101309828756534192126974563045512345480150826844110046993443498659901880251908091868831332407747917677250604900383610173710032872789200024177058385447227384292618267610540401400871990978691542684500421337153536,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323935287680272866522623432439815173875248552274808213869893495377976243412736094527971736196336310859346758157758279976862928573395524323400633942097371485337708555364454035022341816613407081702610366905204720896674540046972540173716940815967832290850238177360461889109545030768540390118026841846095013007731070770277146295748427964883704829757765261467506857579124883913963336830567150016109060394125544409094443399841258029532356489159037769748023507622343839468,
3742053650892133432367999773538322459225928823527575869347258443714776254479140165467924450143929014376701328043796892084250680644651644268919891406030558009514559848402392186697349032657288467726728117428485865736692545611669179323917560467904459270003565249200768855069969069462910188335948939853235385655600614050799627402904169955617680686939217306230732743306013312855692685442723231659949822010462888578091073832552856131420378840703853686445535243055462767679945780563431553986820134725467051353840270015201262955847832589866641019681571016376279703475133297517542073557917754709550486937454822846451632280550418910946262563991699255138480187856382366661603621981981643212128456085078016,
194064761537588616893622436057812819407110752139587076392381504753256369085797110791359801103580809743810966337141384150771447505514351798930535909380147642400556872002606238193783160703949805603157874899214558593861605856727007232]
private def monoT5 : List Nat := [
78193600856611383854492188339534043476608388151367196195518349221747619125282338196360437781489696112029478013935460215554513522707829454092887621012817146759538726386998630171770641125508667595759495316444406508189782757485559241721417537154849764743894674418923109095798852183414075665780864127627457157462210538309854170319080024365284164695344442417574996692083101004318980243301490944744727467950275821214226830928820236054640685745125593471342964305597651652218112587963939794879077928749125913458236331375289021017338474238951383008959639511206930183673586614249881795221754795326846215475352170282909170037089613727345403012608977707987142897936323476465037512845693171970772219252243685954600463645151797171393009747880832427945104683599359147488874844929411712890823949023632438045195159123676712635981239186476979370954156163299999476964467926464602535470587132495153942762033528511628063938079740436055843356135843322770192590898290879685195986699118459934022301735226048935307273857119139489648623246542372472215039106173571866301705545985184636645602562701254377474,
116475046130689346765774506933862161499440057660998790059246301684182793426017790121137073019070546096980629113752949535784970705509319915261014977895588607220175515323574625015062434503546585196743151245406142622231999991456038317503278194160115809836809128697782389995178015992633132782215656313318364267280587829392402001511667540333258051602396967381001666819355560731420988737372413920995194128539358833192865255430033982095442097285645518143741551616703970476723624886592933872568203623559171567182288684549393642348401080466323829309728131816880639961314477944340775462709227994759271990151596139968767736751475105166835479512052658815642730056302472947837732812398854578441212431661752649803534413012390551987613800904557326061961248315876214939755323501785657866998266113264212824763144355701258243982774365526381314265527625187565586203169954089441411560663785508102558573621226999145401469351070296802383130917485681499125063222786358421588668693546978963842141285938375135016000909756611373413035772414944236677247472928398037815688558030819141940777444860993047889293,
89061936793373707233203042948964240376144971981370648268755387995654516549215051017966884359137760870509378106755570013488234631645824229974485114467279645513625541373984154980363342701005835485427841255921817796797167349617502078477174330818986432303546994524892614486723420618297955620988764627018600380336884804768518894771041633615651257839537514753800015448131286253694790001908148864527506976900182966439335944656651779561310868954121973967275531938575299150909857622161168781703469904298095661411070845793495211883277909659652192192095725557624124344724863179261086731552654236461555286613743610117246255717655371296254252723103232845523903196250237268876036818668154225565146860863681752978473886431447577725273414379485065825335327153795469438185684125089241781340158121054387395822349244008660437223640081125267736833631534280270525477016130290742467432147516453734432250111699704566127031351013914920206082089905266974318981631687261548640441596295284399500847945714106780732949267333239695645068323940693356644952749357575673359334948759719674807886221379952834199683,
78828183969384336878455498846816061410069945031643087216848218059401659555508038991753464513612499760063816024623643269233777007900505345536519328739000332005312326880077659576483855276231984585332303680194446519617224126054418670695395910427952124083748917584862505221361697843902411536864455048446379149535054978187239258865031719270020608074775200742598684375908341280065873100091452775099539280550528813216874909136443333853329873920463206015070494802859291263058916185353335835155382132487485066919321629794350772443113296117892711553620125813366836691586802416688449382913276117396458469725820633581840085356043796488198705159711214732970731389248050289032532341037138091403319796157225618461434503171194127660846360511453679880444369783991457915061938704344537335915407601087295358001871403268210364003195342541676940198858866754316972193310530311710971397568931860726189397836941762537306604191196459802094159667765546400083449039589837121387121529751599963971838211579437905423395613333783311248872994248718758448880224798599895812231390376649095965699117994440041152712,
77894584799493678987744183293484471993277988106137612833025494105796729055700885079985163072516047108242896045398133766100667668209327828595540832693634066176250219067522650136594171939862190051007557277480496149836086414822645427892084835803999217838237587613641442315410077310847252756108106604321448376180182531108913344331317831575768649393419657714365170841381461189998781419989638530042165097118842683438537007864724100089195726847093307554840413110659527746064024910495473928287970487891213030903086068041664676848394100626259662155662274308963473704202383230291231429207136467872686440246300620343167082480930073902208021652081160349956171572375365691404718140321447667526443608121392307871390280140617619522353287166948420924359093551311763272600922931280656169616289381670118433651846597219350773800491850803196334756120548916951754364303424192008946774672468943467429100666257554368894579480971406618488086438581642697987315142276173117650873937621548173824344868568589480970632839732423522092722622649339337269398417950556818141608561943492812700131216007317400946997,
91263927806474110042508292664150399076244931124958543465981597902343157035375405203484695523303220108668129931651961090729681456052287950649136487054301640700049237440533946203617822942335683606556152239656913033782519719770968604122344248200749725222251971461420218872885825810137804717037964696072005896155826380713218294892360850256459715690580036673255723652258153825406702806826967846003177428691264727086592723787509688750489232030767891131933317324078422010795081373463188111267997736851196758940176633309516315332513327809048714636967284699387797828471276667421630413904758546951161734862029946000961206557848612766898502759976786320454301050157903414540780677820794780845224131843702628087082213321963658233869600716115184430947599955209310607650087617633025339186186495949929834072735689500334117363463276225070625244516927183052214476998357931379857253498443157380224825405657660047935031880883381770143530248727610524349712956091404589527803288240799234067182758657444199542373120411038643737738778022435029015568773969740408731453562012231044247927935640488845738274,
91277489568276375164346713568749827535434579453114426190442131297373295605187128961849560102177891507911132035383980208844498488819554389150084319866504422162145433704901408606125634634310793661997565992408602672938529508259103657200383600196848754858992538995850407163911844356015383546017397296527840317276279584340676068068194778859981759245139365824421614587239438564226776575854329999349218861948004534609799448548909127650013705308750773571005439223989886686911852241712178284858221735894286483340272163896255150819889205268046958281035005865795063193805831393697266270138783570043387442692238067613730960209609285813717479051225338775211704632151285658548807165855427954337026555337677096013763827277972652061944505494448903155428629327471566012860728063079424889840413229159290329832141029103177442116736964085733292218084720754018941673926409101734723518844277575063145076059133468215848792051059453442438101878499298497655526473226430249042023188592225277396418286440327943252210122630552662354358726557297629621364806203867492687624846521135578387755311900807667911418,
46338814621243762551666093647959407400560499692710293301923522756605517034882343924538193600664245433646957620159243164719668517664571482315842940751005448707790330376125279661815018248238147532816987414293542991548987234136347425504888644683894102119383020126117533833349135165153714037110035198361653378581741272100621384449394449068701047785165772732317006617640278763408027503828244111521487711309065254490003394977822017961997599384239432959675977229949205281024534529177688992039838556474446852147740849279859611532207815115211811251967910176370238135926481962366292328898681505372202140453075242664909412962700314003682942484738022203516176194843436925333]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem monoUnsat5 : ¬ FormulaSat (monoFormula 5) :=
  checkW_sound (monoFormula 5) monoK5 14 monoT5 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem mono_unsat {d : ℕ} (hd : d < 6) : ¬ FormulaSat (monoFormula d) := by
  have casesD : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases casesD with rfl | rfl | rfl | rfl | rfl | rfl
  · exact monoUnsat0
  · exact monoUnsat1
  · exact monoUnsat2
  · exact monoUnsat3
  · exact monoUnsat4
  · exact monoUnsat5

end PackedReplay
end MonoWorker

open MonoWorker in
private theorem mono_table_eq : ∀ r : Fin 64, PositiveRow r = monoTable r := by
  decide +kernel

open MonoWorker in
private theorem mono_direction_witness {M : Model} (hv : ValidPositive M) (hn : NF 6 6 M)
    (hno : ∀ j < 6, M.op j ≠ 3) (hpad : ∀ j < 6, ¬M.pad 6 j)
    {d : ℕ} (hd : d < 6) (hcount : ∀ w, w ≠ d → (references M 6).count w ≤ 1)
    (j : ℕ) (hj : j < 6) (x y : ℕ) (hxy : x < y) (hyl : y < 6)
    (h1 : M.s1 j = x) (h2 : M.s2 j = y) (hp : x = d ∨ y = d)
    (p : ℕ) (hpl : p < 2) (hW : monoWitness d (monoOther d x y) p = true) : M.op j ≠ p := by
  let z := monoOther d x y
  have hzl : z < 6 := by unfold z monoOther; split <;> omega
  have hzd : z ≠ d := by unfold z monoOther; split <;> omega
  have hs : (M.s1 j = d ∧ M.s2 j = z) ∨ (M.s1 j = z ∧ M.s2 j = d) := by
    rw [h1, h2]
    by_cases e : y = d <;> simp_all [z, monoOther]
  obtain ⟨r, hrD, _, hsep⟩ := of_decide_eq_true hW
  set t := r.val ||| (1 <<< z) with ht
  have htlim : t < 64 := by
    apply Nat.or_lt_two_pow (n := 6) r.isLt
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) hzl
  have same (k : ℕ) (hk : k ≠ z) : r.val.testBit k = t.testBit k := by
    rw [ht, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hk, Ne.symm hk]
  have matchR : PositiveRow r = monoTable r := mono_table_eq r
  have matchT : PositiveRow t = monoTable t := mono_table_eq ⟨t, htlim⟩
  have hdiff : PositiveRow r ≠ PositiveRow t := by
    rw [matchR, matchT]
    exact hsep
  have hforce := mono_direction hv hn hno hpad hcount hd hj hzl hzd (p == 1)
    hs ⟨r, t, fun k _ hk => same k hk, hrD, hdiff⟩
  rw [hforce]
  interval_cases p <;> decide

open MonoWorker in
private theorem positive_no_model : ¬ ∃ M, ValidPositive M ∧ ∀ j < 6, M.op j ≠ 3 := by
  intro h
  obtain ⟨M, hvm, hn, hno⟩ := exists_nf_no_not h
  obtain ⟨hpad, hcover, d, hd, hcount⟩ := mono_fanout hvm hn hno
  apply mono_unsat hd
  refine mono_sat hvm hn (fun _ _ => trivial) ?_ hpad hno ?_ ?_
    (fun j hj => mono_pair_contains hvm hn hno hpad hcount hj)
    (mono_direction_witness hvm hn hno hpad hd hcount)
  · intro r hr
    have h : r < 64 := by
      simp only [monoRows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact mono_table_eq ⟨r, h⟩
  · intro w hw
    have h := hcover w (by omega)
    obtain ⟨j, hj, hsrc⟩ := List.mem_flatMap.mp h
    have hj' := List.mem_range.mp hj
    simp [sources, hpad j hj', hno j hj'] at hsrc
    rcases hsrc with e | e
    · exact ⟨j, hj', 1, Or.inl rfl, by simpa [Model.src] using e.symm⟩
    · exact ⟨j, hj', 2, Or.inr rfl, by simpa [Model.src] using e.symm⟩
  · intro k hk hkd j hj i hi e f he hf hneq hval hval'
    have hmem (J : ℕ) (hJ : J < 6) (E : ℕ) (hE : E = 1 ∨ E = 2)
        (heq : M.src E J = k) : k ∈ sources M J := by
      rcases hE with rfl | rfl <;> simp_all [sources, Model.src]
    by_cases hji : j = i
    · subst i
      have hs : M.s1 j < M.s2 j := (hn.ord j hj (hpad j hj)).resolve_right (fun h => hno j hj h.1)
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp [Model.src] at hval hval' <;>
        first | exact hneq rfl | omega
    · have hmore := mono_count_two hj hi hji (hmem j hj e he hval) (hmem i hi f hf hval')
      have hless := hcount k hkd
      omega

private theorem projected_lb (t : ℕ) (h : HasCircuitSize 6 projected t) : 8 ≤ t := by
  by_contra ht
  obtain ⟨C, hC, hsize, hev⟩ := h
  have hsz : C.gates.length ≤ 7 := by
    change C.gates.length ≤ t at hsize
    omega
  have hv := valid_ofCirc 6 7 (rowFun 6 projected) (fun _ => True) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hv', hnf⟩ := exists_nf ⟨_, hv⟩
  exact positive_no_model (polarity_cut hv' hnf (not_two_negations hv' hnf))

private theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 9 ≤ t := by
  obtain ⟨s, hs, hproj⟩ := transfer t h
  have := projected_lb s hproj
  omega

end PEqualNP.Outside.V_meta_94364__k9

open PEqualNP.Outside.V_meta_94364__k9 in
theorem PEqualNP.Outside.V_meta_94364__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096339484797855795957261814300891135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096339484797855795957261814300891135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨upper, lower⟩
