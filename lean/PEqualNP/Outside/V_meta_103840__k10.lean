import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_103840__k10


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
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''


def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def rows_I : List ℕ := [12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 49, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 65, 66, 66, 67, 67, 69, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 80, 84, 84, 88, 88, 88, 92, 92, 92, 96, 96, 97, 97, 97, 97, 100, 100, 100, 112, 112, 112, 116, 116, 116, 44, 45, 46, 47, 81, 82, 83, 85, 86, 87, 89, 90, 91, 60, 61, 93, 62, 94, 63, 95, 98, 99, 44, 45, 101, 46, 102, 47, 103, 44, 104, 45, 105, 46, 106, 47, 107, 113, 114, 115, 60, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 81, 82, 98, 83, 99, 85, 101, 86, 102, 87, 103, 104, 89, 105, 90, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 81, 82, 85, 86, 89, 90, 120, 93, 94, 124, 98, 104, 99, 101, 105, 113, 101, 102, 108, 113, 114, 120, 117, 118, 124]
def xs_I : List ℕ := [0x93e12b9b3679cccd733359adb400f000cd9b3ce666b999acd6da, 0x1242a55e3c79ef0f1bc3c7e36d8000000f1e3cf7878de1e3f1b6c, 0x38e4719fc07e055fe157f9fc71fc7038cfe03f0007f001fcfe38f, 0x24897e1fff800ff563fd59ff81e0003f0fffc007f801fe00ffc0f, 0x3f107fea952abffffc0001fffe1f803ff0000007fffe0000ffff0, 0x3fffc8156ad54ffffffffeac01ffffc000000007ffffffff00000, 0x3ffffffffffffaaa9eaaa753fe1ffffffffffff80000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x6
  | 4 => 0x2a
  | 5 => 0x120
  | 6 => 0x642
  | 7 => 0x4a1
  | 8 => 0x46
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xfd85b599ee56f7a4c9b29baf8a2ac8c44e2780cb2becb183
  | 4 => 0xfd363607f84e3be8f3de5e42f3ad9fa0e979240ee202451dd97f1e6dd8b3fcecd6611b10d33be239cd64074cc5b80af1bb523017b18b2eb2ac7440a0a3c81ad289303ee184c345f8823013758031391d7f72d0537c42732b6c7f1f4f6aacab0e6030fbd25f80fbd95c11e5b45a923f725146798a45394abc42dc57e442218dc540e573d63f2e052f3a8d49f535d75308321278481cf335e710f933fc0fd7a9000e42016e0be778d8
  | 5 => 0xfe18d107fdfbaca6fde43eadfd4f8223fceca26cfcbcd41df91076abf8aa92ecf7fa36c3f6fb9b7ff6e3cd32f6ce4b8ef47b3096f432ac5df365f3d3f10315d5f00e6e0cefc6fbe6edf49bb2ed744f93ed2f4474ec502043eb741af4ea1c0f05e6af6097e53da573e4d21c37e40f5b8be2d52809e0d785aadfc40721de4255f3de02a62ddd818c5bdcde332adc9b7615dc37233cdbcec10eda0959b3d9ccca21d8c09f38d854a2f5d83bb485d69520a1d610de91d60b6081d566912dd4b99dc1d3e43458d2026dd0d1bbf05ad13a084bd0ff7931d0f90c3dd0776ba2d03128f6cfb1f650ceb64efdce5e8ba6cd9dacb5cd64074ccc354543cc090bb7cc067f62cb3ae5f4c9e052e8c9a2d47bc98aeb7bc9464ecbc878c577c6a7b5dcc445d4f0c3ceb1c0c34451b1c190b75bc157b170bfcbd990bf0e14fcbd40fc73baa363e2b8f7a2edb73b9930b57074b4b4d1e491b3fc30c4b3844ad5b30e3645b2dd28bdb2397272b0f2d8f6b0bc745bb009221bafedc003af12ca3bac80e2ecac6df491ac23bc5ea9f1d195a93f93cea8483800a800fba8a7cba51ba72fc3fda6c891bea6b1e61aa58f9281a4b94ff1a4a4e6e0a419772ca36f57aaa1bc61a1a101004d9c9a99749857327395a391d39444cd0e93834c6c9335a56c916f9d0890cc4b619097cdaa906dd20f9060e1198ffea32a8f9c83af8f12aa308f00b26e8de830598d1bc6228c2fd3c08baa05d48b02787b8aba09b18a9764828a5253328871b1c186ce79f98699302c862d0db085aea08c8554955884091fae82d586bf829a3fb0823b87fc801cd1aa7e5275607e20296c7e12cb2b7ddcf2427c5cea277c458f617bc5d37679fd8146793a866678ddd5cd77d6981c77ccba3a776d4a9c7723b15374b2d425736daa9b70fa403170977667707954b76fd004f96fa4d1306f18802d6ee5a48a6e5cfe626e43ff156dc845be6cf0bb9c6cec04a16bc895e06a917c0b6882b6b56877006c673bae76661a0d94635dc7d062c0f622625b3e9561b0279f6193d4e85fee54725e483c315b92c0f359d22a155997b58f585e81605726d1b2562ab44755950c23554f795d54a42f535458f234540560a6531724a452199441519d538b500902ce4d7c95434d6153674ca9e9d94c420bc24b162c58496c8858494ad166488375ff47f2ac4847a8aaa24759fdbc474d837a45ebf29d4481d311446f7cc9421af55d41defb0640fa1ce740ac48554014b0933d716c713ce695fd3cc5de543a3b013738dabb9f3891c21136bd6dd8368f213f3128f6503124760d31119b8a30132dd52e3af51c2c8f92a32c1a48272bd1b83a2a23fafe290967052705b75f266ec832258c438324ea4f3d245841542439f31423fe920523c9468223c3fb2b21adf038219cb72120024f761fa42bbe1e1b774b1df7f27f1cdf74941cc4725c1c6dfc271c5e041b1bac7a531b79e8831af9f51a1a7b2bae17febec817810bf6155ac31514f6485f140d2c7611dba9b8119738410d8817840d0364f30bc1ba4b0b011c760984b1b906491604060c867205675f94053ffad2052f81b604e762d5045b49fd03d37189039f7d6301dfc81801563f8e013167a00023f0a9
  | 6 => 0xffc45f1dffb98384ffaafb10ffa9db2eff5d694aff532c5eff29121bff101695fee79952fddb4267fdc11e70fda2d1c5fd76c168fd470f63fd44e2e5fd1e4724fd0a7fd1fcfad043fc993d2afc5fbfb4fc3aa779fc1cb1defbec653bfbe4ac03fbc16c82fbbfb8effb32e3bffac0abd3fabc3246faa8cd38fa7ec199fa37d77df9e193bbf9d2d651f9cb7edbf9becbb8f9a1dd82f9898a4ef9892bd7f97c729ef957b149f9491631f9482b39f919ce93f8e359def8df01a2f8b0b4ccf8aa1feff8a446ddf86376a4f8459a95f8293826f815ecc8f7fdc70ef7b33d2cf7acfa60f7671927f721ea08f6e54224f6d63edbf6c69b82f6a6c8d7f676c455f65c554df5c679aaf5b0725af5ada9f0f5418b31f5183176f4f9a60af4eb2f5df48b02d0f466ef96f45a4379f44dbedef44afa00f447a993f42a31aaf3f7727af3527c2df325953df31a9674f2a5f381f2816aeff23a5b88f1f0003cf1e97b4ef1aa700cf18fa141f16c955df15967eef13cd4adf04fc978f036d293f0307b6ef0296c38f01b1664f0193c1aefd2f0fcefce706fefbece1aef51641fef423f6cef1e2919eef32771eee92e41ee789ba4ee718aa9edec6296eddebc45edcf0522ed53653becc5082becbf7ec8ecb9e0bdecb00347eca54d3bec7ec26fec313541ebe15f2ceb98443feb6a037beb671cadeb167181eb031d53eac8881eea971ea7ea895611ea7e5160ea6e2536ea5c676eea34a1abea24dd4eea0cb062e9eeada7e9b67e18e98c6e2fe980fd0be978cb76e9673049e9500b86e93c5d66e9320b47e90d37d8e8f887bce8e910c9e8bbfbabe8b20685e89ce3fde889deefe8784036e8663571e857bc95e82bfbc2e8131de0e7f37443e7f17763e7ea3227e7e08b64e7ab8face78c8b40e70c6770e6cdda88e6bbc43ce6adf99ce6a87767e64bf960e627b69be627b273e5eeb731e5d51b9ce5600df6e55cd99fe54e625de54640cce521c543e4de02cee4d40251e4c97272e4b0eabee4a452c4e4956720e46e4671e4656d57e4231c7fe41d9a4ae3f904a2e394e849e384c1fae374c43fe31f76fce2e70290e2e1805be2bead1ee29bab58e274c9aee26ce4e9e1a6ee16e19fe5c3e124415fe11f5c3fe119d3a9e115dc66e0d785aae0aca3c0e039a759e022b290e003c3c2dfe66f88df935c52dedc4ce4dec5263ade83927cde5cde06de4a3326de492c91dd558574dd53d146dcdee548dccd3000dcb7f028dcab09dedc9a55e6dc746e13dc516fc7dbf70bf3dbd8576ddbc7fabbdb911309db8e23f8db776b91db574e29dafe9496dad9dc21da95e6fada5aeb5bda2db2ceda2d130bda1b343ada089016d9e9231fd9bcd6d4d9599be4d95259fad91de495d8f0f91cd8ca3ce6d8c09f38d8a78479d7e05820d7dfab63d790571dd7844da7d74991cfd73f876fd6e78d13d6c64be8d6c20085d660629dd6334a71d6315b86d608d28ad5cc66dad56e4850d55d64d8d53cead4d4c00773d4a8040dd498543dd481e10cd42a7d23d42928e1d3e89ec0d37df56dd346d7cbd34189bdd2d287bbd2cf8278d2c0dc65d2be5303d287fcc1d27b4a63d2635ffcd2364c33d224013bd2056fced2026dd0d1f5bea5d1e4f2d8d1d6f075d1bc6759d1966dccd1936889d15cf869d14be2d2d1327d42d0f37270d06a4444cfbe989ccfb9cbc9cf6856e1cf4d5baccf3179c4cf09f21ccefd050ecef75f1fced75e9fced6eaa6ceae6134ce93f722ce820a96ce785cb8ce757c90ce28293ece17a511ce146c1bcdf6bbe1cdb6f8d1cdacb204cd8a8ae4cd3cb652cd1e50f0ccfee7abccfd124accdbbb92cca4f5f9cc8b9c09cc811cc8cc53e104cc4c8182cc4b8f6bcc0a4277cbfee0d3cbfc2489cb871952cb106793cae6f372cabfa0cfcaad165fca9b557aca4deb42ca4b3c27ca4a03ccc9e036ecc9839672c9626960c96224e5c95d74f7c9100cd8c90dfd02c8e5de56c8d28f93c84a6558c7ffbb6ec7f9d0d4c7f705a1c7dccfb0c777c062c75559cfc74d832cc73f99e1c712bfe1c6dada28c6aa53f6c69417a4c5fee30fc5876926c57e5557c53481cdc511e4c7c4e43bd3c4e2a744c4a19939c4816389c4064b99c3ece32bc3a6380fc353f738c34a97b4c34215e4c278e7d7c2603062c25be8ecc247d6a3c1f72b77c1ef0497c1e456d5c1e31d32c1d7ebc1c10541c8c0ed6a58c0cf6cb8c086fd8bc03d75ddc00553d0bfeda527bfe0877dbfa3fce7bf6c1ecebf5e90e5bf330be8bedcc5a1bed240e2beb1f030be9ef653be8c49a2be571464be4c0980be280b57bdfaaa25bdd692e6bdc7d1e9bdb75402bdb298c0bd98e7f3bd87cd78bd4cd953bd3e281ebd344a78bd1883e2bcfb1906bcb796f1bc82e0b3bc79cc70bbc482a6bbbebcc4bb8ccd77bb85cec8bb3f2379baa5aae6baa3425bba703be9ba44853bb9e25e26b9d8966cb9bed926b9b3e2cdb9b3a844b98816a5b959d205b91d1d53b8e018bab87c4a43b818653eb7fd8b9ab7c0d7e3b791729db781b350b6e854eeb6e3154db6dc4b4fb6c1021cb6863464b6841554b6821a72b5fbedc0b5dc96ebb5c6bbc0b5a5e030b5a51c21b580fa26b57fda86b55c153fb53ac55eb52c33bfb4f6df3ab4c881ecb4ad52b8b4a67f1cb49545eeb48ecafeb4297573b42864b8b41cadb9b40325f9b40201e6b3f93837b3a36f90b3844ad5b375bd76b35ef7f5b354ab9eb31082b0b2cee145b2b32a00b29de7b2b278fe65b27715b4b2505fe0b2165fd6b20a68d1b206a810b1e90160b1e2fb64b1cdbb8cb18a3977b185ddddb17e85a7b0e8e06eb0ca6111b0ac2e98b09d2bc4b099d863b08092a5b0284ce3afc62f61af883e6faf846688af42de6faf36382aaf1dcf75aef2b615aeec32f4aedc2001ae9024ccae651d2cae06c480ada8282dad872c4ead6f7f75ad186561acf576c7ace2b152acac3fbbac8cfc81ac80e2ecac7f4955ac45beffac4209b1ac3a4d5aac07a0b7abe76ba0abdc174cab904115ab762e01ab6f411eab4a2f14aa8d8844aa1911bcaa0c2fa9a9524365a93e72f4a918aacfa91809c2a9170629a8fe6a24a8fd2e88a8ec563ca8d245a5a8c37ea3a8bf3a66a813a8c5a7c8b26ea7b84b6ca7ac86f9a7994385a748c72aa748293da7251bfba65bad6aa647c48ca63dfadaa608eb5ba5ce07dba5c3b579a5518846a54ee753a4c62c5ba4bd4c20a4aad2efa4aa12e4a4632710a4408638a4156e57a3ecb60aa3d45f77a3c4a470a3813231a35d23fea30f7438a2f521e7a2b052d0a2a4d25fa22f9a22a212ddaea211ffe6a1ddffe5a1bac15da1a1676da15a9ed5a148b6a2a12153d8a114ac37a111efeda0da819fa09ad35ea07ae574a0645068a0614fd3a04b12c0a03bb2f29ff4d6d29fe725c59f9b6e139f59af919f56663e9f3a49ab9ee606629e50ebf29e40b0859dd72f819dccb1009dc2ef909dbe48939db7bfb09da6e47a9d805fe69d6030bc9d4426c99d23c8be9d16a1109cd6880c9cbd838c9caf08e39c5565459c302f469bef36509bd8532b9bd07b7f9bceadad9b6eb52e9b67f3049b6033459b144dcc9af97b309af8a37f9aceda599a4618a89a319c5a9a0cae8a99d0160099adc579998772759939d48198e03c2598c510cb9873a8f6986a89e89843fd3c97f6c4c597a2fa1397086f869707e34d9704e5bd96392b8b961b592895e5dfd295df7ad69541bd669535e1b09521181694b9c84b93c531b1939ac5a3939050089383d5c6931ec2ca92ec5e4a92e69bb192d9840192d93de392b6e04992a18af8927e1def927676a4924d798692235a3a922244e991feaf1191f7cd9191e6e720918f97d491864989917ac65a91795c7b9177496191610fa9915705f79105fb6e90c3181c90bcbc8a90a5cf15907374c4904ea6e49033503e90129cb28ff572ec8fb90dbf8f7ebd5e8f758baa8f6f58188f69d7da8f5019268f1fa4a58f128cf58f00b26e8efb6c6c8eee7f5e8e8571728e69ecc28e403a468de6ad8b8db2656f8db181948da873218d9044868d4957838d485a598d2e30a28d02b76c8cae04c48ca0c94e8c6e16318c66231a8c657fe88c5cb5d98c5c9bad8c506f5f8c0b93988bf3da4d8bf216b38b8eaa108b8e0cae8ae364218ae0c8fa8ab049238a9764828a95a5ea8a68129189d3f93e89c7697f89c3874989aaa395899cda9f898011a7896989e889539f35891c903788fc30a088b93af4887b3a7c8801b5a287d91ccf86e9bc5786a2fc9e868e66c28677d20e8671538385feabd285fe896b85a5caa6852fae53852c80d084c42e1084b44370849d8c66848aa4c5847abbfb847382e483c36b4883a5f0308385079983743b348369c1c58340960482ef73ec82e0784482c94ea482ba2ceb82792faa824a89ca81b6846681aff6a381a31e52811d6c1b8108a10f80fd370480ac8bd880a60c79807d7505806ce0017ffe2fe17fa613907fa2cab97f9f8d6b7f7a40e97f0114e47efffe6a7efe30087efd42207ed076a37ec7e4cb7eab73c07e680ec97e3b14317e2981207dea6b0b7dc216197db7edc47d8fd9237d8ce85a7d8207f77d5dba327d5ac8597d41aa037d3938b17d20bed07d18beb97d0fdfc57cfe5a0d7cd56b3f7caf0ee97c458f617c305c4a7c2096a37bed7d177bb037147b8820487b7eae047b7e6b4c7b5d8ff07b4b82ef7ae47cb47a8b30a67a7061407a6e0cd37a52b4a679b047fc797986557919c00b78d0549c78cbb1dd78c1dafd78c15876782eefac7822379d779e3b7b772526b47715b22276ec68bf76c494c276ac7d07765bc04576516cae764d4a39760c30e1760b01aa75b09ec275771b377523a5fd75135e5e7508726a74ff91c574f47dc674eb355b74db093b74b4daa07480edda745b4091740b1ebb7406ab5b73f826bf73e1a0c073df46e873d7446f73c2b7b373b7b7457335edcf732f97e8732a4a8e731f5cfd72ca8cdb72ca235872bdb8c072a64a1672a51a7e729bd7227293de12726319cc7260583e720495dc71c8064a71c4d44771a0ad3871243e4f70e400d270d7b07d709cea117099b2de704bd4447042d8d47040a2c770245f13700bebfe6ff105b26fe31fc46f6653b16f65960b6f6013d66f585f156ef095e26eb68d636e4cc6ae6e39f9176e09a7c46dd8a1f36d8204dc6d3118a26c9b163f6c70c3a56c611dd06c60950c6c23ea2c6c116d8f6bdf70816bd1ffbe6baa6e206b935d966b7c20e56b34a9b66b33ac8c6b2c661d6b28e9146af13d186a6b30696a17fb6369b72c836979fc4369655ac568c2f7bb68b4f8f36880f81d682b041e67cf2b6867cc668a679aed6e6793e95367882cd26778df0467147a75670a74476699c7b566955c45668e26da668aa30266872391665645a06654fb0b65fcc42065fa5b2665702394656f8c976536bee5651cb0b6648bfb016466ac5364351114643301fa640eea9863f866dd63e9fe0563baef4b639aa8a46360346c6317e65962e4516762e0a7d562d8093562d2d0a962c40c2e62c0f62262a1265b629b14db6253f02e62498096622ffdbe620f68f061dc10a361c182f061a14d766191426361784be46173165a616d89c06159e4656150883a613c48e861272ff360dac61f60d4d1c560a823756055cab860316fd16014aff15fdb211f5fa5dd6d5f92bead5f7aaa6f5f39daf95f19b0c95ee889375ec2037d5ec06ef95eb1bd8f5e8403495e68a9ea5e6595205e4fa7075e49f4a85e1c8fd65e1501475e11fc045dcd8a8d5dca764d5d37eaa25d20ac405cfacd225caefddc5c5696f75bc9ede95bc386c55b993ac55b7e366e5b72e3ed5b2788245a55412d594c27565948e2235939b73f592f333958eb1d1158cd4c6458b68b1b58b61fb5589a80f758695ebd5862373f57e951c557e2574357b266bf578efb0e577a712c572ba9da56dee9d756a0e3865686cd86566d7396561d17e255e0b86055ddfc1655d75a2255a6b0b7557655775522336654f313e7549b40335471e0925470965c53f7831453f7267153f653dd53b078a1539bf0f55390c47c53626d6a533f6f8952d99eca52d09cbc5297d35b529262f45271b8b7522c3ce5520d3652520b0ee051fb5bd551d5c9f3519ead7b517576a150d6f1fe50919c495068a36350395cb2501bc2704fb0267a4fa173644f6f43864f5afc6f4f4548c14e8cfb6c4e87eb054e5402744e4468f04df641234de17d414dae7f954d6418804d50e83e4d4b66094d1ce9ff4cdb086e4c5dd47e4c27b48c4c1524e24bfd97bc4bfd0de84bfc44904bba9ef44b7f86fe4b6b64064b2e0ff04aef09b14ac0f3f94abb63f14a4d74974a436d0f4a37180749cb6cce49b2c81049983b114985d474491fd29c4901742e48f5124c48b0a0d5488375ff487ae0d847b86a7347a3f789476ef34a47655c324707eaa54706fc3246f091cf4698022146886cbc465ba3fd4633461b4613a2b045d3089645c8c5bb45b2b575457f7c9d457f3b8645566e2b4529492445281a94451b2d8644deb01a44b3e9cc44b21f9a448519e8447c1f1543d5214943844a4e435adeca4349e0a443400526431b321342e1e16e42b2e64e42ad812d4294b0f242893c984278cba942785a4f4248115d420b88f541ff8da141fa3ccb41a543f9419760d24135a82f40da5fe640be22dc40b182e740a5d88d4079e86f3ff341503f804d5d3f61b2133f5e6ddf3f4536983f3bb1c33eea30033ea28c7b3e75f8033e3d89d53e233dbe3e1afb703dcd40623d85471d3d4ce25d3d3d04353d1268fc3cb48c1a3cabc12c3c7ce5633c6f557c3c1d0b873c00537a3bfd4e373bf7bd1c3bbae5353bb9122a3bb5c8803b6ac66f3b59eab53ae3e6453ae3062d3acab7fb3a8557fb3a5c46b23a2aee0339f8908b39cc273d39a1c24c39709e74395232b43948cd5e39314f3f3908b25b38ffc62038ffc1e13871fc593865ff1b3865a85d381553ef37edd49937c26ab737377989370b92d036e27dd136d18e1136a6f47b35d001d035c9432d35754c173553ec56353182393510357f34aa721a346f53ca346b999434077a1833f7e27e33e9108c33c6e25e33bb759533704ffe334f63d533341af23308a95432d588a132b096f43285586231eccaf931e278a431dce53c31c1c721317b1b123173f7c431493e733104be6330ebe54d30c7ab3230bac89f309401d23083258e3074695d306580e9306423683052f2f23037f0ba30299c192fffc5ac2f3731972f02b9a82eaf38d12de12f092dd3637c2db33d7e2d06e1b72d0104b92c9e89dd2c53501b2c4344112c1abc762bf4f93d2bdda3c52bc408a82bb8d9d72b9708d02b772d352b4bdf242b2370062b0ea6882b031fda2aa75b8b2a7f5c6c2a7caaeb2a55c2fc2a43276029d8a85629c23a1a295c8f5a292b5efa2902af2f28ce417328c9af5d28a225a02896824a287d03582832240b28251885281c7e6e2812d92427f4b4722798ffad27962f81278371cb2780ea652740614027112739270e92f726f72a0026e0647f26c32b402690e070268b42052669d4ba2647bff02622bb9525ee4a4925a8b70925a666e72587e78a2573fc93254f281625310496250ba6012483b5da247206d6245e86f024218d8e241b44ed24129ce823ba0ec2239e07a8238676c82382998c234af6a623479beb22c44af922be9197229d71cd228d86e522364e32221e2589221cac7f21e488c621b2fd40218a096c2142cb362121f46220d7692c20d1f01620a2aaaf209fe44d20999dc52076e3512067b4d52046637a2013df0f1f78e14a1f5d83d61f352ea11ee1a71b1ecd0a2b1ec9b6221ec5b2191e7e74ee1df959d51dc035351dbbf09d1d35cb821cabd11e1c7fd6ae1c677b471c5ff57c1beb84d01be848a11be0869e1bab8aa61b9e38201b9120701b37ec781b3519a01b0d08061ade911f1a3de5f81a30f8ea1a2974261a21608019e4ffb319d3ff0619c7eafe19b65ea0196f16f11920ad89190324f318eaecad18e9cb0318db2f2818bb76a918a5145818822ae91870aa2e18688f64181d411717d61499179157f517901857177f8347174610fa173ae94d16fdda1216f4048e16ed209b16d0642716ab8773169ec9d4168278e0166d599f166049e2165eede61653694b1616345815d926cc15d232b015d10c0215cf766615c13dcc15944a3815936c7015738ab2154cb3881540fc07154004b3153c2de71522d3f7151534151501cf0d14af685d14a89452149618c114935c771429ee78140a494113c98fd7139b0090138c7b22131b0c0312de082d12dbac0412a1082712410af4121db73511dba9b811d89fd911540e12113b93821132d6eb1128510410e19d4610d74a0810d2acb010823817107c2741106efa5c0fd04f8d0f5b18df0ee339430ee2f2a50e8370360e7f54050e7a10090e7609c00e52ffd20e2982b70df75afa0deb17df0de7c6980d9d802a0d8df4750d7bca7f0d63bcbe0d570a100d2b1f530d203aa90ceaa1070cbb410b0c7e84920c5b07370c2440830c215e340c04084a0c022be10bbea9cc0b78314f0afc289c0aec56ec0ae329390ad8dfa10ac420cc0a7de56c0a48b6aa0a40a9940a34c1e009e5e40c09c03d7e09a42c0a099cc5b209774ec40940312708e60ed608d7fb6a085570710841152f083e6d2b083b34d50833bd8c0818e1ca07dc0b6507b727e207970a7a0790ccce07893bb50769694b07691d620763df840763102f0749891c06fe14ed06f2b0a006e1409406b5540a06aaa8e60682f443066dcad4064d1e4d05def33905cfb79605793a1b0573f7a0054829ac052f1121052bb3730511045e04c12ae704bbffe104b3c2d60490bdef047694380403d20203d0136e033a7a4902f0c4a202d70da602a7f0f702a434040230080b0229bc1001eb594c01e24b1401de098001ca01f501ac3526018becbb018b439601842dc20171c8fb01681a1500e53e3500e46ca200d9d40c00c9c6e300bf421000af9d2c0070dfbf0055d7ea004c308900019e8a
  | 7 => 0xff660a67ff6514a0ff14dafefeb52141fea27e6dfe9503d9fe76f3e8fdf0fc9bfdbc1de1fda2d1c5fd9f308cfd8b9e40fd7b0de6fd5ecac8fd206569fd167c71fcfa8c84fcd22381fc2b4d5bfc0a26bcfb3e688afb379470fb346875fb1eca09fb01cf32facee5faface0ccdfabc3246fa748bb2fa6d22e7fa640048fa3d16ccfa32110af9bd7e9af97615e3f94bc45ef8fdbf69f8cacba2f8acb753f8a98b58f7fb5a15f7e2ae8af7b33d2cf78f22c5f7709d64f76d7169f6d817fcf656acb4f6499750f5fe9215f5f946c6f5a8928af5986de2f56c47d7f565fac4f55b4809f545f030f522a888f4f3f837f4e7cc54f4b5b773f4ae8b95f4ab8af2f4a1360cf4a070a3f44afa00f42f88c8f40a3a8bf3f7727af3a7f9f4f3988473f2d847f8f263be64f238774af19a2418f1987085f11b8c6ff10f03f4f0d2cee8f0840473f07a6c02f073be16f066f5acf03c9d5befe073cfefa85456ef51641feed9ee93ee941426ee876a12ee7f9a00ee4757b2ee2773d5ee1435f4edeea45eecf59cececbd2558ecb00347eca01f10ebff38c6ebcdafbbebb0c0d4eb98443feb7d989ceb22a9eaea98c89cea3bbe86ea188fd8e98c6e2fe9745ba9e93c98bfe91ce208e8e72420e88de195e88d7987e83841bae836817ce7fc0caee7f17763e7d92e63e7b0e169e7413dabe6ac6ed7e674c77ae65d1defe6348da4e5e90493e5858c53e534e127e52cba47e4b017d9e46dc2ffe46768dde46115d7e42b2008e3f904a2e3e9aafee3d9714ae3430980e32b5ad7e31e0e72e30a5636e2b0d940e2a2b664e270c198e2295518e1c9ff52e17a0b6ee1527b97e14d44d4e11e7808e119d3a9e0f8accde0f509b2e0933155df571766de11bc68dd961f45dd6218e1dd26023fdcc3b8b6dcb7f028dcacbb88dc69a28adc5ad303dc46c15fdbf70bf3dbe4e734dbbde3b6dbb941cbdb8b385bdb7044a5db59eeccdb5574a3db4a1cfbdab5f0f2dab30426da768c92da5ccb69da2d130bd9dec56dd9cbc7bad9535011d939a370d90a1c3cd8f0f91cd8e395e0d8bf8761d8a2ab7ed899caefd8930825d82868ffd7c4c4ebd7c10f60d77f77aed7700087d73f876fd719b66dd6f813d5d6c20085d6b61dd5d65c228bd6534e94d64e3860d5edc4f4d5b6b415d5688ca1d4c36a2fd41fd52fd3ebfa1dd3e9e448d3bbd30bd3b75fcad3b1dd95d362e7d7d34ef595d2d31e87d2c5f41fd2b3be46d2863484d25265d5d230fc8bd226cde8d1e842edd1b86bbed1af9ff0d194f812d1327d42d126d272d0ea95bcd058de23cfde795fcfbe989ccf93a001cf6d68c5cf16ca90cf0e3f18cef75f1fcec1134bcea25232ce790cedce4911dece48fc6fce1e4e51cdf68010cdecd6b2cdb09eb4cd4106d7cd3cb652cd3766aaccba55a1cc894c80cc76f489cc72bc45cc592ea2cc54bbd9cc52abbfcc3ae438cc34ccd9cc20e4dbcbe257dfcbcd6634cbc1150ecba002b0cb3ed0aacb1b8f12caeb9174cae0ef1fcade44b8cadbf17aca71667dca015f26c9f2a677c9ee4010c9ce5185c9c15656c9b901eec984c990c95d74f7c945d4c0c90bbd8bc8923796c8817a7ac860b457c85647a3c803e20bc7e68960c7dad6e5c7d1e7adc75b25f8c7249a68c6dada28c6d27653c6aa6f71c66b8858c6419db2c632d797c5f7256ec5f69d5dc5dacac5c599cfd7c51bb595c4f20405c4e43bd3c4de135bc4ba836ec497c10ac46927e4c3f25063c3a5212cc3641bdbc2d5cd08c2941beec281a91cc266cb06c253363ec23ec365c21c400cc1dea914c1d11645c17bf13fc160876fc1171c4fc0ce3462c0b74026c03a7d44c038754ec026a2d8c0159934bff4f339bfae9400bf9b6444bf92d3debf55af49bf3bc407bee71262bee0f41bbea0b1c9be9de8f5bdc7d1e9bdad9831bd6f520abd1ec271bd07f6c1bc717e42bc2757febbcbdcd2bbc5019dbb87ecb5bb603089baf53e73ba5f05f7ba4a5ea7ba46d10eba462536ba441d85ba089cf7b9e2ab14b9b18aceb976e13bb91d1d53b90bfb8db8f39c7bb8a14325b85ecdc6b7d428dab76923e6b73ab4f3b6aad994b6980eebb68fd6d2b64e4dafb58b2f36b529cd4bb521441ab517519db4f482eab4ed7a64b46faa2cb4356c8ab4231943b400cdccb36e8a96b362c239b35ef7f5b353ded4b34f2655b2553a80b236d4e4b22ad6f1b2056a2fb1f07783b1cdbb8cb18a3977b186adc8b11a62d8b112c363b0e7399eb0d3af1ab0c44938b0a3cb42b0861009b07d9770b0375040afead632afea26a1afde7efeafdb4391afcf0fbeafc62f61af882f49af7f65f9af7ca9afaf795929af42de6faf0922f5aef66b79aeeebdf4aed9657baed63980ae4a0728ae1e3aabae18ee25ae06c480acf576c7acdcd436acda904fabeccea4abdc174cabbf2a0babbbb0c8aba42425ab6919f8ab500315aadc2047aac9954eaab2d8e9aaa1e9f9aa9efc36aa83101caa78641ba9f019f5a9b3d87da985e1a9a95ff84aa9485cf2a93c3f1ba8fe6a24a8d9755ca827fbcca7ed86fea7aca889a790956ba7048373a70120f8a6fe0e51a6ebe1dda6b16d0fa6aafa4ea6647caea6533609a64e983fa649740da5c62918a56be79da5127e50a4890cb0a4632710a437cadda3c4a470a3bb2ab5a385220aa375043aa35ec7d3a2ff2edda2dd5638a2bcfcc3a212ddaea1c1a915a1bac15da1a1676da114ac37a111efeda0f82343a0ea271da0df72aca09b6fe2a0939d8ea03c0fbd9fc716c89fae0d2e9fa109d19f6721fd9f172a8a9ee49c019ed721ba9e51c8499e23c7819e1db3099e1428b29df7bf319ddd8f919db330499d99e6339d982acc9d6030bc9c4d695a9bcfa77e9b9a98299b8014e79b787b009b5769169ad2c56b9a8917fc99bf54c699bd420a998affe9997a62f89944ca619939d481991cb3cd98def5479881281b9808b0729798dbd4975d11ea97548ec9972e71f39713996a96bfdf7d96a08604966f56f89668003e961b592895e3ffc69548a750952b649894e6f32194b9c84b947b290594518f6b942bf75d941c838b93e9de7892ec5e4a92699867925ad0cc9220bebd9210a9f29207809891f7cd9191d4140c91a11a40918f97d4915179239126df2c9112cd8890957977908c3d1790650051904ea6e4900b73958fcff3af8fc59a758fb90dbf8fb3be178fa79e5e8f602a0b8f05a3ed8ebf014d8e93d9c08e71623c8e6de7bf8e0be3708e0b20f38de6ad8b8ddb96458d8b938a8d485a598d2e30a28d28e0fa8d1bc2708d11c5138c7ac6d08c35595b8c1beca58bf7fd5c8bf216b38becc70b8b9c63df8b8eaa108b3eace18ac5e2828ab449b78a95a5ea8a3498ca89dc362089d77d6589cbdc8a89aa7c3e899cda9f898f95ff89546c2b88b93af4888790ad886e624f87f5ec4687d8408787c1a63a874ca0488610865985feabd285a6b30385358690850fa9b784ffed3384fd6f7284e96084848e3dea842d96eb841b588483ef30df83ec04e483a5f0308315ad2482ef73ec82dad20782c60ab5824b239480fd3704809dc19580339139800e949d7ffaffad7ff1c7e17fe56e507fe2ea2f7f92d3527ecfb1927e8d627f7e680ec97e1337887deee2e17d1eed207d027cbd7ce9e0bb7cc273ed7cb694307caf0ee97c234b857b5d8ff07ae45a657ac099687a65dc007a4b1bdb7a38bb8d7a21400879c6e9c179c48336799524d67942bb497935340d792b5a85791a0c3e787fe4667846d22c783c04a277f4f7a07782317076c185d7760b01aa7607ff9875eae20375b09ec275771b377575551a756302cf753fe0fc7504817774f2af0174b6d53574a72e5e747aa029744db7b67401edc673da465973d8c96973cf51f97372a7ba736004e67334a4e97316b6cb72f35af572f01c2572a64a1672a40bd172672d9f7223eaf771df095571c4d4477197e5b771857a62716d49087164ea567163f09d7141f84d70e03752704e9c73701b4e456fdc50826f65960b6f6013d66efa9d456eb5aa396ea036936e9273536e2c641b6e207b926e00d7026dfd306e6dbe83566d4b7c3e6cc5fde16c7cb5c66c72dd4e6c4c382c6c35300f6c302fea6beb41ec6bd5aae16bb651686bb4d9ee6b959e756b5be2fb6afd17466af620236aa833eb6aa311e26a59848669a552cd69a214a469038ea168ffa9dc68bd324d6870f0cc686938de685868bd679896586793e953676332b967147a7566f0f7606699c7b56669f909659fbb436599cf1f656f8c97656c118a65521c326537f27b65213ef964a7a1a96465dacf64459c4d643e0082640eea9863e862366397750c6390c611637c634663519a9f62d2d0a96289bb9761f49b8961ebd83361da831261d7571761b3236561a69c786160f36e612047fd607709766043ce8560352621602f87b65fd152dc5f6df6225f5c45c65ed616515ec06ef95ea561635e8403495e54a9f45e1a35265e1501475e11fc045df4d26d5df427735dca764d5da4aa995d99fc625d17ef925cd7719e5c7b46675c6890aa5bca1a7a5b7167a65b69f5505b0a3f535af7a068598f34df59877e4f5975e5ba5906f8dd58b301c75866db9e578efb0e5716d5455685b33a563e3616556d56335510cb11546dc9d7544f3416540b46aa53f51f1e53e336b353a3369953a32de3538234e3532902ec52a227685297d35b51968f285142dcba513916e9511c69e85118597c5101cd0b50dead285023753f5007eaf74fe9f0324fdc3f8d4f7178894ec7db444e86b1014e681ce24e259de64dde37f34dc23f074d95afca4d7d0dda4cb0f0374c40f3eb4c3cfe274c209af24c1bb84a4bc1fce64bbab9084af4dfb34ab00bef4a79f28f4a26131a49f770c149ce962049c0fd1449b2c94848f5124c48f011bd48e9f92b48c39aad484a704d48285e7547f096df47cdc868475052984693adf8466c79554669f4ad4664a0d84614644d45fca1d745e8b06e45b2b575447c1f15442c363443e76bcd43b6434b435adeca43558f22431b94754316a266430c912c42a774f84109b9ec40f86ab140ee3da7409d41e7408e3856403201c34026033f3fd72a663f233a7b3f1e3c4e3efebb943eb5099d3e7edccf3e5085eb3d794e703d42c2e03d3457133ce2336d3cdab5b23c985d5e3c90b3963c6b69a13c18ac713c06c2c43be860a33b6ac66f3b5c436f3ae0917a3ac2c3d13a8557fb3a5756503a3b8fc239dc7f84395b67b1391b3c6138f7721438bb3d0838b8110d387eb1b737edd49937e7120b3780d8e4371b071e3701a39736f6f79636e9289b369630f8358df764352eda0d34f5fbc7349c87c2346c1a793416290d33b9e1d8336a75583330008a32fc1d443220a8553204a44d31ea7b1831db99e6319111cb318e80163114551f309401d22fffc5ac2f24691c2ee326e12e8f75132e3467b42de90d682dd83a682d8a09812d0810cb2c5904e12c2ca0a92c10f0192bf7dead2b98c2dc2b9326212b8101fd2b4d5d4b2b2ca3ec2a11435c298cb30e298c631a2982e15e293b753e2848ff692832a4c0281c12b027f6113c27ce739f27bf671e27a1d3bf26db63f0268b42052671debb2635c280262d86f2262d0838261486852608feaa2603f3eb25913593254f28162543968225274b6d24ffbb9624ebd02f249bcf62248743ed24551ba42426d0d22422f3e524077c9323f6f134238676c82343cdeb230214d22300d28322f8704422c44af922b17d8e221c85ec21df004821da898621c24c9d219816c821040bfb2101f49920a1b70a205bfcd9204686892026a0711fd200f51f9fec141f877c471eea86821ea123151e4671e71e1769af1df959d51dabe6491d71aa421d6ee7171d4389e21ce393cc1cc25f891c85e0ee1c66a9881c5b0d731c210f931bbb94ca1b9e38201b9120701b126d3b1af45fbd1a9c562b1a7f7adb1a4abe6c1a3de5f81a30f8ea1a07720019f214f719ed4b2219c7eafe18eaecad18cc0eaf18ab63561870aa2e186b5a86182a6bcd17dfd18d17bd405c177302001767e75f176168fe1746b9e416ad448616abcf75168a525216804fd7165f8e20161f8550151c30a71502c47914ecf5ca149618c114583171144b33c61417f92513d4b10313d158c11394a83313716d8c135c6dd213224a5b12f69fb012f23da3129fccac129897141291eb2f128f19d412588e44120fd2cf11a37dc71196a3781162abe01155c78b1132d6eb112a184b111b52bd1118f9951085463d1014ef8f1002bde00ff796720fbee1f40f7c63fe0f6a78cd0f15ba9a0eea93610ed8d5a00ec3a5eb0e9cf25f0e6c70060d80019a0d7bca7f0d4cb30a0d2c635c0d2b1f530d05afda0ce25b9a0c73c82e0c215e340c1215420b7da7240b27e7dc0b0897f40ad5fb530aa1863f0a6934220a40a9940a245bf80a17f2dc09e8eb1109dcd73a09c03d7e09656c5009531964092c15f908f462d708eb2da808d0a0ed08cf2c3a08acd122086f3a0c0818aff608166e3407f50f150796f029076487a90763102f074507a406f2b0a006a88da10626730e061df6f3060584fa0605231204ff19ca041db08403a9bc020379c21802eb0dc902e196950272962002622c410261bbf301e4010d01db6e7201d638a1018c8d7d0187e8db00d9d40c0086cbfa0055d7ea0052c14200216e40
  | 8 => 0xfea27e6dfd5ecac8fb1eca09fa3d16ccf6d817fcf4e7cc54ef51641fecf59cecea188fd8e8e72420e6ac6ed7dc5ad303d8bf8761d5688ca1c9c15656c7dad6e5c599cfd7c038754ebfae9400b68fd6d2b1cdbb8cb0d3af1ab0861009af42de6fae06c480acda904fab6919f8a6fe0e519f172a8a9ed721ba9b57691697548ec995e3ffc6952b64988f602a0b874ca04883ef30df83ec04e474b6d53572f35af56bd5aae1656f8c9765213ef95ea561635cd7719e5510cb1153a32de3532902ec513916e94d95afca48f011bd484a704d4316a2663c06c2c43a8557fb395b67b13701a397336a75583330008a319111cb2c2ca0a924ffbb96248743ed1ce393cc1b126d3b1870aa2e186b5a8617bd405c14ecf5ca128f19d4
  | 9 => 0x3a8557fb
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0x322300000721300001c24000000e224000008212000004212
  | 4 => 0x3821400000f21300001834000004730200003e3320000093140000d425000002c22400005034100005433100001632100009e20200009c3200000b63300000242230000ce22300006223500000723200003731000009532000004d31200004b20200004022100008c2230000112210000273020000622300000b822400001d20200000634300006c31400005e22100005b22100007b2050000a221000004f22300004523000007b2040000ce340000023230000072240000070230
  | 5 => 0x2c33500002993140000e43240001d3b430001f133200058c2600003616200000c93240000c432400029e3400000bd32100010e3400001a123200000f31300001121600001d23100023c32400001a23100000a2140004d321600040933000005421600007732400027333100025a32100014b23600007cb240001ae32100004e33000011c3100001e43240001bb30200006a31200000531300006722600009832100001331400036231000026da240003b33400001003010002c83100000fa2150003c933000002c34000030e3500001d83320000233400001a730300005331000025e36000026d64100003c23100018d31400006b3200000cc2350000c92150000002260003a132100000e20400030b31000051f20500059033100050c2200003152300002f732000009a21500009623600031421200005530500007cb4300007222500026da500000ca3210003ff2250004733400000552260002cc221000045236000067224000468362000576a030004f934000011d34000058b34000006d30200001b3310001923030005852260002472300001e136100052f3240000043420001d37210000743230001d37240004153600004332020001e13140000cc32100011623200030b7100001262240000bb34000026732100022823000025e3500001152240002d12140004093400000942060001e93400002e53030000e33300001b934000038436200047e3240004273400002003530002353120003ec2410002d220200007c7120004ca2140000173400004593240000873120001a1231000187320000523b0300054823200006a2140001aa34200017f30100053032000009c2150004263240003c22140001d3a040000062410000b93210001d3b1300002a21400027c2320001df3130003a923200012e33000040231500008a20600005421500003530200012622100012631000023c21500007022600004c20500015533200042222600023321500020d3320005ac2060001b72310000be21600002f320000361b510000133610003ab34000033e32100012233200031c24000057e3400001633310004a43010002b035100009f2420002a5351000361a410001123520000d535100041e35000012f31300017e3120004bc2120002e62320000d333200025d35200035f3400000f632300030f32400030d31400017b23400022620300003232300001d32000029621300003e21300001a32000007cb150002872230000793620002e032400003934100017921600007cb2300038b30600001b3510000163320000bb2160003c233200003c203000361a5000021a31300028d34100009c21400009c21600020532100038e21500029231500027e3240001aa3520001a73530000722160002f12140003773200001fe2140001f121400016a31200035733000014f3610000b934200046360100000e2360000812450003cc3210003f82060003383130003ea34000019a22300037634000018b2310001dd33400003e21600007721600038e3240002092400001003410001ca3610001cc33400016a2130003bd21200008a2050001b33350001b13240001963400001a43240001402130000702250000d035000018b3120001983130001d3b140004346410001133210001d362300016f21200011c23200033223200004c20400007c0000001d42160002473120000762060004933030000e833000004c2060000393510002c632100002e3500002772400002bc32100011631400011233400010d32100023c3120002e13400000163420002e42060002a5314
  | 6 => 0xaa3240002ce34000022320400007bb610000002070000fe21400017a20300013a2040000b331500018f20700013cb430000e42030000f721400023da2500003033000009d33500033935000007d3210003fe350000182a61000245a640002fe20400024ea05000093a64000182b320001ca3210002ee2070000e831400022530200031c34000007c22600022fa640001d234300034e3400000193130002c93300001e6205000087a6400026d360000086a6300012d3300002b836000008c3240001fea0500005332100038f20500011d2210003ef2160002867140001bd2210000b8b25000080a150001ca32300011c20500001530200022fa6200027b2030001a933000007a61600012322600009f3400002113600003aa2040001292050003f9340000220a2500022a3040002bfa600000343600002363700000dd21200007833200001870500047820600031520600007633000013522500007132100000b221000460352000220a2400018c321000216a65000065a250003f33500001e0330000220a6100004c2210002062070000f030500018bb030004482030003532140000c42040000ec307000025330000216a6100017734000046120500001032100038021600000a2210002af3030000d12210003bf22000019b3400002ba23000005731200004e3140002ba22100021e350000202a6500002a3210001fea2600004831400007920200039b33000022426000011e20500007ab0400008e2070001a634000003da2400003aa630000a5213000202a63000434a600002842600001533600000882260001692040001fea2400022f720000036a6100003b33500031520400014f30100032836000022821600043b2060000272600001f932100008222700009b2160000b320300017125000003ab0200034da2300009636000022bb030000a521200007a6230002e1a6000002ea530003a436000014936000014d2040000333240003f4204000029a14000065b1400023da60000350217000004b620000403520001103050002d0360000028334000072227000004b210001362050000e1b43000086b4100001aa6300009724300003132100004d3210000253420001a12050003413030002c1a600003e3350000476a030002d03700000353400001033040000852210000f722500007220400009c20300033c3050000313400000ff30500005a21400047b30500045ca0300000821600005a21700024e741000401207000182a5200007d32000013620400026c3020000aa3040001a63500000d72120000e065000019e2050004802040001b4a65000004a520002262060000c5243000005321000127a130003ee25000025830200018e20600001c3700000602060001422040001d73610002273430001b4a640001943010000063210002707410003d83620000462040001a3b510001a3a250002b72050001472210000ae2210003303300002232060000602030000b8b5400032620300001633200042c2120000e630400005b23200002f2270000b62060000a435000012b31300025d75000011e2070002f8a2300019da610003f02040001692050000082100003522210002f4a2300004832000001c34000003c21300047b37000018ba6500003b32500030930300005933200012031400021e34000000821500002d20600007d3300000fa71000012633000022126200018ba6300003b30200003030400004a33200002b21700038c32100035d303000182a620001d2320000286a0400045fa530004782040000283240000a732000016c21200025ea5100036d25000003db61000042342000021237000422350000182a5400003320200026d3300003b922100008c30100000120200033730400015424300011f260000080b4300007fb31000124312000170a6500001c36000026d35000007bb4300002ea6100024ea0400014220600034a20400040f2140000812150000e0b3100007ab43000286626000086650000077b320004183040001662030002c3a230001eb3400002473420002c0a6200035b34000043a613000170a630000d820500011e2060001873720002bea1200002320500006f21500025a2600000a43600000a7b2000043fa61000182a310000e0b5100042f2050000da3700002c52030001c3312000065b4300008e20500045fa600000d72060000682210002462040001462130002912320000ba2030002363600002b7206000255b030000d03600004012050003ae35000023d7130000cf21000000272100022320700000a23100024ea06000315207000218a60000419a130000e422100004c23100000933100013d30400002e72100007222600018572000043aa050003702120000d82040000dc32100013133000046c2060004213140001583120001eab510002af32100026171300013620700023db610003bf22100026d3400003d83050000372370000fc203000248a6100014e20300012521400005a216000024306000248a510000a43700001d9a6000032720400004fa130001ae2210001033300003b42140000f120600020c330000280a210000df30200001332100002b23600002d2070003a23120000d93040001e57410003ac21500015e21300012ca610001dd23200022bb13000277a230000c1742000018b320001252040000c821200026c70200032a340000127a1600012ca640002c52210001fb321000142207000178221000092351000170a60000086b3100035021600009032300001220600030b203000127a140000a77500003152120003c520500026234000002d20500002f221000127a3500041530500023da5100015335000007ba0100030c230000086b51000303360000004b010000082360003262040000fe213000338a61000149321000080a210002ee2030002ca2040001f13600000832140001533700000412210003272070002942040003d83700003472060002593020001493500000f72130001ea35100047b304000077a610000e0a610003d5321000090212000108a650004223400002743020000303120004673600000f221200014937000049773000041a3040003fe37000001733200016b32100018f20600030931200023da2300008c3140003a8b210002372040000e6305000397206000108a630000622100001a3741000065a620000113320000faa6100019920600019c232000108a2400029322100009a2210003f1370000006310000377360000018a0400004f7500001533040000ab21000009f3210002062060002c93210001a33310003a875200009834000012c71000018f21200004125000022ba630001472020002932050003fe3400000faa250001e920600014930400038a613000486302000220a2300016621200008f2040000722300001ca3030000573020001a3b310000ae2400001c22600001b0b240000fc21200015e20700025c3020002c53710003db204000218a2300038aa610000e0a2500046b2030000d82070002082260002d63600000bd22100007c3310003f93300000e1a240003362040000e32210000e0a210000143600001f22320000b222100026b3120000e1a650003fe3600000b870200001e2100000e0a640003ef2320001372040001eab3100002531200002320400044920600005b2100002027030002487140000053200000923010000367100001dd2140001a12210000073030000093010001df2070001ffa210003283500003bf2270001fea2300044f204000185b050000a52040001dd21700046120400040b2050001fa32100028220500003032400007023000008b2120001cb3600001143600003ac2140003623420000272500003152130000ed2160001463010001cc212000182a6000033620300040e30400000a22400009b2130002c735000037a3120001b2b020000483210001b53060000dc3400000a922100033620500009e2210002207140002f221500003da6000009521300018bb0100034b3320000a7a1600048c20500011131300012a262000085203000218b610001fa3430001c024000001c3210000882130003152050003b0360000338a5300008224300018562600022123000002530200001d22500047d350000093a250000792120000cb32100012521000007fa4100018f2050003db31600019c21400027920300018c320000087a21000086a25000171220000093a230003207620001a52260001d431200025e6230001fe71400019c2170001b2a6200012430300049033000002f220000080a26000093a6100007fa6400018c3300003d830400002ea6000004e23200014833100022320500012ba60000093b30000086a2100007aa620001e621500012b741000077a650000bc2160000e93210002623600002c52230001b3216000087a65000086a64000270341000080a2400007fa6300007ba64000187320000266221000086a2000007fa5200026720400007aa64000270a6100007ba250001aa301000077a630000ed2150000ab21700030a3120001613300003aa20500031626000032f31200043464000033537000007c22500001220500004d2100000c02100001433620000b87300002672070001cd23600049733000004730100030d20400003da4100019920700011e20400018ba6100019630100022d321000282207000065a64000277a6000003721400008e22100003b343000371a120003e22050000e326000020b25000038420700013135000002b2140000333010000fd22100028c22100026a20500046935000003da65000028313000170a0400010b34200013cb0300003aa15000196231000022301000036b030002e2304000036a2500021132100001f21000019d63000010331200012920400011a343000131340000326220000159221000463340000417250000029a2600001622100003aa640001cc20500024871300021930400024620700010d350000036a640003fb3500000657200000bc21400004d36000002ea6200020c37000013431300005a23200001aa250000bd202000018a6500038ab430001ae22000002ea540000313300000df3300000f2206000160a620000fd33100014e207000029a150003992500000002050002722320003d9a6000012a23000007a72400000b3010001852250000ab21500001aa210000aca12000018a630002f221400008d3030000a433000000321000017f21500001aa640002033400002f2217000004a4100020f21400025f34300019e2400001012210000a020500009935000018562500047d3040000faa60000004a64000002a64000299a64000202a6000020821200004535000044b3400003033700000a020400001d22100037220400008b2020001ff0000000682020003db207000002a6200003db0300018d2060000b32210002e02240000aa36000034a20600007aa13000004a53000016361000123204000086a0100016735000013ca23000002a530000da3300000093410003de36000012920700025eb6200007aa160000e63600000902520000e1b010001433010001232070002942050001ae2250002763300002d32250000c17520000dc35000009b30100040a2500002cf2250000e637000023720500012ca630003243210002e721400030631200009934000030335000044920500014a34000009f30500012ba230001d43200000fc2020002a020500005b2140000002060001daa6000025db040001b323200013230400001875100027634000022823200025d76200020d36000022d36000028bb30000029b0300025d720000261a6300021034000026b34200044b35000025575200025ea52000218a0300044820500044722100046930400030633000047d370000252a5200005c205000065a600000c1b040001613210001402350000b32060002543520000a8323000100205000248a530000b8b060001182100001b63510001b000000043b2070001eab4100026cb0200011f20300002a343000108a610002b522400019e20300037da61000010310000216b0300028c22700008d3120002a32170000ef20700029320600010b3010002832240001a93600003c52040003b03400000a12120001a632100028d3600002832270000faa6300019d0000002e1b020001a3341000497b300000c62320003e22060001a136100046c2030000fd2200001b32150001ae2270003593130001053210000d820600005730300027822400037220700014022100046026000000c2210000bf2210000b8b240000fd2260002782270002712250002293210000682060001f221500012231200009633000037022600027122100022ba2400027631200018b0000000aca1500008130200009722100011c2130000073130000a7b2400003e33000004b1010000372100002872170000202500000b320400027aa600002f533000036522500034a207000485a60000038324000189a600000e1a2300035e225000294206000245a1300007ba600000d120500017f2070002cdb320001b32170000ba2600000f03210001462050003e933000003c20400039222700015e212000126312000261b420000663210000ec3210002de3200001912260000d930500005e3300001c33420001cb3050002bfb430001583620003822260001422050003c52070000192400000f420400037b20500011433000007ab030002c520400037220600004d30400036c2040001ffa640000423120000f12160000403430003ca3020001b63320000431010001866300002e1b4100014034300029c30400004fa1400041b34000046c2040003c52060000c1a1300014f2500001eaa230001912300000b8a14000065b130001a932100018e22100028220400039b350000307b300003033400003dca6100003da0100000823200023a2170004643500000a7a1400016c3400001daa530001d9a520002cda610002d030400018f23100020d34000017d22000017b2120003dca6400023021300036b33000003037000023a21400001f3300001493610003dca25000004a600000a83210000283620000a020700033c3040001cb3700001c020300007c22700034a205000016314000021210000018a6000007a2160003bda2500017b20300006733000034e3030001bf31400027b2040003b8a250004112030001cb315000087a230000cb3520000822210002942070002cda510003ae34000012c0000000c420300006f205000464340000003312000080a2300007fa610003403120003bda6100007ba630001b0a6400008c22100007aa6300015e206000077a620003323130003b8a6400019c21600028c22500032626000020f23200045130300008321600009d243000018b1200027065000002d20400011f2040001a3a630002602160004132040000aa2150002a630400019da3400004c2270002832260000d435000029b203000065a630000cb3430003f02060002c52070003de3500003882300001e5a0200023c2040003052120001953210002782250001202210000133430003de37000001435000012b71300047d36000015920500045ca60000189a2300004fa62000186a63000185a250002042050004a0206000261650000182a530000f9210000136206000245a1200042422000010b35200000020100018032100014024000039b340000245a1600014c32100013720700007fa500001cc2060001943320003253600000353300000b320700005334300003da6300014a32100003aa120000482100002ee204000476a60000036a230001372060001707510002293060003de30400017331400017231400036323200004fb020000c7226000029a2300026b30300027435000003c2050000d82210004a02070002103300002262120000fe2050001292060000fd2250000bc2150000082140001e03600000b92050003272050002c5206000018a620001372050001fa3250000082170000b120600043fb300000152210000df3120001d133100003c203000160a1400030333000016531500018f2040002e83020000ab21600000a22500001ab100000f420700036624000008131200048020600003e35000036b3400001a22210003253400001553140002e1a5200027ab2100043b20500036433000025ea60000004a6100037220500006b2050001143400002042130000722210003f62050000063400000372360000fe20700017b20600047b3600000fd2270002143500000753300004a020500016737000020a2040003db2060002642150003f02070001bf304000145314000248a6000004e26000002b2350002eb20600041b350000028215000182b4200001c35000015e2040000c82040003393400000c72240001cb30400002121600045b30400010b3310000c100000029f332000317a6300000b3320000db3400001e62160003ed74000012bb130000a43400000b80000003842040001df2160000b9204000182a510000033040001773600002d03050001343240003c03400001232060000ac0000003272060004a02040000b12040000a700000016734000012776200017a2060000ab21400036c2030000e52500002e1a310000b92070003312060000832320002363500001282210003333300000ed2320004923400002f4a240000b1207000277a010000ec2240002d635000020d3300002f4a610001263420003ffb0400007b6150000a77200002113040002473300000930000003c42030002e1a6200016923100023da010002e1a5400007c2200001b4b4300013cb040003b8a600001183130002a524300008520400008600000008c3510001673600000173430002c734000008000000006e21000015e2160003bdb030001e920400014e2240000663600000cb2400003af30400029a2430002c1a6400007a0000000da3600002026400002a636000045d20300001134300000c2010000483040002792060003d9713000245a14000182b0200020620500000d31300041320600010231400027d3600001a120600009b20600015e2050001013140001352270001f932300030b2040000d035000007aa140001583020000faa240002bfa640000fab0300004a362000286a0300009722700017330400035226000027aa510000fb33200036b3700002c1a520000ce3500000832150003c232100002320300003731300006500000004237200022531400007e2030002302040000ec3400000c42050002f53600001402470002082250000bc23200027122000002b3130000b82130003a433000014f2210001eaa6000004f0000000b322300002133100039e33200038534000027e2230000ef34200022a3500000ab23200043b20400012e2130000e83240004802030000e1a6100022ba60000206204000299b3000013521400026e2240000e0a6300026321200003e36000026d37000000330200028ba610001a030300003a000000317a0200003e370000266225000157321000170b3200008321700003600000021f226000125212000317a060000b32050000a020600027d3400003db20500028ba63000033212000075340000182b4100002e0000000952240000002040000290000002c520500028ba2500012521500027aa620002cc204000277a250000d23320003d83600003b9220000286a2600008b20300013c716000087b030001f03140000c1b2300028220600006731200027d3210000ef204000160b3200001a00000037a33000008c33200001800000001922100027aa6100040120400007ba03000082225000277a240000046230000f722700027aa540003f02050003b3a600001b0a30000015204000277a6100002f23000044824000003e3400000c53350000c1a640002363040000a7b040000b8a3600000636000014b2040000f32240001a3a2000005a21500026f2260003e7b020001e62060000fe2160000f220400035d37000007a7250004012060002302050000aca6300019da600000af3340001c22200000040000000ae3150003e93400000a7a3500027a6200000020000001412030000f7216
  | 7 => 0x570500002aa03000010703000022b6000000f102000022a26000007703000012a50000013b3200000a203000002b72000005603000003b5000000f101000040603000012b3100000ca30000002b21000005a04000022610000014705000021a26000020a7500000d100000014a04000001b71000022a7500002e740000035b0300001b603000014a70000001b20000043b70000016a05000007b6000002ee60000004f65000001605000021a24000020a73000035b70000011b1300000475000003a10000000bb71000020a6400000f105000003a64000011703000001704000003b4000000161300001db70000002100000020a7000002ee30000021a0600002fa6000000970400000ff4300001aa7000000aa0300001c400000018b7000002ef02000003330000001760000035100000031b04000005604000002b50000001610000005621000017a70000017b32000017b50000036a60000010a71000010b4300001ce32000000a63000031f0400000bb5000002960300003860200001f604000000302000022b70000022100000001703000006a0400001570300000eb4300002c604000017b5200000f10600000e605000006203000032b3000001fa2600000db32000005706000006207000035b4000001ce1500001c40400001ea7600000060200002db0200001fa24000014621000008103000005602000012b5000001510000000ba7100000cb3200000bb4300001420400000810200001ea7300001262100000f10300001ea2500000ab43000045a5000001410000000b704000027b30000025b60000002b4000001460400002a60500001ce2000000660400000522100001e605000037b5000002060300002ca7000001da75000002b70000043a60000038b5000002ca6000002aa0600003060400001c50600000810500000e703000034100000016205000009b2100001570400001da7300000b101000002730000016605000011b2100001470600002470300001ca15000003a7000001ba71000000b4000001710000002632100000ca5000001cf1600000cb20000035b6000001cf32000003b7000000e100000004103000001a7000000ab6000000560700000b70300001ca1200001ba74000008b21000007b43000043a3000000110100001ca64000002b3000000da5000001ba2600003aa70000011b60000004f1000001cf52000032b50000011a7000000810600001b205000031f60000017a62000025360000004e0400000ca2000001cf1200002c60300001aa75000009702000000100000004101000019a72000007a50000004f0300001b605000026b3000003570300001aa7300000aa21000004f5400002275000003110000000570700002610000000373000000b61300002aa21000011a50000006b43000019a74000021204000008104000014a2100000ba61000005b43000022340000038702000032b6000003fe50000006a0300001132100001f70300003275000002de02000011a4000001ce3000000ba72000006a0700001da6000003db60000007a70000004b32000003b31000039100000002b31000027a30000004f02000018a71000003b30000024704000022b4000002673000000710000001ce60000032a2000001f75000001f10000001d70300003db70000017a75000004106000009a5000001b606000016a76000029a7100000ca70000026b60000018a7400000fe60000001b4300002f60400000620500003470300001b714000018a26000015a26000017a72000023b70000004e32000016a7400000f100000021a05000000b02000017a6400001722100000440600000bb21000011a6100001c501000025b40000007a60000015a2400001a730000000a3000002c705000001b7000000a221000014a76000015a75000004104000017b3000001db50000027a70000031f05000025703000034704000014603000027b20000014a7100001ce42000017650000003b5100001870500004410200000a621000014a2500001ce6200001ba0300001210000000fe64000017a3000001ce1600001872100000760100003e720000012a7500001ba0700001cf20000027720000021a0700002960500001d603000030205000013a7300003db50000006703000012a73000013a65000039b6000000b71300002d100000008a60000030607000041103000011a72000023a71000021606000004f4300003060500000ba60000025b0300004110200002260300003a313000040604000009b60000004e6000001f704000011a71000017a50000024705000001a61000011a6500000f505000010b6000001072400002c60500001060400000e60300001da5000003ff3000002d500000001603000031e0400002672100003f102000023b40000004a61000004503000010a7500000810100001ce12000038312000029100000009b5000000fa64000018321000032b2000000bb7000003e103000043a4000000ff65000010a7400000ea76000000b3000002b606000007b5000003f502000038b30000012603000001a7200003e10200003020300000ba5100000bb60000027b6000003010000000fa6100003f40500000a703000026b5000001cf14000020a7100000da7500002060400000ea7400000b21000003020700000ea25000000b5000002b10000002120600000da73000006a0500003f105000000b70000006607000032b7000003b10300000ca71000017b7000002b60700000da6400000ba76000012a7000003ff4300003b10200002010000003e10600002160400001725000000aa7200000ca7300000ba74000004e6200004060500003fe6000001172100000ff6000000ca6500000b610000032a7000003ff40000043b2000000aa7400001e60600000410200002de6000000aa65000002a4000000722100000570300001e22100000a704000001614000009a75000002a7000003b105000004f60000043a2000002b20600003eb2100001a33000003234000000b360000027360000023a70000009a72000007a21000021714000029a60000023a30000027b70000009a6400001ce1400003060600000ff40000017a21000002b1000001da70000004e65000032b4000000b726000003a3000001ea7100003cb32000004404000039703000024321000001604000007a75000043b4000000ea7000003bb2100000f506000012b60000011b0300000b760000008a6200001660400001a100000007a7400000520300003b106000018100000008a54000007a6100001eb7000001cf60000000a4000001ea0500003860400001c50400001c500000009a6000000671400001b203000000a6000002310000000fe65000016a7000001b207000004501000037b30000006a26000014b7000001cf5000002a20300002a607000005a21000004e02000019b2100000cb70000011303000038b70000006a2400001f350000002a5100003ab1300003f500000004100000030a06000006a7500002eb0200001ba73000005a24000021100000004a65000003a7200001db6000000fe50000002a75000004f61000005a76000001714000014a0500001fb5000000b60400003fa6000000ca60000039b4300002f313000004a63000003a73000018706000001100000002a73000001a7600000b721000036102000004a14000003a65000038a30000038202000002a64000004f5300003610100001f321000038b12000012a60000000a75000025b50000001a7400002c31300001aa71000004f63000006221000039705000001a25000020a5000002a621000019a73000000a70000000a64000022350000015b6000000662100001ea70000023b60000009604000004f62000022a7000003610500002a60600000ff6300000d702000019321000019b70000012221000010b50000031e0500002160300002db03000015604000031e60000030a04000018a73000019b6000002ef40000022703000016b70000011b40000017a71000021205000016a7300001e100000001705000004f5200001d70200000440200000a604000034305000015a23000014205000021605000016100000035b13000036106000004e03000027a60000005a0300001ab30000027a4000000450600003ff20000034705000043a70000014a7300002ba0300001470300003f10000001ab6000000760300000b30300000560600003110400002a20600002120700001660300002b605000004e43000034b4300003fe2000000fe63000031103000033b32000011b50000036103000013a7200001ea04000004e1300002ef5000002e103000012a71000004e6100000ff50000003a60000025313000026b7000003150400002d104000003b6000002232100000aa70000031406000010100000036701000027a20000018b2100002d10300001ba0600002fa5000002e50300002633000003530300002e40600000bb0300002d504000003721000017a40000031106000011a7300002773000002df10000004e12000009a30000024627000037b7000002de4000003fe40000034716000043b5000000f50300003710000002b60300002e106000032b3200000450000002a60300003870400000e60400002d10100002ef5400002f100000040100000037b6000001e60300001660600000bb61000022b03000040a7000000e205000021a0300002f221000010a73000031b3200000ea05000030b43000010a7000000fa60000020a6000002fb13000004e6300000ff5400000272100002ee4000000ea7300002721600002231300002df4000002ef6000002fa2100001ea2100002e50000002db3200001ba0400000a60300000da72000004f6400000171300002721300002cb13000031e32000026b2100002d106000010a5000002bb13000031f10000034b7000003ff60000015b7000002261300001e20500000fe3000002530300000ca7200000ba7300002732000002422700003110500004173000003f64000002ef1000002de3200002472100000fe4300000aa7300002d406000017b71000009b7000002e104000004f0400000b60300001ab4000001da40000019b5000002df03000010714000031500000001321000009a71000044a60000010a72000009a7000000fe54000018703000024707000001721000031e02000017b51000031f5300000070200003e75000000ff53000004e6400003235000001ab50000010b7000000da7000000a605000022b51000006603000004f12000027b32000034615000008a6100000b714000007a73000031e03000006605000044a01000001a6000002df0200000ab62000000b6000002ee5300003150300002de5400002ee50000026b13000034706000024b2100003970400003aa50000025b13000012b70000022101000024b43000022721000004504000007604000024216000003b2000002d50300003ba5000000ff30000021704000006705000006a2300002fa70000026b40000011a60000032a30000035b50000009b30000005a2300000a10000001b20600002e730000017a6100000670700001cf30000004a62000003a7100001b607000000a50000004f15000002a71000031e1200002ef3000000b100000016706000031f02000002b60000027b40000001a7300003110200002f62100000660600001d60200002ee12000027a50000000a7200002de6200000aa60000031e43000015a6000002e102000004e42000009601000022b1300000d60400003aa4000001e20400002d10200000cb40000004e54000000200000022a41000010704000031f0300000db6000002de4300001fb21000021b43000017b3100003db3000001b20400001e604000031400000006a21000001b10000031405000025b7000000a61500001ab7000002160700002ee15000003b6200002e404000030a0500002de6500000850000000b000000004e1500002576000002410000000ba70000023b5000000a000000004f32000004f1400000620600001cb20000001a7100003d100000038a7000002ee02000003a5000003150600002de5000003ff5000001fb70000009000000004e50000032a4000002a60400003db40000004f1300002e50600001762100002d50100001c10300000762100001fb4300000cb3000001c102000001b60000030a2700001264000002fa75000017b6100000960200000440500002ea15000038a02000004f42000029a70000015705000030a0300001c50300002510000002ef1600002da65000022b4100001c406000008000000038a6000002df6000000700000002df61000038a5000002ca7200002df4300001aa3000002a221000030a0700003aa6000002df5000003fe3000002da6300002ba26000011b70000006100000002a3000001c106000022b61000006704000004e5300001db3200002ca65000011100000022b2100001cf5400001ce40000002a5000002ba7500002a10000002aa2600001910000002120300003274000001fb60000017b42000005704000006000000002624000022740000012b61000043b3000001970400002aa2300000520400002230300000500000001db40000021a0400002aa75000017a6000003020600001224000000310000000161500001bb4300000136000001b226000037b40000003b2100000121000000300000000510000001c101000002000000006b6100002f603000014b51000001b21000012a40000043a5000002e10000000e704000029a72000028a75000024706000037a3100000100000002d75000001970300002c100000030603000029a7300001cf10000028a72000017a41000005605000043b6000002ba06000006a06000027a16000029a65000003623000000000000028a64000029604000019b4300001c10400002b604000004505000014221000007704000004e1400001b71600003e710000027a1300001870400001b60400001f721000001b61000032a50000009701000041740000027a7500001cf40000026a7500000e60600001b10000000b304000039b70000025a7600002733000000ca40000011b51000024a27000006204000022a51000019a70000022b50000027b5000000b614000022a7100000671500000332100001b703000004502000024a24000018b43000030204000025a2500000cb50000014606000003a61000018a70000038b60000019721000024a16000017b01000012a2100001e621000016b4300001ce5000001c10000002b20300001cf4200000b321000023a7600000bb04000004f50000032a60000015b4300000cb60000023a7300001ce53000023b30000004105000023a25000001715000034b05000014b1300002776000001ba05000040a6000002de0300003a60300000233000001460500000232100001c502000012703
  | 8 => 0x102000000101000000502000000405000000105000000f43000000b10000000106000000e10000000406000000103000000f31000000e42000000501000000e60000000100000000e21000000e64000000403000000505000000a64000000f65000000f21000000a61000000a53000000f41000000f61000000f60000000f40000000400000000506000000e31000000e51000000e65000000e50000000e61000000f63000000f20000000e63000000f50000000503000000a60000000f54000000e30000000e43000000e54000000f10000000f53000000e62000000f51000000404000000f30000000e41000000e23000000000000000f52000000402000000504000000e53000000f42000000500000000104000000f23000000f62000000f64000000a52000000e40000000e20000000e52000000401
  | _ => 0
def Z_I (s : ℕ) := bar 105 (Sgen 105 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 6 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 6 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 42 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 42 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 138 150 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 288 0 = true := (@span_join (Z_I 5) 150 0 138 h_5_0 h_5_150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 102 1500 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1602 0 = true := (@span_join (Z_I 6) 1500 0 102 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 135 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1185 0 = true := (@span_join (Z_I 7) 1050 0 135 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 70 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 70 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 105 9 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (44 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [10, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 15]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103840__k10

theorem PEqualNP.Outside.V_meta_103840__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_103840__k10.upper, PEqualNP.Outside.V_meta_103840__k10.lower⟩
