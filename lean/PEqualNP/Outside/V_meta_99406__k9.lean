import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99406__k9

theorem credit_adapted_from_V_meta_75411__k9_L_meta_9129_L_meta_9349_V_meta_9507__k4_V_meta_9788__k6_V_meta_9830__k5__by_1bladesilver_k_sandhu_ilovelisasu_Nico_Habets_Stasana_foudres : True := trivial

section elim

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
lemma q79 (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bool)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (c:Bool) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c) :
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bool :=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n : ℕ) (acc:List Stat × List Gate) (g:Gate) (hg:NOk g) (k : ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)) :
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n : ℕ} (pre post:List Gate) (L:List (Finset (Fin n))) :
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n : ℕ} (gs:List Gate):∀ L:List (Finset (Fin n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n : ℕ) (D : ℕ->Prop) (gs:List Gate) :
   ∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j : ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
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
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n : ℕ) (gs:List Gate) (hnok:∀ g ∈ gs,NOk g) (o : ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c) :
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g' :=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g) :=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length :=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length :=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bool,∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
     HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bool) (y:Fin n->Bool),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bool) (y:Fin n->Bool),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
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
lemma q141 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bool,∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ (b:Bool) (s' : ℕ),s'+2<=s /\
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
 have hnc':∀ b:Bool,∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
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

end elim

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def tb (T : ℕ) (x : Fin 7 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def pt (r : ℕ) : Fin 7 → Bool := fun i => r.testBit i
def sb (r p : ℕ) (b : Bool) : ℕ := bif b then r ||| 2 ^ p else (r ||| 2 ^ p) - 2 ^ p
theorem ti_pt : ∀ r < 128, PEqualNP.MetaComplexity.tableIndex (pt r) = r := by decide +kernel
theorem pt_ti : ∀ x : Fin 7 → Bool, pt (PEqualNP.MetaComplexity.tableIndex x) = x := by decide +kernel
theorem ti_lt : ∀ x : Fin 7 → Bool, PEqualNP.MetaComplexity.tableIndex x < 128 := by decide +kernel
theorem up_pt : ∀ r < 128, ∀ p : Fin 7, ∀ b : Bool, Function.update (pt r) p b = pt (sb r p b) := by decide +kernel
theorem sb_lt : ∀ r < 128, ∀ p : Fin 7, ∀ b : Bool, sb r p b < 128 := by decide +kernel
def res (T T' : ℕ) (p : ℕ) (b : Bool) : Bool :=
  (List.range 128).all fun r => T'.testBit r == T.testBit (sb r p b)
def dep (T p d : ℕ) : Bool := decide (d < 128) && (T.testBit (sb d p (!d.testBit p)) != T.testBit d)
def vry (T u v : ℕ) : Bool := decide (u < 128) && decide (v < 128) && (T.testBit u != T.testBit v)

theorem res_eq {T T' : ℕ} {p : Fin 7} {b : Bool} (h : res T T' p b = true) :
    (fun x => tb T (Function.update x p b)) = tb T' := by
  funext x
  obtain ⟨r, hr, rfl⟩ : ∃ r, r < 128 ∧ x = pt r := ⟨_, ti_lt x, (pt_ti x).symm⟩
  have h1 := List.all_eq_true.1 h r (List.mem_range.2 hr)
  have h2 : T'.testBit r = T.testBit (sb r p b) := by simpa using h1
  unfold tb
  rw [up_pt r hr, ti_pt _ (sb_lt r hr p b), ti_pt r hr, h2]

theorem dep_ex {T d : ℕ} {p : Fin 7} (h : dep T p d = true) :
    ∃ x : Fin 7 → Bool, tb T (Function.update x p (!x p)) ≠ tb T x := by
  unfold dep at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hne⟩ := h
  refine ⟨pt d, ?_⟩
  have e : (pt d) p = d.testBit p := rfl
  unfold tb
  rw [e, up_pt d hd, ti_pt _ (sb_lt d hd p _), ti_pt d hd]
  simpa using hne

theorem vry_ex {T T' u v : ℕ} {p : Fin 7} {b : Bool} (h : res T T' p b = true) (hv : vry T' u v = true) :
    ∃ x y : Fin 7 → Bool, tb T (Function.update x p b) ≠ tb T (Function.update y p b) := by
  unfold vry at hv
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨hu, hw⟩, hne⟩ := hv
  refine ⟨pt u, pt v, ?_⟩
  have e1 : tb T (Function.update (pt u) p b) = tb T' (pt u) := congrFun (res_eq h) (pt u)
  have e2 : tb T (Function.update (pt v) p b) = tb T' (pt v) := congrFun (res_eq h) (pt v)
  rw [e1, e2]
  unfold tb
  rw [ti_pt u hu, ti_pt v hw]
  simpa using hne

theorem e1 {T T' k : ℕ} (p : Fin 7) (b : Bool) (d u v : ℕ) (h : res T T' p b = true) (hd : dep T p d = true)
    (hv : vry T' u v = true) (L : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T') t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → k + 1 ≤ t := by
  intro t ht
  obtain ⟨s', h1, h2⟩ := q70 6 (tb T) p b t (dep_ex hd) (vry_ex h hv) ht
  have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T') s' := by
    rw [← res_eq h]; exact h2
  have := L s' h3
  omega

theorem e2 {T T0 T1 k : ℕ} (p : Fin 7) (d u v u' v' : ℕ) (h0 : res T T0 p false = true)
    (h1 : res T T1 p true = true) (hd : dep T p d = true) (hv : vry T0 u v = true) (hv' : vry T1 u' v' = true)
    (L0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T0) t → k ≤ t)
    (L1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T1) t → k ≤ t) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → k + 2 ≤ t := by
  intro t ht
  obtain ⟨b, s', hs, hc⟩ := q141 6 (tb T) p t (dep_ex hd)
    (fun b => by cases b; exacts [vry_ex h0 hv, vry_ex h1 hv']) ht
  cases b
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T0) s' := by
      rw [← res_eq h0]; exact hc
    have := L0 s' h3
    omega
  · have h3 : PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T1) s' := by
      rw [← res_eq h1]; exact hc
    have := L1 s' h3
    omega

theorem lf (T s : ℕ) (rows : List ℕ) (hr : rows.all (fun r => decide (r < 128)) = true)
    (hU : ¬ FormulaSat (enc2 7 s (fun r => T.testBit r) rows)) :
    ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb T) t → s + 1 ≤ t := by
  intro t h
  by_contra hlt
  obtain ⟨D, hD, hs, he⟩ := h
  have hR : ∀ r ∈ rows, r < 128 := fun r hm => of_decide_eq_true (List.all_eq_true.1 hr r hm)
  have hv := valid_ofCirc 7 s (fun r => T.testBit r) (· ∈ rows) D hD
    (by have h0 : D.gates.length ≤ t := hs; omega) (fun r hm => by
      refine (he (pt r)).trans ?_
      show T.testBit (PEqualNP.MetaComplexity.tableIndex (pt r)) = T.testBit r
      rw [ti_pt r (hR r hm)])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact hU ⟨val 7 s M, enc2_sat hR hM hnf hlx⟩

def w4_r : List ℕ := [0, 16, 32, 48, 64, 80, 96]

def w4_f : List (List ℕ) := enc2 7 3 (fun r => (340282366920937254556001455401326346240 : ℕ).testBit r) w4_r

def w4_k : List Nat := [
0x56d0007c5b16b5a9695a00059d00328c90acff3f8fd3f0003ed665956458c0000000588003e8961ec951e8c831c0031879314c430cc23040030000000000016158000250933e4bf2f8bd2f000000f857d5e574f73d8000015c0e0781dc761d4003d4f42ec741ccba2e47202c0d00c1b014010a806,
0x400000000010e0010d0f82f000000f43c0ec3a000003381d5f4004300000000000000000014c1c42c000003900000000000000042852334511887e1404f1384d0017c0017b5e82e4250841d060017900178331775d9755d1050017300097000005c9715c16f000000007d5b8cb411034090100000,
0x400001990000027cdb368d9360d7358003545727916454d46600018d97659956519364800201146459063d1363800634566318b629124440062588100d3348d134000274cf61c000000000000440006189c615841549b268992600043c0060c140003f00182605805fc00000001517e1fc0000000,
0x5ac6adaa0000f37da90012047c82290a3288a1000300000000000000000000000000000de28012044190601705815001a8479a7104004751c46da60011a000dd000000000000000001a5000646900000000000000011968c00205a2000000000000118685a067cdc6799d67000001170019b66800,
0x4a770c00215c270400298e4000e3000002112b0012a001c00d0004a4661600029400000336fc6500128001276f8000c808389bd20ce108c220842007c006f00c6ec00499253812448d22484000c400000006e9b96e1b76d9b56d0006cc1e001b26c40000000000000000006800000006c1af6b9ad,
0x4ea000004f1d10005b168000013b0d5d00000010dcf739cd1acae001cc000002308b00000001cb000004e9394e1ca2b46a00137001361648a00000725c8224002b088108002ad35000e971dc64d13300132001c54c4aa1a5304bc0021ce82a52e0006839d2d000e619c004b0a8000863940071000,
0x5e3000000000000000001e200000001e178000001df779dd771db76800001d976000001d74f5d6755d43b400000460000000010178ec000000a4000000004c28001d3000001bc452c400000eb000001b8000000009c26000b0000001105d1b400000000d800000250905c0000000007748001b0af,
0x5ff53d4e535fe5314b529497f400001fc7ec007e9f97e1f77d800000000000000000001f53c14800000000003bcb47d1f351d461c5f27c54551143000b32c9f0509413b9407bd3f2353e0245f001ee1c1ed7b1eb000007a9e97a1e7000007980a01002000000b1e5001e400000000000000000000,
0x55755955000b7240371204718460550b600000000000000000000000000388f54e1954a1885e168561400213002128461083c0083a0d00000000000020c00000000000000000000000000000000000000000000000000000000000000000000005460b23a0a8260881e06815508120380a01800b5,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015a8721b00000248913c42d1304b128490021a000b856558,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000003c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f87a1d0000000000000000000000000000000000000000,
0x55b3cc000000000000000000000000000000000000000000000000000000000]

def w4_p : List Nat := [
0x40003f4c1d8077da5407180003ec81d70765a5407180003e4c1d6075da5407180003dcc1d504f1a5407180003d4c13c07b20d306f80002c141d407ae0d306f80001a941d307aa0d306f800008dc1d107920d306f800069501c60751a50074cd2206f9a53075400600ace3a0719a5504f1ea201bc11e0794f520745fba07b423607a5a430769a45076da4b0759a4d0761a470771a490775a4f0779a570780000834c1be,
0x4699026869702646950260693025d472060cafb037c6a302306a10021ea201bc233003c6a5074cfd30760ff20764237074501207180007eed8d262c81830008699013c69701386950134693013069b00b13b200182380000235011469f061069d060c6a302306a10021ea201bc233003c6a5074cf5304f0237074501207180007eed8d22be9472060c1e369501c6000101207181e269501c60000ff207641e169501c6,
0x41d83ec81d72c141d40001fbb2bf013d000869b01f4699012c6970128695012469301213b200182380000235009069f083069d082d8320204afa01c4af9048caf70488af50484af304818b2060c233003caff0208afd03806a30230b0304f86a10020b0104f5ea201bc6a5074cf5304f02370744f7307560d306f8b05075101207180007eed8d2060c07e1a780021a7403e50cc044514802808d000008e40ec1a6c054,
0x4afc04f4afb0088af90084af70080af5007caf300798d2060c6a100206a30231ea201bc6a5074cf5304f02370744ff20764f93075a0d306f80007eec06f000869f0140699012c69701286950124693012069b00b069d03c13b20018238000023501b8233009989206e587306c0afe01c46a30230b0304f86a10020b0104f5ea201bcaf30078af5007caf70080af90084afb00898d2060c6a5074cf5304f02370744fd3,
0x4f5304f000062c8697060000008d402808e4006514c17f4ecc04d08cc01208dc1d13fc81d93d4c13c00018b21a5417f000023500a0239001945305f93b3013023300482370744ff20764f5304f000062c869305f81e87eec06f00009eb04f81e77eec06f000058b04f41e67eec06f000011f02300021a740611a6404b1a5c04a1a540491a4c0481a6c02c4ec800608e000008cc01208d40431a7c20d62cc12461481ae,
0x409050c807e2bfc12508cc01208dc1d13f4c1d83fc81d900018b21a7c1ae0000235017023900193f2042d3b301842370744f930758f5304f000008c869d061000008d402308e402c4f480382bec0df08cc01208dc1d13dcc1d53fc81d900018b21a6c183000023500a0239001945306053b3013c23300482370744ff20764f5304f000062c8699060400008d402808e4006514c1804ecc04e08cc01208dc1d13fc81d9,
0x5222019c0040014009071046b01e8469025046701e4465031c463031924206e48cb02740070004471000c00302180007a88dc33488da2378d6a25a081b9001046901cc46701c846502e446302e046b00d918200c8008001400501a046f03e446d02540070004471000c00302180007a88d22378d6a2232924206e401a162408d16140b4162c13d7eec06f000012015e857c15f8580161858227941b000002350110239,
0x5662018964301fc8ce00300070004471000c8d100248c303548c503588c7035c8c903608cb03640007a88dc336896a3360c8cc06e400411ac0c411a4047119c0461194060118c05f488c0a80020005001406511bc14711b40b3580803f232800c2324115231c11423140d3230c1975a081b9000c086233c09e23340da001c00111c400323440090001ea2370cd223508da2378d6a2065c0bf11b800411b4078480c0e4,
0x40000018dc3231000411941db00140030198009017d22303000000018dc32308004118c1da001046d03cc469011c46701184650180463017c46b00d918200c800800140030394005020c46f03bd683015962201540070004471000c8c303548c503588c7035c8c903608cb03640007a88dc33488d625a8c8cd071000411bc0c511a4047119c0461194060118c05f11ac03611b408f488c0a800200050014085000c0a5,
0x400c23341c4232c0d923240d8231c0d723140d6230c0d55a88197001c00111c400323440090001ea2370cd223508d623688de30354005000c066002408f488c0780000006370c8cc001046d077c005000c0e70024036490c07a0000006378c8ca001046b0778005000c0660024047488c0c30000006370c8c800104690774005000c0660024046488c0c20000006370c8c600104670770005000c0660024060488c0c1,
0x4051614c0434fcc05c4ecc0ae08d00002c0807108e40912bf42122be42112bdc2102bd420f2bcc20e1a800b52c041ba08cc0122bfc1252bec0df7a8c02b001c0a75ce8080162408d40481c6047c08c3e4c1d63d4c13c08dc1d12c141d4834c1be3fc81d97eec06f0000da2370cd4227a0120279535a62c80d600c800807d118303d046e001046d077c46b077846907744670770465076c4630768005021566201888ce,
0x41232bdc1222bd41212bcc1202c141d4834c1be7eec06f0001ea236089e85d6c12027958b3035c00008cc02508e4091504c03d1a800b52c041b108d404361c81b261480193a6813839e80580470029046c06a3b6800b5ce80805e6c040162408d08dc1d13ec81d73e4c1d6047c08c7eec06f0001ea236089e85d6c12027958b32c0c0d7001cefb00d18d2011411a00a5473026c11d0160de30354e7b0064d630070d23,
0x4007029c000368846611a046a11b046e230c0df001046504fc46307b8471000c0007a8846611a046a11b046e00208c3036401a160410815fc10715f410615ec105162c13d00005821610586162135b03601b0160c02d160410815fc10715f410615ec1054d680d662cc0d7161c14f7a8c02b001c0a77eec06f0000da2370cd4236089e85d6c12027940d601c4b010238aff0548afb05446a2054cb03035cafd0490af9,
0x41d33d4c13c00006a22bc8af42bd8af82bf0afe1a80239041c06700101db488c0c11190004118c10511c40037a8c02b0000006370c46611a046a11b046e23088c45a0810604ac00803b5203058046400104630415683034c471000dea300ac007029c8c3037c0003688dc3119846811a846c11b88c5029c06700101da488c0c00000006370c8c25a08463041415f480812b118800400200d9119413f11c40037a8c02b,
0x5ea20014d432c0412100308c903488c703448c503408c3033c00023408ca23308ce580c120000869d00f869f00b869900f069700ec69500e869300e469b00e1452009d41200953d3016c2320000239041caf30280af50284af70288af9028cafd0478aff047c23500906a5074cff20764fb2075cf730754237074400060cc6a21a80108000869b01f4699012c69701286950124693012069f024069d03c13b200186a5,
0x4d83370c122001046d01e046b00dc46f024c46902f846702f446502f046302ed222019d1a3015d1e2021000011c16825908d42360cdc30014122001046901dc46701d846501d446301d11a204a160304808cf035046f031446d024846b03e08cd044c8cb0641683039922304b11e307016430704dc30608d83043145303ad41303a8238084c6a004206a3023983206a0471000c8d10024ff20764fb2075e0d306f8000,
0x4001232c09d08e40354f4c10a00240d4233411311c40033e4c1d608dc1d13fc81d93dcc1d50001ea25a096421a84d42360c0d4001046901dc46701d846501d446301d11a200cc46b00d846f02d846d023c8cb02748cf035000011c16822330d4200240d4001046901dc46701d846501d446301d11a200cc46b00d846f02d8008001446d077c00504880070004471000c8cf035000302940007a888ca5a088cc5908d42,
0x5853010c9eb04f8fd30760f9307580002c0c11d27689dc27789e027889e808d412200a411b00d012103a135b00b529b0588582006811d01045870324585032058103f857f03f457d03f057b03ec11f023058b04f40003968e3a3bec5884aec113001046d03dc46b00dc46f024c46902f846702f446502f046302ed1c304a91a3015d1e202100040014d6300713f301702340000233009d453004cdc304880030294007,
0x40021a8c10f1a841851a7c0501a740611a6c02c1a6404b1a5c04a1a540491a4c04851cc0ec4ec80061a941d340481c63d4c13c0000efb378caf22bd0af62be0afa08e412400289e501009e7018d79a010975a04e4eda002ce9a00758b2004987200992fb040133b04109eb04f8ff20764fb2075c0002c0c11d27689dc27789e0278857b27a0233048c00a279c0dc27940805dec08b5cec0583aec03039ec019624c06e,
0x41242bec0222be40212bdc0202bd401f2bcc01e6348031378809f3be80593dcc1d51a941d340481c63fc81d93ec81d7834c1be0000b0304749e95eec233049401939e8058614c06c5ce81184fc801c3e4c1d60000b0304749e908cc6a1358c13f00c0eba022d89302c177a0465432014cfd307600002c0c11d27a42331a84da304ac1335be811638ec02f34880cc604c0e93d4c13c0000b0304749e908cc6a14ecc125,
0x4efa0165ea301786a5074cff20764fd30760f930758f730754f5304f023707460d306f80002c0c11d27a45885eec116006858105d457f05d057d05cc57b041058b04f4000162058216105864cec1040039833016ce5a021d3d2006d71a045cd420354d6304fcda304acd2301453b30494dc2004c6a0000869b015069d00f869f00b869900f069700ec69500e869300e54720175452009d4120095ea301786a30034239,
0x41811a5c1801a5417f1a4c17e62cc00b3b6c0424cec1045e6c11d370c0d5161c096368c119161407b358c118160c02a350c117348c1164c6c08a5dec08b4b6c0895cec0584aec0415c6c0875bec1333aec0301a7c07e39ec019396c00e1a6c03838ec02f624c06e50cc044614c04360cc0244f4c023604c06b08d00001a7418408cc1251a8c00d08e41242bec0222be40212bdc0202bd401f2bcc01e6348031378809f,
0x408f0010469030c46703084650304463030122204b446b00d846f02d846d023c0080014003029160304800070004471000c8d100240007a88dc2350c00423308ca23380c004808cf06308cd06588cb0655602029162204a5662070c00200140050484da205f4d6205f0d420428b000244009086c00700048d100253d200d53f202bd4320748fd30760f930758f7307540007a882391a8410a004c6a0000945200a0699,
0x400400d800411ac03711a4047119c0461194060118c05f468c1bf0020005000c12923240d2231c0d123140d0230c0cf11bc14711b40b3588c18b580803f001c00111c40030001ea2350cd6300108cb030009311b800447881c211ac03611b408f11a4047119c0461194060118c05f00200052324194231c1932314192230c191000c0a45988062580c18823380c0001c00111c40030001ea23708d82350c00423308ca,
0x458616085844b6c060001046901dc46701d846501d446301d11a204a160304808cb027446b031046f03e446d02548cf02788cd0369683039922304b124304b96a304bc00011c08d03788dc2350c005017c00411b407811a4047119c0461194060118c05f488812d11ac0360020005232418a231c1892314111230c110000c0a411bc0ef5888055580c187233008f232c0c0001c00111c40030001ea23708d82350cd63,
0x4b0337898d208e00c000086a30148699013c6970138695013469301306a1042869f024069b00b13d200d53b20018aff020869d0610233003c6a5074cf730754f5304f101207180007a898d23968afa08e40a4006857d03f058103f857f03f457b03ec58b04f4000162058616085844aec09d00d8005017c471000c8d100240007a88de23708d82358cd43023c01a160416a15fc16915f416815ec167162c13d0000588,
0x423803012bb02752db018069d0610233003caff02098d3001cefb016935b0360471000c8d10025ea30178de303757bb04586a5074cff20764fb2075cf930758f730754f5304f101207180002c0c11d27a45881618582161003600086a1026c699026869702646950260693025c69f01f869b00e1472011543301113d3008c23400006a3003469d0610233003c6a5074d0120718fd30760f73075423707460d306f8000,
0x411e40481c608dc1d1834c1be0000b037a88de23a6caf22bd0af62be0afe08d1833030410d1a881071a8410a504c0ea3ec81d70001ea23a6caf22bd0af62be0afe2bf02390304036001405f35881a235081a0360c1a4370c1a75ce81355c680ab5d6c1385e6c1ce39e80cd39680523a6c10d3b6c10e1a880021a6c07d1a6404f1a5c04e1a5404d1a4c04c1a8410a1a7c090514c0eb504c0ea4fc80af4f480354ec8006,
0x41af2bec1ad2be41ac2bdc1ab2bd41aa2bcc1a961480193a6813739e80894be816d4b6807b1a941d33dcc1d53d4c13c3e4c1d60000b030475ea2378858502400021a8409b1a6c0541a7403e1a7c02e1a6403c1a5c03b1a5403a1a4c03951c805d5148027504802508c80001a8c00d1a941d340481c63fc81d93ec81d708dc1d1834c1be0000b03378823408e009b026d47201746a0042023200006a300342390304afd,
0x4036160c0c11614090378c0dd5eec11616241507a8c05e1a941d33fc81d93d4c13c3f4c1d87eec06f00001202c0c11d27a403603042350090aff047caf9028caf70288af50284af302818320038e9a04dce5a01052fa03292ba00a8f7307540002c0c11d7a88de2160c0c100086a3014869d018469b00b0699012c6970128695012469301206a1042869f02413d200d53b20018238026ce5b00398330304235010caff,
0x58d306f06a30238b0002d5ea300ac00702a60d306f80002c0c9e837885881a800eb00289e308249e108209df081c9dd08189db08149e500409e700449eb04f9fbb01bc00027a17ba16240ea00086a3043869f014069d03c069b00b0699012c6970128695012469301206a1042945303ad3b20018238026c23501b8afd06e0afb06dcaf906d8af706d4af506d0af306cd89200c0eda0734eba022933a05dd31a0258586,
0x4af90084af70080af5007caf30078238026d8d200c42350488efa01649e300609e1005c9df00589dd00549db00517ba0241ea300ac00702a46a5074d0120718f5304f00002c0c11d27a0de201200964c6c08a16180d83aec0304d6805a624c06e3be800708d009b63480c008e410a1a800eb16240ea1614090160c0c17a8c02b001c0a93f4c1d80000b0304749e837897ba02400a4396c00e2bec08108e00c060cc108,
0x4d42001046a11a046601280ed002403323101db468c075001c0010001ea2370cd420010465012c0d9002403323081da468c074001c0010001ea2370c46c11b8d42001046a11a0466118c04a00289e708109e5053c9db00509dd00549df00589e1005c9e300609eb04f9fbb01bc00004809e85eec58701240021a8c10f1a7c0501a740611a6c02c1a6404b1a5c04a1a540491a4c0481a8410a51cc0ec4ec80062bec022,
0x400c233c09c23140d357880645a08105460c0b80000dc300188d0348c00523308ca23088c8231846301d807000240e223281de470c15e11a804a11a4074119c04b001c0010000de37a88dc311b046e3588d420010075050800900cc8c807751a301dc00700040007a88dc3350800411a407407bc00900cc8c607711a301d800700040007a88dc33508004119c04b00104630128471000c465012c0007a88dc311b046e,
0x41202c0c11d5eed3b3279407502708ce00315e201908c505048c3050118301c88d100240007a88d2300148cc23288c6232046703040d45a0c115590c18f7a8c00800006a1360cd422324090035168304516430639ea300200001a84d8335088c701dc09c233800c578806423140ed460c0b91190004118c076001c00111c40032344009230c0d90001ea2370cd2311b046e001446a00208cc232846811988c82318076,
0x5ea30020587012458903e929b04c8e3b00bd81303a4d2203306a0000869900f06a3003469f00b869d00f9452009c69300e469500e869b0151472017469700ed412009423200002390490af90084afb0088af70080af5007caf300798d200c4de20120efa016423504889e300609e900d89e1005c9df00589dd00549db0050f730754f930759fbb01bc6a5074cfb2075c23707450120718ff207660d306f8f5304f0000,
0x48c302c518301cc8d100240007a88d2323188c800148ca2338469027009c233800c578806423140b2230c0b1460c07311a0076119c0c12324090231c077232c03f2334055002403311ac037580c065588c083468c0570010075350c01b4f4c05b60c800e3968041358c01c11bc0f211b40f14ae802a4fcc06c160810461480194ce804239e805816140b45e6c0405ce80803b6800b62c8012360803d37080132344009,
0x40ee2314146230c14511b006411a409c233c06211bc0bf232c03f002403311ac037598c085480c0e4580c065468c05723440090001ea2370cd233688d4223188c8001406401d846703048cd019000700040007a88dc3348c8c6232000511a8008232846e11a046c0190106119c0722314111230c11046080645a0c0565888055578c0ce0000dc30018d23001446a11b846811b08cd01900ce233000c578806423140b2,
0x406401c000902988ca07791e203e046a00cc00501908c902408c701dc0070005ea30020000378c6a1360cdc3348cda2350803300cd1a3056c008001446c0128003049846f03bd5e303388cc01d80070004467012c46901d0000378dea2360cdc3348cda2350800411a803302d8008001446e012800302188cf027846d077d6a306e40070004467012c46901d0000378dea2360cdc33688d42001046a233007600308cd,
0x40070004471000c000378dea2360cdc3348c46e3588002001006401588cc06e568203956a20218000378dea2360cdc3368800301d800411940f6118c0f511b409247080e2478c0a60000d8311c046e358846a11a04660024074031046a001122302a046907744670770465076c463076800800148c903488c703448c503408c3033c003049846d02cd60200fd5e306180070004471000c0007a88dc3348c46e00108cb,
0x405d1a5c03b504802508c800008e41242be40212bec0222bdc0202bd401f2bcc01e634803137880483be805908d4122278c0182784017277c0162774015276c014161c04927a40363e4c1d6162c13d3dcc1d53f4c1d827ac13e3d4c13c1a941d33ec81d708dc1d140481c63fc81d9834c1be00001202c0c11d5eed3b3019000411a415d119c15c11940f6118c0f511b409247080e2478c0a6002000511ac1de232c064,
0x4d6300713f301b18520064e7a022446f05692da01ec584006858300a92bb0104e5b0039833016d3d2006cd4200ccda3014d43302c189200c0581040c57f040857d0404eba022d2fa04e577a037175b018c9e600289e501d458903e929b04c8e3b00bd81303a4d22033057b048ce9a00758720098d8200f4dc2004c471000dea300206a0000869900f06a3003469f00b869d00f9452009c69300e469500e869b0151472,
0x414523440090001ea200208ce11b408606e48cd01596a201a1682019d24301e52230308000378dea2360cdc30014da2119c0760010465031c463031924201a16a306e48cd015968204188c5029c8c3037c0070004471000c46f02fd2030390000378dea2360cdc30014da211a846811b046601d400411ac07a11a4094119c07911940c7118c0c649080685a8c1b911b40f72334055470c12a588c0830010064000c076,
0x41f02314144230c143490c07a468803711a807511a406711b4086119c076233c062598c0853788048360803d50480253708013514802723440097a8c0080024032460c127162c13d3e4c1d63dcc1d53fc81d93ec81d70000b0304749e808cc57a1a845863488005368806706e48cd01596a201a1682019d2430251223030c000378dea2360cdc30014da211a406700308cd03b88cb02cc8c907cc8c707c88c505188c3,
0x400523308c623208ca119c07600308cf01fc8c5044964202111e301a08c30364471000c8d100240007a88d83001400811b046e23308c6232046a23284681198075001046502f046302ec00011c046c11b846a11a0466478c068006858501ec581087857f087457d08712db0224589059858300a8e7b00652bb010585301b0e5b00393f20071833016cd6207113d2006c8cc00316a201a0d42015c8cb01c08c907c48c7,
0x5452009c69300e469500e869b0151472017469700ed412009423200002390490af90084afb0088af70080af5007caf300798d200c4de20120efa016423504889e300609e900d89e1005c9df00589dd00549db0050f730754f930759fbb01bc9eb04f8fd307606a5074cfb2075c23707450120718ff207660d306f80000480b0304757bb001405801fc8ce003164202108c505048c305011e302f48d100240007a88d83,
0x4065468c0572324090231c077350c01b4f4c05b233405560c800e588c0833968041358c01c11bc0f211b40f14ae802a4fcc06c160810461480194ce804239e805816140b45e6c0405ce8080279000a1624172279c0dc4c6c08a5dec08b3aec030624c0b050c805336880670024032460c12715ec1233b6800b62c8012360803d23440097a8c008161c049348c0514ecc0641a800021a6403c1a8c00d1a7c02e1a7403e,
0x411d5eec004001046701c846502e446302e046d024846f031518200c91e3029922302a000800140030198000378cd83370c00611c0d22001046811a800401a046f024c46d01e046701e51e2038d2220199242039c000378cd83370c47011a046a000c066050800900c88c8077518301cc00700040007a88dc3348800411a406701fc8ce003164202108c502c88c302c51e302f846801d446701d88cb00fc46b00dd603,
0x446a0010469019c0050160d2301453b30190471000c0070004dc2004cd8200f5ea300206a0000869b015069d00f869f00b869900f069700ec69500e869300e54720175452009d412009423200006a300342390490afb0088af90084af70080af5007caf300798d200c42350488efa01649e300609e1005c9df00589dd00549db0050de201209e900d86a5074d0120718ff20764fb2075c23707460d306f80000480b03,
0x42012774200276c1ff27ac13e7eec06f00009e827909e6161c04100289e104709df046c9dd04689db069579a010933b0410587025858501ec58300a89e3036d31b02292db02252bb010571b021ceda002cebb00c0e7b0064e5b00398b200a189301b9853010d83300902340000233009c9eb04f8ff20764fd30760f930758f73075423707440002c0c11d27a09e4279858808e145200f8070002403223281de460c0ba,
0x49df05349dd05309e3036c584036058300b571b021d35a0168e5b0038efa001d83304218d203846a30238b0002d4de2012058903a858701049e700449e500409eb04f9fbb01be0d306f80002c0c11d27a17ba2769ea21a800580128467012c0007a8800411a0dc311a846e11b0d42012801a16141fd160c1fc16041fa15fc1f815f41f615ec1f5162c13d7eec06f00001201620586276c05400289e3080c9e108089df,
0x4dc2004c234000145200f823902906a00160de201209e500409e7004458903a8233003cafb02058330378237074501207180002c0c11d27a17ba27698d23969ea200f800a278c1fe278414e277c14d277414c27ac13e7eec06f00009e827909e6276858501740d5368c053358c01c350c01b348c05150cc0444fcc05c4f4c0234ecc0ae3f4c1d83e4c1d63dcc1d53d4c13c0000de37a886a1370c235016400a278414e,
0x400d1a880021a840087a8803e38ec1c51a7c1ae1a6c1831a641811a5c1801a5417f1a4c17e4a6c16162cc00b15e801a3b6c042396c0ab16041fb15fc1f915f41f75e6c11a5c6c19b5bec1984aec09d4cec1041a7418408cc00f634c0073bec05a4d6c0d8161405d276c054161c041279c011279401016240ea27a40365eec0043d4c13c834c1be1a941d3162c13d7eec06f40481c600001202c0c11d16089dd0160059,
0x60d306f86a5074d01207180002c0c11d27a17ba2768582278403e00d53d3014823800346a2000869f06b869b060c6990604697060069505fc69305f86a100218b3002dea200f8edb0108e5b02ad79b046d71b06712bb027533b041069d0610233003d8d3001cefb016935b0360585017458701049e700449e5004058903a8f7307560d306f86a5074d01207180002c0c11d27a17ba2768582277c06400193b30424238,
0x4de2012058501749db0150587010458903a89e700449e500417bb00109e900d8f9307582370744f7307549eb04f901207180000480b03047458200f80354f4c05208e000d1a880021a7c1ae1a6c1831a641811a5c1801a5417f1a4c17e1a8400862cc00b7a8803e3b6c042396c0ab5e6c11c5c6c19d4aec09d4cec1041a7418408cc00f634c0073bec05a4d6c0d8161405d161c041279c011279401016240ea3dcc1d5,
0x400004809e85ee858300d800a278c14b278414a277c1492774148160803e276c054161c04116240ea279c01127940105eec00427a40367eec06f27ac13e00001202c0c11d00100cd1a881071a840914fc80af08e000008d40242be40a32bdc0a22bd40a12bcc0a060c800e39ec13539680875cec1a15c680db278800a278403e277c06427740582c040e108cc00f2bfc0822bf40e0634c0073bec05a4b6c0604d6c0d8,
0x49e700449e5004011a00a411d0010f7307560d306f86a5074d012071811f02300000480b0327a17ba00d8013370c059514802808d000037880c008e40a47a8c00808cc00f2bec08160cc0de3fc81d908dc1d140481c60000b036348e5a62c86a101080064ecc10908e000d3d4c13c834c1be0000b0338e86a300f800a278c14b278414a277c1492774148276c054161c041279c011279401016240ea27ac13e7eec06f,
0x469505fc69305f823300498b3002c6a300f8edb01a8e3b04c579b01016fb06646a5074cff207640002c0c11b1a809e5015000a279c19f279419e27ac13e00009e827689dc27789e0278971b01200354f4c05208e000d1a880021a840421a7c1ae1a6c1831a641811a5c1801a5417f1a4c17e62cc00b3b6c0ad396c1344cec1044aec09d160c0361a74184161405d08cc00f276c054634c007161c04116240ea3bec13a,
0x406d08e4006504c03c4ecc04f08cc02608dc1d13ec81d73d4c13c00018721a6403c000023501b4239001941300ed3b3013823300982370744fb2075cf5304f000061c869700ec00008d406d08e4006504c03a4ecc04d08cc02608dc1d13ec81d73d4c13c00018721a5403a000023501b4239001941300e53b3013023300982370744fb2075cf5304f000061c869300e40021a741841a7c1ae1a6c1831a641811a5c180,
0x41d700002381a7c02e000023501b4239001941300b93b3014069e000869b00b069900f069700ec69500e869300e469d0610233009987300746a300f8e9b02b0e3b04c575b018d6fb06689e600289e50150afb02058330378e5b02a971b01202370744fb2075cf5304f06a5074c9eb04f80002c0c11b27a09da27709de27809e21a8002c0000235008c23900b13d200e02370744f7307540002be82321a6c02c0000235,
0x5fbb01bc9eb04f811f02300000480b0327a0e3a3a6c054004d45200a0dc303598b3035c9e400289e7018d75a02b0e9a007587201b4d830431ea30020d43006d3d3008cda3014d43301106a000b09e300609e1005c9df00589dd00549db00517ba00d811a00a411d0010ff207649eb04f8fb2075c11f0230fd30760f7307540000480b0327a0235504803e00002350110233009543201f941300b82370744fd30760fb2,
0x41a3161c049396c0aa5c6c0481a8002c278c0182784017277c0162774015276c0145ee8036046802904740047eec06f047c08c00001202c0c9e83a689e5016000763480423bec11362cc00b4ae802a3b6c06a16081b0162408d5e6c040279000a279c063160410315fc10215f410115ec1005d680ac4be8069161c049396c0aa5c6c0481a8002c278c0182784017277c0162774015276c0145ee803604680290474004,
0x48cd03b800901d046c012846b01e92420158467012c469019c0070004471000c0007a88d223508d62360c8c62320dc3378846e001004a00308cf01fc8cd0159642029568203948cb01c08c505108c3050c002001446a012800904c046d025400700048d100240007a88d42360c8c62320dc3378846e00104684908056001cefb00d18d2010935b03618b3002c5830328edb01a92fb0724589023458502d179b010175a,
0x40b2230c0b111a0075119c076232c03f11ac037002413011b4095233c09e23340da580c065468c057490c12e5a8c12f001004a11bc15a16100d8378c0594d68034160c17637080133be80074cec1cc514802863480423b6c1bb23440097a8c008348c0514ecc0ae358c01c4fcc05c231c0772324090350c01b4f4c0233fc81d93dcc1d53e4c1d63d4c13c0000b03046c9e81618e5a1a84235360d79b16218b200dc1df,
0x413c047c08c00001202c0c9e808d400c01a0469025046701e51e2038d242039c002001400900fc0070004471000c0007a88d62360c8c6232046c11b8de3001046a00fc074119c04611a404700004703588d8323188c811b846a002403f00308c504488c3063564203508cf01888cd01548cb00fd68303996630215623020d60301948d10025ea300208c701dc8c902400001a84d423588da2360cdc2001400c00308c5,
0x446d03c52ba00a85820410585032d33a02b4eda002d8b200dc589082979a06989e600289e50160e9b01508c902408c701dcd8200f541200f8da3014cd630070d43006ce3b00bcd23014543301113f301713d3008d81301ad3b302b85870124e5b02a971b012000700042390429ea300206a000b09e300609e1005c9df00589dd00549db00517ba00d811a00a411d0011fbb01bc9eb04f8fd30760f930758f730754f53,
0x587200990120718ff20764fb2075c0002c0c11b1620233003000a2794040279c0635e6806a5d680ac3b6800b3a6801d62c801261c802608c800008d400c08e410a7a8c0081a8002c278c0182784017277c0162774015276c0145ee80360468029047400427ac13e3fc81d93ec81d708dc1d1047c08c00001202c0c9e80028070002403223281de460c0ba11a803f001400c370c05937880c0634c0073bec11311bc0f2,
0x4b03046c58808d45841a4c02c00086990604697060069505fc69305f86a5074c0001a706a01a8869e1a698b200a000b62c80283b6c06a514c0135e6c11d370c059378801208d000008e410a7a8c05e3fc81d908dc1d10000b03046c9e908c86a100480073bec13a63480c05eec09f0000b03046c9e908e0de2004802d160810416140cb161c07c4d680344ce80ad4be80693be80073b6800b3a6801d634800f62c8012,
0x4f73075423707460d306f80002c0c11b16206a008e002c036058300b458701f135a00d12fa01a4efa001ce9a00758d2011587200ed473026501207180002c0c11b1620235161069700d80d8160c02d161c07c4d680344be80693be80073a6801d634804561c803a51cc09840481c60000b03046c58808d45841a54032036058300b458701f135a00d12fa01a4efa001ce9a00758d2011587200e5473025d0120718000,
0x469301313f202bd3d200d53b2001823800b06a1004869d0610233003058905409e8002811a00a411d001011f0231fbb01bcf5304f0f730754f9307586a5074c0000480b0300100d8160c02d161c07c4d680344be80693be80073a6801d634804561c803c51cc09a1a600021a5c0361a540321a4c02c16140cb4ce80ad3b6800b62c80281a6c0384f4c02308d00001a7c02e1a8c00d1a7418408cc00c40481c61a941d3,
0x41c63dcc1d53d4c13c08dc1d1834c1be00009e908e17bb004801a162417b161c17a1614179162c13d0000de315e857c15f8580160935a00300042c0800a000012000100712c0408e2bfc1522bf42182bec1512be42172bdc2162bd42152bcc2141a881532c141d4834c1be7eec06f0000b02002816b160809d161c0c916140c84b681c84ae813439e80cd39680521a880021a7c0501a6c07d1a6404f1a5c04e1a5404d,
0x41d63dcc1d53d4c13c834c1be00009e908e0001006cd4203fc58802745870590585058c6a000092ba022129a03a0699026869702646950260693025ce5b003869b00e0e3b00bd472011583300913d3008d81301ac234000069d0610233003d8d3001cefb04ed35a00305830560581055c57f055857d055457b0550de2027c9e300609e1005c9df00589dd00549db00506a3003469f00b86a5074c1200010b020029012,
0x446f03d046d03cc46b02e846901cc46701c91e2038d18206f40020014d82023c005017cdc305e133b073ceda002d8b200a06a1006cd2205940090868d6205b0d4203fc588044d2da04d92ba022129a03a0e7b006469d042ce5b003869b00e0e3b00bd853010d3f3017183300913d3008d81301acefa001c234026d8d20300de303757bb004869f00b86a300340070004471000c8d10025ea301781200010b020028f93,
0x46a003ac00702a458900089e90004b0200280003788005000ce5b0038e3b00bd833009181301acefa001c234026d8d20300f5304f0f730754b020028000378823800140884aec113162400204800040000e5a3bece3a000c219048000427a4001000058900080021a7c0501a740611a6c07d1a6404f1a5c04e1a5404d1a4c04c1a8c1591a8410a4ec800608e00017a8c05e1a941d304800043d4c13c00009e90004068,
0x417015f416f15ec16e16140b7161c041279c01127940101624002162c13d27a4001048000400017ba160931b001802661cc01d08c80003a6c1ca08d406b4be80ca604802f160809d38e80034ae808816140b7161c041279c011279401008e41242be40212bec0222bdc0202bd401f2bcc01e63480313ec81d72c0800a08dc1d104800043d4c13c1624002378800527a400100017ba3bece5a000c00508e410a7a8c02b,
0x401c4fcc06c6148019350c01b3708013360803d39e81364f4c05b514802750480254b6c0607a8c00808c8000160c02a1a8010808d40244aec1c760c800e39680031a8c00d08e41242bec0222be40212bdc0202bd401f2bcc01e634803116140b7161c041279c011279401037880053f4c1d82c0800a04800043e4c1d63dcc1d53fc81d93ec81d7162400208dc1d1834c1be27a400100017ba3bec003006858105c457f,
0x4009055812000109df002000015fc008055412000109dd001800015f4006055012000109db000c00015ec00300617ba0004000278c001005d7ba0004000278400900597ba0004000277c00800557ba0004000277400600517ba0004000276c003036058300b535a0740efb000c587010458502dc9e700449e50040589000812000109e900040005ee80010354d2300ccda3014d43302c189200c0eba072d31b0018d63,
0x40a02bf40062bfc0072c04003048000408dc1d108cc0083dcc1d5000183300000e13788005634c0030000b01000c00f40481c6634c00300002330020082634c0030000aff001c0e0634c0030000afd00180072c0800a3bec00300018d3000c13b04800044d680030000efb000c00c378800515ec00315f4006160c00115fc0081604009000135a000c1580480004278c00100005830004157048000427840090000581,
0x409d1624002161c004160c00116140034ae8000000000003252ba0000000161c00403212ba0000000161400302201200010e5b00000004ae80000038b0200298330000000396c000041c6a102446a3056423800002350090af9028caf70288af50284af3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem w4_u : ¬ FormulaSat w4_f :=
  checkW_sound w4_f (unpack 10 w4_k) 14 w4_p (by decide +kernel)

theorem w4 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920937254556001455401326346240) t → 4 ≤ t :=
  lf 340282366920937254556001455401326346240 3 w4_r (by decide +kernel) w4_u

theorem w3 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938458759454587160855838720) t → 5 ≤ t :=
  e1 (T' := 340282366920937254556001455401326346240) (k := 4) 3 false 64 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) w4

theorem w2 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282362880240515315173023802204356608) t → 6 ≤ t :=
  e1 (T' := 340282366920938458759454587160855838720) (k := 5) 1 true 80 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) w3

theorem w7 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366841710300967556732436957102080) t → 2 ≤ t :=
  e2 (T0 := 340282366841710300949110269838224261120) (T1 := 340282366841710300967557013907638845440) (k := 0) 4 32 0 96 0 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

theorem w8 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938463463374325956791500800) t → 2 ≤ t :=
  e2 (T0 := 340282366920938463444927863358058659840) (T1 := 340282366920938463463374607427473244160) (k := 0) 4 32 0 64 0 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

theorem w6 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920630182675452856721305763840) t → 4 ≤ t :=
  e2 (T0 := 340282366841710300967556732436957102080) (T1 := 340282366920938463463374325956791500800) (k := 2) 3 64 0 48 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w7 w8

theorem w10 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920937254556001455401326346240) t → 2 ≤ t :=
  e2 (T0 := 340282366841710300949110269838224261120) (T1 := 340282366920938463463374607427473244160) (k := 0) 4 32 0 96 0 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

theorem w9 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920938458759454587160855838720) t → 4 ≤ t :=
  e2 (T0 := 340282366920937254556001455401326346240) (T1 := 340282366920938463463374325956791500800) (k := 2) 3 64 0 48 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w10 w8

theorem w5 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282366920876803542654241072945823744) t → 6 ≤ t :=
  e2 (T0 := 340282366920630182675452856721305763840) (T1 := 340282366920938458759454587160855838720) (k := 4) 1 80 0 48 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w6 w9

theorem w1 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282365573998040800160501982698668032) t → 8 ≤ t :=
  e2 (T0 := 340282362880240515315173023802204356608) (T1 := 340282366920876803542654241072945823744) (k := 6) 0 96 0 48 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) w2 w5

theorem w0 : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 7 (tb 340282364464789258490624400122986889216) t → 9 ≤ t :=
  e1 (T' := 340282365573998040800160501982698668032) (k := 8) 2 true 82 0 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) w1

def cw : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 14]⟩], 15⟩

end PEqualNP.Outside.V_meta_99406__k9

theorem PEqualNP.Outside.V_meta_99406__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464789258490624400122986889216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464789258490624400122986889216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_99406__k9.cw, by simp [PEqualNP.Outside.V_meta_99406__k9.cw, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩,
    PEqualNP.Outside.V_meta_99406__k9.w0⟩
