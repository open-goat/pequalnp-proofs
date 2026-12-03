import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127679__k14
namespace jn
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def b5 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 if conj then (a&&&b)&&&d else (a|||b)&&&d
def b6 (d a:Nat):Nat:=d^^^(d&&&a)
def g5 (d a:Nat):Prop:=a&&&d=a
def c6 (d a:Nat):Prop:=a≠0/\a≠d
def b3 (s:Finset Nat) (keep:Bool) (a:Nat):Finset Nat :=
 if keep then insert a s else s
inductive Run (d out:Nat):Nat->Finset Nat->Prop
 | done:Run d out 0 {out}
 | unary {s:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:Run d out s (insert (b6 d a) (b3 tail keep a))) :
  Run d out (s+1) (insert a tail)
 | binary {s:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:Run d out s (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  Run d out (s+1) (insert a (insert b tail))
inductive Read (d:Nat) (bank:List Nat):Nat->Prop
 | zero:Read d bank 0
 | full:Read d bank d
 | mem {a:Nat}:a∈bank->Read d bank a
theorem Read.old {d v:Nat} {bank:List Nat} (r:Read d bank v) (nc:c6 d v):v∈bank:=by
 cases r with
 | zero=>exact (nc.1 rfl).elim
 | full=>exact (nc.2 rfl).elim
 | mem h=>exact h
theorem Read.valid {d v:Nat} {bank:List Nat} (r:Read d bank v) (all:∀ x∈bank,g5 d x):g5 d v:=by
 cases r with
 | zero=>simp [g5]
 | full=>simp [g5]
 | mem hv=>exact all _ hv
theorem gh (d a b:Nat) (conj:Bool):g5 d (b5 d conj a b):=by
 cases conj <;> simp [g5,b5,Nat.and_assoc,Nat.and_self]
theorem gv (d a:Nat):g5 d (b6 d a):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [g5,b6,Nat.testBit_and,Nat.testBit_xor]
 cases d.testBit i <;> cases a.testBit i <;> decide
theorem cc {d a:Nat} (nc:c6 d (b6 d a)):c6 d a:=by
 constructor
 · intro e
   apply nc.2;simp [e,b6]
 · intro e
   apply nc.1;simp [e,b6]
theorem gm (d a:Nat):(d|||a)&&&d=d:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or]
 cases d.testBit i <;> simp
theorem cr {d a b:Nat} (cmp:Bool) (ha:g5 d a) (hb:g5 d b):c6 d (b5 d cmp a b)->a=0\/a=d\/b=0\/b=d\/a=b->b5 d cmp a b=a\/b5 d cmp a b=b:=by
 unfold g5 at ha hb;intro nc h
 rcases h with h | h | h | h | h
 · subst a
   cases cmp
   · exact Or.inr (by simpa [b5] using hb)
   · exact (nc.1 (by simp [b5])).elim
 · subst a
   cases cmp
   · exact (nc.2 (by simp [b5,gm])).elim
   · exact Or.inr (by rw [b5,if_pos rfl,Nat.and_comm d b,hb,hb])
 · subst b
   cases cmp
   · exact Or.inl (by simpa [b5] using ha)
   · exact (nc.1 (by simp [b5])).elim
 · subst b
   cases cmp
   · exact (nc.2 (by simp [b5,Nat.or_comm a d,gm])).elim
   · exact Or.inl (by simpa [b5] using ha)
 · subst b
   cases cmp <;> exact Or.inl (by simpa [b5] using ha)
inductive Step (d:Nat) (old:List Nat):Nat->Prop
 | existing {a:Nat}:Read d old a->Step d old a
 | unary {a:Nat}:Read d old a->Step d old (b6 d a)
 | binary {a b:Nat} (conj:Bool):Read d old a->Read d old b->Step d old (b5 d conj a b)
theorem Step.valid {d z:Nat} {bank:List Nat} (h:Step d bank z) (all:∀ x∈bank,g5 d x):g5 d z:=by
 cases h with
 | existing a=>exact a.valid all
 | unary a=>exact gv _ _
 | binary conj a b=>exact gh _ _ _ _
theorem gl {S:Finset Nat} {a z:Nat} (hz:z∈S) (ha:a≠z):b3 ((S.erase z).erase a) (decide (a∈S)) a=S.erase z:=by
 ext x
 by_cases i:a∈S
 · by_cases e:x=a
   · subst x
     simp [b3,i,ha]
   · simp [b3,i,e]
 · have no:a∉S.erase z:=fun hm=>i (Finset.mem_of_mem_erase hm)
   simp [b3,i,Finset.erase_eq_of_notMem no]
theorem pull {d b4 z s:Nat} {bank:List Nat} {S:Finset Nat} (all:∀ a∈bank,g5 d a) (h:Step d bank z) (contains:∀ x∈S,x∈z :: bank) (nz:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=s+1/\(∀ x∈R,x∈bank)/\(∀ x∈R,c6 d x)/\Run d b4 q R:=by
 by_cases old:z∈bank
 · exact ⟨s,S,by omega,fun x hx=>by
    rcases List.mem_cons.mp (contains x hx) with rfl | hm
    · exact old
    · exact hm,nz,run⟩
 by_cases active:z∈S
 · have useful:=nz z active
   have prev (w:Nat) (hw:w∈S.erase z):w∈bank:=by
    rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
    · exact ((Finset.mem_erase.mp hw).1 eq).elim
    · exact hm
   cases h with
   | existing r=>exact (old (r.old useful)).elim
   | unary r =>
    rename_i a;have nna:=cc useful;have ma:=r.old nna
    have az:a≠b6 d a:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    let R:=(S.erase (b6 d a)).erase a;refine ⟨s+1,insert a R,le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact ma
      · exact prev x (Finset.mem_of_mem_erase hi)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hi
      · exact nna
      · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    · refine Run.unary a (decide (a∈S)) (by simp [R]) (by simp [R,Ne.symm az]) useful ?_
      rw [show b3 R (decide (a∈S)) a=S.erase (b6 d a) from gl active az,
       Finset.insert_erase active]
      exact run
   | binary cmp ra rb =>
    rename_i a b;have va:=ra.valid all;have vb:=rb.valid all
    have clean:¬ (a=0\/a=d\/b=0\/b=d\/a=b):=by
     intro hs
     rcases cr cmp va vb useful hs with eq | eq
     · have na:c6 d a:=eq▸useful
       exact old (eq.symm▸ra.old na)
     · have nb:c6 d b:=eq▸useful
       exact old (eq.symm▸rb.old nb)
    push Not at clean
    have ma:=ra.old ⟨clean.1,clean.2.1⟩;have mb:=rb.old ⟨clean.2.2.1,clean.2.2.2.1⟩;let r:=b5 d cmp a b
    have an:a≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp ma)
    have bn:b≠r:=fun eq=>old ((congrArg (fun x:Nat=>x∈bank) eq).mp mb)
    let R:=((S.erase r).erase a).erase b;refine ⟨s+1,insert a (insert b R),le_rfl,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ma
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact mb
      exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hm
      · exact ⟨clean.1,clean.2.1⟩
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact ⟨clean.2.2.1,clean.2.2.2.1⟩
      exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
    · refine Run.binary a b cmp (decide (a∈S)) (decide (b∈S))
       clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R,r,Ne.symm an,Ne.symm bn]) useful ?_
      change Run d b4 s (insert r (b3 (b3 R (decide (b∈S)) b) (decide (a∈S)) a))
      have restoreB:b3 R (decide (b∈S)) b=(S.erase r).erase a:=by
       by_cases hb:b∈S
       · have hb':b∈(S.erase r).erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2,Finset.mem_erase.mpr ⟨bn,hb⟩⟩
         rw [b3,if_pos (by simpa only [decide_eq_true_eq] using hb)]
         exact Finset.insert_erase hb'
       · have absent:b∉(S.erase r).erase a:=fun hm=>hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
         simp [b3,hb,R,Finset.erase_eq_of_notMem absent]
      rw [restoreB,gl active an,Finset.insert_erase active];exact run
 · refine ⟨s,S,by omega,fun x hx => ?_,nz,run⟩
   rcases List.mem_cons.mp (contains x hx) with eq | h
   · exact (active (eq▸hx)).elim
   · exact h
end b0
namespace b0
theorem Run.agree {d out s:Nat} {ws:Finset Nat} (run:Run d out s ws) (p n:Nat) (pd:d.testBit p=d.testBit n) (agree:∀ w∈ws,w.testBit p=w.testBit n):out.testBit p=out.testBit n:=by
 induction run with
 | done=>exact agree _ (Finset.mem_singleton_self _)
 | unary a keep an fresh good c9 ih =>
  apply ih;intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have h:=agree a (Finset.mem_insert_self _ _)
    simp only [b6,Nat.testBit_xor,Nat.testBit_and,pd,h]
  · apply agree
    cases keep
    · exact Finset.mem_insert_of_mem hz
    · exact hz
 | binary a b conj ka kb ab an bn fresh good c9 ih =>
  apply ih;intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · have ha:=agree a (Finset.mem_insert_self _ _)
    have hb:=agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases conj <;> simp [b5,Nat.testBit_and,Nat.testBit_or,pd,ha,hb]
  · apply agree
    cases ka <;> cases kb <;> simp only [b3,Bool.false_eq_true,ite_false,ite_true] at hz
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    · exact Finset.mem_insert_of_mem hz
    · rcases Finset.mem_insert.mp hz with rfl | ht
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    · exact hz
inductive f5 (d:Nat) (h4:List Nat):Nat->List Nat->Prop
 | raw:f5 d h4 0 h4
 | step {p:Nat} {bank:List Nat} {z:Nat} :
  f5 d h4 p bank->Step d bank z->f5 d h4 (p+1) (z :: bank)
theorem f5.valid {d p:Nat} {h4 bank:List Nat} (h:f5 d h4 p bank) (raw:∀ z∈h4,g5 d z):∀ x∈bank,g5 d x:=by
 induction h with
 | raw=>exact raw
 | step _ new ih =>
  intro z hz
  rcases List.mem_cons.mp hz with rfl | inBank
  · exact new.valid ih
  · exact ih _ inBank
theorem f5.reduce {d p s b4:Nat} {h4 bank:List Nat} {S:Finset Nat} (h:f5 d h4 p bank) (raw:∀ z∈h4,g5 d z) (active:∀ x∈S,x∈bank) (nontrivial:∀ x∈S,c6 d x) (run:Run d b4 s S):∃ q R,q<=p+s/\(∀ x∈R,x∈h4)/\Run d b4 q R:=by
 induction h generalizing s S with
 | raw=>exact ⟨s,S,by simp,active,run⟩
 | step prev new ih =>
  obtain ⟨q,R,cost,support,nt,short⟩ :=
   pull (prev.valid raw) new active nontrivial run
  obtain ⟨r,T,smaller,atRoot,final⟩:=ih support nt short
  exact ⟨r,T,by omega,atRoot,final⟩
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def d3 (d:Nat) (w:List Nat) (g:Gate):Nat :=
 match g.op,g.inputs with
 | .and,[]=>d
 | .or,[]=>0
 | .not,l=>b6 d (w.getD (l.headD w.length) 0)
 | .and,[i]=>w.getD i 0
 | .or,[i]=>w.getD i 0
 | .and,i :: j :: _=>b5 d true (w.getD i 0) (w.getD j 0)
 | .or,i :: j :: _=>b5 d false (w.getD i 0) (w.getD j 0)
 | _,_=>0
theorem h5 (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (i:Nat):Read d bank (w.getD i 0):=by
 by_cases hi:i < w.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact .mem (inBank _ (List.getElem_mem _))
 · rw [List.getD_eq_default _ _ (by omega)]
   exact .zero
theorem cp (d:Nat) {w bank:List Nat} (inBank:∀ x∈w,x∈bank) (g:Gate):Step d bank (d3 d w g):=by
 cases op:g.op
 all_goals try exact .existing .zero
 case and =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d3,op,h] using (Step.existing Read.full:Step d bank d)
  · simpa [d3,op,h] using Step.existing (h5 d inBank i)
  · simpa [d3,op,h] using Step.binary true (h5 d inBank i) (h5 d inBank j)
 case or =>
  rcases h:g.inputs with _ | ⟨i,_ | ⟨j,js⟩⟩
  · simpa [d3,op,h] using (Step.existing Read.zero:Step d bank 0)
  · simpa [d3,op,h] using Step.existing (h5 d inBank i)
  · simpa [d3,op,h] using Step.binary false (h5 d inBank i) (h5 d inBank j)
 case not =>
  simpa [d3,op] using Step.unary (h5 d inBank (g.inputs.headD w.length))
 all_goals simpa [d3,op] using (Step.existing Read.zero:Step d bank 0)
def l5 (d:Nat) (gs:List Gate) (w:List Nat):List Nat :=
 gs.foldl (fun l g=>l++[d3 d l g]) w
theorem w9 (d:Nat) (raw:List Nat) (gs:List Gate):∀ {p:Nat} {w bank:List Nat},f5 d raw p bank->(∀ x∈w,x∈bank)->∃ finished,f5 d raw (p+gs.length) finished/\(∀ x∈l5 d gs w,x∈finished):=by
 induction gs with
 | nil=>intro p w bank prev supply; exact ⟨bank,by simpa using prev,supply⟩
 | cons g gs ih =>
  intro p w bank prev supply;let out:=d3 d w g;have step:f5 d raw (p+1) (out :: bank) := .step prev (cp d supply g)
  have kept:∀ x∈w++[out],x∈out :: bank:=by
   intro x hx
   rcases List.mem_append.mp hx with hm | h
   · exact List.mem_cons_of_mem _ (supply _ hm)
   · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
  obtain ⟨fin,ready,values⟩:=ih step kept;refine ⟨fin,?_,values⟩
  rw [show p+(g :: gs).length=p+1 + gs.length from by simp; omega]
  exact ready
theorem p5 (w:Option Nat) (k:Nat):(w.getD 0).testBit k=(w.map (·.testBit k)).getD false:=by
 cases w <;> simp
theorem dv (d:Nat) (g:Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (hop:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) (len:g.inputs.length<=2):(d3 d w g).testBit i=g.op.eval (g.inputs.map fun j=>(w.map (·.testBit i)).getD j false):=by
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 rcases hop with op | op | op
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d3,op,h,GateOp.eval,hi]
   · simp [d3,op,h,GateOp.eval,p5]
   · simp [d3,b5,op,h,GateOp.eval,Nat.testBit_and,hi,p5]
   · simp [h] at len
 · rcases h:g.inputs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩
   · simp [d3,op,h,GateOp.eval]
   · simp [d3,op,h,GateOp.eval,p5]
   · simp [d3,b5,op,h,GateOp.eval,Nat.testBit_and,Nat.testBit_or,hi,p5]
   · simp [h] at len
 · cases h:g.inputs with
   | nil=>simp [d3,op,h,GateOp.eval,b6,List.getD_eq_default,hi]
   | cons a rest=>simp [d3,op,h,GateOp.eval,b6,Nat.testBit_xor,Nat.testBit_and,hi,p5]
theorem bz (d:Nat) (gs:List Gate) (w:List Nat) (i:Nat) (hi:d.testBit i=true) (fan:∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2):(l5 d gs w).map (·.testBit i)=(⟨gs,0⟩:Circuit).wires (w.map (·.testBit i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih =>
  have good:=fan g List.mem_cons_self
  change (l5 d gs (w++[d3 d w g])).map (·.testBit i) =
   (⟨gs,0⟩:Circuit).wires _
  rw [ih _ (fun t ht=>fan t (List.mem_cons_of_mem _ ht))]
  simp [dv _ _ _ _ hi good.1 good.2]
end b0
namespace b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem y9 {C:Circuit} (fan:FanInTwo C) {d out k:Nat} {raw:List Nat} {q5:Fin k->List Bool} (domain:∀ i,d.testBit i=true↔i < k) (rawValid:∀ v∈raw,g5 d v) (rawBits:∀ i,raw.map (·.testBit i.val)=q5 i) (b4:∀ i,C.eval (q5 i)=out.testBit i.val) (masked:g5 d out) (nontrivial:c6 d out):∃ p S,p<=C.size/\(∀ x∈S,x∈raw)/\Run d out p S:=by
 obtain ⟨bank,arrived,supplies⟩:=w9 d raw C.gates f5.raw (fun _ h=>h)
 let root:=(l5 d C.gates raw).getD C.output 0
 have target_eq:root=out:=by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases hi:i < k
  · have step:=bz d C.gates raw i ((domain i).mpr hi) fan
    have output:=congrArg (fun ws:List Bool=>ws.getD C.output false) step
    rw [rawBits ⟨i,hi⟩] at output
    have bits:((l5 d C.gates raw).map (·.testBit i)).getD C.output false=root.testBit i:=by
     simp [root,p5]
    rw [bits] at output;exact output.trans (b4 ⟨i,hi⟩)
  · have off:d.testBit i=false:=by
     cases e:d.testBit i
     · rfl
     · exact (hi ((domain i).mp e)).elim
    have root_masked:g5 d root:=by
     by_cases rvalid:C.output < (l5 d C.gates raw).length
     · apply arrived.valid rawValid
       apply supplies;dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
     · have zero:root=0:=List.getD_eq_default _ _ (by omega)
       simp [g5,zero]
    have both (a:Nat) (m:g5 d a):a.testBit i=false:=by
     have h:=congrArg (fun a=>a.testBit i) m
     simpa [Nat.testBit_and,off] using h.symm
    exact (both _ root_masked).trans (both _ masked).symm
 have root_member:root∈bank:=by
  by_cases rvalid:C.output < (l5 d C.gates raw).length
  · apply supplies
    dsimp [root];rw [List.getD_eq_getElem _ _ rvalid];exact List.getElem_mem _
  · have zero:root=0:=List.getD_eq_default _ _ (by omega)
    exact (nontrivial.1 (target_eq.symm.trans zero)).elim
 have active:∀ x∈({out}:Finset Nat),x∈bank:=by
  intro x hx;rw [Finset.mem_singleton.mp hx,← target_eq];exact root_member
 have nc:∀ x∈({out}:Finset Nat),c6 d x:=by
  intro x hx;exact (Finset.mem_singleton.mp hx).symm▸nontrivial
 obtain ⟨p,S,cost,atRoot,run⟩:=arrived.reduce rawValid active nc Run.done
 exact ⟨p,S,by simpa [Circuit.size] using cost,atRoot,run⟩
end b0
namespace g7.f6
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 (d out:Nat) (src:Finset Nat) (wire row:Nat):Prop :=
 d.testBit row=true/\∃ q,d.testBit q=true/\out.testBit row≠out.testBit q /\
  ∀ t∈src,t≠wire->t.testBit row=t.testBit q
def j6 (d out:Nat) (src:Finset Nat) (i j:Nat):Prop :=
 i≠j/\∃ x y,f7 d out src i x/\f7 d out src j x /\
  f7 d out src i y/\f7 d out src j y /\
  (i.testBit x≠i.testBit y\/j.testBit x≠j.testBit y)
def l9 (rel:Nat->Nat->Prop) (src:Finset Nat) (k:Nat):Prop :=
 ∃ c:Nat->Nat,(∀ t∈src,c t < k)/\∀ i∈src,∀ j∈src,rel i j->c i≠c j
theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {S k} (h:l9 R S k) (a:Nat):l9 R (insert a S) (k+1):=by
 obtain ⟨c,lt,diff⟩:=h
 refine ⟨fun i=>if i=a then k else c i,?_,?_⟩
 · intro t ht
   by_cases e:t=a
   · simp [e]
   · have mem:=(Finset.mem_insert.mp ht).resolve_left e
     simpa [e] using Nat.lt_succ_of_lt (lt t mem)
 · intro i hi j hj hrel
   by_cases x:i=a <;> by_cases y:j=a
   · subst i; subst j; exact (ir a hrel).elim
   · have mem:=(Finset.mem_insert.mp hj).resolve_left y
     simpa [x,y] using Nat.ne_of_gt (lt j mem)
   · have mem:=(Finset.mem_insert.mp hi).resolve_left x
     simpa [x,y] using Nat.ne_of_lt (lt i mem)
   · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
      j ((Finset.mem_insert.mp hj).resolve_left y) hrel
theorem m0 {R Q:Nat->Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (h:l9 Q B k):l9 R A k:=by
 obtain ⟨c,lt,diff⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
theorem jy {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem d9 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v4 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r8 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t4 (a:Nat) (tail:Finset Nat):=insert a tail
def x4 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q3,Finset.mem_insert,j4,or_assoc]
theorem j8 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j4]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j6 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j6 d out S i j):j6 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j8.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d9 dr,d9 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:l9 (j6 d out (x4 d a keep tail)) (x4 d a keep tail) k):l9 (j6 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t4 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l3 d a) _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x4]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j8.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r4 (K:=K) (l3 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l3,ua,va] using ne
   · intro u hu p sp
     exact n4 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,d9 sp.1,d9 sq.1] using diff
     · simpa [l3,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j4,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q3 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q3 d a b c ka kb tail,z≠h6 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h7.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h6,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [g9]) ai
      have eb:=same b (by simp [g9]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h6,inside])
  · subst z
    apply same b (by simp [g9])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [g9])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jy c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [g9]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h6,d1 c dr,d1 c dq,←eb] using change
   have fact:=v4 c _ _ _ g
   exact ⟨by simpa [h6,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [g9]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h6,d1 c dr,d1 c dq,←ea] using change
     have fact:=r8 c _ _ _ g
     exact ⟨by simpa [h6,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h6,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:l9 (j6 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):l9 (j6 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
 let K:=r7 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈g9 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [g9,eb]
  · simp [g9,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (g9 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (h6 d a b c) _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h6,inside,q3]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h7.mpr (by simp [h6,inside,ti])
 · intro i hi j hj edge
   apply r4 (K:=K) (h6 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h6,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
inductive l2 (d out:Nat):Nat->Finset Nat->Prop
 | done:l2 d out 0 {out}
 | unary {b tail} (a:Nat) (keep:Bool) (an:a∉tail)
  (fresh:b6 d a∉insert a tail) (useful:c6 d (b6 d a))
  (c9:l2 d out b (insert (b6 d a) (b3 tail keep a))) :
  l2 d out b (insert a tail)
 | binary {n tail} (a b:Nat) (c ka kb:Bool) (ab:a≠b) (an:a∉tail) (bn:b∉tail)
  (fresh:b5 d c a b∉insert a (insert b tail)) (useful:c6 d (b5 d c a b))
  (c9:l2 d out n (insert (b5 d c a b) (b3 (b3 tail kb b) ka a))) :
  l2 d out (n+1) (insert a (insert b tail))
theorem l2.oldRun {d out n S} (h:l2 d out n S):∃ s,Run d out s S:=by
 induction h with
 | done=>exact ⟨0,.done⟩
 | unary a keep an fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.unary a keep an fresh u run⟩
 | binary a b c ka kb ab an bn fresh u _ ih =>
  obtain ⟨s,run⟩:=ih;exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem l2.color {d out b S} (h:l2 d out b S):∃ k,l9 (j6 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_⟩,by simp⟩
  intro i hi j hj e;have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x5 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t4,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore a
      simpa [t4,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v8 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [g9,r7,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore b
      simpa [g9,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) (h8 (n5 _ _ _) hcore b) a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end g7.f6
namespace c3
open b0
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open g7.f6
inductive j0 (d out:Nat):Nat->Nat->Finset Nat->Prop
 | done:j0 d out 0 0 {out}
 | unary {s u:Nat} {tail:Finset Nat} (a:Nat) (keep:Bool)
  (notTail:a∉tail) (fresh:b6 d a∉insert a tail)
  (useful:c6 d (b6 d a))
  (c9:j0 d out s u (insert (b6 d a) (b3 tail keep a))) :
  j0 d out s (u+1) (insert a tail)
 | binary {s u:Nat} {tail:Finset Nat} (a b:Nat) (conj ka kb:Bool)
  (distinct:a≠b) (aNew:a∉tail) (bNew:b∉tail)
  (fresh:b5 d conj a b∉insert a (insert b tail))
  (useful:c6 d (b5 d conj a b))
  (c9:j0 d out s u (insert (b5 d conj a b) (b3 (b3 tail kb b) ka a))) :
  j0 d out (s+1) u (insert a (insert b tail))
theorem j0.binRun {d out b u:Nat} {S:Finset Nat} (r:j0 d out b u S):l2 d out b S:=by
 induction r with
 | done=>exact .done
 | unary a k na fresh useful _ ih=>exact .unary a k na fresh useful ih
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  exact .binary a b op ka kb ne na nb fresh useful ih
theorem jk {d out s:Nat} {S:Finset Nat} (r:Run d out s S):∃ b u,b+u=s/\j0 d out b u S:=by
 induction r with
 | done=>exact ⟨0,0,rfl,.done⟩
 | unary a k na fresh useful _ ih =>
  obtain ⟨b,u,n9,run⟩:=ih
  exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
 | binary a b op ka kb ne na nb fresh useful _ ih =>
  obtain ⟨bb,u,n9,run⟩:=ih
  exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem gp {d out s:Nat} {raw:List Nat} {S:Finset Nat} (r:Run d out s S) (sub:∀ w∈S,w∈raw) (essential:∀ x∈raw,∃ i j,d.testBit i=d.testBit j/\out.testBit i≠out.testBit j/\∀ w∈raw,w≠x->w.testBit i=w.testBit j):S=raw.toFinset:=by
 ext x;simp only [List.mem_toFinset]
 refine ⟨sub x,fun xraw => ?_⟩
 by_contra missing
 obtain ⟨i,j,dom,diff,other⟩:=essential x xraw
 exact diff (r.agree i j dom (fun w hw=>other w (sub w hw) (fun eq=>missing (eq▸hw))))
def b2:List Nat->Bool
 | []=>true
 | [_]=>true
 | a :: b :: rest=>Nat.blt a b&&b2 (b :: rest)
theorem y3 {a b:Nat} (h:Nat.blt a b=true):a < b:=Nat.le_of_ble_eq_true h
theorem kg {a b:Nat} (h:Nat.ble a b=true):a<=b:=Nat.le_of_ble_eq_true h
theorem v1 {l:List Nat} (h:(!l.isEmpty)=true):l≠[]:=by
 cases l <;> simp at h ⊢
theorem d4 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):∀ x∈l,a < x:=by
 induction l generalizing a with
 | nil=>intro x hx; cases hx
 | cons b rest ih =>
  simp only [b2,Bool.and_eq_true] at h;have hab:a < b:=y3 h.1;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact hab
  | inr mem=>exact Nat.lt_trans hab (ih h.2 x mem)
theorem d0 {l:List Nat} (h:b2 l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a rest ih =>
  cases rest with
  | nil=>exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
  | cons b tail =>
   have hlt:=d4 h;simp only [b2,Bool.and_eq_true] at h
   exact List.nodup_cons.mpr ⟨fun mem=>Nat.lt_irrefl a (hlt a mem),ih h.2⟩
theorem f3 {a:Nat} {l:List Nat} (h:b2 (a :: l)=true):b2 l=true:=by
 cases l with
 | nil=>rfl
 | cons b rest=>simp only [b2,Bool.and_eq_true] at h; exact h.2
theorem d8 {a:Nat} {l:List Nat} (hlt:∀ x∈l,a < x) (hl:b2 l=true):b2 (a :: l)=true:=by
 cases l with
 | nil=>rfl
 | cons b rest =>
  have hab:a < b:=hlt b (List.mem_cons_self ..);have hblt:Nat.blt a b=true:=Nat.ble_eq_true_of_le hab;simp [b2,hblt,hl]
def c8:List Nat->Nat->List Nat
 | [],_=>[]
 | w :: ws,m=>match Nat.beq m 0 with | true=>[] | false=>match Nat.beq (Nat.land m 1) 1 with | true=>w :: c8 ws (Nat.shiftRight m 1) | false=>c8 ws (Nat.shiftRight m 1)
theorem g8 {ws:List Nat} {m:Nat}:∀ x∈c8 ws m,x∈ws:=by
 induction ws generalizing m with
 | nil=>intro x hx; cases hx
 | cons w ws ih =>
  intro x hx;simp only [c8] at hx
  split at hx
  · cases hx
  · split at hx
    · cases List.mem_cons.mp hx with
      | inl h=>subst h; exact List.mem_cons_self ..
      | inr h=>exact List.mem_cons_of_mem w (ih x h)
    · exact List.mem_cons_of_mem w (ih x hx)
theorem g3 {ws:List Nat} {m:Nat} (h:b2 ws=true):b2 (c8 ws m)=true:=by
 induction ws generalizing m with
 | nil=>rfl
 | cons w ws ih =>
  simp only [c8]
  split
  · rfl
  · split
    · apply d8
      · intro x hx; exact d4 h x (g8 x hx)
      · exact ih (f3 h)
    · exact ih (f3 h)
def full:Nat:=18446744073709551615
def b4:Nat:=13298435416962957319
def h4:List Nat:=[12297829382473034410,14757395258967641292,17361641481138401520,
 18374966859414961920,18446462603027742720,18446744069414584320]
def q5 (r:Fin 64):List Bool:=List.ofFn (fun i:Fin 6=>r.val.testBit i.val)
theorem dom:∀ i,full.testBit i=true↔i < 64:=by
 intro i
 have mask:full=2^64 - 1:=by decide
 rw [mask,Nat.testBit_two_pow_sub_one];simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem jt {C:Circuit} (fan:FanInTwo C) (rep:∀ i:Fin 64,C.eval (q5 i)=b4.testBit i.val):∃ b u,b+u<=C.size/\j0 full b4 b u h4.toFinset:=by
 have rawValid:∀ x∈h4,g5 full x:=by unfold g5; decide
 have rawBits:∀ i:Fin 64,h4.map (·.testBit i.val)=q5 i:=by decide
 obtain ⟨p,S,le,sub,run⟩:=y9 fan dom rawValid rawBits rep (by unfold g5; decide) (by unfold c6; decide)
 have ess:∀ x∈h4,∃ i j:Fin 64,b4.testBit i.val≠b4.testBit j.val /\
  ∀ w∈h4,w≠x->w.testBit i.val=w.testBit j.val:=by decide
 have equal:S=h4.toFinset:=gp run sub (fun x hx=>by
  obtain ⟨i,j,ne,other⟩:=ess x hx
  exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
 obtain ⟨b,u,c,r⟩:=jk run
 exact ⟨b,u,by omega,equal▸r⟩
end c3
namespace c3
open b0
def f4 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>if w<=h then w :: h :: t else h :: f4 w t
theorem cn {w x:Nat} (l:List Nat):x∈f4 w l↔x=w\/x∈l:=by
 induction l with
 | nil=>simp [f4]
 | cons h t ih =>
  by_cases le:w<=h
  · simp [f4,le]
  · simp [f4,le,ih,or_comm,or_left_comm]
def c9 (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 f4 w (l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)))
theorem w8 {l w a b ka kb x}:x∈c9 l w a b ka kb↔x=w\/(x∈l/\(x≠a\/ka=true)/\(x≠b\/kb=true)):=by
 simp [c9,cn,Bool.and_eq_true,Bool.or_eq_true,and_assoc]
theorem jb {S:Finset Nat} {l:List Nat} {a w:Nat} {keep:Bool} (eq:l.toFinset=insert a S) (missing:a∉S):(c9 l w a a keep keep).toFinset=insert w (b0.b3 S keep a):=by
 ext x;rw [List.mem_toFinset,w8,← List.mem_toFinset,eq]
 cases keep <;> by_cases same:x=a <;> simp_all [b0.b3]
theorem hy {S:Finset Nat} {l:List Nat} {a b w:Nat} {ka kb:Bool} (eq:l.toFinset=insert a (insert b S)) (ne:a≠b) (na:a∉S) (nb:b∉S):(c9 l w a b ka kb).toFinset=insert w (b0.b3 (b0.b3 S kb b) ka a):=by
 ext x;rw [List.mem_toFinset,w8,← List.mem_toFinset,eq]
 cases ka <;> cases kb <;> by_cases sa:x=a <;> by_cases sb:x=b <;>
  simp_all [b0.b3,or_comm,or_left_comm]
theorem hh (l:List Nat) (w a b:Nat) (ka kb:Bool):c9 l w b a kb ka=c9 l w a b ka kb:=by
 simp only [c9,Bool.and_comm]
theorem fm (d a b:Nat) (op:Bool):b5 d op b a=b5 d op a b:=by
 cases op <;> simp [b5,Nat.and_comm,Nat.or_comm]
def d5 (d:Nat) (l:List Nat) (z:Nat):=z != 0&&z != d && !l.contains z
theorem fx {d z} {l:List Nat} (nc:c6 d z) (new:z∉l.toFinset):d5 d l z=true:=by
 have h:z∉l:=by simpa using new
 simp [d5,h,nc.1,nc.2]
def g0:=[false,true]
def m1 (w:Nat):List Nat->List Nat
 | []=>[w]
 | h :: t=>match Nat.ble w h with | true=>w :: h :: t | false=>h :: m1 w t
theorem cd (w:Nat) (l:List Nat):m1 w l=f4 w l:=by
 induction l with
 | nil=>rfl
 | cons h t ih =>
  simp only [m1,f4]
  cases hb:Nat.ble w h with
  | true =>
   have hle:w<=h:=Nat.le_of_ble_eq_true hb;simp [hle]
  | false =>
   have hnle:¬(w<=h):=fun hle=>by have:=Nat.ble_eq_true_of_le hle; simp [hb] at this
   simp [hnle,ih]
def m4 (a b:Nat) (ka kb:Bool):List Nat->List Nat
 | []=>[]
 | v :: vs =>
  match (ka || !Nat.beq v a)&&(kb || !Nat.beq v b) with
  | true=>v :: m4 a b ka kb vs
  | false=>m4 a b ka kb vs
theorem ck (a b:Nat) (ka kb:Bool) (l:List Nat):m4 a b ka kb l=l.filter (fun v=>((v != a)||ka)&&((v != b)||kb)):=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have h1:(ka || !Nat.beq v a)=((v != a)||ka):=by
   have:(v != a) = !Nat.beq v a:=rfl
   rw [this,Bool.or_comm]
  have h2:(kb || !Nat.beq v b)=((v != b)||kb):=by
   have:(v != b) = !Nat.beq v b:=rfl
   rw [this,Bool.or_comm]
  simp only [m4,List.filter_cons,h1,h2]
  cases ((v != a)||ka)&&((v != b)||kb) <;> simp [ih]
def gj (l:List Nat) (w a b:Nat) (ka kb:Bool):List Nat :=
 m1 w (m4 a b ka kb l)
theorem dd (l:List Nat) (w a b:Nat) (ka kb:Bool):gj l w a b ka kb=c9 l w a b ka kb:=by
 simp [gj,c9,cd,ck]
def p0 (z:Nat):List Nat->Bool
 | []=>false
 | v :: vs=>match Nat.beq z v with | true=>true | false=>p0 z vs
theorem cj (z:Nat) (l:List Nat):p0 z l=l.contains z:=by
 induction l with
 | nil=>rfl
 | cons v vs ih =>
  have hbeq:(z==v)=Nat.beq z v:=rfl;simp only [p0,List.contains_cons,hbeq]
  cases Nat.beq z v <;> simp [ih]
def l1 (d:Nat) (l:List Nat) (z:Nat):Bool :=
 match Nat.beq z 0 with
 | true=>false
 | false=>match Nat.beq z d with
  | true=>false
  | false => !p0 z l
theorem m5 (d:Nat) (l:List Nat) (z:Nat):l1 d l z=d5 d l z:=by
 have h0:(z != 0) = !Nat.beq z 0:=rfl;have hd:(z != d) = !Nat.beq z d:=rfl;simp only [l1,d5,h0,hd,cj]
 cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
theorem bv {z x:Nat} {l:List Nat} (h:x∈f4 z l):x=z\/x∈l:=by
 induction l with
 | nil=>simp [f4] at h; exact Or.inl h
 | cons a t ih =>
  simp only [f4] at h
  split at h
  · cases List.mem_cons.mp h with
    | inl e=>exact Or.inl e
    | inr m=>exact Or.inr m
  · cases List.mem_cons.mp h with
    | inl e=>exact Or.inr (e▸List.mem_cons_self ..)
    | inr m =>
     cases ih m with
     | inl e=>exact Or.inl e
     | inr mt=>exact Or.inr (List.mem_cons_of_mem _ mt)
theorem r5 {z:Nat} {l:List Nat} (hl:b2 l=true) (hni:z∉l):b2 (f4 z l)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [f4]
  split
  · rename_i hle
    have hne:z≠a:=fun e=>hni (e▸List.mem_cons_self ..)
    have hlt:z < a:=Nat.lt_of_le_of_ne hle hne;apply d8 _ hl;intro x hx
    cases List.mem_cons.mp hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact Nat.lt_trans hlt (d4 hl x m)
  · rename_i hnle
    have hlt:a < z:=Nat.lt_of_not_le hnle
    have ht_ni:z∉t:=fun m=>hni (List.mem_cons_of_mem _ m)
    apply d8 _ (ih (f3 hl) ht_ni);intro x hx
    cases bv hx with
    | inl e=>subst e; exact hlt
    | inr m=>exact d4 hl x m
theorem y0 (p:Nat->Bool) {l:List Nat} (hl:b2 l=true):b2 (l.filter p)=true:=by
 induction l with
 | nil=>rfl
 | cons a t ih =>
  simp only [List.filter_cons]
  split
  · apply d8 _ (ih (f3 hl))
    intro x hx;exact d4 hl x (List.mem_filter.mp hx).1
  · exact ih (f3 hl)
theorem z9 {ws:List Nat} {z a b:Nat} {ka kb:Bool} (hl:b2 ws=true) (hz:z∉ws):b2 (c9 ws z a b ka kb)=true :=
 r5 (y0 _ hl) (fun hm=>hz (List.mem_filter.mp hm).1)
theorem m7 {d z:Nat} {l:List Nat} (h:d5 d l z=true):z∉l:=by
 simp only [d5,Bool.and_eq_true,Bool.not_eq_true'] at h;intro hm;have hc:l.contains z=true:=List.contains_iff_mem.mpr hm;rw [hc] at h
 cases h.2
theorem bf (b:Bool):b∈g0:=by cases b <;> decide
def p3 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a =>
  let z:=b6 d a
  if d5 d l z then g0.map (fun k=>c9 l z a a k k) else []
def l0 (d:Nat) (l:List Nat):List (List Nat) :=
 l.flatMap fun a=>l.flatMap fun b =>
  if b < a then g0.flatMap (fun op =>
   let z:=b5 d op a b
   if d5 d l z then g0.flatMap (fun ka=>g0.map (fun kb=>c9 l z a b ka kb))
   else []) else []
theorem jz {d l a} (ha:a∈l) (k:Bool) (pass:d5 d l (b6 d a)=true):c9 l (b6 d a) a a k k∈p3 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,?_⟩;simp only [pass,if_true];exact List.mem_map.mpr ⟨k,bf k,rfl⟩
theorem fw {d l a b} (ha:a∈l) (hb:b∈l) (lt:b<a) (op ka kb:Bool) (pass:d5 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 apply List.mem_flatMap.mpr;refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩;simp only [lt,if_true];apply List.mem_flatMap.mpr;refine ⟨op,bf op,?_⟩;simp only [pass,if_true];exact List.mem_flatMap.mpr ⟨ka,bf ka,List.mem_map.mpr ⟨kb,bf kb,rfl⟩⟩
theorem kh {d l a b} (ha:a∈l) (hb:b∈l) (ne:a≠b) (op ka kb:Bool) (pass:d5 d l (b5 d op a b)=true):c9 l (b5 d op a b) a b ka kb∈l0 d l:=by
 rcases Nat.lt_or_gt_of_ne ne with lt|lt
 · have h:=fw (d:=d) hb ha lt op kb ka (by simpa only [fm d a b] using pass)
   rwa [fm d a b,hh] at h
 · exact fw ha hb lt op ka kb pass
theorem jd {d out b u:Nat} {S:Finset Nat} {l:List Nat} (r:j0 d out b u S) (repr:l.toFinset=S):(b=0/\u=0/\l.toFinset={out})\/(∃ u',u=u'+1/\∃ t∈p3 d l,j0 d out b u' t.toFinset)\/(∃ b',b=b'+1/\∃ t∈l0 d l,j0 d out b' u t.toFinset):=by
 cases r with
 | done=>exact Or.inl ⟨rfl,rfl,repr⟩
 | unary a k na fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fx nc (repr▸fresh);exact Or.inr (Or.inl ⟨_,rfl,_,jz ha k pass,(jb repr na).symm▸run⟩)
 | binary a b op ka kb ne na nb fresh nc run =>
  have ha:a∈l:=by rw [←List.mem_toFinset,repr]; simp
  have hb:b∈l:=by rw [←List.mem_toFinset,repr]; simp
  have pass:=fx nc (repr▸fresh);exact Or.inr (Or.inr ⟨_,rfl,_,kh ha hb ne op ka kb pass,(hy repr ne na nb).symm▸run⟩)
end c3
namespace c3
structure State where
 words:List Nat
 bin:Nat
 inv:Nat
deriving BEq,DecidableEq
def c2 (d out:Nat) (s:State):Prop :=
 ∃ b u,b<=s.bin/\u<=s.inv/\j0 d out b u s.words.toFinset
def y1 (out:Nat) (s:State):Bool :=
 s.words.contains out&&s.words.all (· == out)
def n6 (d:Nat) (s:State):List State :=
 (if s.inv=0 then [] else (p3 d s.words).map fun t=>⟨t,s.bin,s.inv-1⟩) ++
 (if s.bin=0 then [] else (l0 d s.words).map fun t=>⟨t,s.bin-1,s.inv⟩)
theorem dz {d out:Nat} {s:State} (fits:c2 d out s):y1 out s=true\/∃ t∈n6 d s,c2 d out t:=by
 obtain ⟨b,u,bfit,ufit,run⟩:=fits
 rcases jd run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
 · left
   have has:out∈s.words:=by rw [← List.mem_toFinset,term.2.2]; simp
   have all (x:Nat) (hx:x∈s.words):(x==out)=true:=by
    rw [← List.mem_toFinset,term.2.2] at hx;exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
   exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
 · right
   have nz:s.inv≠0:=by omega
   let z:State:=⟨t,s.bin,s.inv-1⟩;refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change u'<=s.inv-1
     omega
 · right
   have nz:s.bin≠0:=by omega
   let z:State:=⟨t,s.bin-1,s.inv⟩;refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
   · simp only [nz,ite_false]
     exact List.mem_map.mpr ⟨t,mem,rfl⟩
   · change b'<=s.bin-1
     omega
end c3
namespace b7
open b0
def fy (s:Finset Nat) (r q:Nat):Prop :=
 ∀ w∈s,w.testBit r=true->w.testBit q=true
def w2 (d out:Nat) (s:Finset Nat) (nots:Nat):Prop :=
 ∃ h:Nat->Nat,(∀ r,h r < 2^nots) /\
  ∀ r q,d.testBit r=true->d.testBit q=true->fy s r q →
   h r<=h q/\(h r=h q->out.testBit r=true->out.testBit q=true)
theorem gr (d out:Nat):w2 d out {out} 0:=by
 refine ⟨fun _=>0,by simp,?_⟩
 intro r q dr dq sub
 exact ⟨le_rfl,fun _=>sub out (Finset.mem_singleton_self _)⟩
theorem gg {s:Finset Nat} {b:Bool} {a w:Nat}:w∈b3 s b a↔w∈s\/(b=true/\w=a):=by
 cases b <;> simp [b0.b3,or_comm]
theorem fk {d out a b k:Nat} {ss:Finset Nat} {op ka kb:Bool} (prev:w2 d out (insert (b5 d op a b) (b3 (b3 ss kb b) ka a)) k):w2 d out (insert a (insert b ss)) k:=by
 obtain ⟨h,rng,prior⟩:=prev;refine ⟨h,rng,?_⟩;intro r q dr dq sub;apply prior r q dr dq;intro w hw
 rcases Finset.mem_insert.mp hw with rfl | mem
 · have A:=sub a (Finset.mem_insert_self _ _)
   have B:=sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
   cases op <;> simp [b5,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
 · rcases gg.mp mem with mem | ⟨_,rfl⟩
   · rcases gg.mp mem with base | ⟨_,rfl⟩
     · exact sub w (by simp [base])
     · exact sub _ (by simp)
   · exact sub _ (by simp)
theorem gf {d out a k:Nat} {ss:Finset Nat} {keep:Bool} (prev:w2 d out (insert (b6 d a) (b3 ss keep a)) k):w2 d out (insert a ss) (k+1):=by
 obtain ⟨h,rng,prior⟩:=prev
 let f (r:Nat):=(if a.testBit r then 2^k else 0)+h r
 refine ⟨f,?_,?_⟩
 · intro r
   have hr:=rng r;simp only [f,pow_succ]; split <;> omega
 · intro r q dr dq sub
   have mono:=sub a (Finset.mem_insert_self _ _)
   by_cases same:a.testBit r=a.testBit q
   · have c9:fy (insert (b6 d a) (b3 ss keep a)) r q:=by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | mem
      · simp [b6,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
      · rcases gg.mp mem with h | ⟨_,rfl⟩
        · exact sub w (by simp [h])
        · exact mono
     obtain ⟨le,stable⟩:=prior r q dr dq c9;simp only [f,same]
     exact ⟨by omega,fun eq=>stable (by omega)⟩
   · have ar:a.testBit r=false:=by cases e:a.testBit r <;> simp_all
     have aq:a.testBit q=true:=by cases e:a.testBit q <;> simp_all
     have hr:=rng r;simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
     exact ⟨by omega,fun eq=>False.elim (by omega)⟩
def d2 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>(if out.testBit r && !out.testBit q then 1 else 0)+d2 out q rest
def k7 (d:Nat) (s:Finset Nat) (r:Nat):List Nat->Prop
 | []=>d.testBit r=true
 | q :: rest=>d.testBit r=true/\fy s r q/\k7 d s q rest
theorem w6 {d r:Nat} {s:Finset Nat} {xs:List Nat} (hc:k7 d s r xs):d.testBit r=true:=by cases xs <;> simp_all [k7]
theorem z6 {d out k r:Nat} {s:Finset Nat} {xs:List Nat} (rank:w2 d out s k) (chain:k7 d s r xs):d2 out r xs < 2^k:=by
 obtain ⟨h,rng,stable⟩:=rank
 suffices h r+d2 out r xs < 2^k by omega
 induction xs generalizing r with
 | nil=>simpa [d2] using rng r
 | cons q rest ih =>
  obtain ⟨dr,sub,tail⟩:=chain;have sum:=ih tail;obtain ⟨le,eq⟩:=stable r q dr (w6 tail) sub
  by_cases drop:out.testBit r=true/\out.testBit q=false
  · have ne:h r≠h q:=by intro e; have:=eq e drop.1; simp_all
    simp only [d2,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true];omega
  · have zero:(out.testBit r && !out.testBit q)=false:=by cases a:out.testBit r <;> cases b:out.testBit q <;> simp_all
    simp only [d2,zero,Bool.false_eq_true,if_false,zero_add];omega
end b7
namespace b7
def z2 (w r:Nat):Bool:=Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem x3 (w r:Nat):z2 w r=w.testBit r:=by
 simp [z2,Nat.testBit]; rfl
def j1 (out r:Nat):List Nat->Nat
 | []=>0
 | q :: rest=>Nat.add (match z2 out r && !z2 out q with | true=>1 | false=>0) (j1 out q rest)
theorem s6 (out r:Nat) (xs:List Nat):j1 out r xs=d2 out r xs:=by
 induction xs generalizing r with
 | nil=>rfl
 | cons q rest ih =>
  simp only [j1,d2,x3,ih]
  cases out.testBit r && !out.testBit q <;> rfl
def bd:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!z2 w r||z2 w q)&&bd ws r q
def x2 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>z2 d r
 | q :: xs=>z2 d r&&bd ws r q&&x2 d ws q xs
def v0:List Nat->Nat->Nat->Bool
 | [],_,_=>true
 | w :: ws,r,q=>(!w.testBit r||w.testBit q)&&v0 ws r q
theorem gb {ws:List Nat} {r q:Nat} (ok:v0 ws r q=true):∀ w∈ws,w.testBit r=true->w.testBit q=true:=by
 induction ws with
 | nil=>intro w hw; cases hw
 | cons u us ih =>
  simp only [v0,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok;intro w hw hr
  cases List.mem_cons.mp hw with
  | inl eq =>
   subst eq
   cases ok.1 with
   | inl h=>rw [h] at hr; cases hr
   | inr h=>exact h
  | inr mem=>exact ih ok.2 w mem hr
def v5 (d:Nat) (ws:List Nat) (r:Nat):List Nat->Bool
 | []=>d.testBit r
 | q :: xs=>d.testBit r&&v0 ws r q&&v5 d ws q xs
theorem dl {ws:List Nat} {r q:Nat} (ok:v0 ws r q=true):fy ws.toFinset r q:=by
 intro w hw hr;exact gb ok w (List.mem_toFinset.mp hw) hr
theorem gc (ws:List Nat) (r q:Nat):bd ws r q=v0 ws r q:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp only [bd,v0,x3,ih]
theorem gk (d:Nat) (ws:List Nat) (r:Nat) (xs:List Nat):x2 d ws r xs=v5 d ws r xs:=by
 induction xs generalizing r with
 | nil=>simp only [x2,v5,x3]
 | cons q xs ih=>simp only [x2,v5,x3,gc,ih]
theorem ff {d:Nat} {ws:List Nat} {r:Nat} {xs:List Nat} (ok:v5 d ws r xs=true):k7 d ws.toFinset r xs:=by
 induction xs generalizing r with
 | nil=>exact ok
 | cons q xs ih =>
  simp only [v5,Bool.and_eq_true_iff] at ok;exact ⟨ok.1.1,dl ok.1.2,ih ok.2⟩
end b7
namespace b7
open c3
theorem t6 {d out b u:Nat} {s:Finset Nat} (run:j0 d out b u s):w2 d out s u:=by
 induction run with
 | done=>exact gr _ _
 | unary _ _ _ _ _ _ ih=>exact gf ih
 | binary _ _ _ _ _ _ _ _ _ _ _ ih=>exact fk ih
theorem n0 {d out b u r:Nat} {ws xs:List Nat} (run:j0 d out b u ws.toFinset) (h:v5 d ws r xs=true):d2 out r xs < 2^u :=
 z6 (t6 run) (ff h)
end b7
namespace b7
def p1 (scope w:Nat):Bool :=
 let yes:=scope&&&w
 yes != 0&&yes != scope
theorem cl {w:Nat} (nz:w≠0):∃ r,w.testBit r=true:=by
 by_contra! no;apply nz
 exact Nat.eq_of_testBit_eq (fun i=>by simpa using no i)
theorem r1 {scope w:Nat} (ok:p1 scope w=true):∃ r q,scope.testBit r=true/\scope.testBit q=true/\w.testBit r≠w.testBit q:=by
 obtain ⟨yes,ne⟩:=Bool.and_eq_true_iff.mp ok;obtain ⟨r,hr⟩:=cl (bne_iff_ne.mp yes);rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
 have neg:∃ q,scope.testBit q=true/\w.testBit q=false:=by
  by_contra! no;apply (bne_iff_ne.mp ne);apply Nat.eq_of_testBit_eq;intro i
  cases e:scope.testBit i <;> simp_all [Nat.testBit_and]
 obtain ⟨q,hq,hv⟩:=neg
 exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def k1 (a b:Nat×Nat):Bool :=
 let shared:=a.2&&&b.2
 p1 shared a.1||p1 shared b.1
end b7
namespace b7
def m2 (mono:Bool) (pos neg:Nat):=if mono then pos^^^(pos&&&neg) else pos^^^neg
end b7
namespace b7.c4
open c3
def tile (s:Nat) (f:Nat→Nat):Nat→Nat
 | 0=>0
 | n+1=>2^s*tile s (fun x=>f (x+1)) n+f 0
theorem n8 (s:Nat) (f:Nat→Nat) (bounded:∀ k,f k < 2^s) (n a p:Nat) (hp:p<s):(tile s f n).testBit (s*a+p)=(decide (a<n)&&(f a).testBit p):=by
 induction n generalizing f a with
 | zero=>simp [tile]
 | succ n ih =>
  rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
  cases a with
  | zero=>simp [hp]
  | succ a =>
   have eq:s*(a+1)+p=s+(s*a+p):=by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
   have ge:¬ s+(s*a+p)<s:=by omega
   simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
   simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem dh (s:Nat) (f:Nat→Nat) (n w:Nat):tile s f n*w=tile s (fun x=>f x*w) n:=by
 induction n generalizing f with
 | zero=>simp [tile]
 | succ n ih =>
  simp only [tile,Nat.add_mul,Nat.mul_assoc];rw [ih]
def jv (s:Nat):=tile s (fun _=>1) 64
def clip (w:Nat):=w&&&full
def w4:Nat :=
 let a:=1|||(1<<<66)
 let b:=a|||(a<<<132)
 let c:=b|||(b<<<264)
 let d:=c|||(c<<<528)
 let e:=d|||(d<<<1056)
 e|||(e<<<2112)
def q7:Nat :=
 let a:=1|||(1<<<65)
 let b:=a|||(a<<<130)
 let c:=b|||(b<<<260)
 let d:=c|||(c<<<520)
 let e:=d|||(d<<<1040)
 e|||(e<<<2080)
theorem bk:w4=jv 66:=by decide +kernel
theorem z8:q7=jv 65:=by decide +kernel
def rows (w:Nat):=w4*clip w
def ch (w:Nat):=(q7*clip w)&&&w4
def cols (w:Nat):=ch w*full
theorem s2 (w:Nat):clip w < 2^64:=Nat.and_lt_two_pow w (by decide)
theorem fb (w r:Nat) (hr:r<64):(clip w).testBit r=w.testBit r:=by
 have f:full.testBit r=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 simp [clip,Nat.testBit_and,f]
theorem fp (w:Nat):ch w=tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64:=by
 apply Nat.eq_of_testBit_eq;intro j;let q:=j/66;let p:=j % 66
 have hp:p<66:=Nat.mod_lt _ (by decide)
 have pos:66*q+p=j:=by dsimp [q,p];omega
 simp only [ch,z8,bk,jv,dh,Nat.one_mul,Nat.testBit_and]
 rw [←pos,n8 66 (fun _=>1) (by intro; decide) 64 q p hp,
  n8 66 (fun t=>if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
 by_cases hq:q<64
 · by_cases z:p=0
   · rw [z]
     have align:66*q+0=65*q+q:=by omega
     rw [align,n8 65 (fun _=>clip w) (by intro; exact lt_trans (s2 w) (by decide)) 64 q q (by omega)]
     cases h:(clip w).testBit q <;> simp [hq,h]
   · have one:(1:Nat).testBit p=false:=Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
     cases h:(clip w).testBit q <;> simp [hq,h,one]
 · simp [hq]
theorem dk (w:Nat):rows w=tile 66 (fun _=>clip w) 64:=by simp [rows,bk,jv,dh]
theorem gn (w:Nat):cols w=tile 66 (fun q=> if (clip w).testBit q then full else 0) 64:=by
 rw [cols,fp,dh];congr 1
 funext q
 split <;> simp
end b7.c4
namespace b7.c4
open c3
def b9:Nat:=rows b4&&&cols (full^^^b4)
theorem z5:b9=(rows b4&&&cols (full^^^b4)):=rfl
def bad (mono:Bool):List Nat->Nat
 | []=>0
 | w::ws=>m2 mono (rows w) (cols w)|||bad mono ws
def kd (mono:Bool) (ws:List Nat):Bool:=(b9&&&bad mono ws) != b9
theorem rbit (w q p:Nat) (hq:q<64) (hp:p<66):(rows w).testBit (66*q+p)=(clip w).testBit p:=by
 rw [dk,n8 66 (fun _=>clip w) (by intro;exact lt_trans (s2 _) (by decide)) 64 q p hp]
 simp [hq]
theorem kn (w q p:Nat) (hq:q<64) (hp:p<64):(cols w).testBit (66*q+p)=w.testBit q:=by
 rw [gn,n8 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),fb _ _ hq]
 have f:full.testBit p=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
 cases h:w.testBit q <;> simp [hq,h,f]
theorem witness {mono:Bool} {ws:List Nat} (ok:kd mono ws=true):∃ p q,full.testBit p=true/\full.testBit q=true/\b4.testBit p=true/\b4.testBit q=false/\∀ w∈ws,(if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q))=false:=by
 have ne:=bne_iff_ne.mp ok
 obtain ⟨j,hj⟩:∃ j,(b9&&&bad mono ws).testBit j≠b9.testBit j:=by
  by_contra! no;exact ne (Nat.eq_of_testBit_eq no)
 rw [Nat.testBit_and] at hj
 have h:b9.testBit j=true/\(bad mono ws).testBit j=false:=by
  cases h1:b9.testBit j <;> cases h2:(bad mono ws).testBit j <;> simp_all
 let q:=j/66;let p:=j % 66
 have hp0:p<66:=Nat.mod_lt _ (by decide)
 have eq:66*q+p=j:=by dsimp [q,p];omega
 have hit:=h.1;rw [←eq,z5,Nat.testBit_and,Bool.and_eq_true_iff] at hit;have raw:=hit.1
 rw [dk,n8 66 _ (by intro; exact lt_trans (s2 _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
 have hq:=raw.1
 have hp:p<64:=by
  by_contra! ge
  have no:=Nat.testBit_lt_two_pow (x:=clip b4) (i:=p) (lt_of_lt_of_le (s2 b4) (Nat.pow_le_pow_right (by decide) ge))
  exact Bool.noConfusion (no.symm.trans raw.2)
 have dom (r:Nat) (hr:r<64):full.testBit r=true:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
 have neg:=hit.2;rw [kn _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
 refine ⟨p,q,dom _ hp,dom _ hq,by simpa [fb _ _ hp] using raw.2,by simpa using neg,?_⟩
 intro w hw;have clear {vs:List Nat} (h:(bad mono vs).testBit j=false) (inc:w∈vs) :
  (m2 mono (rows w) (cols w)).testBit j=false:=by
  induction vs with
  | nil=>simp at inc
  | cons x xs ih =>
   simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
   rcases List.mem_cons.mp inc with same|rest
   · exact same▸h.1
   · exact ih h.2 rest
 have dm:=clear h.2 hw;rw [←eq] at dm
 cases mono <;> simp only [m2,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,kn _ _ _ hq hp,fb _ _ hp] at dm ⊢ <;>
  cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all
theorem gy {s:State} (ok:kd (s.inv==0) s.words=true):¬ c2 full b4 s:=by
 obtain ⟨p,q,dp,dq,op,oq,agree⟩:=witness ok
 rintro ⟨b,u,_,fit,run⟩
 by_cases h:s.inv=0
 · have eu:u=0:=by omega
   subst u;obtain ⟨rank,bound,stable⟩:=t6 run
   have le:fy s.words.toFinset p q:=by
    intro w hw wp;have f:=agree w (List.mem_toFinset.mp hw);simpa [h,wp] using f
   have eq:rank p=rank q:=by have bp:=bound p; have bq:=bound q; simp at bp bq; omega
   have cq:=(stable p q dp dq le).2 eq op
   simp_all
 · obtain ⟨_,path⟩:=run.binRun.oldRun
   have eo:=path.agree p q (dp.trans dq.symm) (by
    intro w hw;have f:=agree w (List.mem_toFinset.mp hw)
    cases a:w.testBit p <;> cases b:w.testBit q <;> simp_all)
   simp_all
end b7.c4
namespace b7.c4
open c3 g7.f6
def p9 (stride:Nat):Nat->Nat->Nat
 | 0,x=>x
 | n+1,x =>
  let a:=p9 stride n x
  a|||(a>>>(stride*2^n))
theorem y2 {stride n x j:Nat} (hit:(p9 stride n x).testBit j=true):∃ q < 2^n,x.testBit (stride*q+j)=true:=by
 induction n generalizing j with
 | zero=>exact ⟨0,by decide,by simpa [p9] using hit⟩
 | succ n ih =>
  simp only [p9,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with h|h
  · obtain ⟨q,hq,yes⟩:=ih h
    exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
  · obtain ⟨q,hq,yes⟩:=ih h
    refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def c5:Nat:=rows full&&&(rows b4^^^cols b4)
theorem bt:c5=(rows full&&&(rows b4^^^cols b4)):=rfl
def c7:List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,rows w^^^cols w) :: c7 ws
theorem y8 (ws:List Nat):c7 ws=ws.map (fun w=>(w,rows w^^^cols w)):=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [c7,ih]
def d6 (i:Nat):List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>if p.1==i then d6 i ps else p.2|||d6 i ps
def f0 (ds:List (Nat×Nat)) (i:Nat) :=
 p9 66 6 (c5^^^(c5&&&d6 i ds))&&&full
theorem jg {w i p val:Nat} {ds:List (Nat×Nat)} (mem:(w,val)∈ds) (ne:w≠i) (h:val.testBit p=true):(d6 i ds).testBit p=true:=by
 induction ds with
 | nil=>cases mem
 | cons cur tail ih =>
  cases List.mem_cons.mp mem with
  | inl eq =>
   subst eq;have hne:(w==i)=false:=beq_false_of_ne ne;simp [d6,hne,Nat.testBit_or,h]
  | inr later =>
   simp only [d6]
   split
   · exact ih later
   · simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem q4 {w r:Nat} {ws:List Nat} (hit:(f0 (c7 ws) w).testBit r=true):f7 full b4 ws.toFinset w r:=by
 simp only [f0,Nat.testBit_and,Bool.and_eq_true_iff] at hit;obtain ⟨q,hq,yes⟩:=y2 hit.1
 have dom (i:Nat):full.testBit i=true↔i<64:=by
  rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
  simp
 have hr:=(dom r).mp hit.2;change q<64 at hq
 have atBit (v:Nat):(rows v).testBit (66*q+r)=v.testBit r/\(cols v).testBit (66*q+r)=v.testBit q:=by
  have bound (n:Nat):clip n < 2^64:=Nat.and_lt_two_pow _ (by decide)
  constructor
  · rw [dk,n8 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
    simp [hq,clip,Nat.testBit_and,hit.2]
  · rw [gn,n8 66 _ (by intro;split <;> decide) 64 q r (by omega)]
    cases e:v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
 have good:c5.testBit (66*q+r)=true/\(d6 w (c7 ws)).testBit (66*q+r)=false:=by
  rw [Nat.testBit_xor,Nat.testBit_and] at yes
  cases a:c5.testBit (66*q+r) <;> cases b:(d6 w (c7 ws)).testBit (66*q+r) <;> simp_all
 have yesPair:=good.1;simp only [bt,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit b4).1,(atBit b4).2,hit.2,Bool.true_and] at yesPair;refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
 · intro eq; simp [eq] at yesPair
 · intro v hv ne
   have inside:(v,rows v^^^cols v)∈c7 ws:=by
    rw [y8]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
   by_contra diff
   have d:(rows v^^^cols v).testBit (66*q+r)=true:=by
    rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
    cases a:v.testBit r <;> cases b:v.testBit q <;> simp_all
   have falseBit:=jg inside ne d;rw [good.2] at falseBit
   contradiction
theorem p6 {i j:Nat} {ws:List Nat} (ne:i≠j) (pass:k1 (i,f0 (c7 ws) i) (j,f0 (c7 ws) j)=true):j6 full b4 ws.toFinset i j:=by
 let shared:=f0 (c7 ws) i&&&f0 (c7 ws) j
 have both (r:Nat) (h:shared.testBit r=true):f7 full b4 ws.toFinset i r/\f7 full b4 ws.toFinset j r:=by
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
  exact ⟨q4 x,q4 y⟩
 change p1 shared i||p1 shared j=true at pass
 rcases Bool.or_eq_true_iff.mp pass with l | h
 · obtain ⟨r,q,hr,hq,diff⟩:=r1 l
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
 · obtain ⟨r,q,hr,hq,diff⟩:=r1 h
   exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def h3 (ds:List (Nat×Nat)):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,f0 ds w) :: h3 ds ws
def q8x (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>k1 a b&&q8x a bs
def q2:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q8x a rest&&q2 rest
theorem t9 {a:Nat×Nat} {bs:List (Nat×Nat)} (h:q8x a bs=true):∀ b∈bs,k1 a b=true:=by
 induction bs with
 | nil=>intro b hb; cases hb
 | cons b bs ih =>
  simp only [q8x,Bool.and_eq_true] at h;intro x hx
  cases List.mem_cons.mp hx with
  | inl eq=>subst eq; exact h.1
  | inr mem=>exact ih h.2 x mem
theorem w7 {ds:List (Nat×Nat)} {vs:List Nat} {w:Nat} (hw:w∈vs):(w,f0 ds w)∈h3 ds vs:=by
 induction vs with
 | nil=>cases hw
 | cons v vs ih =>
  cases List.mem_cons.mp hw with
  | inl eq=>subst eq; exact List.mem_cons_self ..
  | inr mem=>exact List.mem_cons_of_mem _ (ih mem)
theorem cz {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:q2 (h3 ds vs)=true):∀ i∈vs,∀ j∈vs,i < j->k1 (i,f0 ds i) (j,f0 ds j)=true:=by
 induction vs with
 | nil=>intro i hi; cases hi
 | cons v vs ih =>
  simp only [h3,q2,Bool.and_eq_true] at hp;have hlt:=d4 hord;intro i hi j hj hij
  cases List.mem_cons.mp hi with
  | inl ei =>
   subst ei
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; omega
   | inr mj=>exact t9 hp.1 _ (w7 mj)
  | inr mi =>
   cases List.mem_cons.mp hj with
   | inl ej=>subst ej; have:=hlt i mi; omega
   | inr mj=>exact ih (f3 hord) hp.2 i mi j mj hij
def l6 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 b2 ws&&Nat.blt (budget+2) (ws.length+vs.length) &&
  q2 (h3 (c7 ws) vs)
theorem s8 {s:State} {mask:Nat} (pass:l6 s.words mask s.bin=true):¬c2 full b4 s:=by
 simp only [l6,Bool.and_eq_true] at pass;obtain ⟨⟨ndb,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+2 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;have covered:=cz nvb hp
 rintro ⟨b,u,hb,hu,run⟩
 obtain ⟨m,⟨c,small,proper⟩,fit⟩:=run.binRun.color
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i < j):c i≠c j:=by
  have edge:=p6 (Nat.ne_of_lt lt) (covered i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (i:vs.toFinset):Fin m:=⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
 have injection:Function.Injective color:=by
  intro i j equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c i.val=c j.val at eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
  · exact e
  · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
 have n9:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n9;rw [List.toFinset_card_of_nodup nd] at fit;omega
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def s1 (b u:Nat):State:=⟨h4,b,u⟩
end b7
namespace g7.f6
def y5 (d out:Nat) (S:Finset Nat) (w:Nat):Prop :=
 ∃ r q,f7 d out S w r/\f7 d out S w q/\out.testBit r=out.testBit q/\w.testBit r≠w.testBit q
namespace z4
open b0
def q9 (R:Nat->Nat->Prop) (P:Nat->Prop) (S:Finset Nat) (k:Nat) :=
 ∃ c:Nat->Nat,(∀ t∈S,c t<k)/\(∀ i∈S,∀ j∈S,R i j->c i≠c j)/\(∀ i∈S,P i->0<c i)/\0<k
theorem h8 {R:Nat->Nat->Prop} (ir:∀ i,¬R i i) {P S k} (h:q9 R P S k) (a:Nat):q9 R P (insert a S) (k+1):=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 refine ⟨fun i=>if i=a then k else c i,?_,?_,?_,by omega⟩
 · intro t ht
   by_cases e:t=a
   · simp [e]
   · have mem:=(Finset.mem_insert.mp ht).resolve_left e
     simpa [e] using Nat.lt_succ_of_lt (lt t mem)
 · intro i hi j hj hrel
   by_cases x:i=a <;> by_cases y:j=a
   · subst i; subst j; exact (ir a hrel).elim
   · have mem:=(Finset.mem_insert.mp hj).resolve_left y
     simpa [x,y] using Nat.ne_of_gt (lt j mem)
   · have mem:=(Finset.mem_insert.mp hi).resolve_left x
     simpa [x,y] using Nat.ne_of_lt (lt i mem)
   · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
      j ((Finset.mem_insert.mp hj).resolve_left y) hrel
 · intro i hi mark
   by_cases eq:i=a
   · simpa [eq] using nonzero
   · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
theorem m0 {R Q:Nat->Nat->Prop} {P V:Nat->Prop} {A B:Finset Nat} {k:Nat} (mu:Nat->Nat) (mapMem:∀ i∈A,mu i∈B) (mapEdge:∀ i∈A,∀ j∈A,R i j->Q (mu i) (mu j)) (forward:∀ i∈A,P i->V (mu i)) (h:q9 Q V B k):q9 R P A k:=by
 obtain ⟨c,lt,diff,positive,nonzero⟩:=h
 exact ⟨fun i=>c (mu i),fun i hi=>lt _ (mapMem i hi),
  fun i hi j hj edge=>diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
  fun i hi hp=>positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
theorem jy {d out s S t r q} (run:Run d out s S) (dr:d.testBit r=true) (dq:d.testBit q=true) (sep:out.testBit r≠out.testBit q) (others:∀ z∈S,z≠t->z.testBit r=z.testBit q):t.testBit r≠t.testBit q:=by
 intro equ;apply sep;apply run.agree r q (dr.trans dq.symm);intro z hz
 by_cases e:z=t
 · simpa [e] using equ
 · exact others z hz e
def bop (c a b:Bool):=if c then a&&b else a||b
theorem d1 {d a b row} (c) (dr:d.testBit row=true):(b5 d c a b).testBit row=bop c (a.testBit row) (b.testBit row):=by
 cases c <;> simp [b5,bop,dr,Nat.testBit_and,Nat.testBit_or]
theorem d9 {d a row} (dr:d.testBit row=true):(b6 d a).testBit row = !(a.testBit row):=by
 simp [b6,dr,Nat.testBit_and,Nat.testBit_xor]
theorem v4 (c x y b:Bool) (h:bop c x b≠bop c y b):b=c/\bop c x b=x:=by
 cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
theorem r8 (c a x y:Bool) (h:bop c a x≠bop c a y):a=c/\bop c a x=x:=by
 cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
theorem j4 {tail:Finset Nat} {keep:Bool} {a z:Nat}:z∈b3 tail keep a↔z∈tail\/(keep=true/\z=a):=by
 cases keep <;> simp [b0.b3,or_comm]
def t4 (a:Nat) (tail:Finset Nat):=insert a tail
def x4 (d a:Nat) (keep:Bool) (tail:Finset Nat) :=
 insert (b6 d a) (b3 tail keep a)
def g9 (a b:Nat) (tail:Finset Nat):=insert a (insert b tail)
def q3 (d a b:Nat) (c ka kb:Bool) (tail:Finset Nat) :=
 insert (b5 d c a b) (b3 (b3 tail kb b) ka a)
theorem h7 {d a b c ka kb tail v}:v∈q3 d a b c ka kb tail↔v=b5 d c a b\/v∈tail\/(kb=true/\v=b)\/(ka=true/\v=a):=by
 simp only [q3,Finset.mem_insert,j4,or_assoc]
theorem j8 {d a keep tail v}:v∈x4 d a keep tail↔v=b6 d a\/v∈tail\/(keep=true/\v=a):=by
 simp only [x4,Finset.mem_insert,j4]
theorem r4 {d out:Nat} {S T K:Finset Nat} (mu:Nat->Nat) (inj:∀ i∈K,∀ j∈K,j6 d out S i j->mu i≠mu j) (forward:∀ i∈K,∀ p,f7 d out S i p->f7 d out T (mu i) p) (bits:∀ i∈K,∀ p q,f7 d out S i p->f7 d out S i q->i.testBit p≠i.testBit q->(mu i).testBit p≠(mu i).testBit q) {i j} (hi:i∈K) (hj:j∈K) (edge:j6 d out S i j):j6 d out T (mu i) (mu j):=by
 have ne:=inj i hi j hj edge;obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩:=edge
 exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
  diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
def l3 (d a i:Nat):=if i=a then b6 d a else i
theorem n4 {d out a row i tail keep} (an:a∉tail) (gone:i=a->keep=false) (h:f7 d out (t4 a tail) i row):f7 d out (x4 d a keep tail) (l3 d a i) row:=by
 obtain ⟨dr,q,dq,sep,same⟩:=h;refine ⟨dr,q,dq,sep,?_⟩;intro z hz ne
 rcases j8.mp hz with gz | tz | ⟨kept,az⟩
 · subst z
   by_cases hit:i=a
   · exact (ne (by simp [l3,hit])).elim
   · have base:=same a (by simp [t4]) (Ne.symm hit)
     simp [d9 dr,d9 dq,base]
 · apply same z (Finset.mem_insert_of_mem tz)
   intro e;subst z
   by_cases hit:i=a
   · exact an (hit▸tz)
   · exact ne (by simp [l3,hit])
 · subst z
   apply same a (Finset.mem_insert_self _ _);intro h;have v:=gone h.symm;simp [kept] at v
theorem x5 {d out a tail keep k} (an:a∉tail) (fresh:b6 d a∉t4 a tail) (pal:q9 (j6 d out (x4 d a keep tail)) (y5 d out (x4 d a keep tail)) (x4 d a keep tail) k):q9 (j6 d out (t4 a tail)) (y5 d out (t4 a tail)) (b3 tail (!keep) a) k:=by
 let K:=b3 tail (!keep) a
 have gone (i:Nat) (hi:i∈K):i=a->keep=false:=by
  intro eq;subst i
  rcases j4.mp hi with inT | ⟨dropped,_⟩
  · exact (an inT).elim
  · simpa using dropped
 have old (i:Nat) (hi:i∈K):i∈t4 a tail:=by
  rcases j4.mp hi with it | ⟨_,it⟩
  · exact Finset.mem_insert_of_mem it
  · exact Finset.mem_insert.mpr (Or.inl it)
 apply m0 (l3 d a) _ _ _ pal
 · intro i hi
   by_cases hit:i=a
   · simp [l3,hit,x4]
   · have it:i∈tail:=(j4.mp hi).resolve_right (fun h=>hit h.2)
     exact j8.mpr (by simp [l3,hit,it])
 · intro i hi j hj edge
   apply r4 (K:=K) (l3 d a) _ _ _ hi hj edge
   · intro u hu v hv ev
     have ne:=ev.1
     by_cases ua:u=a <;> by_cases va:v=a
     · exact (ne (ua.trans va.symm)).elim
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq▸old v hv)
     · simp [l3,ua,va]
       exact fun eq=>fresh (eq.symm▸old u hu)
     · simpa [l3,ua,va] using ne
   · intro u hu p sp
     exact n4 an (gone u hu) sp
   · intro u _ p q sp sq diff
     by_cases hit:u=a
     · subst u
       simpa [l3,d9 sp.1,d9 sq.1] using diff
     · simpa [l3,hit] using diff
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;refine ⟨r,q,n4 an (gone i hi) sp,n4 an (gone i hi) sq,yo,?_⟩
   by_cases hit:i=a
   · subst i
     simpa [l3,d9 sp.1,d9 sq.1] using diff
   · simpa [l3,hit] using diff
def h6 (d a b:Nat) (c:Bool) (i:Nat) :=
 if i=a\/i=b then b5 d c a b else i
def r7 (a b:Nat) (ka kb:Bool) (tail:Finset Nat) :=
 b3 (b3 tail (!kb) b) (!ka) a
theorem k8 {a b ka kb tail i}:i∈r7 a b ka kb tail↔i∈tail\/(kb=false/\i=b)\/(ka=false/\i=a):=by
 cases ka <;> cases kb <;> simp [r7,j4,or_assoc]
theorem f9 {d out a b row i tail c ka kb s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (goneA:i=a->ka=false) (goneB:i=b->kb=false) (c9:Run d out s (q3 d a b c ka kb tail)) (h:f7 d out (g9 a b tail) i row):f7 d out (q3 d a b c ka kb tail) (h6 d a b c i) row/\(h6 d a b c i).testBit row=i.testBit row/\(i=a->b.testBit row=c)/\(i=b->a.testBit row=c):=by
 obtain ⟨dr,q,dq,different,same⟩:=h;have others:∀ z∈q3 d a b c ka kb tail,z≠h6 d a b c i →
  z.testBit row=z.testBit q:=by
  intro z hz ne
  rcases h7.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
  · subst z
    by_cases inside:i=a\/i=b
    · exact (ne (by simp [h6,inside])).elim
    · have ai:a≠i:=fun e=>inside (Or.inl e.symm)
      have bi:b≠i:=fun e=>inside (Or.inr e.symm)
      have ea:=same a (by simp [g9]) ai
      have eb:=same b (by simp [g9]) bi
      simp [d1 c dr,d1 c dq,ea,eb]
  · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
    intro eq;subst z
    by_cases inside:i=a\/i=b
    · rcases inside with rfl | rfl
      · exact an zt
      · exact bn zt
    · exact ne (by simp [h6,inside])
  · subst z
    apply same b (by simp [g9])
    intro bi;have drop:=goneB bi.symm;simp [keep] at drop
  · subst z
    apply same a (by simp [g9])
    intro ai;have drop:=goneA ai.symm;simp [keep] at drop
 refine ⟨⟨dr,q,dq,different,others⟩,?_⟩;have change:=jy c9 dr dq different others
 by_cases ia:i=a
 · subst i
   have eb:=same b (by simp [g9]) ab.symm
   have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit q) (b.testBit row):=by
    simpa [h6,d1 c dr,d1 c dq,←eb] using change
   have fact:=v4 c _ _ _ g
   exact ⟨by simpa [h6,d1 c dr] using fact.2,fun _=>fact.1,fun h=>(ab h).elim⟩
 · by_cases ib:i=b
   · subst i
     have ea:=same a (by simp [g9]) ab
     have g:bop c (a.testBit row) (b.testBit row)≠bop c (a.testBit row) (b.testBit q):=by
      simpa [h6,d1 c dr,d1 c dq,←ea] using change
     have fact:=r8 c _ _ _ g
     exact ⟨by simpa [h6,d1 c dr] using fact.2,fun h=>(ia h).elim,fun _=>fact.1⟩
   · exact ⟨by simp [h6,ia,ib],fun h=>(ia h).elim,fun h=>(ib h).elim⟩
theorem v8 {d out a b c ka kb tail k s} (ab:a≠b) (an:a∉tail) (bn:b∉tail) (fresh:b5 d c a b∉g9 a b tail) (c9:Run d out s (q3 d a b c ka kb tail)) (pal:q9 (j6 d out (q3 d a b c ka kb tail)) (y5 d out (q3 d a b c ka kb tail)) (q3 d a b c ka kb tail) k):q9 (j6 d out (g9 a b tail)) (y5 d out (g9 a b tail)) (r7 a b ka kb tail) k:=by
 let K:=r7 a b ka kb tail
 have before (i:Nat) (hi:i∈K):i∈g9 a b tail:=by
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
  · simp [g9,eb]
  · simp [g9,ea]
 have dropA (i:Nat) (hi:i∈K):i=a->ka=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
  · exact (an ti).elim
  · exact (ab eb).elim
  · exact dropped
 have dropB (i:Nat) (hi:i∈K):i=b->kb=false:=by
  rintro rfl
  rcases k8.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
  · exact (bn ti).elim
  · exact dropped
  · exact (ab ea.symm).elim
 have other (v w:Nat) (hv:v∈K) (ne:v≠w) (vi:v=a\/v=b)
  (wi:w=a\/w=b) {r} (sv:f7 d out (g9 a b tail) v r):w.testBit r=c:=by
  have tr:=f9 ab an bn (dropA v hv) (dropB v hv) c9 sv
  rcases vi with va | vb <;> rcases wi with wa | wb
  · exact (ne (va.trans wa.symm)).elim
  · exact wb▸tr.2.2.1 va
  · exact wa▸tr.2.2.2 vb
  · exact (ne (vb.trans wb.symm)).elim
 apply m0 (h6 d a b c) _ _ _ pal
 · intro i hi
   by_cases inside:i=a\/i=b
   · simp [h6,inside,q3]
   · have ti:i∈tail:=by
      rcases k8.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
      · exact ti
      · exact (inside (Or.inr eb)).elim
      · exact (inside (Or.inl ea)).elim
     exact h7.mpr (by simp [h6,inside,ti])
 · intro i hi j hj edge
   apply r4 (K:=K) (h6 d a b c) _ _ _ hi hj edge
   · intro v hv w hw oldEdge
     by_cases vi:v=a\/v=b <;> by_cases wi:w=a\/w=b
     · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩:=oldEdge
       have sv:=(other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm;have sw:=(other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
       exact (contr.elim (fun h=>h sv) (fun h=>h sw)).elim
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq▸before w hw)
     · simp [h6,vi,wi]
       exact fun eq=>fresh (eq.symm▸before v hv)
     · simpa [h6,vi,wi] using oldEdge.1
   · intro v hv p sp
     exact (f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).1
   · intro v hv p q sp sq neq
     have ep:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sp).2.1;have eq:=(f9 ab an bn (dropA v hv) (dropB v hv) c9 sq).2.1;simpa [ep,eq] using neq
 · intro i hi mark
   obtain ⟨r,q,sp,sq,yo,diff⟩:=mark;have vp:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sp;have vq:=f9 ab an bn (dropA i hi) (dropB i hi) c9 sq
   exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
theorem n5 (d out:Nat) (S:Finset Nat):∀ i,¬j6 d out S i i :=
 fun _ h=>h.1 rfl
theorem dm {d out b S} (h:l2 d out b S):∃ k,q9 (j6 d out S) (y5 d out S) S k/\k+S.card<=b+2:=by
 induction h with
 | done =>
  refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
  · intro i hi j hj e
    have eq:=(Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm;exact (e.1 eq).elim
  · intro i hi mark
    have eq:=Finset.mem_singleton.mp hi;obtain ⟨r,q,_,_,same,different⟩:=mark;exact False.elim (different (eq▸same))
 | @unary b tail a keep an fresh _ _ ih =>
  obtain ⟨k,pal,lb⟩:=ih;have hcore:=x5 (d:=d) (a:=a) (keep:=keep) an fresh pal
  have nt:b6 d a∉tail:=fun hi=>fresh (Finset.mem_insert_of_mem hi)
  have na:b6 d a≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  cases keep
  · refine ⟨k,?_,?_⟩
    · simpa [t4,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore a
      simpa [t4,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
      omega
 | @binary n tail a b c ka kb ab an bn fresh _ c9 ih =>
  obtain ⟨k,pal,lb⟩:=ih;obtain ⟨s,run⟩:=c9.oldRun;have hcore:=v8 (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
  have nt:b5 d c a b∉tail:=fun h=>fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha:b5 d c a b≠a:=fun e=>fresh (by rw [e]; exact Finset.mem_insert_self _ _)
  have hb:b5 d c a b≠b:=fun e=>fresh (by rw [e]; simp)
  cases ka <;> cases kb
  · refine ⟨k,?_,?_⟩
    · simpa [g9,r7,b0.b3] using hcore
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore b
      simpa [g9,r7,b0.b3,Finset.insert_comm] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
      omega
  · refine ⟨k+1,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) hcore a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
      omega
  · refine ⟨k+2,?_,?_⟩
    · have ext:=h8 (n5 _ _ _) (h8 (n5 _ _ _) hcore b) a
      simpa [g9,r7,b0.b3] using ext
    · simp [b0.b3,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
      omega
end z4
theorem l2.markedColor {d out b S} (run:l2 d out b S):∃ (m:Nat) (c:Nat->Nat),(∀ t∈S,c t<m)/\(∀ i∈S,∀ j∈S,j6 d out S i j->c i≠c j)/\(∀ i∈S,y5 d out S i->0<c i)/\m+S.card<=b+2:=by
 obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩:=z4.dm run;exact ⟨m,c,fit,apart,pos,cost⟩
end g7.f6
namespace b7.c4
open c3 g7.f6
def j2 (m:Nat) (pos:Bool) :=
 if pos then m&&&b4 else m^^^(m&&&b4)
theorem y6 {m i:Nat} {pos:Bool} (high:(j2 m pos).testBit i=true):m.testBit i=true/\b4.testBit i=pos:=by
 cases pos <;> cases a:m.testBit i <;> cases b:b4.testBit i <;>
  simp_all [j2,Nat.testBit_and,Nat.testBit_xor]
def q0 (w m:Nat) :=
 p1 (j2 m true) w||p1 (j2 m false) w
theorem bc {ws:List Nat} {w:Nat} (hit:q0 w (f0 (c7 ws) w)=true):∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q/\b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
 have take (p:Bool) (pass:p1 (j2 (f0 (c7 ws) w) p) w=true) :
  ∃ r q,f7 full b4 ws.toFinset w r/\f7 full b4 ws.toFinset w q /\
   b4.testBit r=b4.testBit q/\w.testBit r≠w.testBit q:=by
  obtain ⟨r,q,hr,hq,diff⟩:=r1 pass;have a:=y6 hr;have b:=y6 hq;exact ⟨r,q,q4 a.1,q4 b.1,a.2.trans b.2.symm,diff⟩
 exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def g4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>q0 a.1 a.2&&q8x a rest&&g4 rest
theorem t3 {ds:List (Nat×Nat)} {vs:List Nat} (hord:b2 vs=true) (hp:g4 (h3 ds vs)=true):(∀ i∈vs,q0 i (f0 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i < j->k1 (i,f0 ds i) (j,f0 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih =>
  simp only [h3,g4,Bool.and_eq_true] at hp;have hlt:=d4 hord;have hsub:=ih (f3 hord) hp.2;refine ⟨?_,?_⟩
  · intro i hi
    cases List.mem_cons.mp hi with
    | inl ei=>subst ei; exact hp.1.1
    | inr mi=>exact hsub.1 i mi
  · intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
     subst ei
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; omega
     | inr mj=>exact t9 hp.1.2 _ (w7 mj)
    | inr mi =>
     cases List.mem_cons.mp hj with
     | inl ej=>subst ej; have:=hlt i mi; omega
     | inr mj=>exact hsub.2 i mi j mj hij
def g2 (ws:List Nat) (mask budget:Nat):Bool :=
 let vs:=c8 ws mask
 (!vs.isEmpty)&&b2 ws&&Nat.blt (budget+1) (ws.length+vs.length) &&
  g4 (h3 (c7 ws) vs)
theorem t1 {s:State} {mask b m:Nat} {c:Nat->Nat} (bfit:b<=s.bin) (small:∀ i∈s.words.toFinset,c i < m) (proper:∀ i∈s.words.toFinset,∀ j∈s.words.toFinset,j6 full b4 s.words.toFinset i j->c i≠c j) (marked:∀ i∈s.words.toFinset,(∃ r q,f7 full b4 s.words.toFinset i r/\f7 full b4 s.words.toFinset i q/\b4.testBit r=b4.testBit q/\i.testBit r≠i.testBit q)->0<c i) (fit:m+s.words.toFinset.card<=b+2) (pass:g2 s.words mask s.bin=true):False:=by
 simp only [g2,Bool.and_eq_true] at pass;obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩:=pass;let vs:=c8 s.words mask;have notEmpty:=v1 neB;have nd:=d0 ndb;have nvb:b2 vs=true:=g3 ndb;have nv:=d0 nvb;have high:s.bin+1 < s.words.length+vs.length:=y3 highb;have included:∀ i∈vs,i∈s.words:=g8;obtain ⟨hboth,hcov⟩:=t3 nvb hp
 have used (i:Nat) (hi:i∈vs):0<c i :=
  marked _ (List.mem_toFinset.mpr (included _ hi)) (bc (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (lt:i<j):c i≠c j:=by
  have edge:=p6 (Nat.ne_of_lt lt) (hcov i hi j hj lt);exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property;have p:=used _ h;have q:=small _ (List.mem_toFinset.mpr (included _ h))
  omega⟩
 have injection:Function.Injective color:=by
  intro v w equal;apply Subtype.ext;have eq:=congrArg Fin.val equal;change c v.val - 1=c w.val - 1 at eq;have hv:=List.mem_toFinset.mp v.property;have hw:=List.mem_toFinset.mp w.property;have pv:=used _ hv;have pw:=used _ hw
  rcases lt_trichotomy v.val w.val with l|e|r
  · exact False.elim (distinct hv hw l (by omega))
  · exact e
  · exact False.elim (distinct hw hv r (by omega))
 have n9:=Fintype.card_le_of_injective _ injection;simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at n9;rw [List.toFinset_card_of_nodup nd] at fit;obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty;have positive:=small w (List.mem_toFinset.mpr (included _ hw));omega
theorem n1 {s:State} {mask:Nat} (pass:g2 s.words mask s.bin=true):¬c2 full b4 s:=by
 rintro ⟨b,u,fit,_,run⟩
 obtain ⟨m,c,small,apart,pos,total⟩:=run.binRun.markedColor;exact t1 fit small apart pos total pass
def jw (w:Nat):Nat:=Nat.mul w4 (Nat.land w full)
def jx (w:Nat):Nat:=Nat.mul (Nat.land (Nat.mul q7 (Nat.land w full)) w4) full
theorem kj (w:Nat):jw w=rows w:=rfl
theorem km (w:Nat):jx w=cols w:=rfl
def s0 (scope w:Nat):Bool :=
 let yes:=Nat.land scope w
 match Nat.beq yes 0 with
 | true=>false
 | false=>match Nat.beq yes scope with | true=>false | false=>true
theorem bg (scope w:Nat):s0 scope w=p1 scope w:=by
 have h0:(Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0:=rfl;have hs:(Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope:=rfl;simp only [s0,p1]
 change (match Nat.beq (Nat.land scope w) 0 with | true=>false | false=>match Nat.beq (Nat.land scope w) scope with | true=>false | false=>true)=((Nat.land scope w != 0)&&(Nat.land scope w != scope))
 rw [h0,hs]
 cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def r2 (a b:Nat×Nat):Bool :=
 let shared:=Nat.land a.2 b.2
 s0 shared a.1||s0 shared b.1
theorem bj (a b:Nat×Nat):r2 a b=k1 a b:=by
 simp only [r2,k1,bg]; rfl
def p4 (m:Nat) (pos:Bool):Nat :=
 match pos with | true=>Nat.land m b4 | false=>Nat.xor m (Nat.land m b4)
theorem x6 (m:Nat) (pos:Bool):p4 m pos=j2 m pos:=by
 cases pos <;> rfl
def v6 (w m:Nat):Bool :=
 s0 (p4 m true) w||s0 (p4 m false) w
theorem cx (w m:Nat):v6 w m=q0 w m:=by
 simp only [v6,q0,bg,x6]
def r9 (a:Nat×Nat):List (Nat×Nat)->Bool
 | []=>true
 | b :: bs=>r2 a b&&r9 a bs
theorem z3 (a:Nat×Nat) (bs:List (Nat×Nat)):r9 a bs=q8x a bs:=by
 induction bs with
 | nil=>rfl
 | cons b bs ih=>simp only [r9,q8x,bj,ih]
def s4:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>r9 a rest&&s4 rest
theorem fg (xs:List (Nat×Nat)):s4 xs=q2 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [s4,q2,z3,ih]
def k0:List (Nat×Nat)->Bool
 | []=>true
 | a :: rest=>v6 a.1 a.2&&r9 a rest&&k0 rest
theorem w1 (xs:List (Nat×Nat)):k0 xs=g4 xs:=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [k0,g4,cx,z3,ih]
def v3 (x:Nat):Nat :=
 let a:=Nat.lor x (Nat.shiftRight x 66);let b:=Nat.lor a (Nat.shiftRight a 132);let c:=Nat.lor b (Nat.shiftRight b 264);let d:=Nat.lor c (Nat.shiftRight c 528);let e:=Nat.lor d (Nat.shiftRight d 1056)
 Nat.lor e (Nat.shiftRight e 2112)
theorem cw (x:Nat):v3 x=p9 66 6 x:=rfl
theorem cb (a b:Nat):a|||b=b|||a :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_comm]
theorem p7 (a b c:Nat):(a|||b)|||c=a|||(b|||c) :=
 Nat.eq_of_testBit_eq fun i=>by simp [Nat.testBit_or,Bool.or_assoc]
theorem t7 (a b c:Nat):a|||(b|||c)=b|||(a|||c):=by
 rw [← p7,cb a b,p7]
def m8:List (Nat×Nat)->Nat
 | []=>0
 | p :: ps=>p.2|||m8 ps
theorem m6 {i:Nat} {ds:List (Nat×Nat)} (h:∀ p∈ds,p.1≠i):d6 i ds=m8 ds:=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have hne:(p.1==i)=false:=beq_false_of_ne (h p (List.mem_cons_self ..));simp only [d6,m8,hne,Bool.false_eq_true,ite_false]
  rw [ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
def g6 (ds:List (Nat×Nat)):Prop:=∀ p∈ds,p.2=rows p.1^^^cols p.1
theorem cg (ws:List Nat):g6 (c7 ws):=by
 induction ws with
 | nil=>intro p hp; cases hp
 | cons w ws ih =>
  intro p hp
  cases List.mem_cons.mp hp with
  | inl e=>subst e; rfl
  | inr m=>exact ih p m
def bh (w:Nat):List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: ps=>match Nat.blt p.1 w with | true=>bh w ps | false=>p :: ps
theorem dj (w:Nat) {ps:List (Nat×Nat)} (h:g6 ps):g6 (bh w ps):=by
 induction ps with
 | nil=>exact h
 | cons p ps ih =>
  simp only [bh]
  split
  · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
  · exact h
def b8:List (Nat×Nat)->List Nat->Nat->Nat×List (Nat×Nat)
 | _,[],_=>(0,[])
 | pds,w :: ws,m =>
  match bh w pds with
  | (pw,pd) :: ps =>
   match Nat.beq pw w with
   | true =>
    let r:=b8 ps ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,pd) :: r.2) | false=>(Nat.lor r.1 pd,r.2)
   | false =>
    let d:=Nat.xor (rows w) (cols w);let r:=b8 ((pw,pd) :: ps) ws (Nat.shiftRight m 1)
    match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
  | [] =>
   let d:=Nat.xor (rows w) (cols w);let r:=b8 [] ws (Nat.shiftRight m 1)
   match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2)
theorem s7 {pds:List (Nat×Nat)} (hp:g6 pds) (w:Nat) (ws:List Nat) (m:Nat):∃ pds',g6 pds'/\b8 pds (w :: ws) m=let r:=b8 pds' ws (Nat.shiftRight m 1)
 let d:=rows w^^^cols w
 match Nat.beq (Nat.land m 1) 1 with | true=>(r.1,(w,d) :: r.2) | false=>(Nat.lor r.1 d,r.2):=by
 have hsv:=dj w hp
 cases hsk:bh w pds with
 | nil=>exact ⟨[],(fun _ h=>nomatch h),by simp [b8,hsk]⟩
 | cons p ps =>
  rcases p with ⟨pw,pd⟩
  cases heq:Nat.beq pw w with
  | true =>
   have hpw:pw=w:=Nat.eq_of_beq_eq_true heq
   have hpd:pd=rows w^^^cols w:=by
    rw [← hpw]; exact hsv (pw,pd) (hsk▸List.mem_cons_self ..)
   exact ⟨ps,(fun q hq=>hsv q (hsk▸List.mem_cons_of_mem _ hq)),by simp [b8,hsk,heq,hpd]⟩
  | false =>
   exact ⟨(pw,pd) :: ps,(hsk▸hsv),by simp [b8,hsk,heq]⟩
theorem bw (ws:List Nat):c8 ws 0=[]:=by
 cases ws <;> rfl
theorem m9 {ws:List Nat} (hnd:ws.Nodup):∀ {pds:List (Nat×Nat)} (_hp:g6 pds) (m:Nat),let r:=b8 pds ws m
 r.2.map Prod.fst=c8 ws m /\
 r.1|||m8 r.2=m8 (c7 ws) /\
 ∀ i∈c8 ws m,r.1|||d6 i r.2=d6 i (c7 ws):=by
 induction ws with
 | nil =>
  intro pds _ m
  exact ⟨rfl,by simp [b8,m8,c7],fun _ hi=>nomatch hi⟩
 | cons w ws ih =>
  intro pds hp m;obtain ⟨hw_ni,hnd_ws⟩:=List.nodup_cons.mp hnd;obtain ⟨pds',hp',hstep⟩:=s7 hp w ws m;obtain ⟨ih_map,ih_or,ih_ex⟩:=ih hnd_ws hp' (Nat.shiftRight m 1);let r':=b8 pds' ws (Nat.shiftRight m 1);let d:=rows w^^^cols w;rw [hstep]
  change
   let r:=match Nat.beq (Nat.land m 1) 1 with | true=>(r'.1,(w,d) :: r'.2) | false=>(Nat.lor r'.1 d,r'.2)
   r.2.map Prod.fst=c8 (w :: ws) m /\
   r.1|||m8 r.2=m8 (c7 (w :: ws)) /\
   ∀ i∈c8 (w :: ws) m,r.1|||d6 i r.2=d6 i (c7 (w :: ws))
  cases hbit:Nat.beq (Nat.land m 1) 1 with
  | true =>
   have hm0:Nat.beq m 0=false:=by
    cases hm:Nat.beq m 0 with
    | false=>rfl
    | true=>have h0:m=0:=Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
   simp only [c8,hm0,hbit,List.map_cons,m8,c7]
   refine ⟨congrArg (w :: ·) ih_map,?_,?_⟩
   · rw [t7,ih_or]
   · intro i hi
     cases List.mem_cons.mp hi with
     | inl ei =>
      subst i;simp only [d6,beq_self_eq_true,ite_true]
      have hni_r:∀ p∈r'.2,p.1≠w:=fun p hp' hpw =>
       hw_ni (g8 w (ih_map▸List.mem_map.mpr ⟨p,hp',hpw⟩))
      have hni_d:∀ p∈c7 ws,p.1≠w:=fun p hp' hpw=>by
       rw [y8] at hp';obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp';exact hw_ni (hpw▸hu)
      rw [m6 hni_r,m6 hni_d,ih_or]
     | inr mi =>
      have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
      have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d6,hbf,Bool.false_eq_true,ite_false];rw [t7,ih_ex i mi]
  | false =>
   simp only [c7,m8]
   have hmw:c8 (w :: ws) m=c8 ws (Nat.shiftRight m 1):=by
    simp only [c8]
    cases hm0:Nat.beq m 0 with
    | true =>
     have h0:m=0:=Nat.eq_of_beq_eq_true hm0;subst h0;exact (bw ws).symm
    | false=>simp only [hbit]
   rw [hmw];refine ⟨ih_map,?_,?_⟩
   · change (r'.1|||d)|||m8 r'.2=d|||m8 (c7 ws)
     rw [cb r'.1 d,p7,ih_or]
   · intro i mi
     have hne:w≠i:=fun h=>hw_ni (h▸g8 i mi)
     have hbf:(w==i)=false:=beq_false_of_ne hne;simp only [d6,hbf,Bool.false_eq_true,ite_false]
     change (r'.1|||d)|||d6 i r'.2=d|||d6 i (c7 ws)
     rw [cb r'.1 d,p7,ih_ex i mi]
def k6 (pt out:Nat):List (Nat×Nat)->Nat×List (Nat×Nat)
 | []=>(0,[])
 | (w,d) :: rest =>
  let (suf,acc):=k6 pt (Nat.lor out d) rest;let ex:=Nat.lor out suf
  (Nat.lor d suf,(w,Nat.land (v3 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
theorem t5 {ins ds:List (Nat×Nat)} (hnd:(ins.map Prod.fst).Nodup):∀ {out:Nat} (_h:∀ p∈ins,out|||d6 p.1 ins=d6 p.1 ds),(k6 c5 out ins).1=m8 ins/\(k6 c5 out ins).2=h3 ds (ins.map Prod.fst):=by
 induction ins with
 | nil=>intro out _; exact ⟨rfl,rfl⟩
 | cons p rest ih =>
  rcases p with ⟨w,d⟩
  intro out h;obtain ⟨hw_ni,hnd_r⟩:=List.nodup_cons.mp hnd
  have hrest:∀ q∈rest,(out|||d)|||d6 q.1 rest=d6 q.1 ds:=by
   intro q hq
   have hne:w≠q.1:=fun heq=>hw_ni (heq▸List.mem_map.mpr ⟨q,hq,rfl⟩)
   have hbf:(w==q.1)=false:=beq_false_of_ne hne;have h1:=h q (List.mem_cons_of_mem _ hq);simp only [d6,hbf,Bool.false_eq_true,ite_false] at h1;rw [p7,h1]
  obtain ⟨ih1,ih2⟩:=ih hnd_r hrest
  have hni_r:∀ q∈rest,q.1≠w:=fun q hq heq=>hw_ni (List.mem_map.mpr ⟨q,hq,heq⟩)
  have hex_w:out|||m8 rest=d6 w ds:=by
   have h0:=h (w,d) (List.mem_cons_self ..);simp only [d6,beq_self_eq_true,ite_true] at h0;rw [← m6 hni_r,h0]
  simp only [k6,m8,h3,List.map_cons]
  change (d|||(k6 c5 (out|||d) rest).1=d|||m8 rest) /\
   ((w,v3 (c5^^^(c5&&&(out|||(k6 c5 (out|||d) rest).1)))&&&full) :: (k6 c5 (out|||d) rest).2=(w,f0 ds w) :: h3 ds (rest.map Prod.fst))
  rw [ih1,ih2,hex_w,cw];exact ⟨rfl,rfl⟩
def l7 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length)&&s4 (k6 pt out ins).2
def l8 (pt:Nat) (pds:List (Nat×Nat)) (ws:List Nat) (mask budget:Nat):Bool :=
 let (out,ins):=b8 pds ws mask
 match ins with
 | []=>false
 | _ :: _=>Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length)&&k0 (k6 pt out ins).2
theorem x8 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l7 c5 pds ws mask budget=l6 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m9 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l7,l6,hnd,Bool.true_and,fg,hlen,hsens,hmap];rfl
theorem y4 {pds:List (Nat×Nat)} (hp:g6 pds) {ws:List Nat} (hnd:b2 ws=true) (mask budget:Nat):l8 c5 pds ws mask budget=g2 ws mask budget:=by
 have nd:=d0 hnd;obtain ⟨hmap,_,hex⟩:=m9 nd hp mask
 have hnd_ins:((b8 pds ws mask).2.map Prod.fst).Nodup:=by
  rw [hmap]; exact d0 (g3 hnd)
 have hall:∀ p∈(b8 pds ws mask).2,
  (b8 pds ws mask).1|||d6 p.1 (b8 pds ws mask).2=d6 p.1 (c7 ws):=by
  intro p hp';exact hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=t5 hnd_ins hall
 have hlen:(b8 pds ws mask).2.length=(c8 ws mask).length:=by
  rw [← hmap,List.length_map]
 simp only [l8,g2,hnd,Bool.and_true,w1]
 cases hins:(b8 pds ws mask).2 with
 | nil =>
  have hmw:c8 ws mask=[]:=by rw [← hmap,hins]; rfl
  simp [hmw]
 | cons a rest =>
  have hmw:c8 ws mask=a.1 :: rest.map Prod.fst:=by rw [← hmap,hins]; rfl
  have hlen':(a :: rest).length=(a.1 :: rest.map Prod.fst).length:=by simp
  rw [hins] at hsens;simp only [hmw,List.isEmpty_cons,Bool.not_false,Bool.true_and];rw [hsens,hlen'];rfl
theorem s9 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l7 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 s8 (x8 hp hnd mask s.bin▸pass)
theorem t2 {pds:List (Nat×Nat)} {s:State} {mask:Nat} (hp:g6 pds) (hnd:b2 s.words=true) (pass:l8 c5 pds s.words mask s.bin=true):¬c2 full b4 s :=
 n1 (y4 hp hnd mask s.bin▸pass)
end b7.c4
namespace b7
open c3 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem gd {b u:Nat} (run:j0 full b4 b u h4.toFinset):10<=b/\2<=u:=by
 constructor
 · by_contra! small
   have cert:c4.g2 (s1 9 u).words 31 (s1 9 u).bin=true:=by
    change c4.g2 h4 31 9=true;decide +kernel
   exact c4.n1 cert ⟨b,u,by change b<=9; omega,by rfl,run⟩
 · have bound:=n0 (r:=0) (xs:=[4,28,30]) run (by decide +kernel)
   have two:d2 b4 0 [4,28,30]=2:=by decide +kernel
   rw [two] at bound;by_contra! small
   have cases:u=0\/u=1:=by omega
   rcases cases with zero|one <;> simp_all
theorem kf {s:Nat} (ok:HasCircuitSize 6 (fun x:Fin 6->Bool=>b4.testBit (tableIndex x)) s):∃ b u,b+u<=s/\10<=b/\2<=u/\j0 full b4 b u h4.toFinset:=by
 obtain ⟨C,fan,size,eval⟩:=ok
 have sampleTarget:∀ r:Fin 64,b4.testBit (tableIndex (fun i:Fin 6=>r.val.testBit i.val))=b4.testBit r.val:=by decide
 have rep (i:Fin 64):C.eval (q5 i)=b4.testBit i.val :=
  (eval _).trans (sampleTarget i)
 obtain ⟨b,u,total,run⟩:=jt fan rep;obtain ⟨binMin,notMin⟩:=gd run;exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end b7
namespace b7.df
open c3
open b0
def mask (mode:Bool) (w:Nat):=m2 mode (c4.rows w) (c4.cols w)
def bank (mode:Bool) (ws:List Nat):=ws.map (fun w=>(w,mask mode w))
def rest (ds:List (Nat×Nat)) (a b:Nat):=ds.filter (fun p=>p.1 != a&&p.1 != b)
def k9 (ds:List (Nat×Nat)):=ds.foldr (fun p r=>p.2|||r) 0
def w5 (pred:Bool) (x:Nat):=if pred then x else 0
def n9 (n:Nat) (a b:Nat) (ka kb:Bool):=n+1+(ka&&(a != b||kb)).toNat+(kb&&a != b).toNat
theorem dn {s:State} (pos:c2 full b4 s):s.words.toFinset.card<=s.bin+1:=by
 obtain ⟨b,u,fit,_,run⟩:=pos;obtain ⟨m,⟨c,bounds,_⟩,total⟩:=run.binRun.color
 by_cases em:s.words.toFinset = ∅
 · simp [em]
 · obtain ⟨w,hw⟩:=Finset.nonempty_iff_ne_empty.mpr em
   have h:=bounds w hw;omega
theorem gq (mode:Bool) (ws:List Nat) (a b:Nat):(rest (bank mode ws) a b).map Prod.fst=ws.filter (fun w=>w != a&&w != b):=by
 induction ws with
 | nil=>simp [rest,bank]
 | cons w ws ih =>
  by_cases hit:w != a&&w != b
  · simpa [bank,rest,hit] using congrArg (List.cons w) ih
  · simpa [bank,rest,hit] using ih
theorem hn {ws:List Nat} {z a b:Nat} (nd:ws.Nodup) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (ka kb:Bool) (mode:Bool):(c9 ws z a b ka kb).toFinset.card=n9 (rest (bank mode ws) a b).length a b ka kb:=by
 let tail:=ws.filter (fun v=>v != a&&v != b)
 let S:=tail.toFinset
 have lengthEq:(rest (bank mode ws) a b).length=tail.length:=by
  simpa [tail] using congrArg List.length (gq mode ws a b)
 rw [lengthEq];have seteq:(c9 ws z a b ka kb).toFinset =
  insert z (b0.b3 (b0.b3 S (kb&&a != b) b) (ka&&(a != b||kb)) a):=by
  ext i
  by_cases ea:i=a <;> by_cases eb:i=b <;> cases ka <;> cases kb <;>
   by_cases eq:a=b <;> simp_all [List.mem_toFinset,w8,b0.b3,S,tail]
 rw [seteq]
 have na:a∉S:=by simp [S,tail]
 have nb:b∉S:=by simp [S,tail]
 have nz:z∉S:=by simp [S,tail,fresh]
 have nza:z≠a:=by rintro rfl;exact fresh ha
 have nzb:z≠b:=by rintro rfl;exact fresh hb
 have card:S.card=tail.length:=List.toFinset_card_of_nodup (nd.filter _)
 by_cases eq:a=b
 · subst b
   cases ka <;> cases kb <;> simp_all [b0.b3,n9,Finset.card_insert_of_notMem]
 · have neB:(a != b)=true:=bne_iff_ne.mpr eq
   simp only [n9,neB]
   cases ka <;> cases kb <;> simp_all [b0.b3,Finset.card_insert_of_notMem] <;> omega
theorem gw {x:Nat×Nat} {ds:List (Nat×Nat)} {j:Nat} (mem:x∈ds) (high:x.2.testBit j=true):(k9 ds).testBit j=true:=by
 induction ds with
 | nil=>simp at mem
 | cons q ds ih =>
  rcases List.mem_cons.mp mem with same|tail
  · subst q; simp [k9,Nat.testBit_or,high]
  · simp only [k9,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr (ih tail)
def k3 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 base|||zmask|||w5 ka amask|||w5 kb bmask
theorem gx {ws:List Nat} {z a b j:Nat} {ka kb mode:Bool} {v:Nat} (mem:v∈c9 ws z a b ka kb) (high:(mask mode v).testBit j=true):(k3 (k9 (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true:=by
 simp only [k3,Nat.testBit_or,Bool.or_eq_true]
 rcases (w8.mp mem) with hz | ⟨hw,sa,sb⟩
 · exact Or.inl (Or.inl (Or.inr (hz▸high)))
 · by_cases ea:v=a
   · have k:=sa.resolve_left (not_not.mpr ea)
     exact Or.inl (Or.inr (by simpa [w5,k,←ea] using high))
   by_cases eb:v=b
   · have k:=sb.resolve_left (not_not.mpr eb)
     exact Or.inr (by simpa [w5,k,←eb] using high)
   have hm:(v,mask mode v)∈rest (bank mode ws) a b:=by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
   exact Or.inl (Or.inl (Or.inl (gw hm high)))
theorem jr {ws:List Nat} {z a b maskAll:Nat} {ka kb mode:Bool} (cover:∀ (v j:Nat),v∈c9 ws z a b ka kb->(mask mode v).testBit j=true->maskAll.testBit j=true) (cut:(c4.b9&&&maskAll) != c4.b9):c4.kd mode (c9 ws z a b ka kb)=true:=by
 apply bne_iff_ne.mpr;intro bad;apply bne_iff_ne.mp cut;apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 by_cases yes:c4.b9.testBit j=true
 · have eq:=congrArg (fun n:Nat=>n.testBit j) bad
   simp only [Nat.testBit_and,yes,Bool.true_and] at eq;have locate {xs:List Nat} (ok:(c4.bad mode xs).testBit j=true) :
    ∃ v∈xs,(mask mode v).testBit j=true:=by
    induction xs with
    | nil=>simp [c4.bad] at ok
    | cons v vs ih =>
     rw [c4.bad,Nat.testBit_or,Bool.or_eq_true] at ok
     rcases ok with first|t
     · exact ⟨v,by simp,first⟩
     · obtain ⟨u,hu,ok⟩:=ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
   obtain ⟨v,hv,on⟩:=locate eq;simp [yes,cover v j hv on]
 · cases bx:c4.b9.testBit j <;> simp_all
def s3:List (Bool×Bool):=g0.flatMap (fun a=>g0.map (fun b=>(a,b)))
def r3:List (Bool×Bool):=g0.map (fun k=>(k,k))
def r0 (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):List State :=
 let tail:=rest ds a.1 b.1;let base:=k9 tail;let zm:=mask (inv==0) z;let nd:=b2 ws
 pairs.filterMap fun k =>
  if nd&&Nat.blt (bin+1) (n9 tail.length a.1 b.1 k.1 k.2) then none
  else if (c4.b9&&&k3 base zm a.2 b.2 k.1 k.2) != c4.b9 then none
  else some ⟨c9 ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem kl {ws:List Nat} {bin inv a b z:Nat} {ka kb:Bool} {ps:List (Bool×Bool)} (mem:(ka,kb)∈ps) (ha:a∈ws) (hb:b∈ws) (fresh:z∉ws) (pos:c2 full b4 ⟨c9 ws z a b ka kb,bin,inv⟩):(⟨c9 ws z a b ka kb,bin,inv⟩:State)∈r0 ws bin inv (bank (inv==0) ws) (a,mask (inv==0) a) (b,mask (inv==0) b) z ps:=by
 apply List.mem_filterMap.mpr;refine ⟨(ka,kb),mem,?_⟩;simp only [r0]
 split
 next denied =>
  obtain ⟨nd,large⟩:=Bool.and_eq_true_iff.mp denied;have card:=dn pos;change (c9 ws z a b ka kb).toFinset.card<=bin+1 at card;rw [hn (d0 nd) ha hb fresh ka kb (inv==0)] at card;have greater:=y3 large;omega
 next good =>
  split
  next cut =>
   apply False.elim
   exact c4.gy (s:=⟨c9 ws z a b ka kb,bin,inv⟩) (jr (fun _ _ m h=>gx m h) cut) pos
  next=>rfl
def n6 (s:State):List State :=
 (if s.inv=0 then [] else
  let u:=s.inv-1;let ds:=bank (u==0) s.words
  ds.flatMap fun a =>
   let z:=b6 full a.1
   if d5 full s.words z then r0 s.words s.bin u ds a a z r3 else []) ++
 (if s.bin=0 then [] else
  let ds:=bank (s.inv==0) s.words
  ds.flatMap fun a=>ds.flatMap fun b =>
   if b.1<a.1 then g0.flatMap (fun op =>
    let z:=b5 full op a.1 b.1
    if d5 full s.words z then r0 s.words (s.bin-1) s.inv ds a b z s3 else []) else [])
theorem t8 {ws:List Nat} {z:Nat} (h:d5 full ws z=true):z∉ws:=by
 have:=(Bool.and_eq_true_iff.mp h).2
 simpa [List.contains_iff_mem] using this
theorem cm {ws:List Nat} (mode:Bool) {a:Nat} (ha:a∈ws):(a,mask mode a)∈bank mode ws :=
 List.mem_map.mpr ⟨a,ha,rfl⟩
theorem kc {s t:State} (member:t∈c3.n6 full s) (pos:c2 full b4 t):t∈n6 s:=by
 rcases List.mem_append.mp member with un|bi
 · apply List.mem_append_left
   by_cases zero:s.inv=0
   · simpa [zero] using un
   simp only [zero,ite_false] at un ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp un;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;apply List.mem_flatMap.mpr;refine ⟨(a,mask ((s.inv-1)==0) a),cm _ ha,?_⟩
   by_cases al:d5 full s.words (b6 full a)=true
   · simp only [al,ite_true] at h ⊢
     obtain ⟨k,hk,rfl⟩:=List.mem_map.mp h;exact kl (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (t8 al) pos
   · simp [al] at h
 · apply List.mem_append_right
   by_cases zero:s.bin=0
   · simpa [zero] using bi
   simp only [zero,ite_false] at bi ⊢;obtain ⟨l,hl,rfl⟩:=List.mem_map.mp bi;obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl;obtain ⟨b,hb,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨(a,mask (s.inv==0) a),cm _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),cm _ hb,?_⟩⟩
   by_cases ord:b<a
   · simp only [ord,ite_true] at h ⊢
     obtain ⟨op,hop,h⟩:=List.mem_flatMap.mp h;apply List.mem_flatMap.mpr;refine ⟨op,hop,?_⟩
     by_cases al:d5 full s.words (b5 full op a b)=true
     · simp only [al,ite_true] at h ⊢
       obtain ⟨ka,hka,h⟩:=List.mem_flatMap.mp h;obtain ⟨kb,hkb,rfl⟩:=List.mem_map.mp h;exact kl (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (t8 al) pos
     · simp [al] at h
   · simp [ord] at h
theorem jm {s:State} (pos:c2 full b4 s):y1 b4 s=true\/∃ t∈n6 s,c2 full b4 t:=by
 rcases dz pos with done|⟨t,h,p⟩
 · exact Or.inl done
 · exact Or.inr ⟨t,kc h p,p⟩
def r6 (d:Nat) (conj:Bool) (a b:Nat):Nat :=
 match conj with | true=>Nat.land (Nat.land a b) d | false=>Nat.land (Nat.lor a b) d
theorem fn (d:Nat) (conj:Bool) (a b:Nat):r6 d conj a b=b5 d conj a b:=by
 cases conj <;> rfl
def p8 (d a:Nat):Nat:=Nat.xor d (Nat.land d a)
theorem dw (d a:Nat):p8 d a=b6 d a:=rfl
def x0 (mono:Bool) (pos neg:Nat):Nat :=
 match mono with | true=>Nat.xor pos (Nat.land pos neg) | false=>Nat.xor pos neg
theorem z7 (mono:Bool) (pos neg:Nat):x0 mono pos neg=m2 mono pos neg:=by
 cases mono <;> rfl
def jf (mode:Bool) (w:Nat):Nat:=x0 mode (c4.jw w) (c4.jx w)
theorem fl (mode:Bool) (w:Nat):jf mode w=mask mode w:=z7 mode _ _
def fv (mode:Bool):List Nat->List (Nat×Nat)
 | []=>[]
 | w :: ws=>(w,jf mode w) :: fv mode ws
theorem ft (mode:Bool) (ws:List Nat):fv mode ws=bank mode ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>simp [fv,bank,fl,ih]
def k2 (a b:Nat):List (Nat×Nat)->Nat×Nat
 | []=>(0,0)
 | p :: ps =>
  match Nat.beq p.1 a with
  | true=>k2 a b ps
  | false=>match Nat.beq p.1 b with
   | true=>k2 a b ps
   | false =>
    let (cnt,msk):=k2 a b ps
    (Nat.add cnt 1,Nat.lor p.2 msk)
theorem bl (a b:Nat) (ds:List (Nat×Nat)):k2 a b ds=((rest ds a b).length,k9 (rest ds a b)):=by
 induction ds with
 | nil=>rfl
 | cons p ps ih =>
  have ha:(p.1 != a) = !Nat.beq p.1 a:=rfl;have hb:(p.1 != b) = !Nat.beq p.1 b:=rfl;simp only [rest] at ih;simp only [k2,rest,List.filter_cons,ha,hb]
  cases Nat.beq p.1 a with
  | true=>simpa using ih
  | false =>
   cases Nat.beq p.1 b with
   | true=>simpa using ih
   | false =>
    simp only [Bool.not_false,Bool.and_self,ite_true,List.length_cons,k9,List.foldr_cons];rw [ih];rfl
def br (pred:Bool) (x:Nat):=match pred with | true=>x | false=>0
theorem fj (pred:Bool) (x:Nat):br pred x=w5 pred x:=by cases pred <;> rfl
def jl (n:Nat) (a b:Nat) (ka kb:Bool) :=
 Nat.add (Nat.add (Nat.add n 1) (ka&&(!Nat.beq a b||kb)).toNat) (kb && !Nat.beq a b).toNat
theorem hf (n a b:Nat) (ka kb:Bool):jl n a b ka kb=n9 n a b ka kb:=rfl
def v2 (base zmask amask bmask:Nat) (ka kb:Bool) :=
 Nat.lor (Nat.lor (Nat.lor base zmask) (br ka amask)) (br kb bmask)
theorem ct (base zmask amask bmask:Nat) (ka kb:Bool):v2 base zmask amask bmask ka kb=k3 base zmask amask bmask ka kb:=by
 simp only [v2,k3,fj]; rfl
def v7:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def x7:List (Bool×Bool):=[(false,false),(true,true)]
theorem cy:v7=s3:=rfl
theorem dt:x7=r3:=rfl
def k4 (st:Nat) (ws:List Nat) (bin inv tlen base zm:Nat) (a b:Nat×Nat) (z:Nat) (nd:Bool):List (Bool×Bool)->List State
 | []=>[]
 | k :: ks =>
  match nd&&Nat.blt (Nat.add bin 1) (jl tlen a.1 b.1 k.1 k.2) with
  | true=>k4 st ws bin inv tlen base zm a b z nd ks
  | false =>
   match Nat.beq (Nat.land st (v2 base zm a.2 b.2 k.1 k.2)) st with
   | false=>k4 st ws bin inv tlen base zm a b z nd ks
   | true=>⟨gj ws z a.1 b.1 k.1 k.2,bin,inv⟩ :: k4 st ws bin inv tlen base zm a b z nd ks
theorem dx (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):k4 c4.b9 ws bin inv (rest ds a.1 b.1).length (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a b z (b2 ws) pairs=r0 ws bin inv ds a b z pairs:=by
 induction pairs with
 | nil=>rfl
 | cons k ks ih =>
  simp only [k4,r0,List.filterMap_cons,hf,ct,dd] at ih ⊢
  cases h1:(b2 ws&&Nat.blt (bin+1) (n9 (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
  | true=>simpa [h1] using ih
  | false =>
   have hne:((c4.b9&&&k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2) != c4.b9) =
    !Nat.beq (Nat.land c4.b9 (k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9:=rfl
   cases h2:Nat.beq (Nat.land c4.b9 (k3 (k9 (rest ds a.1 b.1)) (mask (inv==0) z) a.2 b.2 k.1 k.2)) c4.b9 with
   | false =>
    simp only [h2,hne,Bool.not_false,ite_true];exact ih
   | true =>
    simp only [h2,hne,Bool.not_true];exact congrArg _ ih
def x9 (st:Nat) (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (nd:Bool) (pairs:List (Bool×Bool)):List State :=
 let (tlen,base):=k2 a.1 b.1 ds;let zm:=jf (Nat.beq inv 0) z
 k4 st ws bin inv tlen base zm a b z nd pairs
theorem dc (ws:List Nat) (bin inv:Nat) (ds:List (Nat×Nat)) (a b:Nat×Nat) (z:Nat) (pairs:List (Bool×Bool)):x9 c4.b9 ws bin inv ds a b z (b2 ws) pairs=r0 ws bin inv ds a b z pairs:=by
 simp only [x9,bl,fl];exact dx ws bin inv ds a b z pairs
theorem j7 {st:Nat} {ws:List Nat} {bin inv tlen base zm:Nat} {a b:Nat×Nat} {z:Nat} {nd:Bool} {pairs:List (Bool×Bool)} (hord:b2 ws=true) (hz:z∉ws):∀ t∈k4 st ws bin inv tlen base zm a b z nd pairs,b2 t.words=true:=by
 induction pairs with
 | nil=>intro t ht; cases ht
 | cons k ks ih =>
  intro t ht;simp only [k4] at ht
  split at ht
  · exact ih t ht
  · split at ht
    · exact ih t ht
    · cases List.mem_cons.mp ht with
      | inl e=>subst e; simpa [dd] using z9 hord hz
      | inr m=>exact ih t m
def n2 (st:Nat) (ws:List Nat) (bin u:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest =>
  let z:=p8 full a.1
  let cur:=match l1 full ws z with | true=>x9 st ws bin u ds a a z nd x7 | false=>[]
  cur++n2 st ws bin u nd ds rest
theorem dg (ws:List Nat) (bin u:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):n2 c4.b9 ws bin u (b2 ws) ds xs=xs.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else []):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih =>
  show (match l1 full ws (p8 full a.1) with
   | true=>x9 c4.b9 ws bin u ds a a (p8 full a.1) (b2 ws) x7
   | false=>[])++n2 c4.b9 ws bin u (b2 ws) ds rest =
   (if d5 full ws (b6 full a.1) then r0 ws bin u ds a a (b6 full a.1) r3 else []) ++
   rest.flatMap (fun a=>let z:=b6 full a.1; if d5 full ws z then r0 ws bin u ds a a z r3 else [])
  rw [dw,m5,dt,dc,ih]
  cases d5 full ws (b6 full a.1) <;> rfl
theorem s5 {st:Nat} {ws:List Nat} {bin u:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈n2 st ws bin u nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [n2,List.mem_append] at ht
  cases ht with
  | inl h1 =>
   cases hal:l1 full ws (p8 full a.1) with
   | false=>simp [hal] at h1
   | true =>
    simp only [hal] at h1;rw [m5] at hal;exact j7 hord (m7 hal) t h1
  | inr h2=>exact ih t h2
def n7 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)) (a:Nat×Nat):List (Nat×Nat)->List State
 | []=>[]
 | b :: rest =>
  match Nat.blt b.1 a.1 with
  | false=>n7 st ws b1 inv nd ds a rest
  | true =>
   let z0:=r6 full false a.1 b.1
   let c0:=match l1 full ws z0 with | true=>x9 st ws b1 inv ds a b z0 nd v7 | false=>[]
   let z1:=r6 full true a.1 b.1
   let c1:=match l1 full ws z1 with | true=>x9 st ws b1 inv ds a b z1 nd v7 | false=>[]
   c0++c1++n7 st ws b1 inv nd ds a rest
theorem fs (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (a:Nat×Nat) (xs:List (Nat×Nat)):n7 c4.b9 ws b1 inv (b2 ws) ds a xs=xs.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then r0 ws b1 inv ds a b z s3 else []) else []):=by
 induction xs with
 | nil=>rfl
 | cons b rest ih =>
  simp only [n7,List.flatMap_cons,ih]
  cases hlt:Nat.blt b.1 a.1 with
  | false =>
   have hnlt:¬(b.1 < a.1):=fun h=>Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
   simp [hnlt]
  | true =>
   have hlt':b.1 < a.1:=y3 hlt;dsimp only
   simp only [hlt',ite_true,g0,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    fn,m5,cy,dc]
   cases d5 full ws (b5 full false a.1 b.1) <;> cases d5 full ws (b5 full true a.1 b.1) <;> simp [List.append_assoc]
theorem w0 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} {a:Nat×Nat} (hord:b2 ws=true):∀ t∈n7 st ws b1 inv nd ds a xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons b rest ih =>
  intro t ht;simp only [n7] at ht
  cases hlt:Nat.blt b.1 a.1 with
  | false=>simp only [hlt] at ht; exact ih t ht
  | true =>
   simp only [hlt,List.mem_append] at ht
   rcases ht with (h0 | h1) | h2
   · cases hal:l1 full ws (r6 full false a.1 b.1) with
     | false=>simp [hal] at h0
     | true =>
      simp only [hal] at h0;rw [m5] at hal;exact j7 hord (m7 hal) t h0
   · cases hal:l1 full ws (r6 full true a.1 b.1) with
     | false=>simp [hal] at h1
     | true =>
      simp only [hal] at h1;rw [m5] at hal;exact j7 hord (m7 hal) t h1
   · exact ih t h2
def q1 (st:Nat) (ws:List Nat) (b1 inv:Nat) (nd:Bool) (ds:List (Nat×Nat)):List (Nat×Nat)->List State
 | []=>[]
 | a :: rest=>n7 st ws b1 inv nd ds a ds++q1 st ws b1 inv nd ds rest
theorem fr (ws:List Nat) (b1 inv:Nat) (ds:List (Nat×Nat)) (xs:List (Nat×Nat)):q1 c4.b9 ws b1 inv (b2 ws) ds xs=xs.flatMap (fun a=>ds.flatMap (fun b=>if b.1 < a.1 then g0.flatMap (fun op=>let z:=b5 full op a.1 b.1; if d5 full ws z then r0 ws b1 inv ds a b z s3 else []) else [])):=by
 induction xs with
 | nil=>rfl
 | cons a rest ih=>simp only [q1,List.flatMap_cons,fs,ih]
theorem v9 {st:Nat} {ws:List Nat} {b1 inv:Nat} {nd:Bool} {ds xs:List (Nat×Nat)} (hord:b2 ws=true):∀ t∈q1 st ws b1 inv nd ds xs,b2 t.words=true:=by
 induction xs with
 | nil=>intro t ht; cases ht
 | cons a rest ih =>
  intro t ht;simp only [q1,List.mem_append] at ht
  cases ht with
  | inl h1=>exact w0 hord t h1
  | inr h2=>exact ih t h2
def k5 (s:State):List State :=
 let st:=c4.b9;let nd:=b2 s.words
 (match s.inv with
  | 0=>[]
  | u+1 =>
   let ds:=fv (Nat.beq u 0) s.words
   n2 st s.words s.bin u nd ds ds) ++
 (match s.bin with
  | 0=>[]
  | b1+1 =>
   let ds:=fv (Nat.beq s.inv 0) s.words
   q1 st s.words b1 s.inv nd ds ds)
theorem fd (s:State):k5 s=n6 s:=by
 simp only [k5,n6];congr 1
 · cases hs:s.inv with
   | zero=>rfl
   | succ u =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ft];exact dg s.words s.bin u (bank (u==0) s.words) (bank (u==0) s.words)
 · cases hs:s.bin with
   | zero=>rfl
   | succ b1 =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ft];exact fr s.words b1 s.inv (bank (s.inv==0) s.words) (bank (s.inv==0) s.words)
theorem hg {s:State} (pos:c2 full b4 s):y1 b4 s=true\/∃ t∈k5 s,c2 full b4 t:=by
 rw [fd];exact jm pos
theorem t0 {s:State} (hord:b2 s.words=true):∀ t∈k5 s,b2 t.words=true:=by
 intro t ht;simp only [k5,List.mem_append] at ht
 cases ht with
 | inl h1 =>
  cases hs:s.inv with
  | zero=>simp [hs] at h1
  | succ u=>simp only [hs] at h1; exact s5 hord t h1
 | inr h2 =>
  cases hs:s.bin with
  | zero=>simp [hs] at h2
  | succ b1=>simp only [hs] at h2; exact v9 hord t h2
end b7.df
namespace g1
open c3 b7 g7.f6
def kk (acc:Nat):List Nat->Nat
 | []=>acc
 | w :: ws=>kk (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws:List Nat):Nat:=kk 0 ws
inductive T8 where
 | z
 | l (v:Nat)
 | n (a0 a1 a2 a3 a4 a5 a6 a7:T8)
def T8.get:T8->Nat->Nat
 | T8.z,_=>0
 | T8.l v,_=>v
 | T8.n a0 a1 a2 a3 a4 a5 a6 a7,i =>
  let j:=Nat.shiftRight i 3
  match Nat.beq (Nat.land i 4) 0 with
  | true =>
   match Nat.beq (Nat.land i 2) 0 with
   | true=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a0 j | false=>T8.get a1 j
   | false=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a2 j | false=>T8.get a3 j
  | false =>
   match Nat.beq (Nat.land i 2) 0 with
   | true=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a4 j | false=>T8.get a5 j
   | false=>match Nat.beq (Nat.land i 1) 0 with | true=>T8.get a6 j | false=>T8.get a7 j
abbrev Z:=T8.z
abbrev L:=T8.l
abbrev N:=T8.n
structure fz where
 lengths:List Nat
 symbols:T8
def y7:Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>Nat.land v 63 :: y7 k (Nat.shiftRight v 6)
def l4 (pt:Nat) (pds:List (Nat×Nat)) (s:State) (code:Nat):Bool :=
 let tag:=Nat.land code 3
 match Nat.beq tag 1 with
 | true=>c4.l7 pt pds s.words (Nat.shiftRight code 2) s.bin
 | false =>
  match Nat.beq tag 3 with
  | true=>c4.l8 pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
   let p2:=Nat.shiftLeft 1 s.inv;let rs:=y7 (Nat.add p2 p2) (Nat.shiftRight code 2)
   x2 full s.words (rs.headD 0) rs.tail&&Nat.ble p2 (j1 b4 (rs.headD 0) rs.tail)
theorem j3 {pds:List (Nat×Nat)} {s:State} {code:Nat} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:l4 c4.c5 pds s code=true):¬c2 full b4 s:=by
 unfold l4 at pass;dsimp only at pass
 split at pass
 · exact c4.s9 hv hnd pass
 · split at pass
   · exact c4.t2 hv hnd pass
   · rintro ⟨b,u,_,ufit,run⟩
     obtain ⟨chain,high⟩:=Bool.and_eq_true_iff.mp pass
     have hp2:Nat.shiftLeft 1 s.inv=2^s.inv:=by
      change 1<<<s.inv=2^s.inv;simp [Nat.shiftLeft_eq]
     rw [gk,hp2] at chain;rw [s6,hp2] at high;have lo:=kg high;have hi:=n0 run chain
     have le:2^u<=2^s.inv:=Nat.pow_le_pow_right (by decide) ufit
     exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def n3:List Nat->List Nat->Bool
 | [],[]=>true
 | a :: as,b :: bs=>Nat.beq a b&&n3 as bs
 | _,_=>false
theorem dy {xs ys:List Nat} (h:n3 xs ys=true):xs=ys:=by
 induction xs generalizing ys with
 | nil=>cases ys with | nil=>rfl | cons _ _=>simp [n3] at h
 | cons a as ih =>
  cases ys with
  | nil=>simp [n3] at h
  | cons b bs =>
   simp only [n3,Bool.and_eq_true] at h;rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def q6 (o:Option State) (t:State):Bool :=
 match o with
 | none=>false
 | some s=>Nat.beq s.bin t.bin&&Nat.beq s.inv t.inv&&n3 s.words t.words
theorem cv {o:Option State} {t:State} (h:q6 o t=true):o=some t:=by
 cases o with
 | none=>simp [q6] at h
 | some s =>
  simp only [q6,Bool.and_eq_true] at h;have hb:=Nat.eq_of_beq_eq_true h.1.1;have hu:=Nat.eq_of_beq_eq_true h.1.2;have hw:=dy h.2
  cases s; cases t; simp_all
def j9 (pt:Nat) (pds:List (Nat×Nat)) (syms:T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match l4 pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
   | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match l4 pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
    | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match l4 pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
     | true=>j9 pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     match Nat.blt code split with
     | true =>
      match q6 (next code) t with
      | true=>j9 pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match l4 pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
      | true=>j9 pt pds syms next split ebits emask ts tail
      | false=>none
theorem cf {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j9 c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  simp only [j9] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h=>subst h; exact j3 hv ht_ord hcut
      | inr tail=>exact ih hts_ord ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h=>subst h; exact j3 hv ht_ord hcut
        | inr tail=>exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h=>subst h; exact j3 hv ht_ord hcut
          | inr tail=>exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact later _ _ (cv hfound)
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h=>subst h; exact j3 hv ht_ord hcut
            | inr tail=>exact ih hts_ord ok _ tail
          · cases ok
theorem fh {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y1 b4 s=false) (ok:j9 c4.c5 pds syms next split ebits emask (df.k5 s) code=some rest):¬c2 full b4 s:=by
 intro run
 rcases df.hg run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cf hv (df.t0 hnd_s) past ok t mem r
end g1
namespace g1
open c3
def jj (dictionary:T8):Nat->Nat->List Nat
 | 0,_=>[]
 | k+1,v=>match Nat.beq v 0 with | true=>[] | false=>T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: jj dictionary k (Nat.shiftRight v 9)
def db:List Nat->List Nat->List Nat
 | [],acc=>acc
 | w :: ws,acc=>m1 w (db ws acc)
def fq (dict:T8) (total code:Nat):State :=
 let u:=Nat.land code 7;let xs:=c8 h4 (Nat.land (Nat.shiftRight code 3) 63)++jj dict 6 (Nat.shiftRight code 9)
 ⟨db xs [],Nat.sub total u,u⟩
def j5 (bank:Nat->Option State) (first len:Nat) :=
 ∀ i,first<=i->i < first+len->∀ t,bank i=some t->¬c2 full b4 t
theorem A {bank start a b} (x:j5 bank start a) (y:j5 bank (start+a) b):j5 bank start (a+b):=by
 intro i lo hi
 by_cases cut:i < start+a
 · exact x i lo cut
 · exact y i (by omega) (by omega)
theorem jc (_i:Nat) (_t:State) (h:(none:Option State)=some _t):¬c2 full b4 _t:=by contradiction
end g1
namespace g1
open c3 b7
def jh (pages:T8) (width i:Nat) :=
 let word:=T8.get pages (Nat.shiftRight i 4)
 Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def d7 (dict:T8) (total n width:Nat) (pages:T8) (i:Nat):Option State :=
 match Nat.blt i n with | true=>some (fq dict total (jh pages width i)) | false=>none
def x1 (pt:Nat) (syms:T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y1 b4 s with
   | true=>false
   | false =>
    match b2 s.words with
    | false=>false
    | true =>
     match j9 pt (c4.c7 s.words) syms next split ebits emask (df.k5 s) code with
     | none=>false
     | some rest=>x1 pt syms bank next split ebits emask (start+1) len rest
def m3 (book:fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1 c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem fc {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:x1 c4.c5 syms bank next split ebits emask start len code=true):j5 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x1] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass;dsimp only at pass
   cases hnd:y1 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass;dsimp only at pass
    cases hord:b2 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass;dsimp only at pass
     cases he:j9 c4.c5 (c4.c7 t.words) syms next split ebits emask (df.k5 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass;dsimp only at pass;intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get;exact Option.some.inj get▸fh (c4.cg t.words) hord later hnd he
      · exact ih pass _ (by omega) (by omega) _ get
theorem f2 {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:m3 book bank next split ebits start len code=true):j5 bank start len :=
 fc later pass
theorem f1 {dict total n width pages} (safe:j5 (d7 dict total n width pages) 0 n):∀ i t,d7 dict total n width pages i=some t->¬c2 full b4 t:=by
 intro i t get
 cases h:Nat.blt i n with
 | true =>
  have hlt:=y3 h
  exact safe i (by omega) (by omega) _ get
 | false=>simp [d7,h] at get
end g1
end jn
namespace jn
open b0 c3 b7 g7.f6

namespace sym23
def swapBit (i:Nat):Nat:=(i&&&0x33)|||((i&&&4)<<<1)|||((i&&&8)>>>1)
def swapW (w:Nat):Nat:=
 (w&&&0xf00ff00ff00ff00f)|||((w&&&0x00f000f000f000f0)<<<4)|||((w&&&0x0f000f000f000f00)>>>4)

theorem swapW_lt (w:Nat):swapW w < 2^64 := by
 unfold swapW
 have h1:(w&&&0xf00ff00ff00ff00f) < 2^64:=Nat.and_lt_two_pow w (by decide)
 have h2:(w&&&0x00f000f000f000f0) < 2^60:=Nat.and_lt_two_pow w (by decide)
 have h2s:((w&&&0x00f000f000f000f0)<<<4) < 2^64:=by rw [Nat.shiftLeft_eq]; omega
 have h3:(w&&&0x0f000f000f000f00) < 2^64:=Nat.and_lt_two_pow w (by decide)
 have h3s:((w&&&0x0f000f000f000f00)>>>4) < 2^64:=by rw [Nat.shiftRight_eq_div_pow]; omega
 exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2s) h3s

theorem swapFin64:∀ k:Fin 64,
 let m0:=(0xf00ff00ff00ff00f:Nat).testBit k.val
 let m1:=decide (4<=k.val)&&(0x00f000f000f000f0:Nat).testBit (k.val-4)
 let m2:=(0x0f000f000f000f00:Nat).testBit (k.val+4)
 (m0=true/\m1=false/\m2=false/\swapBit k.val=k.val)\/
 (m0=false/\m1=true/\m2=false/\swapBit k.val=k.val-4/\4<=k.val)\/
 (m0=false/\m1=false/\m2=true/\swapBit k.val=k.val+4):=by decide

theorem testBit_swapW (w i:Nat):
 (swapW w).testBit i = if i < 64 then w.testBit (swapBit i) else false := by
 by_cases hi:i<64
 · simp only [hi,ite_true]; unfold swapW
   simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.add_comm 4 i]
   rcases swapFin64 ⟨i,hi⟩ with ⟨h0,h1,h2,hs⟩ | ⟨h0,h1,h2,hs,_⟩ | ⟨h0,h1,h2,hs⟩
   · dsimp only at h0 h1 h2 hs
     have h1':decide (4<=i)=false\/(0x00f000f000f000f0:Nat).testBit (i-4)=false:=by
      cases a:decide (4<=i) <;> cases b:(0x00f000f000f000f0:Nat).testBit (i-4) <;> simp_all
     rcases h1' with ha|hb
     · simp [h0,h2,hs,ha]
     · simp [h0,h2,hs,hb]
   · dsimp only at h0 h1 h2 hs
     obtain ⟨h1a,h1b⟩:=Bool.and_eq_true_iff.mp h1; simp [h0,h1a,h1b,h2,hs]
   · dsimp only at h0 h1 h2 hs
     have h1':decide (4<=i)=false\/(0x00f000f000f000f0:Nat).testBit (i-4)=false:=by
      cases a:decide (4<=i) <;> cases b:(0x00f000f000f000f0:Nat).testBit (i-4) <;> simp_all
     rcases h1' with ha|hb
     · simp [h0,h2,hs,ha]
     · simp [h0,h2,hs,hb]
 · simp only [hi,ite_false]
   exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (swapW_lt w) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

theorem swapBit_invol:∀ k:Fin 64,swapBit (swapBit k.val)=k.val/\swapBit k.val<64:=by decide

theorem swapW_invol (w:Nat) (hw:w<2^64):swapW (swapW w)=w:=by
 apply Nat.eq_of_testBit_eq;intro i
 by_cases hi:i<64
 · obtain ⟨hinv,hlt⟩:=swapBit_invol ⟨i,hi⟩
   simp only [testBit_swapW,hi,hlt,ite_true,hinv]
 · simp only [testBit_swapW,hi,ite_false]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))).symm

theorem swapW_inj {a b:Nat} (ha:a<2^64) (hb:b<2^64) (heq:swapW a=swapW b):a=b:=by
 have h:=congrArg swapW heq; rwa [swapW_invol a ha,swapW_invol b hb] at h

theorem swapW_zero:swapW 0=0:=by decide
theorem swapW_full:swapW full=full:=by decide +kernel
theorem swapW_b4:swapW b4=b4:=by decide +kernel

theorem swapW_b5 (conj:Bool) (a b:Nat):swapW (b5 full conj a b)=b5 full conj (swapW a) (swapW b):=by
 apply Nat.eq_of_testBit_eq;intro i
 by_cases hi:i<64
 · obtain ⟨_,hlt⟩:=swapBit_invol ⟨i,hi⟩
   have hf1:full.testBit i=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]; simp [hi]
   have hf2:full.testBit (swapBit i)=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]; simp [hlt]
   cases conj <;> simp [b5,testBit_swapW,hi,hf1,hf2,Nat.testBit_and,Nat.testBit_or]
 · have hfi:full.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (show full<2^64 by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
   cases conj <;> simp [b5,testBit_swapW,hi,Nat.testBit_and,hfi]

theorem swapW_b6 (a:Nat):swapW (b6 full a)=b6 full (swapW a):=by
 apply Nat.eq_of_testBit_eq;intro i
 by_cases hi:i<64
 · obtain ⟨_,hlt⟩:=swapBit_invol ⟨i,hi⟩
   have hf1:full.testBit i=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]; simp [hi]
   have hf2:full.testBit (swapBit i)=true:=by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]; simp [hlt]
   simp [b6,testBit_swapW,hi,hf1,hf2,Nat.testBit_xor,Nat.testBit_and]
 · have hfi:full.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (show full<2^64 by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
   simp [b6,testBit_swapW,hi,Nat.testBit_xor,Nat.testBit_and,hfi]

theorem b5_lt (conj:Bool) (a b:Nat):b5 full conj a b < 2^64 := by
 have hf:full < 2^64:=by decide
 cases conj <;> exact lt_of_le_of_lt Nat.and_le_right hf

theorem b6_lt (a:Nat):b6 full a < 2^64 := by
 have hf:full < 2^64:=by decide
 rw [b6,show full=2^64-1 by decide]
 exact Nat.xor_lt_two_pow (by decide) (lt_of_le_of_lt Nat.and_le_left (by rw [← show full=2^64-1 by decide]; exact hf))

theorem b3_mem_lt {S:Finset Nat} {k:Bool} {a:Nat} (hS:∀ x∈S,x<2^64) (ha:a<2^64):∀ x∈b3 S k a,x<2^64:=by
 intro x hx; rcases gg.mp hx with h|⟨_,rfl⟩
 · exact hS x h
 · exact ha

theorem inj_not_mem {a:Nat} {s:Finset Nat} (ha:a<2^64) (hs:∀ x∈s,x<2^64) (hni:a∉s):swapW a∉s.image swapW:=by
 intro h; rcases Finset.mem_image.mp h with ⟨x,hx,heq⟩
 exact hni ((swapW_inj (hs x hx) ha heq)▸hx)

theorem b3_image (s:Finset Nat) (k:Bool) (a:Nat):(b3 s k a).image swapW = b3 (s.image swapW) k (swapW a):=by
 cases k <;> simp [b0.b3,Finset.image_insert]

theorem swapW_j0 {b u:Nat} {S:Finset Nat} (hS:∀ x∈S,x<2^64) (r:j0 full b4 b u S):j0 full b4 b u (S.image swapW):=by
 induction r with
 | done =>
  rw [Finset.image_singleton,swapW_b4]; exact .done
 | unary a keep an fresh useful _ ih =>
  have ha:a<2^64:=hS a (Finset.mem_insert_self _ _)
  have htail:∀ x∈_,x<2^64:=fun x hx=>hS x (Finset.mem_insert_of_mem hx)
  have ih':=ih (fun x hx=>by
   rcases Finset.mem_insert.mp hx with rfl|ht
   · exact b6_lt a
   · exact b3_mem_lt htail ha x ht)
  rw [Finset.image_insert,swapW_b6,b3_image] at ih'
  rw [Finset.image_insert]
  refine j0.unary (swapW a) keep (inj_not_mem ha htail an) ?_ ?_ ih'
  · rw [←Finset.image_insert,←swapW_b6]
    exact inj_not_mem (b6_lt a) (fun x hx=>by rcases Finset.mem_insert.mp hx with rfl|ht; exact ha; exact htail x ht) fresh
  · rw [←swapW_b6]; refine ⟨fun h=>useful.1 (swapW_inj (b6_lt a) (by decide) (h.trans swapW_zero.symm)),
     fun h=>useful.2 (swapW_inj (b6_lt a) (by decide) (h.trans swapW_full.symm))⟩
 | binary a b conj ka kb ab an bn fresh useful _ ih =>
  have ha:a<2^64:=hS a (Finset.mem_insert_self _ _)
  have hb:b<2^64:=hS b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htail:∀ x∈_,x<2^64:=fun x hx=>hS x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have ih':=ih (fun x hx=>by
   rcases Finset.mem_insert.mp hx with rfl|ht
   · exact b5_lt conj a b
   · exact b3_mem_lt (b3_mem_lt htail hb) ha x ht)
  rw [Finset.image_insert,swapW_b5,b3_image,b3_image] at ih'
  rw [Finset.image_insert,Finset.image_insert]
  refine j0.binary (swapW a) (swapW b) conj ka kb (fun h=>ab (swapW_inj ha hb h)) (inj_not_mem ha htail an) (inj_not_mem hb htail bn) ?_ ?_ ih'
  · rw [←Finset.image_insert,←Finset.image_insert,←swapW_b5]
    exact inj_not_mem (b5_lt conj a b) (fun x hx=>by rcases Finset.mem_insert.mp hx with rfl|hx; exact ha; rcases Finset.mem_insert.mp hx with rfl|hx; exact hb; exact htail x hx) fresh
  · rw [←swapW_b5]; refine ⟨fun h=>useful.1 (swapW_inj (b5_lt conj a b) (by decide) (h.trans swapW_zero.symm)),
     fun h=>useful.2 (swapW_inj (b5_lt conj a b) (by decide) (h.trans swapW_full.symm))⟩

theorem db_mem {x:Nat} {xs acc:List Nat}:x∈g1.db xs acc↔x∈xs\/x∈acc:=by
 induction xs generalizing acc with
 | nil=>simp [g1.db]
 | cons w ws ih=>
  simp only [g1.db,ih,List.mem_cons,cd,cn]; tauto

def swapState (s:State):State:=⟨g1.db (s.words.map swapW) [],s.bin,s.inv⟩

theorem swapState_sound {s:State} (hlt:∀ x∈s.words,x<2^64):c2 full b4 s->c2 full b4 (swapState s):=by
 rintro ⟨b,u,hb,hu,run⟩
 have hS:∀ x∈s.words.toFinset,x<2^64:=fun x hx=>hlt x (List.mem_toFinset.mp hx)
 have himg:(swapState s).words.toFinset = s.words.toFinset.image swapW:=by
  ext x; simp only [swapState,List.mem_toFinset,Finset.mem_image,db_mem,List.mem_map,List.not_mem_nil,or_false]
 exact ⟨b,u,hb,hu,himg▸swapW_j0 hS run⟩

def allLt64:List Nat->Bool
 | []=>true
 | w :: ws=>Nat.blt w 18446744073709551616 && allLt64 ws

theorem allLt64_ok {ws:List Nat} (h:allLt64 ws=true):∀ x∈ws,x<2^64:=by
 induction ws with
 | nil=>intro x hx; cases hx
 | cons w ws ih=>
  simp only [allLt64,Bool.and_eq_true] at h
  intro x hx; rcases List.mem_cons.mp hx with rfl|m
  · exact lt_of_lt_of_le (y3 h.1) (by decide)
  · exact ih h.2 x m

theorem k5_lt64 {s:State} (hs:∀ x∈s.words,x<2^64):∀ t∈df.k5 s,∀ x∈t.words,x<2^64:=by
 intro t ht
 have sub:=df.fd s▸ht
 rcases List.mem_append.mp sub with un|bi
 · cases hz:s.inv with
   | zero=>simp [hz] at un
   | succ u=>
    simp only [hz,ite_false,df.n6] at un
    obtain ⟨a,ha,r⟩:=List.mem_flatMap.mp un
    split at r
    · simp only [df.r0,List.mem_filterMap] at r
      obtain ⟨k,_,h⟩:=r; split at h; cases h; split at h; cases h
      injection h with ht_eq; subst ht_eq; intro x hx
      rw [w8] at hx
      rcases hx with rfl|⟨hm,_,_⟩
      · exact b6_lt a.1
      · exact hs x hm
    · cases r
 · cases hz:s.bin with
   | zero=>simp [hz] at bi
   | succ b1=>
    simp only [hz,ite_false,df.n6] at bi
    obtain ⟨a,ha,r⟩:=List.mem_flatMap.mp bi
    obtain ⟨b,hb,r⟩:=List.mem_flatMap.mp r
    split at r
    · obtain ⟨op,_,r⟩:=List.mem_flatMap.mp r
      split at r
      · simp only [df.r0,List.mem_filterMap] at r
        obtain ⟨k,_,h⟩:=r; split at h; cases h; split at h; cases h
        injection h with ht_eq; subst ht_eq; intro x hx
        rw [w8] at hx
        rcases hx with rfl|⟨hm,_,_⟩
        · exact b5_lt op a.1 b.1
        · exact hs x hm
      · cases r
    · cases r
end sym23

namespace autoC
theorem c8_all (ws:List Nat):c8 ws (Nat.sub (Nat.shiftLeft 1 ws.length) 1)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>
  let k:=Nat.shiftLeft 1 ws.length - 1
  have h1:Nat.shiftLeft 1 (ws.length+1)=2*Nat.shiftLeft 1 ws.length:=by simp [Nat.shiftLeft_eq,Nat.pow_succ,Nat.mul_comm]
  have hp:1<=Nat.shiftLeft 1 ws.length:=by simp [Nat.shiftLeft_eq]; exact Nat.one_le_two_pow
  have hm_eq:Nat.sub (Nat.shiftLeft 1 (w :: ws).length) 1=2*k+1:=by
   change Nat.sub (Nat.shiftLeft 1 (ws.length+1)) 1=2*(Nat.shiftLeft 1 ws.length-1)+1
   rw [h1]; change 2*Nat.shiftLeft 1 ws.length-1=2*(Nat.shiftLeft 1 ws.length-1)+1; omega
  have hnz:Nat.beq (2*k+1) 0=false:=by change ((2*k+1)==0)=false; exact beq_false_of_ne (by omega)
  have hodd:Nat.beq (Nat.land (2*k+1) 1) 1=true:=by
   change (((2*k+1)&&&1)==1)=true; rw [Nat.and_one_is_mod]; apply beq_iff_eq.mpr; omega
  have hsr:Nat.shiftRight (2*k+1) 1=k:=by change (2*k+1)>>>1=k; rw [Nat.shiftRight_eq_div_pow]; omega
  change c8 (w :: ws) (Nat.sub (Nat.shiftLeft 1 (w :: ws).length) 1)=w :: ws
  rw [hm_eq]; simp only [c8,hnz,hodd,hsr]; exact congrArg (w :: ·) ih

theorem b8_all_fst (ws:List Nat):∀ {pds:List (Nat×Nat)},c4.g6 pds->(c4.b8 pds ws (Nat.sub (Nat.shiftLeft 1 ws.length) 1)).1=0:=by
 induction ws with
 | nil=>intro pds _; rfl
 | cons w ws ih=>
  intro pds hp
  let k:=Nat.shiftLeft 1 ws.length - 1
  have h1:Nat.shiftLeft 1 (ws.length+1)=2*Nat.shiftLeft 1 ws.length:=by simp [Nat.shiftLeft_eq,Nat.pow_succ,Nat.mul_comm]
  have hp2:1<=Nat.shiftLeft 1 ws.length:=by simp [Nat.shiftLeft_eq]; exact Nat.one_le_two_pow
  have hm_eq:Nat.sub (Nat.shiftLeft 1 (w :: ws).length) 1=2*k+1:=by
   change Nat.sub (Nat.shiftLeft 1 (ws.length+1)) 1=2*(Nat.shiftLeft 1 ws.length-1)+1
   rw [h1]; change 2*Nat.shiftLeft 1 ws.length-1=2*(Nat.shiftLeft 1 ws.length-1)+1; omega
  have hodd:Nat.beq (Nat.land (2*k+1) 1) 1=true:=by
   change (((2*k+1)&&&1)==1)=true; rw [Nat.and_one_is_mod]; apply beq_iff_eq.mpr; omega
  have hsr:Nat.shiftRight (2*k+1) 1=k:=by change (2*k+1)>>>1=k; rw [Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨pds',hp',hstep⟩:=c4.s7 hp w ws (Nat.sub (Nat.shiftLeft 1 (w :: ws).length) 1)
  change (c4.b8 pds (w :: ws) (Nat.sub (Nat.shiftLeft 1 (w :: ws).length) 1)).1=0
  rw [hstep,hm_eq,hodd,hsr]
  exact ih hp'

def gClqR:List (Nat×Nat)->List (Nat×Nat)
 | []=>[]
 | p :: rest=>
  let acc:=gClqR rest
  if c4.v6 p.1 p.2&&c4.r9 p acc then p :: acc else acc

theorem gClqR_sublist:∀ xs:List (Nat×Nat),(gClqR xs).Sublist xs
 | []=>.slnil
 | p :: rest=>by
  simp only [gClqR]; split
  · exact .cons_cons p (gClqR_sublist rest)
  · exact .cons p (gClqR_sublist rest)

theorem gClqR_k0:∀ xs:List (Nat×Nat),c4.k0 (gClqR xs)=true
 | []=>rfl
 | p :: rest=>by
  simp only [gClqR]
  cases h:c4.v6 p.1 p.2&&c4.r9 p (gClqR rest) with
  | false=>simp only [Bool.false_eq_true,ite_false]; exact gClqR_k0 rest
  | true=>
   simp only [ite_true,c4.k0,Bool.and_eq_true]
   exact ⟨Bool.and_eq_true_iff.mp h,gClqR_k0 rest⟩

theorem map_sublist_eq {α β} (f:α->β) (g:β->α) (hfg:∀ a,g (f a)=a):
 ∀ {l:List α} {sub:List β},sub.Sublist (l.map f)->sub=(sub.map g).map f
 | [],sub,h=>by cases h; rfl
 | a :: l,sub,h=>by
  cases h with
  | cons _ h'=>exact map_sublist_eq f g hfg h'
  | cons_cons _ h'=>simp only [List.map_cons,hfg]; exact congrArg (_ :: ·) (map_sublist_eq f g hfg h')

theorem k1_symm (a b:Nat×Nat):b7.k1 a b=b7.k1 b a:=by
 simp only [b7.k1,Bool.or_comm,Nat.and_comm]

theorem g4_nodup {ds:List (Nat×Nat)} {vs:List Nat} (hnd:vs.Nodup) (hp:c4.g4 (c4.h3 ds vs)=true):
 (∀ i∈vs,c4.q0 i (c4.f0 ds i)=true)/\(∀ i∈vs,∀ j∈vs,i≠j->b7.k1 (i,c4.f0 ds i) (j,c4.f0 ds j)=true):=by
 induction vs with
 | nil=>exact ⟨(fun _ hi=>nomatch hi),(fun _ hi=>nomatch hi)⟩
 | cons v vs ih=>
  simp only [c4.h3,c4.g4,Bool.and_eq_true] at hp
  have hv_ni:v∉vs:=(List.nodup_cons.mp hnd).1
  have hsub:=ih (List.nodup_cons.mp hnd).2 hp.2
  refine ⟨?_,?_⟩
  · intro i hi; rcases List.mem_cons.mp hi with rfl|mi; exact hp.1.1; exact hsub.1 i mi
  · intro i hi j hj hij
    rcases List.mem_cons.mp hi with rfl|mi <;> rcases List.mem_cons.mp hj with rfl|mj
    · exact (hij rfl).elim
    · exact c4.t9 hp.1.2 _ (c4.w7 mj)
    · have hk:=c4.t9 hp.1.2 _ (c4.w7 mi); rwa [k1_symm] at hk
    · exact hsub.2 i mi j mj hij

theorem g2_nodup {s:State} {vs:List Nat} (notEmpty:vs≠[]) (hnd:b2 s.words=true) (hnv:vs.Nodup)
 (included:∀ i∈vs,i∈s.words) (high:s.bin+1 < s.words.length+vs.length) (hp:c4.g4 (c4.h3 (c4.c7 s.words) vs)=true):¬c2 full b4 s:=by
 have nd:=d0 hnd; obtain ⟨hboth,hcov⟩:=g4_nodup hnv hp
 rintro ⟨b,u,bfit,_,run⟩
 obtain ⟨m,c,small,proper,marked,fit⟩:=run.binRun.markedColor
 have used (i:Nat) (hi:i∈vs):0<c i := marked _ (List.mem_toFinset.mpr (included _ hi)) (c4.bc (hboth i hi))
 have distinct {i j:Nat} (hi:i∈vs) (hj:j∈vs) (ne:i≠j):c i≠c j:=by
  have edge:=c4.p6 ne (hcov i hi j hj ne); exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
 let color (v:vs.toFinset):Fin (m-1):=⟨c v.val - 1,by
  have h:=List.mem_toFinset.mp v.property; have p:=used _ h; have q:=small _ (List.mem_toFinset.mpr (included _ h)); omega⟩
 have injection:Function.Injective color:=by
  intro v w equal; apply Subtype.ext; have eq:=congrArg Fin.val equal; change c v.val - 1=c w.val - 1 at eq
  have hv:=List.mem_toFinset.mp v.property; have hw:=List.mem_toFinset.mp w.property; have pv:=used _ hv; have pw:=used _ hw
  by_contra hne
  exact distinct hv hw hne (by omega)
 have n9:=Fintype.card_le_of_injective _ injection; simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup hnv] at n9
 rw [List.toFinset_card_of_nodup nd] at fit; obtain ⟨w,hw⟩:=List.exists_mem_of_ne_nil vs notEmpty
 have positive:=small w (List.mem_toFinset.mpr (included _ hw)); omega

theorem h3_eq_map (ds ws:List Nat):c4.h3 (c4.c7 ds) ws = ws.map (fun w=>(w,c4.f0 (c4.c7 ds) w)):=by
 induction ws with | nil=>rfl | cons w ws ih=>simp [c4.h3,ih]

def gAuto (ltr:Bool) (pt:Nat) (pds:List (Nat×Nat)) (s:State):Bool:=
 let ws:=s.words
 let ps:=(c4.k6 pt 0 (c4.b8 pds ws (Nat.sub (Nat.shiftLeft 1 ws.length) 1)).2).2
 let clq:=gClqR (if ltr then ps.reverse else ps)
 (!clq.isEmpty)&&Nat.blt (Nat.add s.bin 1) (Nat.add ws.length clq.length)

theorem gAuto_sound {ltr:Bool} {pds:List (Nat×Nat)} {s:State} (hv:c4.g6 pds) (hnd:b2 s.words=true) (pass:gAuto ltr c4.c5 pds s=true):¬c2 full b4 s:=by
 have nd:=d0 hnd
 let m:=Nat.sub (Nat.shiftLeft 1 s.words.length) 1
 obtain ⟨hmap,_,hex⟩:=c4.m9 nd hv m
 have hm_ws:c8 s.words m=s.words:=c8_all s.words
 rw [hm_ws] at hmap hex
 have hnd_ins:((c4.b8 pds s.words m).2.map Prod.fst).Nodup:=by rw [hmap]; exact nd
 have hall:∀ p∈(c4.b8 pds s.words m).2,(c4.b8 pds s.words m).1|||c4.d6 p.1 (c4.b8 pds s.words m).2=c4.d6 p.1 (c4.c7 s.words):=
  fun p hp'=>hex p.1 (hmap▸List.mem_map.mpr ⟨p,hp',rfl⟩)
 obtain ⟨_,hsens⟩:=c4.t5 hnd_ins hall
 have hfst0:(c4.b8 pds s.words m).1=0:=b8_all_fst s.words hv
 rw [hmap,hfst0] at hsens
 let ps:=(c4.k6 c4.c5 0 (c4.b8 pds s.words m).2).2
 have hps:ps=s.words.map (fun w=>(w,c4.f0 (c4.c7 s.words) w)):=hsens.trans (h3_eq_map s.words s.words)
 unfold gAuto at pass
 change (!(gClqR (if ltr then ps.reverse else ps)).isEmpty && Nat.blt (Nat.add s.bin 1) (Nat.add s.words.length (gClqR (if ltr then ps.reverse else ps)).length)) = true at pass
 obtain ⟨hne,hhi⟩:=Bool.and_eq_true_iff.mp pass
 let inp:=if ltr then ps.reverse else ps
 let clq:=gClqR inp
 have hinp:∃ orig:List Nat,orig.Nodup/\(∀ i∈orig,i∈s.words)/\inp=orig.map (fun w=>(w,c4.f0 (c4.c7 s.words) w)):=by
  cases ltr
  · exact ⟨s.words,nd,(fun _ h=>h),hps⟩
  · exact ⟨s.words.reverse,List.nodup_reverse.mpr nd,(fun _ h=>List.mem_reverse.mp h),by simp [inp,hps,List.map_reverse]⟩
 obtain ⟨orig,horig_nd,horig_inc,hinp_eq⟩:=hinp
 have hsub:clq.Sublist (orig.map (fun w=>(w,c4.f0 (c4.c7 s.words) w))):=hinp_eq▸gClqR_sublist inp
 have heq:=map_sublist_eq (fun w=>(w,c4.f0 (c4.c7 s.words) w)) Prod.fst (fun _=>rfl) hsub
 let vs:=clq.map Prod.fst
 have hvsub:vs.Sublist orig:=by simpa [vs,List.map_map,Function.comp_def] using hsub.map Prod.fst
 have hnv:vs.Nodup:=horig_nd.sublist hvsub
 have hinc:∀ i∈vs,i∈s.words:=fun i hi=>horig_inc i (hvsub.mem hi)
 have hclq_h3:clq=c4.h3 (c4.c7 s.words) vs:=heq.trans (h3_eq_map s.words vs).symm
 have hg4:c4.g4 (c4.h3 (c4.c7 s.words) vs)=true:=by rw [←hclq_h3,←c4.w1]; exact gClqR_k0 inp
 have hlen:clq.length=vs.length:=by simp [vs]
 have hne':vs≠[]:=fun e=>by
  have hnil:∀ (l:List (Nat×Nat)),(!l.isEmpty)=true->l.map Prod.fst=[]->False:=fun l hl em=>by cases l <;> simp at hl em
  exact hnil clq hne e
 rw [hlen] at hhi
 exact g2_nodup hne' hnd hnv hinc (y3 hhi) hg4
end autoC

def j9f (pt:Nat) (pds:List (Nat×Nat)) (syms:g1.T8) (next:Nat->Option State) (split ebits emask:Nat):List State->Nat->Option Nat
 | [],s=>some s
 | t :: ts,s =>
  match Nat.beq (Nat.land s 1) 0 with
  | true =>
   match autoC.gAuto false pt pds t with
   | true=>j9f pt pds syms next split ebits emask ts (Nat.shiftRight s 1)
   | false=>none
  | false =>
   match Nat.beq (Nat.land s 2) 0 with
   | true =>
    match autoC.gAuto true pt pds t with
    | true=>j9f pt pds syms next split ebits emask ts (Nat.shiftRight s 2)
    | false=>none
   | false =>
    match Nat.beq (Nat.land s 4) 0 with
    | true =>
     match g1.l4 pt pds t (g1.T8.get syms (Nat.land (Nat.shiftRight s 3) 63)) with
     | true=>j9f pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
     | false=>none
    | false =>
     let r:=Nat.shiftRight s 3;let code:=Nat.land r emask;let tail:=Nat.shiftRight r ebits
     let dsplit:=Nat.add split split
     match Nat.blt code dsplit with
     | true =>
      let cand:=match Nat.beq (Nat.land code 1) 0 with | true=>t | false=>sym23.swapState t
      match g1.q6 (next (Nat.shiftRight code 1)) cand with
      | true=>j9f pt pds syms next split ebits emask ts tail
      | false=>none
     | false =>
      match g1.l4 pt pds t (g1.T8.get syms (Nat.add 64 (Nat.sub code dsplit))) with
      | true=>j9f pt pds syms next split ebits emask ts tail
      | false=>none

theorem cff {pds syms next split ebits emask ts s rest} (hv:c4.g6 pds) (hord:∀ t∈ts,b2 t.words=true) (hlt:∀ t∈ts,∀ x∈t.words,x<2^64)
 (later:∀ i t,next i=some t->¬c2 full b4 t) (ok:j9f c4.c5 pds syms next split ebits emask ts s=some rest):∀ t∈ts,¬c2 full b4 t:=by
 induction ts generalizing s with
 | nil=>simp
 | cons t ts ih =>
  have ht_ord:b2 t.words=true:=hord t (List.mem_cons_self ..)
  have ht_lt:∀ x∈t.words,x<2^64:=hlt t (List.mem_cons_self ..)
  have hts_ord:∀ z∈ts,b2 z.words=true:=fun z hz=>hord z (List.mem_cons_of_mem _ hz)
  have hts_lt:∀ z∈ts,∀ x∈z.words,x<2^64:=fun z hz=>hlt z (List.mem_cons_of_mem _ hz)
  simp only [j9f] at ok
  split at ok
  · split at ok
    · rename_i hcut
      intro z hz; cases List.mem_cons.mp hz with
      | inl h=>subst h; exact autoC.gAuto_sound hv ht_ord hcut
      | inr tail=>exact ih hts_ord hts_lt ok _ tail
    · cases ok
  · split at ok
    · split at ok
      · rename_i hcut
        intro z hz; cases List.mem_cons.mp hz with
        | inl h=>subst h; exact autoC.gAuto_sound hv ht_ord hcut
        | inr tail=>exact ih hts_ord hts_lt ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz; cases List.mem_cons.mp hz with
          | inl h=>subst h; exact g1.j3 hv ht_ord hcut
          | inr tail=>exact ih hts_ord hts_lt ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hfound
            intro z hz; cases List.mem_cons.mp hz with
            | inl h=>
              subst h
              have hc:=later _ _ (g1.cv hfound)
              cases hcb:Nat.beq (Nat.land (Nat.land (Nat.shiftRight s 3) emask) 1) 0
              · simp only [hcb] at hc; exact fun r=>hc (sym23.swapState_sound ht_lt r)
              · simp only [hcb] at hc; exact hc
            | inr tail=>exact ih hts_ord hts_lt ok _ tail
          · cases ok
        · split at ok
          · rename_i hcut
            intro z hz; cases List.mem_cons.mp hz with
            | inl h=>subst h; exact g1.j3 hv ht_ord hcut
            | inr tail=>exact ih hts_ord hts_lt ok _ tail
          · cases ok

theorem fhf {pds syms next split ebits emask s code rest} (hv:c4.g6 pds) (hnd_s:b2 s.words=true) (hlt_s:∀ x∈s.words,x<2^64)
 (past:∀ i t,next i=some t->¬c2 full b4 t) (hnd:y1 b4 s=false) (ok:j9f c4.c5 pds syms next split ebits emask (df.k5 s) code=some rest):¬c2 full b4 s:=by
 intro run
 rcases df.hg run with terminal | ⟨t,mem,r⟩
 · rw [terminal] at hnd; cases hnd
 · exact cff hv (df.t0 hnd_s) (sym23.k5_lt64 hlt_s) past ok t mem r

def x1f (pt:Nat) (syms:g1.T8) (bank next:Nat->Option State) (split ebits emask:Nat):Nat->Nat->Nat->Bool
 | _,0,_=>true
 | start,len+1,code =>
  match bank start with
  | none=>false
  | some s =>
   match y1 b4 s with
   | true=>false
   | false =>
    match b2 s.words&&sym23.allLt64 s.words with
    | false=>false
    | true =>
     match j9f pt (c4.c7 s.words) syms next split ebits emask (df.k5 s) code with
     | none=>false
     | some rest=>x1f pt syms bank next split ebits emask (start+1) len rest

def m3f (book:g1.fz) (bank next:Nat->Option State) (split ebits:Nat) (start len code:Nat):Bool :=
 x1f c4.c5 book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code

theorem fcf {syms bank next split ebits emask len start code} (later:∀ i t,next i=some t->¬c2 full b4 t)
 (pass:x1f c4.c5 syms bank next split ebits emask start len code=true):g1.j5 bank start len:=by
 induction len generalizing start code with
 | zero=>intro i lo hi; omega
 | succ n ih =>
  simp only [x1f] at pass
  cases e:bank start with
  | none=>simp [e] at pass
  | some t =>
   rw [e] at pass; dsimp only at pass
   cases hnd:y1 b4 t with
   | true=>simp [hnd] at pass
   | false =>
    rw [hnd] at pass; dsimp only at pass
    cases hord:b2 t.words&&sym23.allLt64 t.words with
    | false=>simp [hord] at pass
    | true =>
     rw [hord] at pass; dsimp only at pass
     obtain ⟨hb2,hlt⟩:=Bool.and_eq_true_iff.mp hord
     cases he:j9f c4.c5 (c4.c7 t.words) syms next split ebits emask (df.k5 t) code with
     | none=>simp [he] at pass
     | some rest =>
      rw [he] at pass; dsimp only at pass; intro i lo hi z get
      by_cases eq:i=start
      · subst i
        rw [e] at get; exact Option.some.inj get▸fhf (c4.cg t.words) hb2 (sym23.allLt64_ok hlt) later hnd he
      · exact ih pass _ (by omega) (by omega) _ get

theorem f2f {book bank next split ebits len start code} (later:∀ i t,next i=some t->¬c2 full b4 t) (pass:m3f book bank next split ebits start len code=true):g1.j5 bank start len :=
 fcf later pass
end jn

open jn jn.c3 jn.g1
namespace w3
abbrev Z:=T8.z
abbrev L:=T8.l
abbrev N:=T8.n
def B:fz:=⟨[],(N (N (N (L 0x1e70400) (L 0xc70800) (L 0xdb) (L 0xb71440) Z Z Z Z) (N (L 0x194c308) (L 0x113) (L 0x1648304) (L 0x371440) Z Z Z Z) (N (L 0x1c3) (L 0x8b) (L 0x57) (L 0x151) Z Z Z Z) (N (L 0xe1) (L 0xa7) (L 0x114c300) Z Z Z Z Z) (N (L 0x2d8c308) (L 0x75) (L 0x34da48) Z Z Z Z Z) (N (L 0x1a3) (L 0xb9) (L 0x16b) Z Z Z Z Z) (N (L 0x34d140) (L 0xd5) (L 0x298c308) Z Z Z Z Z) (N (L 0x1671440) (L 0xfbed74) (L 0x1649104) Z Z Z Z Z)) (N (N (L 0x504308) (L 0x404308) (L 0x45) (L 0xa08300) Z Z Z Z) (N (L 0x1e70800) (L 0x97) (L 0x154d648) (L 0x306148) Z Z Z Z) (N (L 0x1470400) (L 0x3e70400) (L 0x51) (L 0x13b) Z Z Z Z) (N (L 0x143) (L 0x1e70404) (L 0xd71440) Z Z Z Z Z) (N (L 0x505140) (L 0x157594c) (L 0x308aac) Z Z Z Z Z) (N (L 0x67) (L 0x6f) (L 0xd7) Z Z Z Z Z) (N (L 0xeb) (L 0x4b) (L 0x1e70c00) Z Z Z Z Z) (N (L 0x37) (L 0x802104) (L 0x1482104) Z Z Z Z Z)) (N (N (L 0x306180) (L 0x1a1) (L 0x39) (L 0x800308) Z Z Z Z) (N (L 0xc71440) (L 0x77) (L 0xb4d140) (L 0x321) Z Z Z Z) (N (L 0x6b) (L 0x1e71140) (L 0x3ef2400) (L 0xe5) Z Z Z Z) (N (L 0xcb) (L 0x154c300) (L 0xb4c300) Z Z Z Z Z) (N (L 0x183) (L 0x1570800) (L 0x308a70) Z Z Z Z Z) (N (L 0x9b) (L 0x155de70) (L 0xb7) Z Z Z Z Z) (N (L 0xf7de70) (L 0x3ef2480) (L 0x1e70300) Z Z Z Z Z) (N (L 0x1649a70) (L 0x77de70) (L 0x144c300) Z Z Z Z Z)) (N (N (L 0x305140) (L 0x161) (L 0x2d) (L 0x79e648) Z Z Z Z) (N (L 0x154c308) (L 0x2c71440) (L 0x79e688) (L 0x19b) Z Z Z Z) (N (L 0xd3) (L 0x1a4c304) (L 0x2d8c300) (L 0xd1) Z Z Z Z) (N (L 0x164c304) (L 0x78e180) (L 0xa70800) Z Z Z Z Z) (N (L 0x506180) (L 0x155c608) (L 0x308a00) Z Z Z Z Z) (N (L 0x1c1) (L 0xf70400) (L 0xb5) Z Z Z Z Z) (N (L 0xe70400) (L 0x1e70504) (L 0x1a6c800) Z Z Z Z Z) (N (L 0x306100) (L 0x60838c) (L 0xe71440) Z Z Z Z Z)) (N (N (L 0x608304) (L 0xe7) (L 0x258c308) (L 0x74c304) Z Z Z Z) (N (L 0x73) (L 0x259c608) (L 0x79e480) (L 0x191) Z Z Z Z) (N (L 0xa3) (L 0x1575e70) (L 0x1e71400) (L 0xb1) Z Z Z Z) (N (L 0x93) (L 0x75d648) (L 0x75d440) Z Z Z Z Z) (N (L 0x1141470) (L 0x1470c00) (L 0x305180) Z Z Z Z Z) (N (L 0x7b) (L 0x770400) (L 0x71) Z Z Z Z Z) (N (L 0x402104) (L 0x1e4c304) (L 0x1a4d974) Z Z Z Z Z) (N (L 0x771440) (L 0x506100) (L 0xe70800) Z Z Z Z Z)) (N (N (L 0x1441104) (L 0x1a70800) (L 0x196ca08) (L 0x50434c) Z Z Z Z) (N (L 0xb3) (L 0x194da48) (L 0x253) (L 0x187) Z Z Z Z) (N (L 0x33) (L 0x1470800) (L 0x164d574) (L 0x99) Z Z Z Z) (N (L 0x1b) (L 0x670400) (L 0x74e648) Z Z Z Z Z) (N (L 0xa08304) (L 0x1141870) (L 0x304400) Z Z Z Z Z) (N (L 0x1841104) (L 0x671440) (L 0x2b) Z Z Z Z Z) (N (L 0x163) (L 0x1570400) (L 0x1975e70) Z Z Z Z Z) (N (L 0x74d140) (L 0x38ea88) (L 0xd8c308) Z Z Z Z Z)) (N (N (L 0xe3) (L 0xab) (L 0x194c300) (L 0x400804) Z Z Z Z) (N (L 0x63) (L 0x1649a6c) (L 0x153) (L 0x173) Z Z Z Z) (N (L 0xc3) (L 0x74c300) (L 0x154de70) (L 0x61) Z Z Z Z) (N (L 0x123) (L 0x308670) (L 0x60834c) Z Z Z Z Z) (N (L 0x5b) (L 0x74c308) (L 0x283) Z Z Z Z Z) (N (L 0x904308) (L 0x608300) (L 0x25) Z Z Z Z Z) (N (L 0xf3) (L 0x155d648) (L 0x165c400) Z Z Z Z Z) (N (L 0xf1) (L 0x306140) (L 0xbaea88) Z Z Z Z Z)) (N (N (L 0x1e71440) (L 0xbb) (L 0x165d574) (L 0x400304) Z Z Z Z) (N (L 0x114c308) (L 0xd9) (L 0x59) (L 0x167) Z Z Z Z) (N (L 0x3b) (L 0x193) (L 0x1442104) (L 0x31) Z Z Z Z) (N (L 0xc7) (L 0xe9) (L 0x441104) Z Z Z Z Z) (N (L 0x1670400) (L 0x304800) (L 0x18b) Z Z Z Z Z) (N (L 0x53) (L 0x400308) (L 0x1d) Z Z Z Z Z) (N (L 0x79) (L 0x1104308) (L 0x164a104) Z Z Z Z Z) (N (L 0x3ef0400) (L 0x133) (L 0xb8e180) Z Z Z Z Z)))⟩
def E:T8:=(N (N (N (L 0xff00ff00ff00ff) (L 0xffff00ffffff00ff) (L 0x500050005000f) (L 0x7ff07ff07ff07ff) (L 0xffaacc88ffaacc88) (L 0xccc0ccc0ccc0ccc0) (L 0xf0ffa0aaf0ffa0aa) (L 0x22002200220022)) (N (L 0xfafafafafafafafa) (L 0x33003300330033) (L 0xffc0ffc0ffc0ffc0) (L 0xf8faf8faf8faf8fa) (L 0xf0fa00aaf0fa00aa) (L 0xb3b3b3b3b3b3b3b3) (L 0xccff88aaccff0000) Z) (N (L 0xffaaffaaffaaffaa) (L 0x555555555555ffff) (L 0x333333303333333) (L 0xaaaaaa00aaaaaa) (L 0xaabbaabbaabbaabb) (L 0x80f080f080f080f0) (L 0xc8fac8c8c8fac8c8) Z) (N (L 0x3333000033330000) (L 0xffffff00ffffff00) (L 0xffffffffcccc0000) (L 0xff0aff0aff0aff0a) (L 0xff00cc00ff00cc) (L 0x3303330333033303) (L 0xbbb0bbb0bbb0bbb0) Z) (N (L 0xfcfcfcfcfcfcfcfc) (L 0xf080f080f080f080) (L 0x3333777733337777) (L 0xfa00fa00fa00fa00) (L 0xffc8ff88ffc8ff88) (L 0x1111555511115555) (L 0xaafaaafaaafa0000) Z) (N (L 0xffccffccffccffcc) (L 0xc888c888c888c888) (L 0xc8ffc8ffc8ffc8ff) (L 0xc0ccc0ccc0ccc0cc) (L 0xfca8cc88fca8cc88) (L 0xfc00fc00fc00fc) (L 0x333f333f333f333f) Z) (N (L 0xfcccccccfccccccc) (L 0xccccffffccccffff) (L 0xffff) (L 0xaaa0aaa0aaa0aaa) (L 0xf0f5f0f5f0f5f0f5) (L 0xffffffff00700070) (L 0x1111ffff1111ffff) Z) (N (L 0xfffffff0fffffff) (L 0xaaa0aaa0aaa0aaa0) (L 0xfaf0faf0faf0faf0) (L 0x55555500555555) (L 0xcfcccfcccfcccfcc) (L 0xfaffaaaaf0ff0000) (L 0xaa008800aa0088) Z)) (N (N (L 0x8888888888888888) (L 0x3030000030300000) (L 0xff888888ff888888) (L 0x777777707777777) (L 0xff008800ff008800) (L 0xc8fac8fac8fac8fa) (L 0xf0ff00fff0ff0000) Z) (N (L 0xf8f8f8f8f8f8f8f8) (L 0xfffff0f0fffff0f0) (L 0xffaaffaaffaa0000) (L 0xf3f3f3f3f3f3f3f3) (L 0xf0f00070f0f00070) (L 0xaaaaaaaa00aa00aa) (L 0xccff8888ccff8888) Z) (N (L 0xc8c8c8c8c8c8c8c8) (L 0xffffffffaaaaaaaa) (L 0xf0f08080f0f08080) (L 0xffffffffffff0055) (L 0xaaaaa0a0aaaaa0a0) (L 0x80aa80aa80aa80aa) (L 0xc0f3c0f3c0f3c0f3) Z) (N (L 0x3030303030303030) (L 0xfafafafafafa0000) (L 0xffff0055ffff0055) (L 0xff00ff00ff000000) (L 0x88008800880088) (L 0x3300333333003333) (L 0xbabababababa3030) Z) (N (L 0xf0fff0fff0fff0ff) (L 0xbbbbbbbbbbbb0000) (L 0xcc00cc00cc00cc) (L 0xf8888888f8880000) (L 0xffaaffaaffaaaaaa) (L 0x77777770777ffff) (L 0xaafa88f8aafa88f8) Z) (N (L 0x88ff88ff88ff88ff) (L 0xf8f80000f8f80000) (L 0xc0f0c0f0c0f0c0f0) (L 0xbbbb8888bbbb8888) (L 0xfc00fc00fc00fc00) (L 0x77000000770000) (L 0x3333ffff33330000) Z) (N (L 0xccfcccfcccfcccfc) (L 0xc0ffc0ffc0ffc0ff) (L 0xfffffffff0f00000) (L 0x777077707770777) (L 0xf0aaf0aaf0aaf0aa) (L 0xfffff8f8fffff8f8) (L 0x111155553333ffff) Z) (N (L 0xfcfcccccfcfccccc) (L 0xffffccffffff0000) (L 0xf8fff8fff8fff8ff) (L 0x5500ff005500ff) (L 0xccffccffccfcccfc) (L 0xfafafafaf0faf0fa) (L 0xaa000000aa0000) Z)) (N (N (L 0xffffffffffff0000) (L 0xffffffffaaaa0000) (L 0xfcf8fcf8fcf8fcf8) (L 0xff33ff00ff33ff) (L 0xfcfcf0f0fcfcf0f0) (L 0xc0eac0eac0eac0ea) (L 0xf0faf0f0f0faf0f0) Z) (N (L 0xff000000ff000000) (L 0xa8a8a8a8a8a8a8a8) (L 0xfcf0fcf0fcf0fcf0) (L 0xeeeeaaaaeeeeaaaa) (L 0xeeeecccceeeecccc) (L 0xaaaa00aaaaaa00aa) (L 0xccff0033ccff0033) Z) (N (L 0xaaaaaaaa00000000) (L 0xff880000ff880000) (L 0xaaaaaaaa00aa0000) (L 0xffffffffff000000) (L 0x88ff88ff88ff0000) (L 0x3f3f3f3f3f3f3f3f) (L 0xbbffbbffbbffbbff) Z) (N (L 0x8888888888880000) (L 0xcc888888cc888888) (L 0xf0f0fffff0f0ffff) (L 0xfcccccccfccc0000) (L 0x55337700553377) (L 0x3300330033003300) (L 0xbabababa30303030) Z) (N (L 0x55005500550055) (L 0x33ff33ff33ff33ff) (L 0x7000700070007) (L 0xf0fff0f0f0fff0f0) (L 0xffaaff88ffaaff88) (L 0x357337703573377) (L 0xaaaaaa00aaaaaa00) Z) (N (L 0x7777777777777777) (L 0xffffffff) (L 0xbbbbaaaabbbbaaaa) (L 0xb8b88888b8b88888) (L 0xfafaaafafafaaafa) (L 0x70007000700070) (L 0x3333ffff00000000) Z) (N (L 0xc0c0c0c0c0c0c0c0) (L 0x3333ffff3333ffff) (L 0xffffffff33330000) (L 0x555055505550555) (L 0xeeeeeeeeeeeeaaaa) (L 0xffffbbbbffff0000) (L 0x1111333311113333) Z) (N (L 0xfcccfcccfcccfccc) (L 0xfafaf0f0fafaf0f0) (L 0xaaffaaffaaff00ff) (L 0xa000a000a000a) (L 0xccffccfcccffccfc) (L 0xfafaf0fafafaf0fa) (L 0xa800a800a800a8) Z)) (N (N (L 0xaaaaaaaaaaaa0000) (L 0xffff8888ffff8888) (L 0xf5f5f5f5f5f5f5f5) (L 0xfa00fa00fa00f0) (L 0xfafa00fafafa00fa) (L 0xc0c8c0c8c0c8c0c8) (L 0xf0f2f0f2f0f2f0f2) Z) (N (L 0xf000f000f000f) (L 0xf8f88888f8f88888) (L 0xfafaaaaafafa0000) (L 0xecececececececec) (L 0xeeeeaaaacccc0000) (L 0x8fff8fff8fff8fff) (L 0xccee00aaccee00aa) Z) (N (L 0x77007700770077) (L 0xfafaaaaafafaaaaa) (L 0xaa88aa88aa88aa88) (L 0xffffffffbbbb0000) (L 0x88ff888888ff8888) (L 0x33ff33ff33ff0000) (L 0xbbffaaaa33ff0000) Z) (N (L 0xfafafafafafaf0f0) (L 0xc8c88888c8c88888) (L 0xeeeeeeeeeeee0000) (L 0xfccca888fccca888) (L 0xffffffff30703070) (L 0x3030f0f03030f0f0) (L 0xaaffaaffaaff0000) Z) (N (L 0xaaaa0000aaaa0000) (L 0x55ffff0055ffff) (L 0xffaaaaaaffaa0000) (L 0xf0f7f0f7f0f7f0f7) (L 0xffaa00aaffaa00aa) (L 0x333577703335777) (L 0xa8fca8fca8fca8fc) Z) (N (L 0xff000000ff0000) (L 0xfffffffff0f0f0f0) (L 0xaafaaafaaafaaafa) (L 0xb888b888b888b888) (L 0xfac8fac8fac8fac8) (L 0x5f005f005f005f) (L 0x333333ff333333ff) Z) (N (L 0xfff8fff8fff8fff8) (L 0x3000300030003000) (L 0xffcc0000ffcc0000) (L 0x3ff03ff03ff03ff) (L 0xeeee0000eeee0000) (L 0xffff0070ffff0070) (L 0x1111111111115555) Z) (N (L 0xbbbbbbbbbbbb3333) (L 0xf0f0f0f0f0f00000) (L 0x88ffffff88ffffff) (L 0xaaaaaaaa) (L 0xccff88ffccff88ff) (L 0xf8faf8f8f8faf8f8) (L 0xa000a000a000a0) Z)) (N (N (L 0xfff0fff0fff0fff0) (L 0xffffffff55555555) (L 0x3377777733777777) (L 0x37003700370037) (L 0xf8f888f8f8f888f8) (L 0xbbbbbbbbbbbbaaaa) (L 0xf00af00af00af00a) Z) (N (L 0xff88ff88ff88ff88) (L 0xf0f000f0f0f000f0) (L 0xcfffcfffcfffcfff) (L 0xc8f8c8f8c8f8c8f8) (L 0xe0e0e0e0e0e0e0e0) (L 0x88cc88cc88cc88cc) (L 0xcccccc00cccccc00) Z) (N (L 0xfff0fff0fff0fff) (L 0xcccccccc88888888) (L 0xaa00aa00aa00aa00) (L 0xffffffff00ff00ff) (L 0x88ff000088ff0000) (L 0x33ff00cc33ff00cc) (L 0xbbbbbbbbbbbbffff) Z) (N (L 0x5555555555555555) (L 0xfcfc0000fcfc0000) (L 0xcfcfcfcfcfcfcfcf) (L 0xfafafafafafaaaaa) (L 0xffffffff00550055) (L 0x3030333330303333) (L 0xaaffaaff00550055) Z) (N (L 0xffff0000ffff) (L 0xffccccccffcccccc) (L 0xf0ff0000f0ff0000) (L 0xeeaaeeaaeeaaeeaa) (L 0xffa8ffa8ffa8ffa8) (L 0x33333330333ffff) (L 0xa8aaa8aaa8aaa8aa) Z) (N (L 0xcccc8888cccc8888) (L 0xffffffff00ff0000) (L 0x33ff000033ff0000) (L 0xaaafaaafaaafaaaf) (L 0xf3f0f3f0f3f0f3f0) (L 0x37007700370077) (L 0x30fc30fc30fc30fc) Z) (N (L 0xeeeeeeeeeeeeeeee) (L 0x333033303330333) (L 0xffc8ffc8ffc8ffc8) (L 0xff00ff00ffffff) (L 0xeecceecceecceecc) (L 0xffccff00ffccff00) (L 0x357035703570357) Z) (N (L 0xeeeeeeeeeeeecccc) (L 0xf0c0f0c0f0c0f0c0) (L 0x3777377737773777) (L 0xffff3333ffff3333) (L 0xccfc88f8ccfc88f8) (L 0xf3f3f0f0f3f3f0f0) (L 0x57005700570057) Z)) (N (N (L 0x3333333333333333) (L 0xffffaaaaffffaaaa) (L 0x3070307030703070) (L 0x33ffff0033ffff) (L 0xf800f800f800f800) (L 0xbbb3bbb3bbb3bbb3) (L 0xeeaaeeaaeeaa0000) Z) (N (L 0xccffccffccffccff) (L 0xccffffffccffffff) (L 0x30f030f030f030f0) (L 0xaafaaafaaafa00f0) (L 0xbbbbbbbb00000000) (L 0x88c888c888c888c8) (L 0xccaaccaaccaaccaa) Z) (N (L 0xaa00aa00aa00aa) (L 0x88aa88aa88aa88aa) (L 0x77ffff0077ffff) (L 0xffaaff00ffaaff00) (L 0x88aa88aa88aa0000) (L 0x3333333330303030) (L 0xbbbbbbbbbbbb1111) Z) (N (L 0xcc88cc88cc88cc88) (L 0xf8888888f8888888) (L 0xb8b8b8b8b8b8b8b8) (L 0xfafaf8f8fafaf8f8) (L 0xffffffaaffff0000) (L 0x11ff11ff11ff11ff) (L 0xaaffaaaaaaffaaaa) Z) (N (L 0xffaaffaaffaaff00) (L 0xff00ff00ff0000) (L 0xf0a0f0a0f0a0f0a0) (L 0xccffccff00000000) (L 0xffa0ffa0ffa0ffa0) (L 0xffffff00000000) (L 0xa0f5a0f5a0f5a0f5) Z) (N (L 0xfffafffafffafff0) (L 0xf888f888f888f888) (L 0xfa00fa00fa00fa) (L 0xaaaa88aaaaaa0000) (L 0xf0ffc0ccf0ffc0cc) (L 0x5000500050005) (L 0x3030fcfc3030fcfc) Z) (N (L 0xccffccccccffcccc) (L 0xffaaaaaaffaaaaaa) (L 0xff00cc00ff00cc00) (L 0xf800f800f800f8) (L 0xee00ee00ee00ee00) (L 0xff33ff33ff33ff33) (L 0xff00ff00aa00aa) Z) (N (L 0xcccc0000cccc0000) (L 0xccffccffccffcccc) (L 0x3377000033770000) (L 0xffff00aaffff00aa) (L 0xccf8ccf8ccf8ccf8) (L 0xf0fff0fff0faf0fa) (L 0x55007700550077) Z)) (N (N (L 0xf0f00000f0f00000) (L 0xa0a0a0a0a0a0a0a0) (L 0xffffffffffaa0000) (L 0xffffffffff00ff00) (L 0xf0fff0fff0fff0f0) (L 0xbabababababa0000) (L 0xccffcc88ccffcc88) Z) (N (L 0xffffff00ffffff) (L 0xfaaafaaafaaafaaa) (L 0x1111111111113333) (L 0x88aa888888aa8888) (L 0xbbbbaaaabbbb0000) (L 0x88a888a888a888a8) (L 0xcacacacacacacaca) Z) (N (L 0xffffccccffffcccc) (L 0xcc00cc00cc00cc00) (L 0x77777700777777) (L 0xff55ff55ff55ff55) (L 0x5ff05ff05ff05ff) (L 0x3333303033333030) (L 0xbbbbaaaa33330000) Z) (N (L 0xf000f000f000f0) (L 0xf0ff00fff0ff00ff) (L 0x88f888f888f888f8) (L 0xfaf8faf8faf8faf8) (L 0xffffff88ffffff88) (L 0x1155115511551155) (L 0xaaffaaaa00ff0000) Z) (N (L 0x3377337733773377) (L 0xfffafffafffafffa) (L 0xeaeaeaeaeaeaeaea) (L 0xccff00ffccff00ff) (L 0xff00ffffff00ffff) (L 0xff00ff00f000f0) (L 0xa0f0a0f0a0f0a0f0) Z) (N (L 0xfafa0000fafa0000) (L 0xccffccffccff0000) (L 0x5500550055ffff) (L 0xa0aaa0aaa0aaa0aa) (L 0xf0fcf0fcf0fcf0fc) (L 0xffffffff00aa0000) (L 0x3030707030307070) Z) (N (L 0x333333333333ffff) (L 0xbabababababababa) (L 0xfcf8f8f8fcf8f8f8) (L 0xf500f500f500f5) (L 0xeaeaeaeaeaea0000) (L 0xfca8fca8fca8fca8) (L 0xff00aa00ff00aa) Z) (N (L 0xffaa0000ffaa0000) (L 0x4444444444444444) (L 0x3337333733373337) (L 0xffff0077ffff0077) (L 0xcccfcccfcccfcccf) (L 0xf0fff0fcf0fff0fc) (L 0x55005500555555) Z)) (N (N (L 0xf000f000f000f000) (L 0x550055005500ff) (L 0xffffffff30303030) (L 0xfafafafa00000000) (L 0xf0fff0fff0ff0000) (L 0xbaba0000baba0000) (L 0xccff88aaccff88aa) Z) (N (L 0xcccccccccccc0000) (L 0xaaaa8888aaaa8888) (L 0x1111111111111111) (L 0x3737373737373737) (L 0xb0b0b0b0b0b0b0b0) (L 0x888c888c888c888c) (L 0xc8ffc8c8c8ffc8c8) Z) (N (L 0xf0000000f0000000) (L 0xbbbb0000bbbb0000) (L 0xfffffffffafa0000) (L 0xff0fff0fff0fff0f) (L 0xff77ff00ff77ff) (L 0x3330333033303330) (L 0xbbbb3333bbbb3333) Z) (N (L 0xbbbbbbbbbbbbbbbb) (L 0xf0f0c0c0f0f0c0c0) (L 0x888f888f888f888f) (L 0xfac8c8c8fac8c8c8) (L 0xfffffafaffff0000) (L 0x1133113311331133) (L 0xaaff0000aaff0000) Z) (N (L 0xffffaaaaffff0000) (L 0xccc8ccc8ccc8ccc8) (L 0xccff0000ccff0000) (L 0xcceecceecceeccee) (L 0xfcfffcfffcfffcff) (L 0xff00f000ff00f0) (L 0xa0b3a0b3a0b3a0b3) Z) (N (L 0xf0f0f0f0f0f0f0f) (L 0xccddccddccddccdd) (L 0x3f003f003f003f) (L 0x3033303330333033) (L 0xf0fc00ccf0fc00cc) (L 0xffffffff00770000) (L 0x115511551155ffff) Z) (N (L 0x3333333333330000) (L 0xaaffaaffaaffaaff) (L 0xfafac8c8fafac8c8) (L 0x5555550055ffff) (L 0xcfcfcccccfcfcccc) (L 0xfafffafffafffaff) (L 0xff008800ff0088) Z) (N (L 0xf0faf0faf0faf0fa) (L 0x33333300333333) (L 0xf0fffff0f0fffff) (L 0xffaaffaa00000000) (L 0xccccc0c0ccccc0c0) (L 0xf0fff0faf0fff0fa) (L 0x3300ff003300ff) Z)))
def p13d0:=d7 E 13 2 9 (L 0x3f7fa)
def p13d1:=d7 E 12 39 18 (N (L 0x257e87dfa0bfe849fa237e811fa02fe867fa10fe88ffa04fe805fa1afe803f900ee40df9) (L 0x17ecd6fa12fe84b7a00fe803ba037e80dea0efe83bf201fe806fa367e826fa297e80ffa) (L 0x6fb03fec7dfb047ec0bfb19fec13fb) Z Z Z Z Z)
def p13d2:=d7 E 11 353 27 (N (N (L 0x3067f2000cfe5fa06fc8200df90281bf233037e44206fc91c0df90481bf2060d7e4001afcb280df90101bf202037a44006fc80041f9) (L 0x881ff45904fe8122ffd0005ffa048bef40017de81207fd12813fa0b827f409127e822a6fd0014dfa04823f40504fe85209fd0448ffa) (L 0x1819d407037a80c19f50200dea0281bd409037a80c1af50800dea0001bf2030ebe800457d01c3bfa04077f4050efe8121df900109fa) Z Z Z Z Z) (N (L 0x1a8077201516e41c01dc8042db93c0077203037e406067c9b00df909819f252037e40e06fc9280df91f01bf217037e44806fc9180df9) (L 0x10893f4003efe80a29dd0a467fa0012ff40024fe406477d0a48ffa4a91ff4005cfe800ccfd00c13fa01825f4c704fe812c87d02426fa) (L 0x897723000ee40001fc80c0cfa0381bf43e037a80019fd0200dfa0281bf433037a8001afd0080dea00083f40612fe40c01fc81803b9) Z Z Z Z Z) (N (L 0x6a807720700ee49401dc8f803b90b807722400ee48c01dc80459b920807723300ee44201dc91c03b90480772010fee44401dc80803b9) (L 0x2833f200067e40633fd00c66fa1984df41719fe8008bfd22467ba00227740053fe8ae63fc800c7f901885f42903fe8005dfd0847dfa) (L 0x1007f400077e80016fd0044bf918007f20300ae80e01dd0f803ba008b3743300ee81201dd0043fba11007740200ee81c01dd0042dba) Z Z Z Z Z) (N (L 0x10807f24700fe41201fc8043ff911007f20200fe46a01fc83803f90003bf2010b7e40078fc80c03b901805726c00ee426015c94803b9) (L 0x13ff4080afe40015fc80c0bfa01815f40509be8a405fd0140fda0b817f44602fe80141fd014f3fa001e7f46702fe80a08dd014119a) (L 0x2896f43312de81225bd26c4b7a01096f47112de806017d02c03ba000b3f40800ee80a01dd15c03ba08807740900fe8001ffd00045fa) Z Z Z Z Z) (N (L 0xb807f22400fe48c01fc80459f920807f20800fe41001dc81403f902807725700fe4ae01dc8a403b94a807721100fe42201dc8cc03f9) (L 0x10df407125e82e24bd000f7fa0042ff40016fe8002df500c11fa01821f40809be8a408fd00031fa0b823f446047e8003bfd13c11fa) (L 0x39adf43e35be8106b7d014d6fa199adf40935be8046b7d001f8fa01894f40712de87c25bd0244bfa0026ff40212fe80071fd0204b7a) Z Z Z Z Z) (N (L 0x437f435017a80090fc80c03f901805f2c700ee4d801fc84c02f929007f20b00fe41601dc96403f92c807720700fe49401fc8f803f9) (L 0x3ff200a07e80112fd1280f7a018f9f4991f3e800997d0f826fa0040ff40065fe87c73fc800e7f90185cf400307e80050fd04c48fa) (L 0x2c5f403039ec000ffd000e7fa00057f4050466c000cfd000c7fa01825f60011fe806027d81c05fb0400bf605017ec000ddd80057fa) Z Z Z Z Z) (N (L 0x400bf405017e86602f508405fa2380bf409017c81402fd00015fa0680b740006ee806357d01c6bfa250d7f4009a7e81035fd0146bfa) (L 0x13f4033e3e806107d00c08fa00011f400143e80055fd00c0f7a0181df403039e964077d01c26fa000ebf45403fe80054fd02c1ff9) (L 0x8fb) Z Z Z Z Z) (N (L 0x484bd400097e80012f50a423ba0888ff20011fe40602fd00c04fa3600bf413013e80e02fd12805fa1f00bd417017e84802fd11005fa) (L 0x1077e4003ffe83a01fc87403b90e81bf21d037a4061d791143af203877e43e0efc8101df90143bf219877e4840efc83a7ff900021fa) Z Z Z Z Z Z))
def p13d3:=d7 E 10 1278 36 (N (N (N (L 0x1c41f90012841f90005c41f900080b1f900000b1f900080b17900000b1790008049f90002041f90001441f90008441f90008221f90000221f9000808ff90002441f10008005e9) (L 0xe66fa0000c6ef9001f008fa0004008fa0000c38fa0007008fa0001036fa000f408fa0001c097a0001c08fa0181c207a0181c087a0001c087a0000c0e7a000a00e7a0000c747a) Z Z Z Z Z Z) (N (L 0x331f9000b40de9018183279002cc0cf9005f40df90000c33790000c32f90000c32790004c32f9002cc32f9000f83379000903379002ac33f90000157f9003f43379018200df9) (L 0x27403b9000c02dd9180042db90000419b90005403b90000c02f90002403f90000803f9000100cfa0181c0c7a000181ff90000c327a000182bf9028200d9a0001819f9018080cea) Z Z Z Z Z Z) (L 0x3a403b9113bc03b9003bc03b90488803b90180803b90180802b93600803b90980802b96a80803b90380803b92500803b91f00803a90b80803b91200803b92200803b90100459b9) (L 0x2c8042db9040042db9028042db92b8042db90004403b90010003f9010042df1000382df90000cf0f9000a4f1b900084f1f9001e08ff90004003b90001003b900004cdb9019f002b9) (L 0xfc03b9088fc0339000fc03390881c03b92504403b90b84403b90889003b90880459b92084403b908a9803b90029803b90887803a90007803b90007803a9000042db9148cc03b9) (L 0xd01bba0002825ca0003443ba000348fba0003429b90000029b90000138fa000d408fa0181c6a7a000d41ff90000363f9000d42bf9028206b9a000d419f900002bdf90043405ea) (L 0xfc47f9000fc47790029847f90007847e900044e1e90000c47f90000c46f9001b047f90004c46f90047446f90002c47f90016447f90001c47f90012847f90005c47f90009047f9) (L 0xc18f90004c18f90014819f90001c19d90005c19f90011819f90002019b90002019990036019b9000027ff900031f7f9003b419f9000cc08fa000a066fa0185c667a0000161f9)) (N (N (L 0x50080de9068080da90101835e90000835e9018800cf9038800df90008033f9040800df9028800df90008035f9000080de90000c41f90000c40f9001b041f9000821cf90008026f9) (L 0x28740de9048740de10e81835e9000ac0de90181c3a72228203af2228143af2028203b920007419f101a103af201874fef200210fff2000006ff90000039fa0000dbafa0000deaf9) Z Z Z Z Z Z) (N (L 0x5901c0cf90384c0cf9000e80df92a01c0df9004480df900002aff9002640cf90040c0df90185c0c79001800df9001400df90000033f9098900cf90010c0cf9038900d79001ec0df9) (L 0x700803aa018042cba0010003ba010042db2018044a39048044bb90026c03b9010044bb9001c403b9008584bb90003c03b9018c002b9038c00399000c059d9048c00399010c003b9) Z Z Z Z Z Z) (L 0x38043f990b8043fb9230043fb9048043fb9190043fb9000c803b9560043fb9002b003b90188803b90188802b91104c02b92908803b90029403b90b88803b92308803b9113a403b9) (L 0x3826f9001481df90005c1df9001181df9000141db90027467d9000441df9000441db9000841df9000241df900038adf900038adf10003805f90003805e9018042cf9058042db9) (L 0x1a5402b9002e403b9004d403b90184402f90882c03b92c84403b90007803f90007803e90882003b90284403b90184403b90184402b908c0002b93604403b90884c02b9088fc03b9) (L 0x1a03405ba0003415ba00034159a0680829b90000829b90000c1bba0000c1aba001b01bba0003426ba00034a7ba0047c1bba000340fba001281bba0005c1bba0003449ba00034c3ba) (L 0x16bba000004ff90000c24ea0002c25ea0001c25ea0002025ea0001425ea002d425aa000784fe9000004fe9018a422ba148440fba000001bba0004493b90184446f90040046f9) (L 0x2820269a29014119a00014319a0b814119a23014119a02820f39a33814119a00014779a0293c119a028202b99000142b99001e419f90019c19f902820199900015dbf90000c19f9)) (N (N (L 0x835f90000041f9018080de9018080ce9360080de9098080ce9038080de9250080de9120080de9220080de90101833e90000833e9040080de9028080de9238080de9048080de1) (L 0x1fc03b90707403b90000447b9018740cf9001140cf9038740df90007433f9040740df9028740df9002100df90007435f9001fc0de9018740ce9038740de90e81833e9040740de9) Z Z Z Z Z Z) (N (L 0x5e003b93c11c03b90053403b900038f1b9000100df90000071f9019f00cf9018100cf9000100cf90000c70f900002adf9000a00cf9001540de90181c0d790181c0cf90181c0c79) (L 0x1cc03b9000d803ba0049c03b90054c03b90182402ba000c047d9000c803ba0036003b9000c03fd90180802ba0380803ba0100459ba00028039a010043fba1100803ba000ac03b9) Z Z Z Z Z Z) (L 0x481c03b92502403b90b82403b90489003b90480459b92082403b90484803a90004803b90004803a9048055db9000055db9108240399018043fb9018043eb9098043eb9290043fb9) (L 0x10043ff91100803f9000a805f9018d402f9058d403b92c8d403b9040d403b9028d403b9004d803b91a80803e90015c03b90883803b90700803e90000c1df90000c1cf900039ccf9) (L 0x195c03b90195c02b92b84c02b90b95c03b90022c03b94595c03990022c03990039403b90003803b9018a402b9002d003b91481c03b9148f803b91489003b9001f403b90025003b9) (L 0xd005fa0682005ba0283405ba0000829f90000c14fa000280fda001641bba0000069fa0003411ba000141bba0000029f90183404ba0694c05ba0681c05ba001101bba0698405ba) (L 0x2824119a0002419f9018a412fa0000259fa0004497f20002493f90182424ea000bc25ea000bc256a0038425ea000444fe90000c24fa0002c25fa0001c25fa0002025fa0001425fa) (L 0xa00afa00014abfa018140e5a00014cbba000141fb90185c0a7a00014a1fa000145bfa000145bea0000353f900014d1fa00014d1ea00016ddf9000142bb901814119a01814109a)) (N (N (L 0xeff9001dc35f100000eff101b280cf90032833f9005d835f90032835d9018080cf9038080df90b8080de90000833f9040080df9028080df9108080de9000280df9000340db9) (L 0x587403b90407403b90287403b90887403b10035c03b90021003f9001fc03f9000383bf90000047f90187402b90011402b90387403b90e80459b90021003b90e8043fb91107403b9) Z Z Z Z Z Z) (N (L 0x87c2db9110042db90085b79b9200042db90010003b9010042db9010042db11a8042db9070042db90000635b9740042db9003a003b9019e002b90068003b9109e003b90069c03b9) (L 0x81fa000082df2018044a79088044bb9010044bf9000001ff9040c00399028c00399088c003b9010c003f9000c02df90000019f9000002bf90001002ba0181c023a0030003b9) Z Z Z Z Z Z) (L 0x108f803b91089003b91080459b90012c03b900006d3b90191c02b90033003b90182403b90182402b904b2002b90484c02b96a82403b9048bc03b9000bc03b9048bc0339000bc0339) (L 0x2b80803e92b80803a91480803b94a80803b90880803f10880803b10680803b90003403b91980803e91080803f92380803f90480803f10500803f90002803f90500803d90002803d9) (L 0x1e403f90282003990181403b90181402b90284c02b92901403b90281c03990b81403b92301403b90050403b9029e403b9001e403b93381403b9000043fb90039403f9000001df9) (L 0x1f405fa028a405ba0000893f9002e405fa0033005ea0182404f20881c05f22c82405f20481c05f22502405f20482005f20282405f20182804fa001a805fa0501c05da0018405fa) (L 0x3205e7a4c0245e7a088fcc979002605e7a000bc267a000fcc979018240e7a000441ff90185c127a0000171fa00024a1f20484c48f20010c12fa000262ff9000022ff9000242bf9) (L 0x1e7f90013c2bf90000c2bf90000c2af90004c2af9001482bf90005c2bf9001182bf9000543fd9000011bf900055e3f90001421fa0001409fa0181420fa0181408fa0001408fa)) (N (N (L 0xc35f90000c34f90004c34f90014835f90022034f90005c35f90011835f90000085f90001435d9000a435f90004435f900000e9f9000cc35d90002435f90002435d9001dc35f9) (L 0x11410fa000742bf9001140afa028203b9a0007419f9018243af20000d08fa018083af2038083bf2040083bf2028083bf2000343bb20021005f20000cfefa0187402f90011402f9) Z Z Z Z Z Z) (N (L 0x18042cb9360042db9098042cb9038042db9250042db91f0042db90b8042db9120042db9008b02db9208042db90085b75b97f0042db9198042db9108042db9238042db9048042db9) (L 0x182c023a000006dfa0184402ba000c047f90000065fa0180802fa0580803ba0000859fa0400803ba0280803ba0002803da000083ffa0008805fa000ac03f90003805ea0000c2cfa) Z Z Z Z Z Z) (L 0x67803b90190402390013403b90013403990052c03b9208900339018cc03b9018cc02b91984c02b90b8cc03b90029c03b9001c867b9001c803b900000e5b90188402b90017403b9) (L 0x580803f90580803b92c80803f92c80803b90380803f92500803f91f00803e90b80803f91200803f92200803f90100459f92080803f90400803f90400803b90280803f90280803b9) (L 0xd803f90190402790002c03b90013403d90013c03f90182003b90182002b90404c02b92902003b90006003b90b82003b92302003b9000ec03b92782003b90013c03b90008803b9) (L 0xddfa040082bf9000082bf90181405fa0181404fa0284c04fa0281c05da3381405f20282005ba02820059a0280819f90000819f9018cc04ea00008c7e90188404fa0017405fa) (L 0x24b4fa00000b4fa0182408f20002408fa0002408f20048012fa000a012fa018440e7a0019413fa000241ff9018245e7a0026012fa00044c9f90000c5e7a000bc26fa00000c9f9) (L 0x20abfa0000c307a0000063fa0000073f90185c107a00020a1fa000205bfa000205bea0000c76fa000ec26fa0011877fa00000ebf900020d3fa00020d3ea00021e7f90000c9efa)) (N (N (L 0x18240cf90881c0df92c8240df90481c0df9250240df90002433f9048200df9028240df9000480de90181834f9002200cf9003f435f90001885f90281835d900018e9f9004b40df9) (L 0x30042db90018c03b9000100cea0181c0c6a01818326a028200d8a018240cea0001847e9018800cea0000c0cf90001c0df9000200df9000140df9000103af20181c3a7a000741ff9) Z Z Z Z Z Z) (N (L 0x2903803b9002a003b90b83803b92303803b9002a803b9004a003b91083803b90483803b9000881db90715803b90715803b10015803b90015803b10700803b90700803a9018042db9) (L 0x104a7a018244a7a0008c4bf9018084a7a038084b7a000344bba0026c05fa0000ce27a001c405ea028204b1a040084b7a028084b7a000344b3a4d8084b7a388084b6a0001002fa) Z Z Z Z Z Z) (L 0x989002b90010c02b90389003390b8900339001ec03b90042c03b9000b403b9000b403a9000076fb90180458b90980458b93680458b9001b402b90038c03b91b00459b9000d803b9) (L 0x484803e90004803f90004803e91082403d9040043f99088043fb90001403b9000c803f90002003b90288803990888803b90180803f90180802f96380803b93600803f90980802f9) (L 0x5d403b90032c03f900001cff90185c0279002d803b90014003f90989002f90010c02f90589003390b89003790035803b90042c03f9000b403f9000b403e9001b402f9058045939) (L 0x8e7e90185c047a0018005fa0989004f20010c04fa03890057a001ec05fa01910047a0024805fa0182005fa0182004fa0404c04fa0006005fa000ec05fa2782005f2001b805fa) (L 0x2c97fa00001bffa0000c92f90001c93f9000f893f90009093f90001493b9000cc93f90000223f9000108efa0011c93f900002d9f900002c1f900000b5fa0002409f20000cb4fa) (L 0x8fa0384c487a0010c0e7a000e8497a000901f79001ec26fa00001f5f90000367f90000143f9000b543e90002021fa0002009fa0182020fa0182008fa0002008fa000a010fa)) (N (N (L 0x2b1f9028200db9028200d99018cc0cf90022c0df9002240db9018840cf9001740df90008433f9001f40df9028a40db90012c0df90000035f90191c0cf9002e40df90000293f9) (L 0x56c03b9000183ff9000880df90101803e90008003f9000182df900000c7f90181802b90381803b90006403b90300459b90006803b9030043fb91101803b90101803a90008003b9) Z Z Z Z Z Z) (N (L 0x250d403b9004d003b91a80459b9208d403b90043403b91a8043fb9110d403b90180544b90380545b91200545b92380545b9004bc03b90183803b90183802b90739802b90704c02b9) (L 0x2820059b0000819fa0000c1abb0000029ba0000c56fa0001c57fa0002057fa0001457fa02820d69a0008cd6f903808d6fa04008d6fa02808d6fa00034d6ba00021f8fa00015f8fa) Z Z Z Z Z Z) (L 0x15003b90017c03b90050003b90044803b900006d1b9018f802b94c8f802b90026402b91f04c02b90040c03b90032c03b90039c03b90185c02390018003b90014003b90000633b9) (L 0x182403f90182402f96382403b904b2002f90484c02f90582403b92c82403b9048bc0379000bc03790b82403f904b8403b90038403b90482003b90282403b91482403b904a5403b9) (L 0x182c02b90182c02396982c02b90584c02b90019403b93b02c03b9001d803b92c82c03390063403b90068c03b90000459b90181c0279000e803f90015003f90026402f91f04c02f9) (L 0x1004f20000c36fa000a004fa0181c057a0181c04fa0181c047a5901c04fa0384c04fa000e805fa2a01c05f20013005fa0000099fa058081ff9000081ff92501c057a018f804ea) (L 0x18d1dd9000011dd90000327f90008408fa018a40e7a000841ff90000cba7a000018df900084e7f900001e9f90181452ba028a40f9a00014fb9a000a419b900084c7f90000c96fa) (L 0x3da3f90000359f9000f808fa0000218fa0000381f90000d96fa00002c3f900264e6f90000ce6f90004ce6f9001cf56f900002b9f90005c087a0000cc07a0000187f900001bdfa)) (N (N (L 0x18200cf90404c0cf9290200df9000600df9230200df9000ec0df9278200df9018140df9018140cf90284c0cf9290140df90281c0dd9230140df9029e40df9001e40df9338140df9) (L 0x38080dea0000833ea040080dea028080dea000340daa0000835ea0000c40fa0026c0df9010184be9000804bf900000e7f90181802f90581803b90001859f90401803b90281803b9) Z Z Z Z Z Z) (N (L 0x2080803b91980803a91080803b92380803b90480803b10500803b90002803b9050080399000280399010043fb91100803b91500803b9000a805b90000055b9018d402b9038d403b9) (L 0xa2fa0001c087b0001d627a0000c1e7a000142b9a00020199a0002408f30002562fa0000c46fa0001004f30000962fa0181c047b000081ffa000082bfa) Z Z Z Z Z Z) (L 0x184002b90181002b90001002b901804ccb900006cfb9000a002b90015403b9000076db90052803b90181c03390181c02b90181c02395901c02b90384c02b9000e803b92a01c03b9) (L 0x22403b90029c03f900000e5f90188402f90588403b9004a803b90288403991095c03b910a5403b90888403b90012c03f91491c03b94a91c03b90891c03b90049803b90033003f9) (L 0xd20f90001d21f90012921f90002121f90001521f90000921e90004003f90001003f901b6802b90184002f90181002f90001002f9000a002f90015403f90182c02790182c0339) (L 0x26847f90026847790002047f90001447f9000a447b90035c47b90008447f90011c47f9004c447f9001c047e900000e1e90001005f2019f004fa0184004ea0181004f20001004fa) (L 0xcd61b90000d12ba0005d13ba0022561b90000161b90000d4efa00002bff90022cc7d90015d1dd90000cc7f90000cc6f90004cc6f90005cc7f9000015bf90054c35d9000011df9) (L 0x101f9019500e7a0001cb9fa0001cb9ea0002df3f90000ca8fa00001f3f90182c1e790034c1ef9001d81ff90000c1f790000c1ef90000c1e790004c1ef90003eccf9000009df9)))
def p13d4:=d7 E 9 1856 45 (N (N (N (L 0x35040583c80000d42c1e400002c04cf2001004c48f10000086207c800003b107e4000000667f2000282041990000c42207c8000a29106e400000027bf2000182440f10000c4002748000058017a400002c00ad2000044005e9) (L 0xc74013c800010c00be4001702004f20001ad80239000024601dc800000400be416131200472002182c02390019448019c801ac1300ae400009e0b7d2000024c02f9001b416011c80000cf00fe4004102004f2000182c0239) Z Z Z Z Z Z) (N (L 0x1a1adc80000023a7e400000506bb2000000c40f9000100406f080000021c7a4067c01019d203020080ce1000100406748000802033840003010e1d2000000aade9000a004067480c0e02035a4060701019d203038080c69) (L 0x28080279000066a011e800000125bf2030501c045a00034040fdc800000260fe400000128ff2001a020059a000340415dc8000a6101668000d0103372000180828f90002c0414dc80010020a6e400050105372000002808f2) Z Z Z Z Z Z) (N (L 0x10c0e063c800f613033e4000403064f2000001033790000008197c80006040c9e4000002064f200000a032790000001977c80000030c9e400004c864f2000989032790000086193c80006ab0c9e4000059aadf2000000d56f9) (L 0x13470b48000131387a40000019c1d2000007005f20000c04f57c80006021bba4007c02009e4000801004e20000c3802790003804013c800070200ae4000381004f20181c20023500c0e04011c8000702008f400038100472) Z Z Z Z Z Z) (N (L 0x26001dc800072f00ae400003780772000701003b90000cde015c800006f00ae4060e0200572000701002b9001e81c011c800500e00ae4000e2a80752005404c02b90185c1c011c800003600ee4000e2800772000062003b9) (L 0x140e49cc8000000c97e4000001c45f2000000351f90000000affc800000357be4000008abdf200002295ef90000000af7c800221c023c8061103810e4000881c08720000cca093d0000000707e8000004a03f200018241e79) Z Z Z Z Z Z) (N (L 0xc36015c80c0401332e4000200d9f72001400802b9005280401d880c0e0200ce406070100572030380802395901c04015c81c260200ae4003a0100772540380803b1001300401dc800004c00ee4005f01007720001006d1b9) (L 0x50157c80000550afe400030b854f200001402bf9000005a15fc800002d0afa40000028573200000146ff90000c0a377c8000a10023e8000017011f4000281036fa000147a047d00c0a0708168060503810b4000281c085a) Z Z Z Z Z Z) (N (L 0x33e015c8012601162e400004980572007184c02b9001b46c015c8019e01166e400031b00572001b04c02b9000d99e01dc80000cf00ee400410200472000193402390000c9a010c802564d00e640000bd80772001981002b9) (L 0x18443a015880006d700ae40000003dff200001141cf90000006237c80c0e1d008e400360e807720001a1002b90000002f7dc8008a010fae400320e80772002288802b90000cfe015c8008a0e00ae400030088d7200020740cf1) Z Z Z Z Z Z) (N (L 0x2a0c01cc800680a00e640029050073200052540399000282401e482004010fe6422020087f62000280803b9000c80401f4800100200ee40a220100732111100803b10000c54027c800162a016e400081500b7200028a805b9) (L 0x40ffc820043000e640a021800732000036403b9000086016f88000002067e4000001057f2000014402b90001c08011d00006c0008e40000ad00772000481002b20000c60236c800015900ee400009c80772000200802b2) Z Z Z Z Z Z) (L 0x1824080178800120400bc4060b0480472003282403b90185c12013c800125000fc40629048057200004b003b9000252801d88005e1200da400e10900752000184802f90002c2401dc800101200ee400050900772000184802e9)) (N (N (L 0x627c8000620023c4000010011f2000008008f100002e6207c8000028103e4000303880f200000e841f90000c2e203c8000000757e4000310160f20000438b0f900001a8207c80000032c1e400002c04df20000438b079) (L 0x176047c8001604009e4000b0200672000581002b90182c20011c80c1604008e4000b0200472001402c02390000cca011c80cec0b008e4000b2d80772000596c03a90000cec015c80c0e10009e4060702004f200038100279) Z Z Z Z Z Z) (N (L 0x280e06ec800000a0cfe400001a01bf200068200db9000141a06dc800060d032e4000d2981b72000003433b900034c206dc800680d036e4000301069f2000b80835e9000000442fc8000a020d76400290106bd2000003435f9) (L 0x4c6fc80000027a7e400053e80b34001480819b90000c04497c8000a0224ee40000015b3f2000000ac1e900000b4027900c2207011c800090103fe2030481c047200044040ff880012020afc40a090400b24000480819f1) Z Z Z Z Z Z) (N (L 0x7457c8000e04035e4000702019f203038100c790001c08063c80006071c1e4000303818f2001401c0c790000c74063c80ca807031e400072e01bd2000b8100c790000cc0063c80000de037e4000002019f207098900c79) (L 0xc0e233c800003a11fe400030b88cf2000010c46f900001a4237c800069a119e400d24d08cf2000282047990000c52235c800520711ee400036b88d72000188446f90000001a6fc800067011ba400008e9c1d20000268e1e9) Z Z Z Z Z Z) (N (L 0xc54025c8000e2a016e4002a8a80b72000011055b9000a80551dc801742a016e40000050ab32001515805b100000062a5c8000017156e400004e00572001a81002b90181c6a011c80c8235008e4000400a897203038054439) (L 0x1452045d00c0a290386800051083f320000015e9990000c520c5c80052070666400003e8333200000035bf900000084b79000060b259e800002583ff200000037bf90000008497c8000607249e400000062ff2000181492b9) Z Z Z Z Z Z) (N (L 0x25c01dc800445000ee40000c08077200110b403b9000885a01d480006e900ae400002000772001104803b9000882401d4800080200ec400020099b72033e00802b90184004015480c080200ac400040100572000200802b1) (L 0xdcfd00000033abe40000099d5f20000118ebf90000010bdfc80010695efa40000042f7d2000013c08f20000006f37c80000690afe4000034857d200000402bf9000000815fc80006100abe4000302055f200000102af9) Z Z Z Z Z Z) (N (L 0x27601dc8007c0400ae4000086005720001b2c02b90005c08011c8000660008e400006f0077200005fc03b90000008015c81c2624008e400430380472001d0900339001ec26015c802782d00ea40000c000772000200458b9) (L 0x1c081d39000061d079e4000022855f20022814109a000143a15cc8000045063e400080e83332000021008f20181c041d3901410020ee4800020e833e200018343ab200000087f7900c161d008e400450400572002281402b9) Z Z Z Z Z Z) (N (L 0xd00401dc828100200e640a0a010073200000d003b9000281001cc8000a0a00e64060a01005b20b050080399054180401cc8d0140200e64000d0500732000182802d90031c1401cc800141300b64000b0500732002c8280399) (L 0x44080159000080200bc8060b010047400000d805ea000006014dc8000032017a8000315805f200058ac03b9000205601dc8000a2b00ee40000070afd200000102cf2000008002f90000801129e40611008947203010044a79) Z Z Z Z Z Z) (L 0x10601cc800061e00aa400070f00752000f00459a90020c3c01c480006010b2e4002102005f2030588402390181442014c80c222100ae40000bb80772000192c02f90002c9601dc800224b00ec400009280772000481003f1)) (N (N (L 0x8008067880c0e20031e4000310064f200002cc40f9028204006cc8000088103e4000301019d200038080de9000000419f48001002037a400050101bd2000000835e9000000062fc8000020027c4000001989f20000080c4f9) (L 0xc6a0f3c8000a350ae6400081a83332000000abde90000008907c8000607481e400050424332000009803b90000e44015c801b40400ae4001002005f2000189802b90009808015c800380400be400040d805f2001e81002f9) Z Z Z Z Z Z) (N (L 0x1004067880c0e02031e4003a0101bd200001300df90185c040634800c002037a4000301064f2001d8080de900000dc06fc814100203664062101019d2002e8080de9000840419f4800fa02037a40a290101b5200018280cf9) (L 0x4c040c7c8000e0206764000801033720004008199900360040cdc800013f017a40002063efe2000028005f90000000a0fc80066040138800030118dd200000095be900000048ef4800000247724002102009e40001974047a) Z Z Z Z Z Z) (N (L 0x1580401d883804010b684000300c6972e8010042da1003a00401d4800019c00ae400780200572000069003b90000e9a015c800001c037e4007c02019f200018700cf900000063c7c8003804033e400001e011f2000001070f9) (L 0x84120fec800000306ae800000005372000184492b9000440e49dc800008a11be400008f08df200018fc4679000010e237c8010e3f119e400030f08dd20001844e0e90000008237c800002811be4000000675f2000182c4679) Z Z Z Z Z Z) (N (L 0x1104c04015c8014a0200ee444e90100752227780803b1003bc0401d8824440200ec41422010073200050880399018a804015c8022a0200ee4002a010b372000154403b9002e80401dc800142a00e64002a0107f7200110a805b9) (L 0x14e04790000003afbe4000000553f20000010c6f90000007547c800002831be400030b98cf20000002abf90000006ad3c800001356be4000001a39b2001481c087a0000c420f3c800005d021e8000001b18f200000035df9) Z Z Z Z Z Z) (N (L 0x29e01dc8029c010fee4003256007720001ab002b9000021001dc800441000ee4002202007720001c2002b90188820015c80c440400ae400220200572001408802b900088aa01dc80006a5008e400a50980572030b8880239) (L 0xc10377c8001010023e800260401174000401036fa000207a047d0000618081e800030c010f40000060087a0000006313d000000048fe40000018e4f2000b820087a0000010a1fc800102d50fa400001d811f400000a076fa) Z Z Z Z Z Z) (N (L 0x2fc01dc800017a00ee400070200672000381002b90181c20011c80c0e04008e4000702004720303804cc390000c0e011c8005007008e400031d00472032a01c02390001cb801dc8000e5c00ea400032a00572000197c0239) (L 0x83201d48080c01166a400020d0075202030043fa9110080c01d4800062000ae40040030077202030042da1000800216d88000e04031a8000403064d400048100ce20000c0c23748000062033a8002002019c400028200d99) Z Z Z Z Z Z) (N (L 0x80216d880c1a0200ae400530100772003080803b90000c1a015c8000072017a4012a010077205108080399004980401dc801980200fa4060901005e20b0480803b12c8240401d8824100200ec40a090100762008300803b9) (L 0x560ffc800002b0afe40005040af3400000ac19f902820046b4d0000a087e268000902094e4000188c4a7900010042539000060d128e800000a0977200001c4087a0000ce20235014100212c68000028805f20005810023a) Z Z Z Z Z Z) (L 0x185c22011c800010100ee400112800762110989002b10010c22015c800da1100ae400111b0077203208440239000449a01cc80c221e00aa4003f0f00752001f8780329002983c01d4800061e00ae400070f00772000f00459b9)) (N (N (L 0xc041a7480026020d3a4008801069d2002200835e9000000442f48000a020d72400110106bc2000680835e900034041ad480000023a7a400090106bc2000500835c9001dc041af080000770178400004f00bd200001880cf9) (L 0x614dc80000030a2e400003605372000004c28b9000000e14dc800004a0a6e400000b85372000009029b900000296adc80000ff0a6e400001085372000011c29b900000296bdc80000e40a6e400000705372000001d387a) Z Z Z Z Z Z) (N (L 0x1281afc8000a290d66400000f06bd20000014e99900001121acc80000120d7a4000304869b2004402434d900000241ae480000883bbe40000019ddf2000000291790000110777880000033bbc400003bd22e20001b283279) (L 0x140415dc80c0a080166806050400934050404c049a000143002cd19c0a080164800051d80b340527820059200014dc02cd0000005376680a08010573200028082b990019c040cf8814100206664000301033f2000180818f9) Z Z Z Z Z Z) (N (L 0x100021fcc84c04010b2c4000a0085b32002000803b90180802165881c04010b6c47c020085b4202008b02db1198080216d088404010b6c414020085b620a010042d91010043e16d888804010b6c480020085b62002000803b1) (L 0x143c27f4800008313f2400000f21bd200000790dc900000062774800000b13fa400000389fd2000009d7de9000001027f4800000513fa400006806bd2000034035c9000004e86f48000027437240029088116403148440e3a) Z Z Z Z Z Z) (N (L 0x2e81401cc80c04010fee406020087d7213010043eb903808021fcc82404010fec414020087f3200050043f99000c80401dc8c804010fea400320100752ac010043fb10027c0401dc800009f00ee406220100772031100802b9) (L 0x20260c4c800a4080666400000c03332000b820199900118100ccc800003b06664004f0403332000002019990002018fbcc80000d9066e400087683332000054019f90000c2e891d0000003582e400000bac37200000026efa) Z Z Z Z Z Z) (N (L 0x10021f5c80050010fae400550087f7203038043e190185c021f1c800a0010fee4002d0087f7200168043fa900048021fdc80024010fea400031900572001904c02b9001486401dc8008c3200ee400091900772001953c03b9) (L 0x64e3c800060f689e40000006c9f2000000ec2f90000008737c8000000d53e4000030010f4000000d86790000001befc8000007021e8000012202f200098901e7900000860f3c80000137d3e4000016ebfd200000206ff9) Z Z Z Z Z Z) (N (L 0x20e01dc800007e00ee400036e805720001ccc02b9001f008015c800200400ae400030e00572000e01002b90001036015c8007a0400ae400bb02005720008004ccb90001002665c800070700ae400033f0057200004e803b9) (L 0x58080c01d48000406167a410020300752050101803a90000ab601d480004060ffa400220101bd200001000df9000080c16f080000200b7c400040300572030381802390000c32011c80000f000ee406020300552070101803a9) Z Z Z Z Z Z) (N (L 0x195c04015480c520200ae400b40100772003e80803b9002e40401dc8026a0200ea4061101005e2110580803b12c8440401d8844100200ec40a110100762030880802b10881c0401d8928220200ec42202008b362410880803b1) (L 0xe513d0000004079e8000004945e4000001046f20000046b17c800000228bc8000702008e60003809627a0000c040f3d0000a020ae6800080103334000003408b3000001ab15d00000030a2e80000020ade4000181c567a) Z Z Z Z Z Z) (L 0x114015c80c220400ac400110200572000881002b10047822015c800501100ae406111f80472004384402b90000c7e011c8007e1300ae401001f8047287088fc02390021c7e011c8007e13008e40611038047200088e803b9)) (N (N (L 0xd00406f48341002036a40a0d0101b5203068080ca90694c0406d48340e02036a4000d01067520d308080da91a0340406d480c04060d3a4008801019d2000101885e9028080c1ae480004063a7a4012d0101bd2000180835e9) (L 0x140fec8000617068e8000d0989164000010c1aba0000014c1ec800003430e68000006a8f72000182824ca000001a27d4800000a24f6400030685172000014c29b9000023e14dc80000610a6e400001a05372000007829a9) Z Z Z Z Z Z) (N (L 0x2419f48001012037a400050901bd2000201834f90000c0c423c8000a063a66400000206bf2000181034f900000081a7c80000280d3e400000066df2000015435e90000c2e1a3c80000500d7e400001686bd2000000c8479) (L 0x13c0415f880006020afe4000301055f200098082af9000082a1fec800008d017e400004680bd20001055e3f1000029802fc8000a04017c8060508009d4030281004f20001408027900006050dbe8060503808b400028081fb9) Z Z Z Z Z Z) (N (L 0x190402161c8009a010b664016f008597200c18042d9901bf802161c80000720b6e40000a18077203108042cb90012c0216d88000001ddee4002f0085a7200190042db90000c80015c800801300ae40040a20077200109000399) (L 0x86ec800001202388000305848d400000481fe90000c0e1235000001e07fa4000009057d20002820258a00000240cf480006b5092a80000093175200018784ee90002c3c27f48000e1e13fa400000f2fbd200040784fe9) Z Z Z Z Z Z) (N (L 0x1101401cc828040116664140200bdb32ba0500803990000c1401cc800060a00a64000a0980532006a828039900028d401cc802e40a00e64001705007320005090039900028022ccc800820a00e64000a09007120005005ed99) (L 0x1410edcc8000010067e4000002033f2000184018f90000c080c7c8000004063e4000014031f2000015419f90000c0e0c2c8000065066e400030b830f2000014019f9000005a0cfc800002d067a40003040333200018201899) Z Z Z Z Z Z) (N (L 0x48022cdc800000054ee400030900552000384803a900048022cd4801521200ea400005484b5200178055d390000c02ae5c80c420900a644209008b3320000028039900040021fdc80008010fee406100087d7203020043eb9) (L 0x2cb685f4800000b42fa4000305be4f2000015008f20000006f97c8001604079e400033b03cf2000016c1ff900000b60ff4800000407de400000203df200018401e790000c080f3c8000004079e400001403cf2000000c1e79) Z Z Z Z Z Z) (N (L 0x24801dc800013200ee400790085b62000063803b90000c22015c8000a4000e64060200859e20b010042db1040080216d881404010b6c4ae020085b42002000803f1000380416f08000078023e40003149e172000007003b9) (L 0x1004067100c0e02031a800020303fd20001808326a000080c15f4814100203628000203033d200018340caa0000000627d0000020023c8000000577f2004d8080de9000100c017c80c1606008e40000003c3f2030101802e9) Z Z Z Z Z Z) (L 0x18200401dc80c100200ae410130100572000c00803b9000ec0401dc93c100200ec4006e010077200001b803b9000880401dc814100200e6406050100772030280802b90284c04015c8140e0200e64ce05010076200010043fb9) (L 0x4408017880c220b008e400030f005f2000587803b9000010601ec800061e00ba4000b0f00752004187803c9000203c01dc800101e00ea400050f00772000287803a9000011401dc800220400ec4000345005720008a2802b9)) (N (N (L 0x28200406d481410020362400b90101bd203048080ce10881c0406f096412020378412070101bc24a048080de1000240419f08241002037840a090101bc203050080ce9001a80406f48280e0203724000a01067d200308080de9) (L 0x1414dc800000a0a66400020a5af72007200829b9000380414d48000414e0ec400001505372000003409b20000c1a1055000060d022c800000681174000003408b200000500d5d000060d298e8000006a5b7200018340e3a) Z Z Z Z Z Z) (N (L 0xd12065c8004204033e400032e818f20001884327900014fa06cc80000df037e4000001d25f200001680cf90002408067880c2207031e4060903818f200018243279028241006cc8000612033a4000b0901bd200038480de9) (L 0x1ec26027900000027d7e4004402008e40001a48047a000000518fc8001004017c8060808009d4030401004f20002008027900006080dbe800030c008f40000000bdfa000000439fc80000023afe40000013cbf20000001e5f9) Z Z Z Z Z Z) (N (L 0x100216d880c08010b2c40004008597200020042cb1000a002165c80c0e010b0e4003a0085b72000042403b9000031801dc80c2e010b0e400500085b62000000773b90989002165880086010b2e4006d0085972001b0042db9) (L 0x14c27f48000012023c8000305848f400000481ff90000c0e123d000001e07fe4000009057f20002820259a00000240cfc80000035aae800000031772000000c4ef9000001627fc800000713fe400000409ff200000144ff9) Z Z Z Z Z Z) (N (L 0x18240401588240e0200ec494090100762090100459b1208240401d88000401576c4060a0100572003500803b90501c0401cc80004017b6e400030500572000501c0399001281401cc80000017b6e4060a01005320a350080399) (L 0x1410f3cc8000a4f0ae640003028573200018142a990001426154c800a4050ae640017028573200230142b9900014f215cc800ce050ae64000002a37320002855e39900000d00cfc8000068067a400083c8333200338201999) Z Z Z Z Z Z) (N (L 0x17001dc800125000ec4000900c6772090989002b10010c12015c800da0900ae40009718073200048d803b90190412011c800010400ee400092680732030484802a9000bc2401d48005e1200ca400030900572000384803b9) (L 0x88f7c80006071b9e4000708010f400018700e5a000980e043d00038070216800070206cf400038f4087a0000074043d0000003401e400004601cf4002a01c08720000c0e5c3d000000b42fe4000303970d4009081cb9aa) Z Z Z Z Z Z) (N (L 0x140eec800060e017a4000307009d2000739804e900038260274800880e017a400050700b52000883805e1000341c02d4800000d076a400090700bc2000503805e9000281c02e48001c5601784000400859e203058042c39) (L 0x38086001cc800043016764009d010075200018c02cd9000086016e8800803000e6404300085b62000100419b9000082a01dc800060200be4000028819f200038100c7a0000c0c0f3c80000040c9e80005030573200040181999) Z Z Z Z Z Z) (L 0x181c04013c80000e7017a4061701004f2005b00803b909890040178800860200be416240100672006b00803b90191004013c802040200ee4006d01005f20b010045939000d80401f480c8202009e4000b0100772002680803d9) (L 0x145a01d48000a6800ee400053400752002b81002b9000a0ae015c80c2e57008e400034580532000ba2c03990000dca015c800520400ae400035a00472031481c02390000d28015c8000e9400ee400006f80772000225402b9)) (N (N (L 0x4c04197480166020cba4002401066d200003a805e9018200406f480c1002033a4101301019d2000c0080de9278200406f0800dc02037a406050101bd203028080ce90284c0406748140e0203724ce050101bc2000000ab1e9) (L 0x28040fec8000644068e8000a01307b2001a184059a0003404a3dc800000a0a76400030682934030680828b90014c0414dc800c2020a6e400340105372000682829990000c04145c8000e020a6e4000022053720001052d5b9) Z Z Z Z Z Z) (N (L 0xa00a067c8000a55037a4060503818b200028b40de9000000b46fc8000a68037a406050401b3203028200c990282026064c9480a080366400050c01b3246028200d9902820f206cc99c0a080366400051d81b3205278200d99) (L 0x4c040f7c800040fb33e400002700bf2000013805e9000081ed1f880000bc017e4003e02009c40001808e6e900000055cf48002e04011c8000330008f4000000987f90000008027901c2624011c8004303808f400120081f79) Z Z Z Z Z Z) (N (L 0x281c01dc800140e00e6400220700b72030700803a901838040154839cc0200aa41c130100552005400803a9220380401d4801540200ea4120e01007420a0700803a9050380401c4800440e016a41c56010074200070a805a9) (L 0x1204790000a090ae640009040333200000036bf90000c224b79000060924be400002d049d4000484808e20000c5e1235000001e327a4009817848d4001f878c969000002517f4800061113ba400001f89fd200000fc4f69) Z Z Z Z Z Z) (N (L 0x38c0401dc8006c0200ee46c02008b352001b00803a9004500401dc800011400ee406410100472002680803b9001340401cc802960200ec406330100552003900803a900000e402d480c420200ae4005d01007720001006d3b9) (L 0xc0a180d000000518e680000028e732030b814101a000141050cd0000a0816e680005040b7140002820d19a000141068c50000a08b76640003028ed3400028ec269a001180a3bcd00000053ae640005041a7340002820d38a) Z Z Z Z Z Z) (N (L 0x1824080158800120400ae4000902005620304804ccb90048012015c800500900ae406091780472004c02402b90000c5e011c8005e1300ae400c8178047298048bc0239002605e011c8005e13008e406090380472030b8240239) (L 0x145606f4800002b0d7a48a050407524002287418f1000203a0cc88000000247e4000001efdf2000000f68f90000007957c80000dd023c80000023d5f200000106ef90000038107d0000003243e4000002121f2000007036fa) Z Z Z Z Z Z) (N (L 0x1160ecc800009d097a40003088397200002771fd9000013a12e48000a210766400000712ff2000003825e9000001c02f4800220e2b6c4000307009f2000b83805e9000141c02dc800000d076e400210700bd200000281df9) (L 0x1000401d90000801128e40609008947203010044a39000280225cc801360200ee400033880472003880803a9018042c251c800060f008e40002078077200020c002b90181c60010c800013800ee40609180053203010c002b9) Z Z Z Z Z Z) (L 0x1004017c800080200bc400030d805f2001400802f90182c04013c80c160200ce4060b0100572030580802396982c04015c82c260200ae400650100772760580803b1002080401dc800008200ee4b20b0100672000100459b9) (L 0x1187601dc800106900ee400083480752000193c02b9000142001dc8000a0400ee406050800572030281002b90001408015c800500500ae400052a80772030281c0219000147401cc80c2e05008e40005280077200028b403b9)) (N (N (L 0x5901c04067481c2602033a4a8070101bc200260080de9000000557f484c480203384004301019d207120080d69001ec0406f480c8802031a400920101bd203010183269002cc04067480006020cda4000301065d200018083269) (L 0xc14072d000000d07ee400000028ff200000d0119a000001a15dc800000d066e4000001851f2000002c29b900000b214dc80000080a6e400000285372000681004b201834a6021d0001a024b6e4060d0380874000003499ba) Z Z Z Z Z Z) (N (L 0x200806fc80000081c7e4060802019f200040100cf90000c10387c8005008033e400082a81bd200018600c79000006206f4800102d037a400083481bd200028100df9000000a38fc80c0a04033e4000502019f2000181470f9) (L 0xc0e1b3d0000607011e8002803808f400018e8047a000000480fc80ca807011c8000326008f400000092ff900000064c3d00000004bfe4060b0103cf200698081ef9001d8040ff8800060207de400030103df200018081e79) Z Z Z Z Z Z) (N (L 0x385a01d4800003200ee4000e2580772000050803b9000382401d48001c0200ea400032b00572000032403b90000cac0158801925600ec4060e0100572005400803b90b8380401d4801540200ee401280100772210700803a9) (L 0xc22643c8000000463e8000001990f2000004cc8f9000245e04390010e11321e4000017810f400002305e7a000010e643c8007e13321e4000903810e400018441e79000002e5a3d0002e09021c8000001ae0f4000000237f9) Z Z Z Z Z Z) (N (L 0x18f8040154801ce0200ea406170100472003000803b9000080319dc84c480200ac40043010057207120080339001ec0401dc80c8802008e400920100772000100771b901808022c5c84c0401162e4da02008b172003680802b9) (L 0xc0a651d0000005406e400030283c72000b814087a000000aa1fc8000a2d50fa4000002afff200029a17fe9000000abff48000a0808668000504013340302820209a0181410044d0000a0802268002802821340002820ab9a) Z Z Z Z Z Z) (N (L 0xa066015c80c2e33008e400035380572000000ce4b900000e552dc800420400ae400032e80472000192c02b90012c022cdc800084700ae400002d00772000481003b1000240266dc800065a00ae400092d00572000016802b9) (L 0x181c3a063c800061d0c9e4004504019f200228140cf9028203a06cc80000450d3e400033f819d200020740ce10181c3a063480c3a060c9a40a080e81b1203048740ce10000c5606748000e2b037a4000015867d200040ac0de9) Z Z Z Z Z Z) (N (L 0x1a2adc800000a1576400004e005f203058d40239004d80401d48001c1e00ea4220e0100742000003809f90000c1c047c800000e023e400003d038f200000a01cf9000001c55f48000617071e4000007143f200000385be9) (L 0x181c04011d00004c000ee400360100754009380803b90000c14014d000640200ea800d8010077200010c03fd90000c56015c8000e2b00ee4002b008b37200158043fb9000885601dc8001c2b00ea40004008596400000c1efd9) Z Z Z Z Z Z) (L 0x2c2401d4800101200ea40005090075200002a425e90188412016c82c420900e64000005007b2000f0043fb900078021fd4800223200ee400220f00772001107803a9000100401f880db40200ae4061001005d2030200802f1) (L 0xc9a012c800101000ee400080200772030404002b90182008015c800100400ae400280400572000415403b90000c30011c800003100ee406170400472000414003b9000205a01dc800102d00ea400031d80572001d84c02b9)))
def p13d5:=d7 E 8 1257 54 (N (N (N (L 0x622c1e40000101600871000000058021e400000043cb079000000020023c4000000001d9f9000000a3b10664000000084c4f9000004220023c400000000d3cf90000000054f76400000016840f1000000009313c400001001004e1000000658011a400006a1600469) (L 0x10100666400000401019990000c10100626400030401018990000010040626400001402018990000010550666400000186018190000000310666400030b8201819000001050066640000040b4199900000102d066240000018ec1899000007613062640000230ec1999) Z Z Z Z Z Z) (N (L 0xc1407031640000018283279000006808036640000068100cb10000c1a53030e40000018343239000001a530cce400001a1840d990000008020d3c400030b8083469000000602211e40005148083589000000a0d0d66400001a0343599000000a023a66400000182834d9) (L 0x14102b036240045040741891000000010243e400000006c90f9000000e041b9e400000e01c205a00000060b240e40000038109079000001604240e400001301c367a0000038070d9680000038111e79000000004401e400000002df079000000e5c021c800000182d0a79) Z Z Z Z Z Z) (L 0xcde0200aa400003780802a901838080200a84000e0200802a1001e81c02008a4064407008022900003140200ea40000a100803a1000019a0200ea4000a550080389018281c0200a24000a540080389000299a0200e2400ba05038058900028440e01624001c020042cb1) (L 0xcfc0200aa400009d00803a90001c080200cc400070200802b10181c2002008a406070200802310001c0802008e400070200802310000c0e1b008e4060701004cc390000c0e02008e400280380802390000c7402008e406540380802310000c9802008e40000019300239) (L 0x34076e40000028281d9900000680a0766400000701005e10000c1c040138400000701004e100000f40e011a400032203804690000c1a0e012a40000018341ca900000680e016a400050503805890000c140e013240034050380589000001a0a07624000006838ada1) (L 0x440e04008c40003088e8023900000012900ee400000ba2802390005c2204008c4000001c0402390000022cf00ec4000308934021900001141e00aa400110f01002a10000c7e1e008a400871f8780229000003c0400ac40003038780239000006c1e00ea4000001a0c0299) (L 0xd506e400000682808920003408020a2c400032980828390000008020a2c4000303808283900000004c0a6e40000019102839000006c020a6a400000045029b900000060a0a26400001900829a900000009f0a6e400030700828a90000150020a6a400005500829a9) (L 0x80207bc40003080081e690000c0802079c40000020081e79000000802079c400000186c1e79000005002079e40000018081e7900000064e011e400000193804690000c040f689c4000001af0047900000080239b840000300100472000000602619e40000038100472)) (N (N (L 0xc0e02031a400000180832690001410020362400000007041f100000061c103c400000e08008f1000000607311e400000001cc4790000c0e20021c4000003880087100000063a101e4000000001d7f9000000017311e400000000dd479000000000313e40000000021ef9) (L 0xc2e050a8640000029402b99000000a2d0ae640000028b42b89000000a680ae640000029a02b89000001068066640000041a01989000002004063e400000206c18f9000007a04063e400030384018590000c0e04061640000038101859000000665060e400000b8101879) Z Z Z Z Z Z) (N (L 0xa3be40000001dc08f1000000077a3bc40007020080c710000c7402031a40000019300c790005c0802031840003300080c690000008020c9c400051d8080d89000000a6e036640021020080ce10000cba02031a4000310808326900014fa02036240000050100cf1) (L 0x6200ae400001001002b100100040600e8400000201846e1000008a050aa64000022820189900020041d066440000228c802b90001c081d031c40045028200c9900000087f033840007020740c61000103a060c9840000020ac0ce10000c0e2b031a40000018ac3269) Z Z Z Z Z Z) (L 0x18900ae4001707010023900000085600ac400002b45802b100000de0200ae4000e0200802b10185c1c02008a400001b00803a900000640200ea400000033403b90000014aa00e64000005334039900001740a076640000050881d9900000de0200ea4000e0200803a1) (L 0x88081b00ae400221e81002b9000014a04008e40000005e402b90005c4404008e4000001cb8023900000380200ec400003f00803a9001f0080200ac400100200802a10000c380200ac4001c0200802b1002ec080200ac4001001004cca9000100401332c400000d804ccb9) (L 0x60d152e4000005a700239000000026076e40000018981cb9000004c0e022e400003d039dc79000002e0e021e400000048c1db900000220e022c4000001a7424c9000000125076e4000007078ada1000001c04013c400030b838046900000060d072e40005108380589) (L 0x1ca0400ac400005a0100239000a40e04008e400000225002b10000c0e94008e40011058100231000003c0400bc40003058780239000003c0400b84000305878022900044380400ac400000029002b9000447e04008c400001f810023900001483f008e40611038100231) (L 0x340ae6400000001028f100000060b0a0e4000d2981004320000c1a024b0e400000693805a900000000d5e6e4000d03810043200000060d260e80000000292fd90000c14020796400000513805c900000880d020c8000006a3405a900000680260e640000308094799) (L 0x802243c40003038086e690001c20040118800030e01c0452000980e04011c8001c038100452000007404011c80000018090079000011807011c800002601004720000006024b9e400000013008720000000034b9e4000b020081e710000cec02079c40000020081f71)) (N (N (L 0xc1a020d2a400000680885a9000d01a020d624000002808e9890000000ec017a400030500834c90000014022172400001a00835c9000001a023a6a4000001a7804e9000000a9e017240000039880c790001c4004031c400000018832790000040040c9c40000020080ce1) (L 0x56e668000001814ea99000000a133aa64000023014eb99000000a085ee640005041a57b89000000a085ee240000029a42b99000000a690ae240000028402b99000000a040ae640003028402a990000c0a040aa640000028102a990000050050aa640000029542b99) Z Z Z Z Z Z) (N (L 0xc0e12031a4000001848326900014101203624000002018847900000001c0d76400000187034d90000038040d36400000000334f9000002e040d1e400000037835d9000000604211e400000001084790000000df0d76400000481034d10000006120d32400004404834c9) (L 0x1404060ae240008010181989000001a0403288000000080a2f1000000002aefa4000b02018023900010040600b84060b010180229000000002787a40000200080de10001c0806008e4000002064023900010040600a8406070101802290000c0419008a40000013c003a9) Z Z Z Z Z Z) (L 0xc0e2a010e400001b0a805a9000000644150e40000190a805a900000060a152640000648a805b100000142a2b64400000185c5439000000e9c008e4000020a7002390001c0801510e4000001cc0023900000df1600ae400003781002b900000f46f008e4007a073b80239) (L 0x1c08010f8640017020043e390000001a200ee40000004f403b9000027a2d00ea400006684803a900000640400ae400001915403a900000642d00ea400001904803a900000654e00ea400000068402b900001580400ac400008404002b900088200400ae4001c110100299) (L 0x19042202008c4000d0200802b10000ca602008e400000681002b10182c1202008c4000a0200802d10182c140200864000041028039900000140400b6400000501002d10000c160a0086400111900803a100000082a013c40003058a80439000000082156e40000001b855b9) (L 0x5c1004008e400001d81002b900000503b00ae400000037003b9000009e0400ac400050801002b9000005c0400ae400050206c02b9000147a0400ae40605038400219018140e040086400050381002190000c0a3a0086400170281002390000c2e8b0086400000061802b9) (L 0xc2202079c40005048082b910002410020664400003501004720000006024b1e4000a0381004520000c1a02078e400000400947990000068020ae64000002809839900000c2020666400000200828f10000c16020a0e400000501c085200000060d078e40000000214799) (L 0x6274332400008e09d0cc90000c42090796400000000c28b900000220424ac400030881c923900000063a119e400031481c46390000000d2383a4000001a68e06900001a49a381a40000001c008e9000000002247c4000002009eaf10000008021bb8400000180890f1)) (N (N (L 0x34080203284060d298080c29018340e02030a40000069300da90000c1a020c8a40034308080d890001004060d38400030101884690001404063a62400000200835e10000c08020d38400000200834e10000c88020d1a400000180884690000000eb017a40005068083589) (L 0x1410040da680005040f4089a0000c0a1808068000302860081a000000a1802068000001814621a00000000548e6400000181472190005c0a0802068000002821439900014102d50e240000028217f990001410685fe240000028217f89000000a3b02268000014014769a) Z Z Z Z Z Z) (N (L 0xa00a08032640005041540d890000c0a18030640000028c40d8900014102d036240000028228d99000141068036240005041a40d8900000ba04031e40000108103279000440e04031c40009038100c7100000005a0c9e40000048103271000002404033840003058480c69) (L 0x80f008e400030103c02390001c0830008640009020c0029100010043000ac40607010c0021900002700200ea40000020c02cd100100043000e440000039440c79000000806079e40000001443279000000451033840007020080c620000c0406079a40000020083262) Z Z Z Z Z Z) (L 0x24640200e84000a190080389000c9580200e84000001a7c02b9000000e9f00e6400220200803b101888200200aa406220200802b100088080200ac400031106c02b90000d4a02008e400002000803b100010540200ac400008980802b900000082a012c400001544c04b9) (L 0x240400a84000303848022900003201200ea4000001aa424a90000152122b6840000020055cb100084120400a4400000182802990000000ce00ee40010020043eb90000006ce00ae400040d8043eb9000f408010fae400006701002b90181c20010f8640607020043e19) (L 0xc101b00ae400030c008023900000005e00ee400050200803b101814200200aa406050200802b100014080200ac400030286c02b9018140e020086400570200802a1000a4080200ac400035a0080239018441602008c400004500802b1018440e02008c400111b00803a1) (L 0x700e040096400070206c02790001c7a04009e400001d0100279000016c04008e4000005a4c0239000001604008e4000026810025900020200400ae4001c04010029900020081b00ae400081e81002b90000c3010008e400030c0100239000003004008e40000018c40239) (L 0x100206664000801031f79100001b202066c4000004280059900000000850664000002008c6e1000000602569a40000018091cc900000ba04011c80000018098c79000000a027a66400003e8081999000000029506e400000200892f100000000257bc40003048081e71) (L 0x61262aa400000f0104ee10000c161e139a40003038784e6900000061e5f1a40005040784f8900000068313b240000018790cc900002381e433240000000104ee100000060b139a400000181c4e690000006275f1a40000028204f890000006d00d32400004434034c9)) (N (N (L 0x282026020322400050c0080d89338141002036040a4f040080d8100014dc020362400002d0080ce1018440e02031840609038080c610000c12020c9840a09040080d81000280802033840003350080c69018280e02031240003050083269000d01002036240005308080d89) (L 0x2e0dbe80000028111ef90000c0a071b964000503840085a000005c0702168000503810365a000140e3d02168000002994083a000000605400e40003028401e390000c0a04078e40000028101e39000000a081be640003028206e9900014101002268000017020089a) Z Z Z Z Z Z) (N (L 0xc3004031e400000c0100c790000006181c1e40000018c40c690000006051e3e40000170100cf9000000a3c023e400000281070f9018140e04031640005038100c590000c0a071c1640005040100d99000000a081c6640605040100c99000141004032640003028207099) (L 0xc04c0008e400000156803a900000140400a4800000156403a900002720200ea40000020ac02b10000c0e2b008e400001b0ac03a900000642b00ea40000010c1efd1000240801128c40004010044a310000c14011286400003881002390000ce202008a40004008584a31) Z Z Z Z Z Z) (L 0xc2e0a00864000a09890029100000860a00a6400003682802990000c820a0086400030504802890000015a500e440004010043fb10184004010faa40604010043eb10001004010fac400030d8043eb90181c04010f8640000050c803990000c640200aa400320980802a9) (L 0x1182f008e40009038100231000002e5a008e400170481002310000006b8008e400000481002b100000019100ee40041048100231000000704008e400002d04802a900024240400a840003178480229002605e12008a400000901002b10000c0e12008e400001b04803a9) (L 0xd6c02008e400000200802f10584c4802008c4004305808023900358260200ac400440200802710000e0402008e400004980802f1001b41602008e400410200802710000c1602008e4000326808025900020080200ec406080800802a901820080200ac400080200802b1) (L 0x4c1b00ae400000e06c02f90002c2004008e4000b0e01002390002c081b008e4000b1e81002390000016bb020e4000032810023900001480b008e400760581002310000c165b008e400030596c02290002d6e5b00e2400003b01002b10001c2004009e40026038100239) (L 0xb4c016640067040081991000000802067c400030800818e90000c0802063c400000200818f100000061b063e400030380818590000c10020666400030400818990002026020626400000c008199900000760206664004f04008199100000dc02066640000001b81999) (L 0x61e079e40000028482b99000001012066640000002d408b200000000362ae40000000104ef100000060b139e400000181c4e79000000a0813e640000058480862000000612079a4000003848086200000061e079a40000028482b890000010120662400005a84808a2)) (N (N (L 0x6ea011a40008020080de10000010021c7a40608020080ce10002008020338400030400870e90000c3002031a40000001780de90001408020378400000280871e9018140802033840005020080ce10000c0a021c3a40605038080c49018141002036240605040080c89) (L 0x631021e80000000c4087a000000003489e400000184072790000006041c9e40000000107279000000000b27e4000000010eaf90000000283abe40000080102af9000004c040aae400000206c2af9000007a040abe400000b8102a79000000a041bbe400000001102f9) Z Z Z Z Z Z) (N (L 0x7404031e400004601c0c79001500e04031c40003039700c6900000c004031e40000038100c7900000061c0c9e400000e01032790000000040c9e400000043c32790000156040c9c40000002ac08f10000006081e3e40026040100cb900000103c023e400000401070f9) (L 0x614128e40000388100462000001651008e400000894402b100000045100bc4000b02008023200000082b00bc40003058ac0239000440801128c40004010044a7100001b20200ec400000394402390000008c0008e40000020c046d100000045100ac40007020080232) Z Z Z Z Z Z) (L 0x28080200ac40003350080239018280e020086400000501002b10000c140700864000a02008029101828d402008640003220280219000286c0200e2400000501003910000c141000a24000305010029100000140400a64000005010029100000500a00a640003051a80219) (L 0xe04008e400001b24c02b9000006c0400ae40000005f00399000009a04008e400002681002190000e564d008640000004dc02b9000014e0400ac40000001c808b900000ba04008e400000212c02b1000240801332c400000023002b9000245e04008c40000178100239) (L 0x2c080200ac4060b0800802290182c0802008c4000b0200802390002c0802008c400030586c0239000a01602008e40003328080239019d81602008c40003410080239000000682008e406070800802690181c0802009c400070200802710000c0e1b009e40017020080271) (L 0x1700a2e40000000d829b90000006ff0a0e400000042829990000001710a2e40000005d029390000000320a6e400000183828b90000000a80a6e40000002a829b90000000e4076e400000015829b100000009c079e40000000032cf900002440400ac400001304002b9) (L 0x14100401248000302820369a0000c0a1801068000000014bd9a000000a021ce64000002808eb99000000a0279664000000015e599000149e020ae440003028082b990000c0a020aa640005098082a990019c0a020ae44000002a340599000000a8d01624000501055e391) (L 0x4321e4000000290c879000002204079c40000002e008720000000038d9e40000000795ee900000061e321a40000178480862000010e1e321a40000002284ee900000220413b840000018fc4e69000010e3f139a40000058480872000000612079e40000038480872)) (N (N (L 0x19500e02031840003260080c690384c4802031840043038080c69001ec2602033840044020080c610000d2402031a400040101832610000008020cd8400000200832e10000c08020c98400000200832690000008020c98400001400832690004c48020c9840000218083269) (L 0x7a04079e4000001938087900000004e021e400000203da271000000004619e40000000101e790000010041bbe400000401090b9000004c080dae80000040111ef90000006181b9e400000c040087a000004c18020e800000c010367a00000303d021e800000000db67a) Z Z Z Z Z Z) (N (L 0xc804010b68400032000802b100102880200e84002120008039100028800200e4400006480803b100000145600e4400000200634b100000001c1e3e400000051408f10000c38070316400000181c7879000980e04031e4001c038100c59000000e3c021e40000038107079) (L 0x3808a272000000802079c8000000034a2b20000000040a2c8000003810567200000062b079e40000028ac2b9900000102b066640000068104a32) Z Z Z Z Z Z) (L 0xd8260200aa400410200802310000c9a02008e4000326808021900000010500e6400330200802a1000000672012a400003900aa5a100084080200ac400032e808023900000b40200ac40609038080231000246c0200e84064104808023100002080200ec40003010055cb1) (L 0x1c081b008e400071e81002390001c2001330e4000702004cc390000c0e7e008e400001d0100239000011807008e400540381002310000c0e5c008e4000303970022900000a80400ac4000001e0802390000cbe10008e400032f810023900000be04008e40000300100239) (L 0xc1612008e400000901002e10000c1612008a4060b10824021900000013e00ee400009f07803a900000641e00ea400001300803b100368080200ac400100200802e10000c4c0200ac400260200802b100070080200bc400005d81004f10002c0802009c4000b020080331) (L 0x6151e6400000504808c200000060d13aa400000681028b10000006530a0e400000187828a90000000040a6c400000184028a90000006040a2c400000001028b90000000040a2c40000000a028b90000006070a0e400000185c28390000026240a2c400000010c28b9) (L 0xc20020aba40003020082af10000008020abc400000186c2af9000000a020ae640003028086ee90001420040138800001701004f2018140e10011280605038100452000140e040114800030281c365a0000c0a02078e40005040100592018141010012280605040100492) (L 0x1604259c800000192c1e79000000e04249e400000281092b90000c0a072486400000044408f1000001204243c400110e01c0852000000003701e8000000002c7f9000000609401e40003048101e71000001204079c4000000001f0f9000002204321c40000000fdf079)) (N (N (L 0xa217640000000d035d900000000d3a6e400000e0080de1001f008020338400030e0080ce10007008020338400001e01004e10000008021c3840007020080d610001c0802033840607020080c610001c0802031a40007020080c610000c0e021c1a40028038080c69) (L 0xe5c0218800039081cb82a000000e5cb6ea400030596d0a690000016b742f2400000182d0a690000000a4079e400003b0101e7100000065b079e400000196c1e69000016e5b07f240000080101e79000000626078e40000130101e39000003804079e400000206c1e79) Z Z Z Z Z Z) (L 0x181c08010b0c40007020042c310000c74010b0e4000001c2402390005c08010b0c40000020042cb10010408010b0c40003268042c19003f808010b0c400002001002b100100260200ac40607010042c3100002120200ec40036010042da100002860200e8400c9050080391) (L 0xcbe02008e400009d80803a9000f8080200a8400170200802310000cc002008e400000200802b10384c4802008c40043038080239001ec260200ac400440200802310000d2402008e400040100458b10024c0401162c400004980802b1001b46c0200aa400031b00802a9) (L 0x2c08010b0c4000001c90023900000220400ac4060b010042c3100002640200ec4000520008039100001ba0400ac400000e04002b9000000801622e400000e06c02b9000020e1000ae400003f04002a900000fc0400ae400070801002390000c380700864001c038100219) (L 0x3c0400a840003038780229000030e1e00ea400034187802890002c4204008e4000510810029900000084b00bc400030592c02390000c224b00ac400260481002b10182c1204008c4000b0481002310000cca09008e400000038003b90000c129400ac400000901002f1) (L 0x1c80e016a40000c200829b100000062a0a2e400000045429b9000001a100228800000687008b2000001a53020c80000018352c3900000000d276e400000681c083a000001a07020c80000018281e59000002e0d020c800000003408b200000000d46ee40000000d18399) (L 0x4c4802079c40000218081e790000026027d3c400004901004720000006028c1e40003040086ee90002020040138800260401004b20000c3010011a800030c0100472000003004011c8000001860367a0000000032f1e800000000185f90000006021c9e40000020082bf1) (L 0x1069066640000041a41989000000185066640000045401999000000617580e400000000360f9000000003aa9e40000000115a79000000000ca3e40000000111cd9000004204079e40000000118c79000145207020680003028841e19000005204062e400031481c1819)))
def p13d6:=d7 E 7 502 63 (N (N (L 0x1a040106942000000c1a02210a4000000015d802c4800000a0200834c100000060a0110892000000068023a6240000002780802708000007020080c6100000000401064c2000000c38071014400000e01c4004288000000000e8c47900000000001bacf200000000005766640000000013c047880000002c0100461) (L 0x11807010046200001300802008c4000000130080118800065f0800802290000cbe040100462000017c0802008c400000197c36011c8000060020080231000000e04010046200002480802008c4000026810040118800004d02008021100000000382804320000000e4040128400002e810040118800006a020080231) (L 0x1a2373200000001a0413a8400000014c08141880000000f01028a10000000100205142000000038040a2c400000001c08141c80000000381028310000000170205062000000000040a2c40000003fc081418800000001c282819000000000378517200000001c040a2c400000587036011c800000b2d8100231) (L 0x520702030320000000084b079c400000281c08490c800000b04810903100000000001d8cf200000981204078c4000000000091b3880000000f010c86100000003f0209cc200000002404079c4000000078080f388000000000118ab100000000b0209ce200000000e04139c4000000048080f3080000000f0101e61) Z Z Z Z) (N (L 0x52f01b120000000b4020c9840000350100406308001407020080c4100000140401064c2000694c080203084000d038100406108000003069300c29000001a0401064420000010040621184000000070041ae080000030e00834c10000038040106982000000c080221184000000010044230800000001bac0469) (L 0xe1202004420000001521202284000708010021f0c800000303b3802190001c081b0087c3200038f408010f864000003b3808010c800001c1106c029900000080200b11620000000fc1b00aa4000708010040110800061c038080211000700e040100422000001c3601330e40003039f8040114800003a020080231) (L 0x60a27008920000000688d0162400002981004141880000070200828310000000032605072000000088040a0c4000000028081448800000e0200828a10000000041505162000000001130a2e40000000280848688000000068112c3100000000306938720000034380702048000000028080f2c8000000050101e51) (L 0xe1002030b2000001c081b061640000038f4080c2c800000032810183900000101002031320000020081b062640000040f4080c4c80000030c04018190000006180203032000000030040606400000000c620c0c800001704010181900000003b02031320000000503b06264000000001b80ccc8000005108101e19) Z Z Z Z) (N (L 0x380401064c2001302008020328400030c0100406308000018020080c61000000618010e0d20000000065e031a400001701004067080c0a07020080c41000140e04010188200018140e021c1240005040100406c080000050400871890181410040101902000282008020320400030282004384480006050c0080c09) (L 0x140e020098200000003601622e400000e01c20010c80000070200588190000038070d80432000001cfc10008a40000039f808011c80000072e0100231000000e5c0200442000017c2004008e400000e17c08010c800005f0206c023900000be3d020047200000017004008c40000178480801108000007090100231) (L 0x37283320000000003b5066400000001004ad308000000020091cc100000000401318e2000000008024b1c4000006810040f18800000b02008283100000000d0203c62000000016040a0c4000006810049618800000306938042900000000306af07200000001a4c020c800000000c14972c800000a020081e51) (L 0xa180206c340000014303d0206800000181462040d0000000028c4081a00000000302a4432000000c0a101c86400000181408390c800000002810721900000000002d933200000000a043aa640000000a00a754c8000005080102a9900000002e02055320000014081b0aa640000028f408154c8000017028102a19) Z Z Z Z) (N (L 0x1a53020186200000001a040c8c400000001004423880000000501034d100000000305108b2000000000343a664000000070780270800061c038080c41000980e0401018c2000e01c0802031040000038f0080230800000702008706100001180701018c2000013008020318400004901004063080000030e0083261) (L 0x68205004320000098140400a4400000582808010c800000b050100211000001604150086200000000682150e4000000034082a5880000003d0981c3900000009d090118200000001a0e022c40000000981c02d080000031303804a1000004c0e020094200001e81cee0118400000683808025080000000683808a1) (L 0xc0a100105512000181408020aa4400000281004154880000030286c2a9900000200401031c2000181c200206124000303810040c2880000070200818510000006070d830b20000020080206644000304040040c4480006080200818910000010040103122000000c101b06264000001860040c0c8000000001781999) (L 0xa07020dcb200000000e04409640000000b80e1b2d0000005038111e59000000005022007200000142004078e40000000b8080f1c80000050206c1e39000000a3d0203c72000001410041ba6400000002008814c800000017020369a000000a080223d32000000c0a181b86400000286020040d000000017060081a) Z Z Z Z) (N (L 0xa08020e132000181430040306400000286008060c80000030286070190000006051881812000002c24040318400000384808063080000000901032610000000030e108b20000000380421164000000048081a60800003a020080c6100000c00401018c2000017408020318400000501c0806288000000050103271) (L 0x2020040100542000e020080200a4400030c04004011480006180200802310000030040100462000000c301b008e400000000cbc011c8000a100200802a1000005c040100562030281c2002008240605038100401088000a070200802110000c0a070d8043200002d00802008c4000029810040118800160a020080211) (L 0x5c0702008a400018142002078a4000302810040f188000005020081e310000006050d83c72000181410021ba24000504040080241000002e0401004920000c0a1808008140001814300401048000002860080209000000302860361a0000000030297834000000000056166400000181404390c8000005020082b91) (L 0x18021207200000004c180d8e8000000001c4043d00000000c0111e7900000000001d94f2000000000db021e800000009862041d0000000188f4086a00000000302244f200000000004489e400000004008393c80000001301072390000000040d8e4f200000007a041c9e400000009836155c80000000006d02f9) Z Z Z Z) (N (L 0x26040f172000000006181e1e400001306008061c80000000c0f00879000000018020e0f2000000c6204031a40000000c40806348000000018c47069000000000170f1f2000000c0a071e16400001701c08062c8000005038f00859000000a07020e0b2000000c0a081e26400001702008064c8000005040f00899) (L 0x161202004420005840080200884000b0e010040118800000b5d810043100000ca04010046200002901602008c400004101004011880000004101002310001c200401004c2001301c0802008c4001c0381004012880000b60200802310000204040100462000002d2602008c4000005810040118800004d020080251) (L 0x10040112162000000c30021b9a400000c04008023100000260c01004320000000002f010e400000000003611e40000018400439348000003020087271000000004010e4e20000000061b1c9e40000080100415708000026020082ab1000000a04010ddc20000000080240bc400030281c0437248000a07080100442) (L 0xb0d9207200000001604429c400000181cb96d14800000b2d8110a6100000060b5ba1492000000016044298400000016c080f3880000002d8101e610000006b72d83c9200000004c10078e4000000098360f1c80000000e06c1e79000000003131387200000004c4e020e400000002036485c80000000c0106e79) Z Z Z Z) (N (L 0x6074f804320011040080200a84001c1101004014880000a5020080231000000e0415008620000000140415244000037c58040150800006f0200802a100000f46f0100452003d039dc0200884000a070100401408003807020042c11000009a04008582200000004c071e1e40000000700e3c2c80000072e0100c61) (L 0x140e3d02004320000014740400864000003811280118800000b0f010023100000161e020044200088700e040084400000000e52011c8000000808100231000007e1e0200442000001c3c04008c400000020c08014880000070f010022100001061e0200502000002c084b008c400000000dc0011c800000b090100231) (L 0xb013e0e2000000008024b9c40000000000897388000000520081e710000020040103cc2000000c4c02078c4000013010040f18800001c020081e7100000004e02008e2000000c9c04011840000001380802308000000022f004710000000040130ce200000000802079c40000000100518388000008020086ee1) (L 0xe041580462000002808011284400003881004011080000040103c02310001c08021800422000001c0451031840000020080c0f30800000001144326100000000d288194200058100406008840007020080c01108000004010640221000000e0415818c20000000082b0c98400000002c20481c80000000386c9079) Z Z Z Z) (N (L 0x280e04010042200000280e0400844000a35010040108800004405010021100000141002005020000028d4040084400000b828080108800000005010029100000820a02004220000028240400a04001002008021f5080c0e10010043e090181c08020087c22000381004010f84400030386c021f0c80000000227c02b1) (L 0x165b0200442000182d6e5b0082400001301c36011c800001c0386c02590000038080d8053200000602004008e400000e06008010c80000180206c023900000303d0200472000000006db008e40000018c408011c800000018810023900000002e0d80572000281c20040086400001701c08010c8000a070206c0219) (L 0x120231542000002c3c041398400000387808273080000000f0117c610000000830209d8200000003c044330400000002c0827308000000038104e6100000000413af8c2000000008d00d3040000000104e86608000007020086e6100000060b0112062000001c0802241c40000058100448188000000020090071) (L 0x10560f388000000020504a310000016022880462000002c082b008c4000003808a201188000004013000231) Z Z Z Z))
def p13d7:=d7 E 6 119 63 (N (L 0x605188e012000000014042114400000e01c7802208004c18020080c2100000005e02018c2001701c080203104002e0401004064080c0a18020080c010001430040101802000181430021c024000001814bc0604800000d260100c2100000061c01108820000070080221104000006810044210800000a020088441) (L 0x70be04010042200000020a04008440e1002008021f0080000070227c02110000000260c0f072000000006311e1a40000130c40806148000000188f0086900000002e038f0b200000005c081e264000001814303c0c800002e0c0100c19000000a181e01032000001430041c0640003028c40806048000005188100c09) (L 0xdb020047200000c43804008640000188f4080114800002e0386c02190006020040100442000e0600802008440000001780801188140e10020080201000b80e040100422000020814040084400003d0981c021080000070d805881900000385f0d8043200038100401620440000039f8360114800be10020080221) (L 0xc300401030220000060080206044000001860360c0c8000000019781819000001a4e020084200000001a045e0c4000000028089728800000a27010044100000004c020506200000001a4e020c40000058280848088000026050101e110000038070205022000000214040a04400000e06036010c8000000710100239) (L 0x141004010dd020000020080240a440003028600437048000a18080100402000005c18020082400000000a5e0204800000000c0ac20c80006050800872090000c0a04010e422000001408021c84400000181436390c8000a10020082a81000005c0401055220003840080206104000808010040c408000618080081809) (L 0x2e0d85532000006020040606400000c010360c0c80000181e81018190000006310203032000000c4c4e010840000131380802108000018020086e61000003004011206200000000004611c40000080100439308000026020087231000140e04010dc82000001c080240944000508010040f10800002e020081e31) (L 0x70da04b200000005c1b078e400000002036814c80000050c0106e19000000018022043200000005c180d868000000015c4040d00000050c0111e1900000002e18810340000014623d0202800000181408910c8000000028112219000000a10020e43200000005c041c86400000281036390c80000051e8107219) (L 0x301b240e400000000009623c800000000012ca79000000031021207200000006204479a400000009808911c80000001306c7239))
def p13d8:=d7 E 5 20 54 (N (L 0x5c1b1c86400007101018190286008021b8040018020090211000000a04610440a10020087201000b808021c844301002008180100000bc04060440000130c47829000005c181e0640003028c47809000b86204030240005188f008091706008020300400052f0100c01) (L 0x301b40864000002812c419000146204478240000170112219) Z Z Z Z Z Z)
def p13d9:=d7 E 4 1 36 (L 0x170c47809)
namespace Cp13d9
def R:=m3f B p13d9 (fun _=>none) 0 8
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d9 i n:=f2f jc ok
theorem a0:R 0 1 0=true:=by decide +kernel
theorem safe:∀ i t,p13d9 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp13d9
namespace Cp13d8
def R:=m3f B p13d8 p13d9 1 8
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d8 i n:=f2f Cp13d9.safe ok
theorem a0:R 0 16 0x700e00700e00=true:=by decide +kernel
theorem a1:R 16 4 0=true:=by decide +kernel
theorem safe:∀ i t,p13d8 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (s a1))
end Cp13d8
namespace Cp13d7
def R:=m3f B p13d7 p13d8 20 8
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d7 i n:=f2f Cp13d8.safe ok
theorem a0:R 0 16 0x170000e0005c005c000170001c00000e000000000000=true:=by decide +kernel
theorem a1:R 16 16 0xae19c08e0dc338270ce1bc2b82b811c0dc05c160ae15c138034f011c06e0027=true:=by decide +kernel
theorem a2:R 32 16 0=true:=by decide +kernel
theorem a3:R 48 16 0x87001dc0000ee0000000000000000000000000=true:=by decide +kernel
theorem a4:R 64 16 0x1ae00c70d70021c538d70180c18e25c0b80c0600770b70072a702dc00a7014e012e0000010e0870438=true:=by decide +kernel
theorem a5:R 80 16 0x4b710e0e711b896e0000035c0016e0029c012e01ae031c00=true:=by decide +kernel
theorem a6:R 96 16 0x26e26e06b88dc063937026e3dc162301839c9382c460322e11b90706e2345e8dcf645c468bc08383d80a7004b8f703dc0=true:=by decide +kernel
theorem a7:R 112 7 0x49c5f7045c838f7=true:=by decide +kernel
theorem safe:∀ i t,p13d7 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp13d7
namespace Cp13d6
def R:=m3f B p13d6 p13d7 119 9
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d6 i n:=f2f Cp13d7.safe ok
theorem a0:R 0 16 0x17020002e00000000070400003800001000000040010080000000000000000000000402000=true:=by decide +kernel
theorem a1:R 16 16 0x570000000080000800080000e00010000e000003c20004008e00b80023800000f0002e00000b60000000006e00004e0000006e00002e0027001c100000=true:=by decide +kernel
theorem a2:R 32 16 0x2700c704b8010e000770c700cf0016e000ce002dc00ae0015e14e025c0010e00a7001dc404000ce000010e0003b8025c040019c010e07705819c1002b80=true:=by decide +kernel
theorem a3:R 48 16 0x1de00000ef00000000e700000738000001ce000001ae000000037029c0638014e19e10c00013806b8001ae100000200010008e040000002000000dc=true:=by decide +kernel
theorem a4:R 64 16 0x49c002c24e08b821c16055c0a38041c001dc0b3d800c4dc127007b80338098f08b88381ee0000001100000010100010080000370001380008000400800000040001000000039c000000e70=true:=by decide +kernel
theorem a5:R 80 16 0xdb8b382ae34e14719706382c36e26e36e37e30e049c00b08b81a7020e1970067c0c3807b80bf8bb859c157051c029c16177177137012700157051c025c161671370b38=true:=by decide +kernel
theorem a6:R 96 16 0x38e10000000000000000000000000000000000000000000000005dc36e1771bf0000d70000040=true:=by decide +kernel
theorem a7:R 112 16 0x1d70075c03ae002000071c01c70000=true:=by decide +kernel
theorem a8:R 128 16 0x1002070081c0003ee00000000000000000000000000f380400003ce08002000000000000000=true:=by decide +kernel
theorem a9:R 144 16 0x84000000eb800000000089c042e0c2f00075c040e0000000227007dc0042e085d16000=true:=by decide +kernel
theorem a10:R 160 16 0x48e0000001139238091c046e000085c085c00000000004040e0007dc8dc08dc0000000002000000000=true:=by decide +kernel
theorem a11:R 176 16 0x99c000000000000001000000000000000000000002572000000000000000080000000012b80000000000000=true:=by decide +kernel
theorem a12:R 192 16 0x56e0153856e056e02a7000a5c00014b80014380277028700a1c013b800801160000000000004ce000=true:=by decide +kernel
theorem a13:R 208 16 0x801056e00003000153800600000000000002670000001002872b7012c0604ee110e13b95382580600000000000000000000000080=true:=by decide +kernel
theorem a14:R 224 16 0x20000400800003ac0000000000000000101000000000000200000000000400020000=true:=by decide +kernel
theorem a15:R 240 16 0x8010100b1e21c16398b896018c5c2f72b70173815398b862e3070b5c05ee017b80173816b82c7050e0009dcb1c2c70=true:=by decide +kernel
theorem a16:R 256 16 0x4000000000000000000000000066e0000000033700000000000000000c9c000008064e00000000000000062e01800000=true:=by decide +kernel
theorem a17:R 272 16 0x1c3800000004000006ee000ddc00000000000001000100000000000000357000000000000d9c01b380003371af8d3c4300c000001a382000=true:=by decide +kernel
theorem a18:R 288 16 0x4020000400000004000010002076e01d38000800000003670000000002076e01d381db8001d3800001bb8e7c4de04746b83970000401c380=true:=by decide +kernel
theorem a19:R 304 16 0x2238088e00021b8004bf842f42720b8084e40704273f701f38201003d70105c80e082e7ee03e7002007ae101cfdc7ce7ae00f1c000f1c00=true:=by decide +kernel
theorem a20:R 320 16 0x4b7149c9dd43c29c06035170145c05070020004f726b8131c0a682e88e9ee0301a5b8534e74370970180d31c03680e90e9ae2b01a6380ecfdd1dc21c060325b8025383e723381dc060300c0d9eba2b82c460304a7001b1e3925c0ae15892e00243a3b919d15c8b010000=true:=by decide +kernel
theorem a21:R 336 16 0x577161c9ae098e02b72bf5575870180d2dc2bb957aa386380c06129c00a5cace29f05ba33c2b38497002ab921c155d1dc0119ca8e02a7800115c111c010dc14fd4dc13dc0a5ea4e4e70537135c04c7109ca1d47d4dc0603=true:=by decide +kernel
theorem a22:R 352 16 0x1cb82000000000005170800eee02004000b4e507001a3bbb82cb8141c3bb8006ce00000169c0005970edc01c39000e9c0100000800004000010b0e4f700=true:=by decide +kernel
theorem a23:R 368 16 0x4010400080040200040200400000001000080402000001040020100010004008002a6eb0e01002004000aee00315dc001ab80c0000010=true:=by decide +kernel
theorem a24:R 384 16 0x3ac000000000000000800200000000004000001000000000000000000000040080002004=true:=by decide +kernel
theorem a25:R 400 16 0x5e7084e2eb82e380002f38417175c171c05e7015de2038f5c2f3816dc07ee7ae010ce001f3975d71c015de0b6f0ce000000000000000000=true:=by decide +kernel
theorem a26:R 416 16 0xd4e6972ebb0b82c460301b3385c76076873d88c073fe46fadbb2b88b88e7619dc333a19cc8e10708e17e17c0caec8e4c38000018dc024388ae018dc0011dd15c00189c119cc2ec0e000000000004470004375f70bee0000=true:=by decide +kernel
theorem a27:R 432 16 0x6c70a6e0d6e005276f70d4e6f72c76ef0588c06d0e000028b800a0edce1b9c0363827b835b80273b6b86a714db5d7dc162301b43806c70004d70064ffa638bcec6e0b6c71180ccee25bb539adcc4e28e0b08c03=true:=by decide +kernel
theorem a28:R 448 16 0xe6e0aeeece1a9cece63ee0e0b1180da5c183bab98782c460368772701d1c261c4ff82f77472ff0588c06ceee6ee2e5de32e23cdb3396b9ecb7dc9c479b65703238e2e1c7c1ec31b8aae062700a8ee0e185dc1ce1e181c17dcdfedee6d7=true:=by decide +kernel
theorem a29:R 464 16 0x1d9c00030000000000080208008000804000000100002004080001037381ddc0dceeee000b4e002cb9d9cd8e161c=true:=by decide +kernel
theorem a30:R 480 16 0x100004000000000010000000010080000000004000000000000000000200201000021d9c03=true:=by decide +kernel
theorem a31:R 496 6 0x1000000000000000000000000000=true:=by decide +kernel
theorem safe:∀ i t,p13d6 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7)))) (A (A (A (s a8) (s a9)) (A (s a10) (s a11))) (A (A (s a12) (s a13)) (A (s a14) (s a15))))) (A (A (A (A (s a16) (s a17)) (A (s a18) (s a19))) (A (A (s a20) (s a21)) (A (s a22) (s a23)))) (A (A (A (s a24) (s a25)) (A (s a26) (s a27))) (A (A (s a28) (s a29)) (A (s a30) (s a31))))))
end Cp13d6
namespace Cp13d5
def R:=m3f B p13d5 p13d6 502 11
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d5 i n:=f2f Cp13d6.safe ok
theorem a0:R 0 16 0x80100000020040001c001002000003800020040000220000000000009c1020000000004e00800000100000b8000002e00008000000000200000002040000000440007002010000003800100410000380010041=true:=by decide +kernel
theorem a1:R 16 16 0x87002040800003b8008020200040800000000019c000002b80000000000000010100472080000000ce00000000570420ef00d00047000006e0000370000400220000000000000100908110000000008800000000=true:=by decide +kernel
theorem a2:R 32 16 0x3dc000e7008801ce002200014e0000000014e006b8001ae00000c7002016e0408016e00080000538000a7008009700000000000005b02000000008021c0004008000002004007700023c021c0001dc0043200b6400=true:=by decide +kernel
theorem a3:R 48 16 0xd380cb8010c02ee0019e028180f7000034e00100bf040032e0010030e01ce0030e0001000017700405f84407382800080538008059c000b60002d80b3801005b0005b00002d800818000100157000020024e0028e00040941170003dc009b8031e03702012e840001100093a08b800039c000b70041c020e004000000=true:=by decide +kernel
theorem a4:R 64 16 0x1038002007dc00000000000000100004003ce0000020000000100000001e70004010400000075c038e001b7008100031c001d7002010080071c0080402dc0006dc00002005b8000100a700004080=true:=by decide +kernel
theorem a5:R 80 16 0x220440095c00247000b5c08dc0002c700089c2e700bbc0000056e042e00b5c16382c15b8103820401538002a700101f704000025700091c000a3c2870046e00027f0277002970002271020009bc2670042e00a1c13b82c13382020704020012b8123800237044e0b042e02070804080=true:=by decide +kernel
theorem a6:R 96 16 0xcdc00000032700030e00100000004021c0004380204080000008031f0317000770010c802d9000062e00408100010c432016f016c5b2016700000000000201002100000804004200061e009780c1c012700000200100000bfc0df82ee823e05ee06dc17f4117000003b80080202001002001dc0000001dc00080202=true:=by decide +kernel
theorem a7:R 112 16 0x1db8100040001d380100e9c0100000055c0010e0400000200000e1c060e000147037f00367005ee0a5c2ef086000009b8072e035f03570001c0080e7c101cb8001a781a380003b80219720203720000000000400020000010000347050e16b800e1c00049c000218000084004ee0b1c0ddc032e43006ce01c72d9019b80c9cb64167045c00d5ca068e04ce15b800000010e00408080=true:=by decide +kernel
theorem a8:R 128 16 0x82e000103b7000101c000000edc0000040e9c00fdc0043007ce0003cf0000000fdc002077e000003e70398077e022282080100000081d3800807ae00001e3800005c2000088801eb801001db8000dc00400000000200e9c000000e9c0004e01e384081db80000ab=true:=by decide +kernel
theorem a9:R 144 16 0x8800000000044000000004400000000000020b80447003d7004088e00400400000000010fc10dc001dc00864016c800043700204020008081e0f9c1ef82020383ef07ae000000020000000000109c04002000213801010080100004000040800082e0040700000001e380=true:=by decide +kernel
theorem a10:R 160 16 0x24b80408040000090e039803980100002040000000b3801000002ae00008ee0028e00046700026e00880000404000040008000000000004770127000100208ce0f5d045c0110000000400022b8020045700201008000002010=true:=by decide +kernel
theorem a11:R 176 16 0x2060000010000b04e7135c131c000025b8002070004b70000000000000100000000000100800000204000000400213808000400200095e0020008800024b80020100000000401e7000020243800400129c125c00121c0086100b6108ae0000253808080400=true:=by decide +kernel
theorem a12:R 192 16 0xb0b6e139c169c16b82c0bce09ae05d700bbe0165c002c702cf6003171c16dc131c0058700adc002c0b4e2cb82c380096e0000002b78ace02938157c5570028b8052e0b0aee153c547015dc50700a7e29b8027b8002c29b82738050e0b02b38155c04d7043002d8004ee059ec0062a3814dc0263880804ce000012b8000008048e00584f709ce008dc160527026b83d800517040c0044e059ec006283813dc098e200402170=true:=by decide +kernel
theorem a13:R 208 16 0x100111c00000001019b841de000c0e0000800607008102000000002043700000001004380800000023b8183800000046702f70000801001dc000004008000001002003b80110000000005e70a4e05d7051702e70585f7171c2838bee2ff802db827b80=true:=by decide +kernel
theorem a14:R 224 16 0x200000000000000000000020000200100000000018bc0617015dc5ff0000072e110000000000b00000047701c3800ce020ace2f380000557005d700ddc16189c557177c0000119c06ce016002b8185c547171c0c4e0185c2003570229b8b6e000080d1c021=true:=by decide +kernel
theorem a15:R 240 16 0x323800000000000000000000020000000000000000000063700000000031b80000820000000000000010000000000001001000000000002000000=true:=by decide +kernel
theorem a16:R 256 16 0x1a1c00000019dc0000069700001a1c000000904400cae080840cee0cce0000000010000000000000400000000010032b800000000020010000201560647000800=true:=by decide +kernel
theorem a17:R 272 16 0x40000000000000000000000000000000002000000080000000000000400000000800100401000004000000000000000=true:=by decide +kernel
theorem a18:R 288 16 0x35b80100800000000400004000001a9c0841200200001000011678000000000000000000000000000000000000000000000000001a5c0000000000d0e00000000000cee00000000199c00=true:=by decide +kernel
theorem a19:R 304 16 0x38380dee08080006f70080000dce0003738000d8e000006d700042de0006c7004040000000000010800000000000d6e0000001a9c0800000000=true:=by decide +kernel
theorem a20:R 320 16 0xf2e08120000000000078701003c382104800100100900000077702a10800001d9c108200ab0400004000007570747001d5c1cdc003938001008007070e2e003a38e6e1c9c71700820001bdc0000200000000=true:=by decide +kernel
theorem a21:R 336 16 0x80703fb8000000000403800808000fee00100400fce0000000100001f9c10420801f5c0007c7000032b8001a9c0fae001004000f8e0890480000000000000000003db8000000001edc0000000000400000003d381e5c07770ece0000078704202400000f4e0821040=true:=by decide +kernel
theorem a22:R 352 16 0x857211c00000777008000215c008100400004238002148370022414837020082000000000004827000082700020100000002000817000000081700202000000000100000000000022000200000000=true:=by decide +kernel
theorem a23:R 368 16 0x8c722dc453912e45880020000000000000040088700003cb804000443802010008770000003c38040000000043b8021dc020100000000867000003e38040004338040200000004000002000000000800400010000=true:=by decide +kernel
theorem a24:R 384 16 0x212ce48b80458000000000000000000080004ab800747008c700012ae00251c0e6e0116e00000000000126e07f71f9c3938120e11ee08e7235c229c0001adc124e01c5c0225c0124e22c48b8021dc020100010ee0100400048380080023dc0000047380010040011ae02400080=true:=by decide +kernel
theorem a25:R 400 16 0x130e0000000001b1c000000000000000000000000000000001160010ee00000000255c0000007b71d5c6e7001000000251c000009370000977001b5c00000004000000000000000100124e00216f04b380=true:=by decide +kernel
theorem a26:R 416 16 0x44ee000039389b7269c000132e0000000000000000000000200000000040000000000000000000000000000000000000000001b9c0000006d7261c=true:=by decide +kernel
theorem a27:R 432 16 0x27dc000ece01279c004fb81008000000002013ce005580ab000000002ac0000040000000001e1c0040000f0e084120000000004eb80eae0000138e00004db8004d380099700000004eb80003a3838b809d700001cdc7170009c7=true:=by decide +kernel
theorem a28:R 448 16 0x200a0727dc000000000000000051380000000000a270080100000000000000200000000000000200001010001000010100142e000000000142e008040000285c0100800140e0000001e1c0020000a07010420000000=true:=by decide +kernel
theorem a29:R 464 16 0x87700000004000000202002008000000000085700000211c10c6e00000280202000000000000000000000000000209c00000000102e000000000f0e000000000000000000020050b8800400000020000558=true:=by decide +kernel
theorem a30:R 480 16 0x55b8136e00a4700009a70146e00000000aa7249c00000249c54b8000154e54b800458048b80000113b848380000000008f7000a8729dc00000000a87020100000a77020100000000000000000000000299c00008c7089700053380000116e44b8000000a570114e291ca3700000000221c00=true:=by decide +kernel
theorem a31:R 496 16 0x100000000000000400000000000000000000015ae0000000ac7000025dcae70000ab70015ce0261c0000002a9c00000458009670152e0011600084b3800ad7275c00a6709570000056b8000004a38002b1c000a57126e156e03238=true:=by decide +kernel
theorem a32:R 512 16 0x200000002d5c00000c0005a3800812080166e0b172c1c015ee400030b2700004cc0000200080058b8010010000b0700008000000000002bdc00080000400000a008000000ab00=true:=by decide +kernel
theorem a33:R 528 16 0x5cb8030008000002000000000000002d5c3ac00002d1c000000b3700000170e00002c9c000000008000102000016fe0080805bb80101560000020000002ac00080016ce0000100044000c05b38108000800040=true:=by decide +kernel
theorem a34:R 544 16 0x880000305c000000402c5c005cb8305c00804000000831c0000080b67160e0000000301c000000802bdc000603800bf700042fdc0010002f5c00000000002f1c00000c0017ce4000000bd72f1c10852040000005db8000002e5c00400bb70002e9c0402e9c000000000080000=true:=by decide +kernel
theorem a35:R 560 16 0x194e019ae6638cb7329c0400c97000325c0040000006438319c00321c315c00062380031dc00400458c3700c67315c623986e4581004000000000001000c270000000309c008080000000000000002010000000000=true:=by decide +kernel
theorem a36:R 576 16 0xd47002010001a2e000000008000000068b80068b8010080000001034dc00000004001a6e00402000d27000000400d270002000d170d070000001000d17002010000d0700020408008400067b8cd70033dccc7000cb700673800000=true:=by decide +kernel
theorem a37:R 592 16 0x80000400000de70335c000030001bce0198e00001800000017ae000065b88db70da706cb9b0e086eb8301cbc70060406e382edc0ca700000c00d170008040006db800800369c000000d9700017ee005d3800361c0202010035dc319ccd702580601aee18ae66380960180311c32dc0359c06ab80960200600001986e653812c0301a8e000000080=true:=by decide +kernel
theorem a38:R 608 16 0xe0705584010000df70000000100080037dc015601000040100004000000400000000000005ab8345c0000000001bce35dc00cf7321c02002580c020000800000b4701ace0063b8000be781dc0b3700dd71aae18ee673812c0181b8e000000000400000020000000000=true:=by decide +kernel
theorem a39:R 624 16 0xe4700071b804b7f001c8e0402000000000038dc108200ab0000713801000000000e270000000000e270000800000000000000000000100809c0e6fb808004010e170156000e170000000000381c000000000080=true:=by decide +kernel
theorem a40:R 640 16 0x1cce7238eb01d4e00010001d2e040003a5c004000000000000743800000000001d0e0100002ac000000000005000400008000081000e7700000000001cee00804000039dc01008001cce00000072b80025bf8000399c082100000000001cae08412004=true:=by decide +kernel
theorem a41:R 656 16 0x80613800003b5c000813c01dae00000000001dae02000007639d6e000000203b1c00000000010001d8e084020000eb7000000010008003adc0100800001d4e0000000000000100073b8000000000000000000000020000000=true:=by decide +kernel
theorem a42:R 672 16 0x79380190e003c5c000063b9e6e0f070f3700ef7000f2711600018ce186e00f27022c000315cc370003c5c0773800311c7839dee00003b9c0000000000000000000000000000000=true:=by decide +kernel
theorem a43:R 688 16 0x1e2e1f2e01d4e02580019aae7e3800c1e0e7c38fd70fc712c0301dee7bb82580c0007738000088fc0400000806a38000000006938000000100d1700000000001a0e0200601f4e00cf701f2e000339cfb70f871f6e00f77000fa70003d9c335c65380fa70003d5c0663994e0003e5c03d1c0032dc7c39eee003d9c03d5cf470000000=true:=by decide +kernel
theorem a44:R 704 16 0x1fae00f370103b80202e7e3879b9f6e2580c7d380000186f38000083e5c004200066eba02e1f0e00202e0030007bb8000300000000220371c000008409e36dc0000000000369c00401cff70000000008038040200001fee00803f9c0003f9c200000000000007939f4e012c0335dc003c5c000207701ace7eb8843c=true:=by decide +kernel
theorem a45:R 720 16 0x4000080000000000020ae05411c200082a08e21021000010000000040040000000000081b810270420080080020000000808008000000000000000001100000000000000000000000080=true:=by decide +kernel
theorem a46:R 736 16 0x100100214010000046ce8ece433c877806010e70220730008086b80000180431c000016ce2c1c0010d70421404000218e0eb082200000000000000042dc00000000216e000000010970010000000210e10770415c214e0409e0b7001067042020000084ba10e00841000010770408008000000008338080419c1082000=true:=by decide +kernel
theorem a47:R 752 16 0x200000008bb88b380108000100200202000000f190b70f7e7f3d17b80449c00078c853915f17de2180600000086b91470f5e1fb90c030011470120a04089b8226e000020000425c5ef911f10c0300c020112700421c5e7910f10c060300222e883808148204000003c641dc3cf886831c000001e320ce1e3c4300c0043dc01040001105043dc=true:=by decide +kernel
theorem a48:R 768 16 0x888000023a75197519f40c0311d7000000402c5c02e5c23ae0040200471c0011a7000232e011870045dc238e01d6011b70011b7000880000234e0890400400020000004000119707584120040000000010000008c380202000002000008=true:=by decide +kernel
theorem a49:R 784 16 0x10000441410f7024ce00000000000001267042140400000411d724ae1f7c0d3806018495c000409238246e248e0000246e000010020244e08e38c0f241e065c0300c12270003646dc90f8bff030e15890b80000012070010023ee088fb800000000078c8d387cf10d063808f38000000479c2f6000200=true:=by decide +kernel
theorem a50:R 800 16 0x200000000000000000040392af183e075c0300c254e00201000020001fdc947929f038e01806129700010248e091b800080000011e70bd800100000010004a1c000000010100250e00402000000003f3926f24fe20b96c030012770120a04089b82002004280=true:=by decide +kernel
theorem a51:R 816 16 0x4000010000000000025ee00000009738000440096b800804963800012d70010040204b1c001004020000040b92bf185e109c0300c256e002020000008000000800000000000000402200000000000009600=true:=by decide +kernel
theorem a52:R 832 16 0x2f6000000009b3809db89d7a74e26ae009db89cfa72e268e009c789c380099b8202000137f4ddc4c9c04e9d397270e9bb84c5c04010004d9c009aba68e4cdd327098b810080000000004c5c0004c1c00000025ce00000000025ee2000010100=true:=by decide +kernel
theorem a53:R 848 16 0x28ae0521c020a64cdc9eb82270180c03511c04c76993a78e0b1180d477519ca2ba88e020286e0ec364c5ca0b82070ac0314370001306c983942703ee158a0b800040000008000004000800000100000000a0388b013f74f9c9eba78e4580804000000000000410e000000021ee00000000479c00000=true:=by decide +kernel
theorem a54:R 864 16 0x555c13f70155704f9c000013d72a8e02a9e00000189e3800008001537151f545c0a538150f541c292e0a69db990e647aa6e030194ff53dc521c29aa4e63b98fe14b80c06a838a3b80da74e633a9dea8b8ac06541c519c0ed397315d4df0a1c060329ee0515c1021387188e533c13b80c060194470369bb986ea5f82c460329cea6b94c752dc8b0100400000329a6cea0384ae0301a92e51dc0263b4d5d3f7529c5603292ea3380763b4d1d3e708dc0603=true:=by decide +kernel
theorem a55:R 880 16 0x4589c00589c0080400000000000008671a7e587c18ba0bf00c2c2e00402000b0395e714a702baea4b8014ccf733fd557581c0603571d48705357dccef551c2e70180d5d728ee01b335ccdf565d5e71580d5d7519c01d998e667ab0e16b80c0628ae571c15cf0056dc196e32fcabb82c70180c03511c06cca732bd5670588c060adb8286e001b192e569c64f82a70ac569c00a138000acbab0e55dd56700c282e0402000140700=true:=by decide +kernel
theorem a56:R 896 16 0x800000080016b7029ce0004b00002d6e029ae16a7000960b33800000445c020014c721697094ba4ee08b438481d1073ece02ceeacae1930591c052dc00096002c4e002010000589c00402000059dc00226e010001a599d595c000491c011f70064c00000164700048dc040220000ee008040000000110e353cb1f843766d9b0b1b800804000000010ee347cb17808700c03=true:=by decide +kernel
theorem a57:R 912 16 0x17175c9c00afb80022ae0180000ba381517579c00000a83abae00800035dc9571bde5afcba38060184007ac4a3973f2d5e0e1c0353dc2b8e1727359cddf5a3c3770180d4f7573c224e0001aae49b971f2d3e0d9c0300c000120e5c3c6df844766d9b0b83801010000008f72dfe36bcb67833700c0489c000239cb778d9f064e82fc030b738010090b800080000246b96df1b1e2da0bf0016d701008000000105b1c000400c02d8e000000000000010=true:=by decide +kernel
theorem a58:R 928 16 0x5d5c000000000000000080403f1e0020ce08410000000000000000001080000008013b0000008001000000000100000400081000000000000000000001002e9e2e8e0000ee581d537107f3c8421af20000205cdc0000=true:=by decide +kernel
theorem a59:R 944 16 0x17f707584110005f9c5f5c0017c70021ce108be017b7097a700017e70100402000beb804020100002f8e039803980100002010000bdb8110398080005e9c008040100000040102f2e2f0e0bbb815dbc2bab800bcb800000001787000000002eee0000000000000000bb3800000000000000=true:=by decide +kernel
theorem a60:R 960 16 0x30ae004020000000400000002000000000833cc238e5f10d3b00611c10822000c1b8c138000000000000c1b800100000609c00002000000000000002037dcc0b8e4f5f7d78f00c00c0b8010080000200004fb8ebf301ebf7af3e018018070020100000000080000000040001000020cf2fee9c7e5efd3b=true:=by decide +kernel
theorem a61:R 976 16 0x800000000001cc001857601c00000010000004a27313e3a3c7b66c00625c01000000400000000000c43802010002000001285cc478e7f30fe01801887004020000000000000061dc040200000030ee00000000187700000000001000e0730ce39bc253982f00c0619c01004000000000281c767985f092e60fc03=true:=by decide +kernel
theorem a62:R 992 16 0x1c4e639c76f8b60180618e700200800c6b800000040c6b8000000635c0000000100000000631c000000000008c75398cf315e05806080036385cc5f8e9f10c2b18b70000000802ac000000000000629c1619d81713ece100202000000000188700000400100000000=true:=by decide +kernel
theorem a63:R 1008 16 0x80000000040000000000400000000000000001100000000000000008000200412d700000000000000040009638000c8380c738004447e0000020256e04000031ee635cc8788611a7602320e0000000063dc00000118f70000000=true:=by decide +kernel
theorem a64:R 1024 16 0x4d9c0019b70cc3800809ab932700cdb8065dc00268e9938019670ca380064dc0099b99a7665c00000000649c00000080330e65dd967032ae04c5c00cab80000000000651c0000000000000000bd84000000017b00008c9b80000000019270000008191717b00=true:=by decide +kernel
theorem a65:R 1040 16 0x681c000000000040000000000000000000000400000000080000008400000000100067fd9f719b704edc033decf38cd380677d9d7332e0019f70cc3880004e9c9bb8067dc032ee0009cba6ee00659c31ee00339e00270e679d9d7000019c70000000000328e0000=true:=by decide +kernel
theorem a66:R 1056 16 0x260d991734ee81856034ce0000000001a57000000080bd800000000000002010000000000000020000000004000000000000000000280e00348e22c00027ee278e01a47022c00027ce9e3800d0380001a3704f5cd13b42e00000000000000000=true:=by decide +kernel
theorem a67:R 1072 16 0xd7b9b47053669da270588c06036b9c14d997685db373d88c060d8b80217f51dd447036661cd538166c9c06231b17006b5c28cea2383b32ee6a5c4e70584601806c1c6b1c028ae6bddae732ce6a1c4d7058460301885fc1ad76b1c000e186ccab9ab7096f3b118356e000000000354e6a5da8711600a0b80000a6651cd038f611b36000020000000800000020000008040000000000000419e64dcd33a0611a76001c370cc939a5740c23=true:=by decide +kernel
theorem a68:R 1088 16 0x6f7dbd7368e53701cf373cfc1623019bcf6f1c366e006fdc0364e2001517006362e150719f73c9dbaf05b7ee230186c1c0a7bb7ae6f9c78b9b9f155c1611806deb9af70cf39e0edc782c460301b5ce19d73bddb7f6f1cf62301800338e6edc77788611a04f00376e00000000374e0040539c52dc00374e000029aea5b800372e0641c00531cdc3b6ee0000000000036ce06c9c0010529c019b170525c29b36ed2382db671180c360e0290eda38a66d5cd1b8a2e0b08c03=true:=by decide +kernel
theorem a69:R 1104 16 0xe53b5ae233f3d5dc773d7c5a71180c358e392e0e4f8e438f4738ce3d3c2cb8479bcd8071ddc67240f0356e0000000715c1aa700159715670038ae01a970001587559c00d4380711c00713c1577386ee1380000d3b800000d33800000001a57000691c555c0001a3700aa3b82e01a27705ce0f80685c000340e000037fedfb80db382a6e0df78df3801b5700549dc0700=true:=by decide +kernel
theorem a70:R 1120 16 0x36ee007d9c00000001d37002cce0008e93804222ceeacae0000000100000004058dc080000040589c080e839b6700b0381cf700015f7745c39ce6d1ca6e8b9f7ee0b82c4603731db37000e838364e000579c019b171ca7575c3e9cfaf715c16e8388c06360e1c9715c7739ce7b8f9f388e2eb82c2300daf7739ce779cd71f0e7c7b86e0b1180c06d73b90e0f773dfdc27731cf623018729c42fe0363d9ce5b8f6f02c0623=true:=by decide +kernel
theorem a71:R 1136 16 0x40000a771ffe763ddcf76bc0308036775c7f79d7f3b7e158eeb840000771c040100edb800edb8400000ed38000000000000016c70000ecbbb0e000000200ecb80201000001d8700201d770001d77000006e9c0759c03ece2d6e000100759c000000b53874dc1b97000629c3ece2d2e3aae1d2700372e0011f67005a1dd470dc38755c03a8e0fb3800=true:=by decide +kernel
theorem a72:R 1152 16 0x2000785c00000803beef0380745c000301bf7741c01127802174700000042b5cf0f9d6f02d1278461e1700000017370039ee00100035c9de070039ee0000631c0065c5c77dc00debb9ce781cfd7407dd4f0588c06debb9de003f1cab73bfe757c0b08c036f1dcc70000008376e000080b83820000000016f70000000150e403cecf86073bde0183bce0000000=true:=by decide +kernel
theorem a73:R 1168 16 0x1000000000000000000000000400000100000000000008100018000040088000000000010000200f1b8008010003c4e0f1f8f1b800f138008020078dc000000001e270000000=true:=by decide +kernel
theorem a74:R 1184 16 0x400000040000000000a681bc433cee01910000000000020004003cce00803cce020002000001e670040080000000000000200795c0000000f23800000795c00791c002d8000001e57008080000791c004002000000=true:=by decide +kernel
theorem a75:R 1200 16 0x2007b1c080001ec7002000000003d6e0000000002800000f5b80000000000f5b80200000020000000000000000000021ea700400003d2e021000010020f4380003d5e3d4e003d0e01e77081e7f0800000040f2b9e6f3d3e7a9cf1b8063d2e0020100000201005e475e4f3d0e789c53=true:=by decide +kernel
theorem a76:R 1216 16 0x3e0e004000000000000001ee748c5b441e01800000001ef700000400100419c1ef70000000800008000000000000000001003dce0020f6b80001ec7007b9c020201010000043dae00003dae0004000000000000=true:=by decide +kernel
theorem a77:R 1232 16 0x1f4700020080800000bdaebdbe01dc5314c0000203e6e000000000000003e6e0000000080000003d8e7afcf339f373e4e018f93800000001001f27000000020000000000000000088002c4e0000000000f8b80000003e0e00000000000000007c5c0000110780100000007adcf839e573e2e7bdc03=true:=by decide +kernel
theorem a78:R 1248 9 0xf8b9f3f424e7a9d12b806000081ec73e1e7a5d0939f5700c000001e3427e8c1cf3b8060000007d1d2340de84fc0300000f7b9f2f3ebe78dd12b8061f570000000040000000800000020000003e8e7bbc5378c03=true:=by decide +kernel
theorem safe:∀ i t,p13d5 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (A (s a7) (s a8))))) (A (A (A (s a9) (s a10)) (A (s a11) (A (s a12) (s a13)))) (A (A (s a14) (s a15)) (A (s a16) (A (s a17) (s a18)))))) (A (A (A (A (s a19) (s a20)) (A (s a21) (A (s a22) (s a23)))) (A (A (s a24) (s a25)) (A (s a26) (A (s a27) (s a28))))) (A (A (A (s a29) (s a30)) (A (s a31) (A (s a32) (s a33)))) (A (A (s a34) (s a35)) (A (s a36) (A (s a37) (s a38))))))) (A (A (A (A (A (s a39) (s a40)) (A (s a41) (A (s a42) (s a43)))) (A (A (s a44) (s a45)) (A (s a46) (A (s a47) (s a48))))) (A (A (A (s a49) (s a50)) (A (s a51) (A (s a52) (s a53)))) (A (A (s a54) (s a55)) (A (s a56) (A (s a57) (s a58)))))) (A (A (A (A (s a59) (s a60)) (A (s a61) (A (s a62) (s a63)))) (A (A (s a64) (s a65)) (A (s a66) (A (s a67) (s a68))))) (A (A (A (s a69) (s a70)) (A (s a71) (A (s a72) (s a73)))) (A (A (s a74) (s a75)) (A (s a76) (A (s a77) (s a78))))))))
end Cp13d5
namespace Cp13d4
def R:=m3f B p13d4 p13d5 1257 12
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d4 i n:=f2f Cp13d5.safe ok
theorem a0:R 0 16 0x1ee001ce000000080038800006b800005000e010040000031c880000040080000b70000005b80100000002000000012e00029c00000000000000000000000000000025c0001800021c007700000019c00880000022000be00000ce0000020015c08882a4c51421200023800037000400000204000009c00000b810010040005c00000020020081000038005d94266508000000002020bb1=true:=by decide +kernel
theorem a1:R 16 16 0x40c79030e009b807b80011e8007e010e8006e004200005fc02ee000000df80036e01100035c00040020000027040b7902ce001ce0003fa00d7803ba00d3806009c000117000b700200000004000020e0016e00400000002000065d030e00bba059c000000015700006000ab8000000051c00000004dc800281270022044a40812700000089004408942100003dc0039c00000010017100840000000000000022e00000045c002dc008000000100001ae00001400b8210000000000000000838080200001ee0=true:=by decide +kernel
theorem a2:R 32 16 0x11f808dc000010b80218080b6020040e000091c02370000016c0001f70000044e0042e000000080f381000000000000001000000002060000eb8000000000000002000081c0007fc03ee02a2079c08521810a5b00003ee100004082040000f3800000008020100000eb820410200000081000eb8201000000000020034b05d9000000008800000000000000001100000073c001c7008400019f00cb80000000000220007b800100100000016e=true:=by decide +kernel
theorem a3:R 48 16 0x6ae83470000033700c9c000bdc00054f3d9c17604ce02000000000000000000004006960bb20066e000000440064e000000005ce000a5c176062e0000000002870030700b1c0095c000000000081200000a1c00030708027702200bdc0020005ce016b8813b85168978a940000000058e004ee004fe0bb02b7000000000102402a700020040a5c028710b44bc09fc21528000176000004003499c85d8000931028501338000000257022114225d81278091c03d80011380218080b60200000=true:=by decide +kernel
theorem a4:R 64 16 0x20041704051e080a1c0000105c04111013b80000208888080e0080c1c0003f70003e701eb85eca43283b702055e12581817b89280f9c20022008880a7c08007ae100001044078e02e70041db800241120814f8440b9c2500003a701044404ee000004403a700a3c1016b800e5c02040070e02020b60040b6200000100a30b49fc085a5800038700400400b60040b6000105b0043001bb800b6004001bb810c02d8010818000041020080001b38000000000=true:=by decide +kernel
theorem a5:R 80 16 0x8046702008005170a0e009ee0004e701004d7084172d802638425bc0c06ee0b1c0000002081002000129c00093e20487088477082090440092e08020000000000000121c0800000000000000008ee00000004010400008ce00000002000119c0000022b80111c043704084e0082011015380088e100000208408020021b8400020222029700109c000000004014b800002038410208100=true:=by decide +kernel
theorem a6:R 96 16 0xc2e00c4e0000000000001e700000002008040030b8030380008008000319042fb80001318800220440179c0bae0028b8005c705b70582d380597040141c102081000004f70000000000165c20009ce081040161c000004c7000000001025b820840100057702b3800028b800557054705829b880a5e05270808100283820100000000027b80000002938000809ce0804000000009ae00000000000a00500bb2=true:=by decide +kernel
theorem a7:R 112 16 0xfb80001020810000dae070700101000100006f70400000000dce000001e382100400000000020050081b7c0dae1000c2e0035f810c8035b816c80103800002001038006cf036380a8860702148604296c0001b5c0d8e00e30081080000d6e080008204008000035380034f81a5c140f3812521819f8494b6066e24a0697000008104080000d0e000410d21840e3c20b696c2070e24014f62000000402148604296c000019dc0000000000000033380000500802010032b86470c6e0023f821783b7032f011dc109c1df8193842fbd157=true:=by decide +kernel
theorem a8:R 128 16 0x8008cf1f0024104e59807d724891494c60040040b801f5c00fbe0100538201c001166930080fee40fce101f7c966a410a4accc600022e0016e0040000000800000000ede076700033b82f3857703e7810c0dbc07c702d81b380000000000175c2b380a18e004f6700003db8001f70400408204001efc07b70003bb80e9e0747000195c171c2ab81ebc08606be03d3816c0d5c0000e7e07370080032380004320005b2000270003af872f07570e4e006a706670d0e18dc16dc2a383cf822f90c1fb90c1cf834f03cb822b96c1ff96c1cb8347003c38013d00f001ddc00e3e0717000079c169c29b80a18e004f67000000000000000000020700070f0383881510c4e04290c0852d82001d9c00008020408003ab80008004082040001d1c39b8727016038b80a4e0b2e024b841eb90c0121c210dcb600dee10dce5b01c3832700=true:=by decide +kernel
theorem a9:R 144 16 0x47b84000001100fee2008e70020000002003fb880000061800046b840fde081f9c00000235c004403eb88000000c3103988000820dc00004638022dc44a430a229c83990203c921249208b7080040897001100ffe2001114e00119e3e112e09207300ffe40922920000221c004403eb8800000c3103988221c207ef04104e0010ee040219c20857004010201c020067010ce000000444042b8020008007f7008051c0000203f38108e020dc102e0002b80000042388088e30008003f380040837001f5c400e3=true:=by decide +kernel
theorem a10:R 160 16 0x139e09c7004cb8004bb80129e0243c231c21fc0251c04838467843b800000b70138e0008008f7009b70134e085700009b700001000100269c0000008c30000000099700098f04c38281e704290c21bc214b610ce094130e00001020204000009770004978811de88a7085f0124e20473a22bc215c0a14093800012ce080008000008255c0230c000000000046b804b380957040b8000128e0093702092700800840049b8400800808100400927000000080000091708204040800004420245c01042380009070008f70411ce000e60003988080710=true:=by decide +kernel
theorem a11:R 176 16 0x200100051b8004080000000008008470000005d80001660059d2c02018c000000102e0b1c40000000288000005d800002cc0059d2c0100c6000a2700040001142e2100000000001140e2100285c00281c20504b349d2c400000000000000104bb00027dc0279c00400000000825d8000000098c000000002bb0013ae004000aec00000029300400000000040=true:=by decide +kernel
theorem a12:R 192 16 0x5738000bb000073003980080000056b8408010080000004020ad708040001ec102b1c00000072e00400000ac700000000070e0400000000000001bb81000000000100002adc06ce00000080014ae000055380d5c000040a7700a291c008002144e0a97087741a380089e7045438040400000000010396008000000000000000001072c000a770100000000210ce01200400010299c002040000800000001039600a57148e000042b832710=true:=by decide +kernel
theorem a13:R 208 16 0x1ec000000801000b770005b38000100009470003b80016ee0000000400000937000005b38000200040249c0000000000000400245c00000006180008146e000000000000000800100f60166e0000000008025380008e16be00b4700f60164e002100b1700016c2144e00000b5700058780004300016c0092e01005a38000af700040080121c00166e00164e0000b315ce00201047710000000015ae00080119c000058b802c1c15ee09cd0598ae7204e6430213996c1142e48080b070c3000040080a66e100015ee1860000204008040=true:=by decide +kernel
theorem a14:R 224 16 0x4020bf708040000002002f9c20200002c18ee319c18ae00005eb804300016c00149c00000020105db84020000000000ba700000000010082e5c201000001606238186e00000000000028b800160c27182e0c070017ae01ec0000040c00141c001005fb875800010300013dc0000017ce00000008000bd700000000000178e0009ce008000176e00000206000000008000002e9c000000b9700040080135c0000000000000012ce0012e00000002e1c00100098e0=true:=by decide +kernel
theorem a15:R 240 16 0x6238002f380000030dc00000bae002c341c33dc184e000b8e0b034dc067381ec0060b81a4e01a5e020600005b702cf60031a2e0341c066b840180e000005a7000000017ee00081804000017ce001000005833dc6738335c017ae000000198e000b2e000cc70000000002f1c00400000002edc00080400000170e10201008000000311c02bb8000000000c3710100ace000b0c87063f8c77000c2700aae0b032dc018de0c6707b00000ca700182e086005b00151c0b3d800c64b80321c018be0c57100000603880805370=true:=by decide +kernel
theorem a16:R 256 16 0x1b4e000000000800363800000000000406b70100430102b3c0b6020563806870000085c000000000002004033b8080420100100100100667000351c0041c8400000d9f0a5f000d970a5700cae010005b782cbc363d149e0b67059386c3a291c12ee191c31b8106ab8359c00d7700002189c5000800000000d7700002079c40000000a0000200100c2e00000d7700000d7700000430388000d6700d5700000004079c0200000000000000040000083806a38010000000080=true:=by decide +kernel
theorem a17:R 272 16 0x11700e67002000000040000000000000407670100400100000000200eae02000b00381c0c7719ee0001cae00052b80e8e0160017700e470633867388860b570e37003202d1c1c4e420df72d8375c1bce45638a470271c39b87272058f6019046e059c030e17000e070315c335c00800100071700000da700000000040007dc00006d38000000002000707000006fb800000000004db800ab8379c0375c0001b8e000040037b801b8e186000020402010036fc1b6e001aee00029fc00053b804cb80000000db70000001000200130e00000000c300010299c01b5e0da700040d77000100040081c0000b7000000002036b8020da70=true:=by decide +kernel
theorem a18:R 288 16 0x2000001003a9c3ad1d2e0049200000000800000e870042085400a8000000001000000000000400000001d651f7000000000000000000000000080002000000000400000400000000000c30000055b80f8e0071c0369c0080000000200f6e020002c000395c01b2e001cc0000154e03d3801b70000117007278391c00069b8cb700000001c7e00e27001b0e0ca71a5e0000000054b80f2e0160069c0e770e1f070b8001ae00345c64b8400e7f0801cee0078700005b87078381c0000d7706838c87002001007770000e6700117=true:=by decide +kernel
theorem a19:R 304 16 0x810004000007ab80000000800200491049049401eae000422200040000007a382222040773800101e8e10000079b800000000201000020000f270080000000402080f170000001d8e00000401d4e2003adc03ac400080201e0e228a28e97000101dee014602004000000010000001dce0800800ed701d4e4076383adc80=true:=by decide +kernel
theorem a20:R 320 16 0xf970003e1c000082001f0e0000000004100000000000082000000000008200007bb80000001040000000000048800000000400843c5c00000000440800804000000822000820000008015020000000000104000004408077b800001ece000101000400ee700000000000003d5c000000004076b8010001002a2884241d8e0=true:=by decide +kernel
theorem a21:R 336 16 0x3fdc00000000000000002ac00000000fe703edc07cb81eee080380f670874380003e9c001000400208003fdc3f9c000007eb8003f1c3d1c1003f5c00020400007e380000000200000f3700000000000400200000fb70104080012080400000401200082000000801502000000000000fa70000000fa700040000041000000000800410000008100f2708=true:=by decide +kernel
theorem a22:R 352 16 0x8b3800022ae200449c75804020024011472598089b9474b922880008000089380222e088380000000021ee90e7086ba431c000085380020ae000020216e0000000000220000000000000800000104700212e000214e01097000000000000020ce00107703180000000010870010000020ee000833820202e00415c000104700206e108139249200000003180000405c000000000800000000000100=true:=by decide +kernel
theorem a23:R 368 16 0x80000000000002008bb8000000842000000000000400242210e000000000000016600630000000000010000008eb80004008000210000000000000a0002003a9c00238e00880100000000001318038c00ea700236e0234e0208cb840084000200000201187008000232e0118700000000000455c0117700808b38400020202000008bb800400=true:=by decide +kernel
theorem a24:R 384 16 0x491c0000000020000000000000080040000000000000000000111700000000000000110700000489c0000000000010f7000242e105da4a0246e046dc873820244e00000000021ae0002208f3802008088eb840469d218e010412170240e00000216e00047dc0800000000400000000000000000000000000200002011e700000000a08cb8000000000002008c38000000084000000000000000a00000=true:=by decide +kernel
theorem a25:R 400 16 0x262e13070097b8208525ae040a4adc02097b8400008040200200200804b9c010092d7000254210102000800000a300963820518004021007180895b808aaaaaaaa371aaa4a5d10000001004a9c38d252e00000250e00100009438000400000001277000499c000000000000000000224ee000000000000093380010000000024ae0040000000007438000495c00000001247004=true:=by decide +kernel
theorem a26:R 416 16 0x135708000000804000020000000040000004000000268e280022100009a3827db8800000010084220405c1c62040048115241424481127013370993800421008000800100001008c380108002002004b9c01000010045dc1014601001008404000400108049251828c94671849251d2e4a400000a30096382051800004200038c0=true:=by decide +kernel
theorem a27:R 432 16 0x40800a9008a9294972414089b8148700000a3b94671457288e0286e0410100282e08009e38000001407000000a1b80002080009db8000004fdc00000027ce085188a31001000490101142709000000a13800000000027ae00505c0501c000004fdc13e71001dee04b1c000004f5c0000008518022ee08214613c700009db8020518151a284085189460274e22c0001397270e26ee4d9c8b09ab804108401000=true:=by decide +kernel
theorem a28:R 448 16 0x95870012549249010400004000055dc04440000013e70428c451800804200204e0e30001567211000840040000aab8551ca9b95274a541d529eeaa52dd294eaaaaa80a7382a2e4000012492488000040004a8384500512220892490004005492494020000253dc0049249020800100539c44a6b842512090240910011298e406853902481212114a5b81054924811a14e4002294e02555555555998d44004200924281142709=true:=by decide +kernel
theorem a29:R 464 16 0x4b2b800216470442c4e41607042010b2381000000000000002000040b1b802c4e0b0b84200001607000000449f6e13470004015f702bce0aeb80841041100215e7080002010201000575c200041110020000204022ee0808a30200571c0894adb9104a842092490052b6e1142042082249240208004449248802000400040044142a040800569c00acb89094ac389085082b91292b70acb8400202088801=true:=by decide +kernel
theorem a30:R 480 16 0x102100000000800002e2e000000b8380b7b80000058dc2aee22c00f27112e70000080461c0211000000880442042240005b9c0096d72d8e248880589c294b7002240b6b80000081002040014b63810401040214b5b801120800000028c4001100016a7000040080140b4b8000000000040004205a5c0001099945a1c8c602cee0599c0200108002cce1001001020100000020011770008=true:=by decide +kernel
theorem a31:R 496 16 0xbeb800100080140000000000200000005f1c00bdb81210a53dc108cb912250e17b70000100408000000400230e0040bcb8040001777029ce00102f4e00001005e9c00bc382054408529ae004480bcb85e1c00804200002eee0800081002000005d9c00bab89048494ac385085391292d70bab8000100408000000400461c00882e8e00804005c1c0010000005bdc0000005cdc001001717000440172700002204294c700224=true:=by decide +kernel
theorem a32:R 512 16 0x641c30ee0000004a2393670000649c322e19070619c000022c00c7b800000000000c73800000bd38018470481510214a8b8408922000000028c40011080c6b80002010080018c700008040102000316e18a7312e621c30ee186700b2384aeb95b714370306e182709817300e17f7003d1c44bdc0c2b8000401020000bcb8611c0100001000060dc000001000609c10000000605c0002208040114c0380101104054a84200800bfb8000842100400000004005f9c001=true:=by decide +kernel
theorem a33:R 528 16 0x19a700000000040000000002100800000000004000000000102000000000000040000000000080001010000000000200080268e0000020400080000000000200200000000018d700000665c0ab39487274e01107000000400022c00cc380000197700c2b8080802040000cb380324e18b7000000155728ee4e5c0280032ee032ce00645c18a70000032ae0551ca3393870086b8000c4b8004000001537000800018c7310e17d717c7017672e8e2dce2d4e59dc651c57dcae395a72a4e515c9bb811a7218e064dc3a1c99b9317=true:=by decide +kernel
theorem a34:R 544 16 0x2000002010a8081120000100695c000518000200518101a5704f5c001a4701a3700400200210000000000000000000000000000000000000000000009d3800689c00000000000001a2701a17116000000009cb84d9c000685c08b000000004e1c9b38019d70066dc00000200d038137719f733ce0000000000200000000108000000ceb8020004d5c00000000019c700000000019b700669c00010000=true:=by decide +kernel
theorem a35:R 560 16 0x35ee0d7380003a60028ae368e6cdc06a5c00d1b806c9c0000000010004000001006a1c00e30d8b8d839af701d3001286e00000d7380000080000100000001001ad700001080034ee00358e000000004000d5b80000004001a67000459c000000008000d5380001a9700080000100505c000040000000501c000080d4380000080101a770000000008b380d3380802027ee000014270008bb80=true:=by decide +kernel
theorem a36:R 576 16 0x8002000701c0020000000098c001bf7037ce2824a538246f1c037ce010000080200000000800400006f5c0000000000059800c60001bc70000ab038cc60ddb931800000002001040000dd3800200274c002c0e0800001b970442094dc38a0a74c400202040046e1c04aaaaaaaaaaa000000000080000000000000a43800006ddc06d9c01b17000100a3b80a23800036ce000360e0000a33944700001b57=true:=by decide +kernel
theorem a37:R 592 16 0x272dc0002201012a10820008a00240042101000001020020000000000000729c00000e5380008050040400000000014010100000000000201000000e4b80e03808080b1b810029c870071dc080280201627001c77000000000400100b0b8010000000050040400e33800e2b80711c0200101000711c08000200010010001c3700040a0918c0001c270382e0a85410a14dc3810842bd80705c2000020204000=true:=by decide +kernel
theorem a38:R 608 16 0x74dc80008000000741c0000800000015603a2e0e738398e29c871c57384e6fdc9ba706e5c02a2074dc0000000000000729c0004028020200749c00729c000400a008080000745c09c470008040400000394e00020140101000e83802001000000400001d27000000000000280000745c09c3700080404003a0e00800400073dd000000000e7380e0b9be70040100b238009cd7200731c14e5b80815082020=true:=by decide +kernel
theorem a39:R 624 16 0x800008000000004040803b0e00ebb800200100a010001d670100025a5c000000000008b438801d57000201d4700001b970e9859dc0001d57004000b338000ea38021022050a6e1c0408801001000005580000000000000000000000000000000000000200000000000000000000000010000100000000000402719c000729c0010000e6b8002012cae0=true:=by decide +kernel
theorem a40:R 640 16 0x200bd800000000005cdc00ef380000010002e4e0800000000000000000779c0000000802e2e0001001000400800775c002000004017070000080008b00005bdc000000020011870020000021010a771c0408903b6e769c001390e02dce087cb8000edb80840405b5c003b4e84765c2d8e98c3e1c0765c0000000140101000000000400101460000000000b5380075dc013ace0=true:=by decide +kernel
theorem a41:R 656 16 0x200bf38000000000beb8000020040007355800000000020000280401e070001cc70d7399b717c7023ce1f6e000f03810080bdb80400022401508412100000000008008003bee00401ca7017a7043e9c00000000017970000efb8001df7000405e1c00012000000000000000000001777000000000000010000000000400000000004002e8e00775c0000=true:=by decide +kernel
theorem a42:R 672 16 0x1000000000000010004051800000000000000c6b80000000000001e5701d27018c700000f9387b5c001b1700003c6e316e030ee0003e4e01ec70003e2e360e0003c4e314e187700ff7001ce70f838d7b83d4e1e870f4b8785cc4b98871ef73dce495c1fce01ed70f6380000011603c8e619c03d6e000efb8002030ae000efb8002018470000f53a040174c60dc0fd703d2e003d0e003cee799c000100609c01e77080001010200001e67008000040100000e93800f2b800080014000403c8e0f1b8f139e17116080005fdc0=true:=by decide +kernel
theorem a43:R 688 16 0x8b000661c00001f970001000a00020000000200005008000efb8000000003f2e000cbb8003e4e000000007e1cdb39a170659c00000200003f0e0000f8b800800001957003a0e03e0e000001ca71f772000681c651c3ece0401c0f7b80000007d9c0368e67dc000003dce00000006cdccf380000000000004400326e040001ed700000001161f571927003e8e320e00403d8e00000074dc1160322e190700f9b80000007d5c0000000000000407d1c3e6e07adc0000008b00063dc00000000000000639c0=true:=by decide +kernel
theorem a44:R 704 16 0x7f9c00000000400008000000000008003f6e000000000000000000000000909000000001fd70001000a00080000000000400007e9c0001fc7004000800001fc7080002000000003f6e0000000401fa70000000000402020000041fa7000808000000000200800800000004000000000001000000000000100000332e0=true:=by decide +kernel
theorem a45:R 720 16 0x40080090106b949112c9460a0324000c20c700000000000680c416ea0a700002087000207740ce0080dc008104b800001ac00000088000003580000010438000c0001000000000020570020470000000003760081103b8000001808815ca212c21500b92206701ac358805473331a020070000000000412c0400020570811c042580258202037000000c0202728a2a01712c24800000000050038020ffb800001800003fae000080000ffb8002007f9c000fe3820=true:=by decide +kernel
theorem a46:R 736 16 0x4c60000000000059801669300930008085dc001000e685bc00080000000000c318c4010b3800040e3318429e40000000000400420e000000855c011080000000000028e660051826600000000000ccc010000000000039a1470010018109b804212708010845c01100849c0001800110000001083dc0841c10738108b8010000190820f730d8651b0cc640964214680cc320000841c110960080000041ee10738025800258804=true:=by decide +kernel
theorem a47:R 752 16 0x10fb800021000190e32a121409c64094699940644800092012719c6492a538c1c6424a03210f38000003000000000000043ce0400000000000000000100800000000000166003180000000000040100000000000010eb800010638000c00000010e38000105b84088432e0000242ee21b700420184084dd414e00030434e0000000412e000302000000000010000000000000000040432e000000040039f2c2127000000558430e00e60e600000000000000020=true:=by decide +kernel
theorem a48:R 768 16 0x2100048041249250040004901152494909041ae080009002492902122200800484120484944800248049249212128c9860002080014600000800891c04000010200800000002247080004b00000200408000010200000001fb7008000088dc01811138042004021f7008021113840000200885c040000038c0200881c00000080718038c0=true:=by decide +kernel
theorem a49:R 784 16 0x104010102b838c000082220071800042088800408e0e3100004808a842884820f7042000900824924a00900048021112494810107380454e022970084104440080dc422229708001044450e00080001044400e3000082001013838c40004900924a924a412128d402e4900227744ce09512b921094064924904848e648420400004000005580043ac00000000000a895c8a055805ec55924924a408041001249252024800=true:=by decide +kernel
theorem a50:R 800 16 0x2000000204d1c0008045ce022d70084104020103b88443ee22d7080000081004000000801020000011638222421280c254214090908b90339200000000009984010000020102010000008210021070000001020100400000000000022b70000c20004b00008adc2008000000000000000000000040009e7e000000804080400=true:=by decide +kernel
theorem a51:R 816 16 0x236700004001002800046ae08d1c020002000468e10010010201000000100204000000040801000800000010011000119b8000c080000023370400000000000000000000000000080000001464e00088c5c11117b890a0410823170401000000000000004000008c1c04117b844200000=true:=by decide +kernel
theorem a52:R 832 16 0x121b80002427482e480e8fdc11f38080801020000000000000023e70800200408f5c000000004000000000000022080200440e2000080054a8424024000008420080000001004000184023c71160000476e8e9c8e5d1c3916211bb81002040100000000000000008ddc00020080000013cfc0000000008011770400a3=true:=by decide +kernel
theorem a53:R 848 16 0x4a8e94dc949d28b80608ddc47ce008c5c081096010030001840000000004cc40100025070127b81041020402127108127b800001020100024d700000092dc00008939c000024e701263800400810200210126b8931c0083980bd80000496e080002040200800929c0492e010411102010438844492e0000040804000490e0247700801020400420048ee008156000000002307080000c20123380915c488e00008bdc08100108122b84000040804002447000000408100108=true:=by decide +kernel
theorem a54:R 864 16 0x25c70000000000227700200004bee985d2db84a4e24a0e0494e018919c06480e472e48d9c8d5c2647045ce8b1c898dc22a744ce2580602137505380989c00c88dc00030969c945c008fdd1c3800009603000024e7012cb80108010204004200985c0008cdc08044080003080981c00008010080025f700008400810080025e712eba5c74b6e25a7023e704b0e25770a5674aae5022b70a29744ae00c01fc712227048ae00001020100049ae2597000000ab00ab0000961c00000100095dc1000000012b380002080228700442e2a557002ac04039842542120100000002000400400461c001=true:=by decide +kernel
theorem a55:R 880 16 0x4dae040000002ac008000000000080100000000000080100000000000000147330014609980041363804080804ebf004d8e10008020090004900924924824249000010800134b8009adc20000000100026a70080000204d2e004022470000020400400000000001004000000000981c00486e8f1c026870012c060418e00026770122b804400810080002667000c25e72547002427476e00002580c0000267700999c001812eb929b80120ba3a700995c004b018105b800=true:=by decide +kernel
theorem a56:R 896 16 0x88000604eae000000000a9d1c90084406400249d9ca7074dce225820010900275753a380009cdc026f74dae009b1c022b7009cdc00009c9c02055800004010004010800000004004000020004027170200010000400254212104030c4e2e0017b001c610e301000000000400010020000000000400800001383826f7021073008100404020137b8400002ac08008000000040204000000002040040000009b9c0136b80402ec02020040=true:=by decide +kernel
theorem a57:R 912 16 0x2500e02555555555531a804fee09f9c504a7c70490b7809f9c020000100400000001000800013eb8093e38095555555566635003e9c00100100082013db8000009e9c004f2e00044ebf0100027b70000013c38004d8e000089e9c000000010000000000eb011027770003ac0001000a950840240e3009e5c04f0e00804eee040400730813c384000204010009ddc00100090a04200400010082542140810ab90040000800000000=true:=by decide +kernel
theorem a58:R 928 16 0x5463900516e0aa29c0402542804240a8a70000880404a842000ab0450012001214021560000000000000feb800000feb8000800500040000000000028002000000040a05c0144b80460e00000007f9c2887000500022f7000510e000000000a00080050ee0050ce0285700800081000285702000080004004000a11c001028246300000000400800000028370504e0a8541085500e0423990b7908e60504e10000202040000010008000a05c004=true:=by decide +kernel
theorem a59:R 944 16 0x14638000028c9c00000029070000000001493800000000ab000027e78149b851ee145b801433a8374fee4fcf1f4e14ab8142ee0000feb800080050004002947001fd700010002800200000526e00542b80080020000003fae00020014001000292700400200000000000a51c000000000000a00002937002a11c0040010002927004002000522e00000000a41ca3dc00028274fce00028e70118b800a39c0000a35c0201c600=true:=by decide +kernel
theorem a60:R 960 16 0x534e00000532ea5dc00600000040000a69c00530ea59c0040008cdc00014cb829870210730081008080402987080000408010001200092012492490484920014bb80296700805d8040400800a59c080000004008000900049009249242425192000010081000000000002004000000002040210000000000008010000000000000000000000000000000000000000000000000000000000800543b8001fd700100=true:=by decide +kernel
theorem a61:R 976 16 0x801000000001020108000000000004008000000000000236700053ee02000000000010000000000000542e040100000a85c0020002a1700010000000015038053ee000800014020014f3853ae00400538e000427646ae000014f38020008d1c00029d700014db8000013b000029c700536e102209c5c20202490a6dc200080e30200040001200a842090800000015600000000=true:=by decide +kernel
theorem a62:R 992 16 0x201563807180000000020102000000000008010000000aadc0004002800080080000000000000000000000000023c70000aa9c4580a99c000000808edc470e000155381160152b80000008e9d1c38000a91c2a27000000aa5c09e9c00472e550ea9dc0000000000020040000000010020002a672a57548e22c00546e0237700151b8000000000000000544e00000024000000000102000000000810084000=true:=by decide +kernel
theorem a63:R 1008 16 0x2b870004288700488e20060000000000000000000000000090dc0002b770566e0000000909c8fdc002b7700564e000000120ba3f7000562e0abdc00015b38055ce0556e00901cad5d5a38000000000000ab5c0000000002000acdcac9d58b8001583811f3801583800000002000000000abdc000000010000000804080000000071810000000000000e3000000ab9c000000800000000ab5c0000000000=true:=by decide +kernel
theorem a64:R 1024 16 0x2bc70000546e01473800009d7e0001800001565580000559d60000015db8000157b951380145b802293bb364a0e0219719b00015db80200093dc010000880412a10a040861c82b97000000001fd7004024e70100300000000200935c000572e00015cb802000931c0001200000000000000000000125b810000000000000004015d3800000000002487010000574e0000123b80000000a25c0820039840572e15c38000000040246701003000ae5c0100048ae0=true:=by decide +kernel
theorem a65:R 1040 16 0x2c9700000000024402627000100a69c00000100985c0400c0000000000001013038000100000000584e0528e01012fb8000059ae0566e00000000325e7025a70002cd7001593800009d5c00192eb8969c000562e4b21c58ce2c770a7b754e8e598e00d2e3a5b7565baca723fee164b815cb80100025970001643a0402737276961c1058ee0058ce0058aeb11c00200025770058ae10000081002000162381000000080161b8000528e00584e0002000500020002c170060a99c566e000012c0000d2a38928b8000160b800602a57159380a41c0004b0001a5374a2e0018002a470ac5c0a75c0a3dc2c0700afdc12c15e380001929395f3abd700c20190=true:=by decide +kernel
theorem a66:R 1056 16 0xb4dc080000000000000000000000000000000000000000000010080088000000000000016e1693804000000000000000000000000000000000000200004d0e10eb80002d170001000a000400ae5c0000000168b80010133b8000b35cb05c0015bbaaa700002d07012c06266700000800016838000000040000995c21c7014938580e0000552e003fae013b389f4e2647167b8436e281f80598e10afdc008aa5c56ce029570084b10001a63759ce00302cb72be7000ad5d54380167b8059ce04b01800000b29caf5c00ad1d53b800009603000000=true:=by decide +kernel
theorem a67:R 1072 16 0x8005d2e404801020000022e87173bae675cae8ae3755713aaadd7555556c3cfe752102102000000020b85c2e47000000ab8dc234b08284011249200820024924a0200000ae2700124920210010402e17115c0e10944090240473100115bee014049012de767f3848056eb800ab71c9248891400410001200493aca240820080048002404a3100115b6e4012ada710a025b2ecfe7096962100120113ac90282d57416c38040016bb90816b39d6105aae59ab51c90000000000024ee43de5a7ea55e05a23=true:=by decide +kernel
theorem a68:R 1088 16 0x55e8e01561562282f62ab10290484920005e6e22020004d1dab89d29fe90d158000000002f2778cb85c53bc4300c031002f271108100026f8d5c0e94df48680c4001002455e0e0520a12f1f2440010102009a1b577babc3c44396d158800088092aef71214428473524005dce22101001347694a757579cd76fa2b4bb5c422aa9cd5551d1175566aa200000244a12904852400176380abadc9084a0324aba9c920484845d40ce48575b91a58004473124924940400080092d2c9250090010420009000924928010001240454925109041ee89753a0475aaaaaaaaaccc6635=true:=by decide +kernel
theorem a69:R 1104 16 0x1d6040049d6402a4924a4924113057011d6aaaaaaaaace8a3a804020200c11c10303700010844080bfdc38c604e0000602e021803842d14717fb92402000401082fe71282ad4717eb8002000bf1c840946438c09663180ab51c80000000000000378cba5c55bc4300c00bedc000000098765d0e2abe9dfe158005f6e0000000761d973b8aa78860182f670010000003c65cce89fca9f886018065f2e2f570bcdc0bbbc05f4e0efc6bb1d72ba26f2a5e231c860301800bc9c44201000768ed5c8e951f4868ac005f2e12084001b575babe1d2a1e22dc868ac2be1c00045111cc5120a0484bddc9002f675eae12200401b571ba897d5e9e90c062b=true:=by decide +kernel
theorem a70:R 1120 16 0x18ab800001000c51c430c4000c4dc44481000268ed610e958f4868ac000c45c0800625e211c60000809836620e623e074e1580600018838004022187b89000120124949252090949001873888558104009a3b582bac17ce703398ac0c35c0618e010820810081dc421f71863840040411100800000208222000000820080815c38c4000120124952490484a3500b9200c2dc018538909584389093ad60ae14604e457eb8614e10001d61044612e0000b08700125a5924900840040080080183b803067=true:=by decide +kernel
theorem a71:R 1136 16 0xc89c24040803695b758efac87c47b96d158ac85c02ac2ac44073155890502425eee48800088025640e10a21400080020204013436b20758fb88d72da2b10004009158fb9050284bc5c910004101241024214239924800c79c0563ae4840a922492804000ac75c8d2c0ab0039849249280802080091248900200010800240024924a0048002480092448810031c718c38003137000098738078d86bb0b7455e56bc0fdc0300c31c70004080d986398db8acf81f3856018c6dc00010004031a7108c65c318700080c5dc06cc29c8a7cc57c0f5c2b00c62ee00012887801306cc25cc5bc8a3c0f1c2b=true:=by decide +kernel
theorem a72:R 1152 16 0x19638654e0001000005315f7324f22ef045700c030cb1c008020406c579ccafc8b7c111c2b00c656e000000401001080ca9c008020362bae647e653e086e1580632970000004031a7108c65c000c99c0804002100001943808020000000101306cca1cc9dc105c2b00c000c9dc0080624e211c600040404c1b3257326f04070ac030000c95c0010088461ee0648e03237008410444020000646e1000411100800000208222000000822200400000c89c00080000014c571cc7bc8b3c48396c03=true:=by decide +kernel
theorem a73:R 1168 16 0x66ce0001004020021000066ae02010008400010101306ccd1ccd7c245c2b4ec00334700200199b8664e0010810804000000210040000000201001081000000108040001000000009e4e2cae663ea32f04a700c000000d856462e457e661e092e018cc1c000004b0000800001b16475ac8cfccbfc121c03197b80001000000019738020000000260d996bad665ce08ce018000cb5c008000=true:=by decide +kernel
theorem a74:R 1184 16 0xd15c0000002cc000d21c001a2380802000000065ae0401100347768ce068ae00d11c0081a1b8d09c2d05da0394033e7133c733b7000cfdc00080000000000050028000cf9c033d700cf7c0000000678e0061ee0061fe0080000000033b70ccdc00667e001002200000000014d2d4ea36f33af00c0300ce9c00010ce5c0080219c380019cb80000000802008000000000802103188ce1c0004128250cddc000000a62cee665e46be128e0180619bb801008101b1667336f234f09370ac03=true:=by decide +kernel
theorem a75:R 1200 16 0x1100cb9c08000d89c0076031db4776ace145c560336176c0e6beed79c1aeb8102020ec261d9a339aab82838560180000001b3457354704f70ac0300c6bae000406b8e0260d9a239adb82738560180000260da7af9a739a9b826b806000201306cd0dcd69c259c2b4ec0000260d9a138566aee098e0180004009836682e6b2e096e15806200000404004d0dad01d6b0e255e068ac00001100d5dc08000c20d59daab81aa38000122c06a6e164eec7dca06a4e6a2e6a0e269ee00008d39c0000000000d39c08088000c2034d700068ee00d31da5b9a53b4970348f1a438108d19c040100108=true:=by decide +kernel
theorem a76:R 1216 16 0x6aee002000370700601ab380dbddb739b6bb6c700c0108d55c08040042000d51c000000000000106d6e00014600003527005e2e00bc7c400000000d45c0189380312f0006a0e0000000000d3dc038c038c0100362700329b4d7478e8f3c2bb80c066d2e367f6cee0d85c04c76d31d1dba3bf6d4e2b0183697366f6cce0d81c0ec76d2dd1d3a3af0aae030180d97c6cae006d0e035f704105334a72397239f05470180c031b27b64706bce04c76d25d1c3a38f0588c066ceed99cd95db23808d75c04041d86cd21c8ddcd8fc149c2b00c6c6e0000401000=true:=by decide +kernel
theorem a77:R 1232 16 0x7ac5ddcdf7c92fc1adc0300c37d70000020100020df3c6f8e0000313700313f0053494e5d9d257976f06a74fef00c1be380102020362eae493e6f7e0d2e1580637b700001008008406c4e000329a437487edc1c2f380c066f2e6eee6c2e004c76909d217b6f76f4e2b018de5dbb39b03800ec76905d20fb6e70b8e03018375700d7dcde1c1bc7800014c901c903cdb5c16dc060300cdd1cd79c0131da3f747fedb1c162301b7776ece6eaedd1c35d7020406e6e0ec3647ce47de6e2e0b2e1580637370011ae382000983647ae6e4e47be0b0e158dc5c00035b702010010c300006b4e04020000001acb810040000400000115ac3804804800=true:=by decide +kernel
theorem a78:R 1248 16 0x6fee3897000ab00ab000000000e21c055805580000038770000002f77004403867000000000c69c018a380e15c00000000038470000018cb804011100000000014d2fae97df383700c0300e0dc0000401e7008020000000000040220bb1382f1c138000bcdc00bcfc014d28397c74a1e5f3c265d9b66c1c13801010101b17b724ff381f09870ac031c0b8000040200210701e38070000017938017978029a4e72f4e93bcbd78103806018000000700e0bcb926f9bff836b806018061c03801020228db8bc392679bf78363806018dfdc6fce000e602f60000=true:=by decide +kernel
theorem a79:R 1264 16 0x6c8edd1c00001b4a2e61dc96bce2bc0b08c030e01c00810101b1857245f388f01f70ac030700e004080406c611c967ce27c1c1c2b00c1ccb8010080d8c1b9cc792c784db856018e61c00008040001cbb800001b18275ac95fce47c1bdc03072ce0062ee002036302e72be4ade0dce158063957000010062ce0000000e51c040240003698075c9fa957c4d396d158ae4dc02ac0201cc11009008000e49c00602200722e04080003081c4380000100800840e45c0000400000720e000040040200038f70018000200804004200e39c71aee31dc5b8e29c00f263637032f70b297642e5033070b1575e8e2580e1dce19ce15c4e11c=true:=by decide +kernel
theorem a80:R 1280 16 0xe95c0004084500000000010000100748e0040014000013dbdeb19973a3f268f07c700c0e89c0010010080084001d0b800e7bc73ce0000f39bd3b6a7013bfc00a1be0000e01c000000003b1977267f3a2f07b700c0339df1ceb8006f2eda5c082fb7020befc00029a66732ce99bccb79d0b806018040e71c0009ede9e4e32ae741e4cbe0f4e01b9bf01cd380da1dbc785f4e00000534c6e651ce7fc993c1e5c0300c00000000018c6b93079c8783b3806018080000000076318e4bfe71fe0eae018060e75c36776eee0000006d2a398b725ef38ef39e70ac0301ceb836676ece00e71c0000ed29b98a725df38df074700c03005ece000000625c973ce33c1cdc0300c031b2b9bab88e6dc31875eae439a70ca9d913939971cbb872cee51c04a4e621d30fa5bf725ee2fc4e387270180c0603=true:=by decide +kernel
theorem a81:R 1296 16 0x11a230100750e0000752e0006158003a9701008002000000008c0a0111410280488a0000460200804100004000008c0080410000413a77000011808020200008274ce000230020200008274ae00001fb00000600100560000023091d438410a2409d9120750e1000009d80014b1c0010020020008400400158000000000000100002cc0000a59e03a7700403a6704000101d3b80008108a03a7703a6700000000040002=true:=by decide +kernel
theorem a82:R 1312 16 0x75ae000040275f80002f2711081000268ed758e9b8f4868ad3ac7408aaaaaaaaaccc6a400eadc11d538411289008123aa7040080000004000c00230400000800001180802010400010000023010040820000800000118080201040001000002301004082000080000a05e02ec0100bb04007300880000502f0000802bb04010200000000100000e91c040023010040082000082404100000000023010200081000ac00=true:=by decide +kernel
theorem a83:R 1328 16 0x2011dd38402009dcba0455539aaaa35559d2d500000bb0000059800b3a5802018c770e0076ee1028296693a588076ce0ed5c768e0ecdd03b1f43af7503b57013e5c000000001000ed1c013e5c000000000203b3700039600400000000000000764e0000400000000021d9380000000e580000000000631d8b801d838102884000072c0000000000318ebdc00eb9c081452610080179380000f19d5b8469b9f10c030440006cea9cea1c9b3ceb7c434f2f=true:=by decide +kernel
theorem a84:R 1344 16 0x1401e338f11c00780e0bb9c0534dce6fdd4bfa7ff77deedbc03003c670100eb0401b26d73c5727ef779eed3c2b078ae000000002010030c0003c4700208200d8df394b79e1fbbdf76be1583c37000000001008010000000001e1388040100000002080260d9e0b9e13bbaf765e15800000001e0b84020080003c07110eb004013786bbf753e79cddcfa2b4efdd023ad55555555666331a80077ce03bd71de38273e582cdddb902735dae08a1f2139bb9705dc3921077ae18600008004021001de3861800008040080a65e00eedc0005d800039801cc00400000ee9c201002010=true:=by decide +kernel
theorem a85:R 1360 16 0x43d271e83800000798e001797800534e0e709d4cfa83f0b173caf00c07a4e020eb08080364dee7a2e505e160e791e158f45c000001004061804003d07008084200d8e0b94c79e7f857b9e4f8563cf70000002010100800001e738100404020000040401306cf35cf39c2b5cf1fc2b00001e6b84200808040003cc71108102009bc35e5baa03d21a2b4f2dd022aaaaaaaaaccc6a001e5380f25c790e09cf960b3102ab0484112001e4b8618000000804000790e186000000008040000078ee00004020000001008f1dc00400=true:=by decide +kernel
theorem a86:R 1376 16 0x2000000000a69ca74ac7f7d3a7c03000000000000f39de1380cb9c0000000000f35de0b802032d7004000001110204480000000269e4e1593bb938f8b60180400010040000000000000001d8e339ed7943f9eb79b641ec380040000534e2ba7af94379eaf806007b0e008041050871c473d9f285f51bd4f514f03d9700000010008020040003d870040208026386e7afe509ea37a7ea4be07aee000000200802004000000000200801003d67003d5701ea3800004000007a8e0e58000002000100007a6e00008142a=true:=by decide +kernel
theorem a87:R 1392 16 0xf85c0059bd970208000800000000000763a4e7c5e529e0584601efb80000200120000000000000002003d8700004e8ba567c3e527e9d3e0180007c2e002cdebb8104000402000000002741cf7fca4bc0b08c0300000000073dcf83cf7bca47c0b08c03df70000040024000f79c00000800000000f41de23800039ce9594d79eef8b479d3e0180003dd7001e7bbc37020400065ee00000000000ec735d9328cf1ec2320f71c0000000a69cc74aca2fc7b66c000f71c0004041421d396ebdbf5457a8cf6d14f0bdb7000000e60a08100800=true:=by decide +kernel
theorem a88:R 1408 16 0xfadc0000000000000000000002000200000c0fa9c008000000400000000000000000040000400000000000900008000000000020200103da700000000101000024000000800254c9800052998b80007d0e000002984652ae7d3e4ede058060000007611948393af9f27816018217a5ef1bc0080fa1c4111947ba9d3d7c7e2d5c1603018021f3b801d6006cf95c9cdcea7ca3bc4336c7cee0020001306c9c9cf9bca37c430ac7cae00000156000002007c8ebe3700680003d1778ae02583ad700cc1c0=true:=by decide +kernel
theorem a89:R 1424 16 0xfcdc000027ff9f8b9f6393d788611a76023f370000000d9f839f5b9f978873b1183f270000000000000000000335700023f17000fc1c00000000107e0e0000000000000000020668e000000000000201010fbdc00000002f2f0014d3cb9d4729cf16c0300c3ef70080040364f0e7dce537e2d856018fb9c0000200801081000100121228040003ed700200fb1c01d5b80080664e080fa9c001f6b801f5b800ea9c00000800000000000080001001f63800fadc000100000=true:=by decide +kernel
theorem a90:R 1440 16 0x220000000014d3aeea9ff4ac0b00c0023010040040001000000000000000000110003f8700010027ece0674e000000010000000000000000000100040400000000fe5c0000420407f2e00000000000101003f8700002ce5c2000000000000003f7703f67004002ce1c000fbfc0fcdc0401f6b94eb93df9faf88611806000fd5c001f93803ee70201d6b89d7e000020000019bb81d573f4f29ef16ee0b08c0300fd1c00000cd9c00000000000020404=true:=by decide +kernel
theorem a91:R 1456 16 0x820538401700d15c000040970000000200020438000080ee0688e00080ce0001015c00000000400000808f00dc0000800e000804e0802e80400710686e0a000000001ffbbfe70040342700000002067ee000000000803fd733e70400000000000080cf5c00000000002001fe38000001fe380000004000000000009b867f6e543e3da230001fdb80410003fb700010000000110000000014d3b0eaa0f3faf02c23=true:=by decide +kernel
theorem a92:R 1472 16 0x4008000c000000040f700000000000000000081ce000d35c0000105dc0829e414700040d710040698e0d25c000105dc00413f209b801031c001a5bb4970000825e1049c4107000102dc3f17001f8f801a53a0b3c15700000000000002053840200800001025c080400201051d04de09381021c3f0701047c0d21c01045c0000000000000004107000000203380000024000080ae0000108000020238420420201000000000201b840200800207b881ce0000000000034770081ae818f02dc0810e203380804e068ce0=true:=by decide +kernel
theorem a93:R 1488 16 0x3f600000c002002b00000000000000428784ee0357700042671095c08b00000000006ace01091d08de11388b020fb8001aab8020842e458006a8e0000210380000000000020fb8001079c08b000000010000083af071c08b00000000000000000000000000000836f069c13edc4035370000000001a93b51700000000000d41c0800000832e1081080804000000000830e1008020000000004000000000000000832f061c02034e700=true:=by decide +kernel
theorem a94:R 1504 16 0x10f5d0f1e1db80874e35d70ec36810e870e2f5c160311843a7000000000260da03ba1cb85e3cec4610e1c00000035b7000021bb8000000987680ce83ee3d80c4600010009b0680ae83ce3d8060180001407c2009836808e83ae176e86ce158000000a03e009836806e838f0d5e8238560000421004c1b419741b70b9743470ac000002080260da0c3a0d3c337864e1580001449c000513710020a43e9ebe000090c5c00000004dc3402742e740e76230010c1c000070c36802e85ae818469d88085ee280f8009b860da003a163a061590b9c10b5d010b1c050d69c080002020098367fee850e170e856e1580000041004c1b3fe74277854f0a5c2b=true:=by decide +kernel
theorem a95:R 1520 16 0x44870000000da08ba23b951f8873b118447700000000000002233a22bc447116003f2701b1b800000086ee014d041ca89ca8bc7b08d9b0000020121b38402000000010090d5c201000000020121a38402000000010090cdc20100000000000221938000000000004c1b40f7426702d10dc23000000001b138018a681ce84ae311c16118060441710f5c00106c2ed79c0987681ae848e05a21380c4604417021e38001b03b5e70761da063a11b8c270584601810edc43770004407218b80d7dd0fde1f38a6816e844e305c161180c060000000430700ec3b40a7421717ee0b08c0000804c1b409742070be700c2b=true:=by decide +kernel
theorem a96:R 1536 16 0x42170000200001081c000020001149c0000041f7000001cc000083ce080800e6100001075c00010080000000020e380001000000001b5b8008000000044370000000228b8044df226b800002213880836a700644cf898e0441706d2e14e0bbaaa7555e0b8a2e23018112fc896e0022038368789ee29a283954b954f8ca70584601a257c4a7227b90fdc14e0b3aa87551e0b1180c06893f125c43e705382aea9dd53fc4e73d88c06044c7043d71000d9ddb2381b41472a67446f02d135c0623022638010f1c01b33b647076826e54ae88be31dc16118060225b8876e1f9b80891e01b2ba253c49741272a47444f18ce0b08c0603=true:=by decide +kernel
theorem a97:R 1552 16 0x85ee000260d9563a2cb9567a0615804587000000217380000000022bb8042d700000000002001c6000858e00000042b7000020100000215384020040200000000214b800010808000000053555b846aabf02c030008c0400e601000002000000428702010100800000000213b88040100000001099c00000000000000212b8000dc1c000045670060001091c006dee0db1c001159c003000108dc0006dcedb1c00001149c0002113808aae00455f06dae8a8f14dc000=true:=by decide +kernel
theorem a98:R 1568 16 0x8d2e0465700221380000de9c01a323a20b806f2e14d5bbab7f8ace0b8d2e2301846370440700de1e33b8a68d0e56de8aae349c1611807189d0fde33ba33f805356aead7e2a382c460301c61787ce014d5a3ab4f8a6f199cf623018232390f5c002303b7776e8e06cacdcacfd171c0b46570188c2323821e380117dc37676e8e0ecac9cacbd16dc67b82c2300c21db808c6e0231f9179c0375746278c2e562e563e8b4e339c161180c0623038117de2f38043a700000761b2b0745d72b0f0cc70188c22eb80000000872e00000001171d16de2d3803043870001b8b800086ee00014cabdcabfd149c7b08d9b000086ce000402000004357000201000043170000299573a2c39577a061180600010c1c00ec3b2ad745772adf40c23=true:=by decide +kernel
theorem a99:R 1584 16 0x348dcf1b5c00000e1ddc338011b1c064c0000000e15c080002a0000000008020000002001100006bb80080081c1b800000000000000080000382703c0e577e8d7e36dc1611b360235b801000702e008000800a42450080000100000700e077dcae7d1abc6d382c2300c0024000000000000001006fee01008d4e0002353800001bf38000000000001beb80000000200000000100c600000221b800000=true:=by decide +kernel
theorem a100:R 1600 16 0x11f1c30c000100080447b70008f4e027cb8000000002000023010000200002b00080000000028afa795c232c2f02c030008c04010000000200000002023c3823cb8201c9380801800608f2e0023c380011dde3b380000039170023bb80000020101008023b3800000000808eae004000000000000101c838100004000000004038f7010000011d1c088ce0000012c71ce038a7000011d1c0088ae00473700f91c04b1c6b8e29c2373802223a1eeb91c9c2fd5d5f1ba38ba74b9c63b8b76383c6f731b5d1b1cc9802353800001c4b80011a9c00000e21c0=true:=by decide +kernel
theorem a101:R 1616 16 0x909e48470002333c4e70000000000016e000245b81135d195c00000000e79c0032263c647001229c0073ae002c173e4e59be8e9e05a45b8460181229c000001ce39eb1f17489f473f1cae0b08c44b710108c6e0039b790ce910e580e599e8e3e38dc161180644b7463f03e87000039a7242b95fb9f07487f472f1c4e0b08c03894f189d219c048570000af9cf7b965fa3878161180601c4978c2e000002bd73dce595e8dfe908e3d84601822478200000e65c2bc73d4e907e591e37dcb611b360120dd044770407cae1cc38100000000e5dc3d2e905e58fe8f3e379c161180001205e3fb80007a1c232c6f478f1bae0b00c0902e01020200d8f3b962fa3bf86e3a40785648070c30000001008000023fb8023f382080363cce589e8edf1f3e3d785647e71443c0001306d1f5cb0fd1d7d1efc2b=true:=by decide +kernel
theorem a102:R 1632 16 0x102048f70000000000000000002ec000001000da348e768f47a300c000000091ce1008020002473800100000000000000001d1b8000023010040000001000000200800000100000045c00200000004080000000028afa7e5c232d1f02c030000000000403a2701000917e48b700006bb91a5e28b80528720050ef20742e000000914e00000214c7e1d237cb43c0b50ef08c048d7000912e000000000e81c00243b9221c00011a1c00003e97080673ee48c7000243784857044f78cfe0005359ce7d9d233cb3fc0b08c03=true:=by decide +kernel
theorem a103:R 1648 16 0x24bb820000010005600000030008c024c000000085601200000049670002010000001009259c201000024b38000008002b000000180000800000000806301255c04000200000000a4a79251c2124dc050bf413ebd08492701251c020000000000049170124dc018c0000000063001920e000004ef70000000000048f7020000000000000101249c01247c922e044648381110222001245c2000000102001241c00000400000000048f700008100=true:=by decide +kernel
theorem a104:R 1664 16 0x800500000000023000100000010000000000100002b00000000000000004000118080201040001000008c020000400056000000200008000560000011800080000010000000000002b000000000001000930e0001261c00010000ac00000000010000001401c0402010000000000000000000800002300408008004000092fe4977002008c0004001004957040003=true:=by decide +kernel
theorem a105:R 1680 16 0x400001008d2b08e4bbc94708c030008c02000000001580000000000024db800010000000020ed8a6934e936f259e77bb46000049b7000000002b00000000000024d384020080000049a7000008004997000020000000002344601a569f5e118004080803b0ad6b5ac2b0ac030004040158a6932e158561580600024cb810040008100091081000768ed15b6b45680c8800000002803b401da53e92aea00e016e0046010080000005600000000000001000000000001002000=true:=by decide +kernel
theorem a106:R 1696 16 0x942e000000080020002004000010400000000a0104000002001000820002104a07020000093ee093ce0080000040000000100004024eb8004000002024eb80100000000000400008000042016b9816928e058da70180080100020b6e6926e0586bb8164000000009d3ece9f49cf5cd3a7c0301271c010000400000007372c880000000005a0b6e605856022e440000001403da01ed2a74957500f00b7000000000000400075c0=true:=by decide +kernel
theorem a107:R 1712 16 0x12a1c2000204004000020020100010800040408000000020400400000000000200204000000402008042000008108253b8100000001000101299c0200000020a2094ce040000000000008252b800225238020004a37002093ce00001295c0000008004a27000004a47000650b88000000000000940e000004a37001289c054650b844296c0040901289c200040810000=true:=by decide +kernel
theorem a108:R 1728 16 0x4b2f25938012c1c012b5c8095be40014e54bca37953f28fd2cdd249c03259380102040216944e951e963e15a48b8064b170000040201020004b0700100404a5be942e943e15b241c3b0004af7040201020000102011b42d2b9d2bdc2b48f700c0004ae70400801020004ad702208000a0feceff67cfa4345680c88000000009ddec9f764ff816098464400000000a6c9e764f7a807a803a56380000000000012adc0000000408255b81012a9c004000008004a97004200000954e00010000004a870000000000000000253b8004a97012a1c080810200804080=true:=by decide +kernel
theorem a109:R 1744 16 0x12e9c20000810000001001004b9f000400000000050000012e1c001001000410010000000850022100000000400096ee0000000025bb800008000020000804000020004100049ce0245700840081020021096de4b6700044b470001000412cdc000958e00000044b27011295d2abd2d7d25dd2d9c012d5c000000000962e0000400100212c1c001948eca4f02c234b4714c000000000004af70000200000000008004ae70000=true:=by decide +kernel
theorem a110:R 1760 16 0x260da637a5bba4eba7838061315c02623824c274c070012fdc001315c014008200400001311c00021661b8400a60b9048484be72330dc000492492a3fe40481212480001020020000984e0000660b80260b800000000800002603800000208000004bf7000097ce0012f9c00001000410025eb800000025e38025db8004b8f000025eb804025d38000000000000080972e00012f1c000800a002000025db812e9c04200810008200=true:=by decide +kernel
theorem a111:R 1776 16 0x4d0700804000da5d3a67ba513856992e01933dc00001000410000001360d234ce70ad321c03000008100100004cd70420900009b30dd91a5b45680c00004c1b4fbf4cc70ad31dc4b00004210008000000400265f820051801329c0264b820888111000045758e1325c200000102000802000004c8700808000000263b8088080008428c0000020000000000040118c0000000004c0748c0b519f00c230000000040098ce0000=true:=by decide +kernel
theorem a112:R 1792 16 0x38870000020100108000010200000cfdc0000102000000dadc00000000200009aae0000000026af8001000067ee0200800840001b5b81008008426a380101433c1345c10a33e000000268380097ae9a6f295c1611a6a380609a6e000133dc000000000000099ce00000000000004c574d2f4bc74e9f50cf40602693802040044004000000000000004cc70000000000000010132dc04d07000001335c02004c47976f234a374d174ca749ce03=true:=by decide +kernel
theorem a113:R 1808 16 0x135dc234bcf02d371c0326d380000000201359d2efd2a5d36dd365c4da7002010003697ce975e950e15a6c380600401360c461d2e7d2afc2b00c4800848121249212090900000983622ee997e94fe1589609b2e04d870008010200000841361c20000204000020000001020008000010200000100000000000000402000000000530fa765c3816018460000260d89a3ad69abe94ce0180026bb8000801359c04414c00011a9c00135dc001401000400001359c00020440400042003887=true:=by decide +kernel
theorem a114:R 1824 16 0x271b800000000002100009c4e000000084000000046d0b4e174e2748f70ac030001385c000000042000000036098268d8568d806000000006ddb76e83b82c0300c000000000cc574ad35fd3a7c5300c00230100800000800000004e070009c1e004de7004d67988f35be6278a6298a601801381c020808101b66fbb30fd9dfe8ed01919bee000275924924024048492000000026f386613b30bc35dc0b08c530026f3800100406d305d307c079d493d1d80101001b06c1b42c5342c031375c00000001371c010136dc040018000001026d38004bf74bdf954e0b08d375c03=true:=by decide +kernel
theorem a115:R 1840 16 0x800004e8701351d377d415e5b382c2300c0000409cee0404bf74d3f96ae0b08d415c03200000000014da19e95a6e7a74f806080000000002308d9a4e938e1180608000000000000000a74793a1c00002733802737800a736de68bcdbf9a3e966ea0de01800004d074daf4e7f4b274e874e47000000001b06c1b42c3b42c03139dc004020001b4be74cff4b170ad38dc0300020000983691a57b8569c4e0180008000983691a573a4cba70b8060000009c0e9cae99be95ae9cce00080000001b46c13507f0ec03009cae0841000236cdf7646cf9f45680d393c9c8e000000000029cd97994f367e657a493a8378062723800000010b4c974d8f4e3f49170ac03=true:=by decide +kernel
theorem safe:∀ i t,p13d4 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (A (s a21) (s a22)) (A (s a23) (s a24))) (A (A (s a25) (s a26)) (A (s a27) (s a28)))))) (A (A (A (A (s a29) (A (s a30) (s a31))) (A (A (s a32) (s a33)) (A (s a34) (s a35)))) (A (A (s a36) (A (s a37) (s a38))) (A (A (s a39) (s a40)) (A (s a41) (s a42))))) (A (A (A (s a43) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (s a49)))) (A (A (A (s a50) (s a51)) (A (s a52) (s a53))) (A (A (s a54) (s a55)) (A (s a56) (s a57))))))) (A (A (A (A (A (s a58) (A (s a59) (s a60))) (A (A (s a61) (s a62)) (A (s a63) (s a64)))) (A (A (s a65) (A (s a66) (s a67))) (A (A (s a68) (s a69)) (A (s a70) (s a71))))) (A (A (A (s a72) (A (s a73) (s a74))) (A (A (s a75) (s a76)) (A (s a77) (s a78)))) (A (A (A (s a79) (s a80)) (A (s a81) (s a82))) (A (A (s a83) (s a84)) (A (s a85) (s a86)))))) (A (A (A (A (s a87) (A (s a88) (s a89))) (A (A (s a90) (s a91)) (A (s a92) (s a93)))) (A (A (s a94) (A (s a95) (s a96))) (A (A (s a97) (s a98)) (A (s a99) (s a100))))) (A (A (A (s a101) (A (s a102) (s a103))) (A (A (s a104) (s a105)) (A (s a106) (s a107)))) (A (A (A (s a108) (s a109)) (A (s a110) (s a111))) (A (A (s a112) (s a113)) (A (s a114) (s a115))))))))
end Cp13d4
namespace Cp13d3
def R:=m3f B p13d3 p13d4 1856 12
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d3 i n:=f2f Cp13d4.safe ok
theorem a0:R 0 16 0xcb80066000000000000000c380e8fe04d806000000002010000000000400102ee001010940b39000a48022044a4001570001470004dc0004000000000801384000049c002022e0008000001401380cc00041d4b007b80849852c8e86e1d31d536005ca9b3ec0001ce01af4b084991d0dca005d34c0000018e000b700400000000040100000000000021c00000029c0747f026c0300000000000010025c754701ac0087003380000de0000c00077000080202902006f022500ae42215a62a520000000000000000d3048003840033000000000002140038067d15c0000000000000000802004700006b05d31c1ac229b24d8cfa2b8a254d800dc0000009d36005c10003c1aca000e1365=true:=by decide +kernel
theorem a1:R 16 16 0x151c02000053720a4e424145c0a1e09ee09de09be24b03038f12a5048e4952beca0d1c9254131c42004b74253aa8cd21a125d090e11dd541a7aaab03606837755550233800022115c0084111c810dc410d2184109c107c5444d2d949095052d820383f7003e7003d7000f1c0edc03a701cb81c38377036700d5d2fb068fd35c198337064e8317e9ae000183900bdc005de02e7053d8a4105ae40430731082d851884a0a5c8499202e70800000000005b07417081014380005ae000000b1c00000000000409dc08000000015b800008183a0b8408099c00000000113a0f84080adc10c000b600012b800000000a9c000000000020902470200cd02974840051e8287552a09dd04ce095d54f44f486824f554bed2da091d54668cc66000011b840227000000400000000000000217040e07dc80f381d7038e019f00cb8817700ab81272000fe176004f00771330023a03006e8037200400800000000000000000014701070036e00000000000022e01ae00638034e00000000=true:=by decide +kernel
theorem a2:R 32 16 0x4ab800023d23c0094702126e4124e048b88120e88f708e700c522a22688d705254a015c118e00100469f54f20475470d64747f136a33466484022dc800114e09081000082f0413800072706b70cae0043040f0016c101c0044f844b8221c43b886740b0215c207c407a205c403aa943b3a87170e8e1c1d0d4e191d42e7a0a9e43098e4308de0ffd50b8e82a396c26796c23383f755006e80370590908a00423900800000000218000001fbc1f9c0f4e041b8037b834b86370008607de000b607ce0000104e205c4038103fba0fce081ea6e0f0e0803138343902db8425390c0165c2149cb6083eba8887c72d8111c1db9004100012488a887b721ea6e04005af0a43005870a5b0004007a7110f2e003c781e1c50a886d70241dfc290c0907770a5b0022a4a800876700003af90757249413b902289049486079e1252d81e3892843a38000221cdc0844a8208690c2089e4416d2d84111c92120a7b039387170e0e00dee00dce00dae2a015fc147c24b81df80aee0a2e127c0edc0cd0d8fdb1c1adc3538101a5c000343902017fc2fb85e702b78427390c0159c213bcb60833ba888667818109c1b39000cae191c90063700483178189c041061751484f72d8860720bfe17dc2f38157c2135c86043f075e02ab8426f96c086e0e9c004010000908065905df0a43050a8011525420b8e85005bf0b4ea85970b0ea8577550ace155d541cfaad8d4a835755369b=true:=by decide +kernel
theorem a3:R 48 16 0x5ab80040630234c5a390630841ac8426d46628cc193900000b3700000001419b88164e006302162e6308d649b4193a04000020020160e000000518100810160e0400080000000000040202000200000000000090090000000000a2000057b8002bbc15ce25156e054a2a5c84297c40a0f44d384af9214ae20503a26bc255c8a49288c70573840000008009f70415ae100ac7049b880001156e0000aaf2154e492827702112410a43094f0852d84a382508a97000047a4780a4844028fc409ef44c3849f9028dc409e744c7849b90524a059c0000053380271c004e7820a8708053b8239c4000000011088275c4414ce050b809b7049780a1f0137e09270000a5700000148e402146e0a2f20a1f10b03091f114a091c542bec9094140e010000109f728990279c813ae139e137e8990243ca275b19924a261e82fd1fd13ad8ccc4df64a271311ae6b6d32494269c4020265d546690d5130e98c4bb8967ad8cde7d13d596237fa0fd4d19b035447ba9b5555=true:=by decide +kernel
theorem a4:R 64 16 0x64b800000000000000000020380000c8718ee020030dc0301c00000b9712ae0fdc405ab859380818ce00000000f9c0000315c000462380100002000000002018c00000000002e1d07ae202d9c2cdc0061b8000800184e004000200004251c024200001001182e004000000002018c060380008000000937076e2033745700000000417ce0178e124e0e9c400000080000017ee00405f3810202122e012000003a478000004898bd7002040002072e201ac000080000bc70011ce0d9c4066e8ae000000005db8288420000000800000000113174e028206ae2026c172e0002e1c220241516ee54a8400000016ce000000000002048123840cdc20=true:=by decide +kernel
theorem a5:R 80 16 0x361c8006bb8035bc290d57053d82351c8404305ecacc69381228e6614b6045cb9285c708804706b38040000020d1f00004300005b01e21c0b6e000002010080000730004002d3801aae0080000001a0e00080040205970000004080100000730004002c38006a380000748f000000002cc67b803a3f88020aee2026c000000069b80339c0010008040ace00000000204008034dc200cd70004002ab83a0f8693f41756c030c068b9cc6839ceb639ab361acc67bb0d76339c66bd6cf3e89e3321acd658bdfe83f53ada26fb1996d6262e9d16efd05da6a8cfa0bf47feb0ea8cc00331c004001ec000cb7000000080233810091001000908132c2121422b9265054e00000400000000000480480cb7000004000000000004470201200000000000100043000329c086e040000000400000194e00000084e04024000000000000000084020400105c0=true:=by decide +kernel
theorem a6:R 96 16 0x4000000010c0e20337457000000000000001034dc02040017dc00e971d0e001cee399c00e5703d87238018471b8e2708470bc0c381c194e2f1c8a670bce058060adc043800000007b02000006fb801002042000000000000000400024804021009001bee002000f6418c0a842a445db9534ca330000de7000375c0040371c00001002204295c001dc06eb8040000010000000002100800148e000dc700000800000001002040851b804000000000006db810000800042010a2700000000000080cc10206db8002017ce050b800338800000240921232c0daf0bff248a2268cc922951492428cc0000800000014123880cdd15c0000000400000000010020006cb80000000000000001240204000bae00365c014400900a809428a33=true:=by decide +kernel
theorem a7:R 112 16 0x583f5c7e383edc000f87007b0003a1c00000040c203b4383538000401f4e1d6073b8000000020600000d2e00000041f2e0000000e67000201001f0e00400000001cae00000007bb84020d0e008000083d9c00000e4700040c020000000000000385c00020000150e0014e0000000e07000f570000080206770000002c0f4703cdc0000000000000000e9700000cae00002c1e4e3c5c1e0e0403b7c076b807b0000920176074380860002d800323800010077b8758022600001cee000000000c6e00000401dce00000001008399c2010001dae000000000000395c0218000b6000c4e0080008003b1c000001008391c20100000000200838dc2002000000eb710044c000100204004200242452015000000075380008020e27080400c2e0=true:=by decide +kernel
theorem a8:R 128 16 0x20008047aa79201204851466948041552aaa8f671d8e955183ea955182eaa8cd554660021ae8008640b0f0cbf02d902c1c32dc874726ca9416b91001000908121090a1cdc93282c7000000000000000047417008100200010c70000498000001c9c200216e0005080000871710200e010a7212e930373c353c303c1b8e1a8e180e152e1c1d54409c02208e11087000bb0054c1bdc080083b8106700000000010dce20405c0020ae000000a00200208e0206e0000010dae021f60ea9e0409c0000080b800000000000204ee0100401c002008d3ea9e47d823aa386b23a3f89b51988cc8004401408114520000b03fdc0fe7000000000000e9700000035b8=true:=by decide +kernel
theorem a9:R 144 16 0x465c000000000000000084020fee0000441c2230e00000000001000001f9c000022ee0000000000000008000056b800c38459c02000000008ab8000040103eb8000000000000000000040080019800010000000043db880cc4004002a4482b90242121524ca33000000000000000021008020480000451d0113f089b91483383d92187e47b2430dca2adc940bb811370000000000000002000108042a9c01000000122124244112f0c2f2488224e184e48a5452490a33020ce00020000000413b880cc443c220e00080823800010ef200010e7200f4e000000638088b800080088ba021fe10f70548903720484242879724ca02dc0008838443dc00000000005b082003c380000000439c0040000000001080408001ddc0=true:=by decide +kernel
theorem a10:R 160 16 0x10005004000000000000010000024ee02000840a112252a2480000000008444660000000040047bc23ce0000218e0ff71e8e00126f0c9f00024ce192e0116e0000113800000040003f9c79b8020084538019800495c000119700800000000008402112e0092f824ae005800481c0473c238e0000214e0fd71e4e00124f0c8f000248e190e0110e0058000f380246e477c8df88eb91b701611473d8110b721ae425c1f8e3c5c0b1bde4306bf89178ccf18fe01816379cb60d771227198e31dc030af710ee219c0b02c7b00c075c17b81c700c485c00481c235e11a702020ce0fb71e0e0080210ae008fb800004000000004238019a40222e82463d48c3aa4d552a908751f4e3bdd05aaa31bd505aaa319d5106ea4d5034e948042aa555268f971dce955189ea554623aaaaa8cc0023ce000000420100000000800413800023ae00001080400000000420108170000b08e391b74469c076b87c3810c359c00c21aae1091772d88b3832dc603915ce201c0b00c1738197=true:=by decide +kernel
theorem a11:R 176 16 0x40027ee266e014472000cc02000000000200001327020000000000002410200000000002000f3002262e0f30050dc220a1380890282efb0921280eee5e13f713c7260e7981004f9c80101210904cb0f349eb844f1c812256e5249b2b4c86689dba8124e9d49cbaa4e1d549bb936749ab9347266e4c9d262e4c1d4973aa4b1d5292f719d8c000000000000008200000000000000019844b9c489866044b5d025455554aaaa95a6ab1319a80000000000000198044b1c0ba7f81000000000119d8c8292b73a7f84012a704a5c01260000049dc40000200220000a0200000000000094381000410000000000011082040=true:=by decide +kernel
theorem a12:R 192 16 0x579caeb95c70115a712ace053dc252dd14870050dd276e492d7200800010000000000240001537056dc0800284e27ce000000ad3801980000000002b2e0000ac389d38200000008000400000120800006600000000044e5c1000015770012ace00084a555c214aa3800808012080002a6e0152700080000004108008040000545c0000dd8000138700a839001008014f7000029ce100000000208000000535c0000000a639040800296e0000200000000104000000000020044ddc1000529c01497014870000420013cd28ee10a519c0479905e6501c4d9c10000000000000772f20840019804000000515c000119803cc0065820=true:=by decide +kernel
theorem a13:R 208 16 0x26602615c0000000000004000008308e0000000609c205d1cb438000c1b800000609c0605c000000000a0b9b8008000000300e025fdc0000000080000000000800bf397272cce0204000002000a002e2e0000000000017e7017d7000804079d4c170700000000000002f8e044cbdb8000800d6116570000000004000016d72c4e000000000000000008b0b845e9c000000000000004b0b800bcb8010204210f306b05e1c497b8a506641986642eee02048a98bb384bdd4d86642eae0100002e8e41737020b938b8b82e0e20b7ba5b9c2dae525ee414944c82d8e5adc16a70b4b80168702cee0b3382cae2c8e58dc2c4e2c2e44b9c334662c0e000afb800100000010000400000=true:=by decide +kernel
theorem a14:R 224 16 0x400110000420a00000008000000000000000324e0000206980000000000000000000401083d29c00000000000000002000000000000006980000000000c8ba28320e0c643184c6840639d0492d720641c020000000000100063dc01000018c00000200000020004000000000000002000431cea00810212f4c70845241e600635c00631c00000000000000000b6380062dd314e0625cc438004306e000017972eee17572d6e002018770000000016a7000c23820c3380000001697000=true:=by decide +kernel
theorem a15:R 240 16 0x114f4b810427a1cf3b92a4a799c95f620104f48701db70a709c008903cae00020825414aa0ccf239e3713772698789c00003c2e4202114781c5c5ca2a1574c2170713671244010000484050a8097a538211524928efb8a028d53bce775d553b8e76dd553b4eaaa5374e6a9d4b2baa1d97020001d8723aee48242a4951d671a372a4952a372e352e50b2389ab8979a8eab828094a9d474e9baaaaaaaaa749d2aaaa9b874d43aa5bdde6a3a2e0204e83aaaaa73dce73aaaa735ce63aaa58dd268eaa9a27332e9cb7394e0392e8e439c7738ce9c57388e9c37384e9c1754e039bf754b7393d746f9cdeb80de38020ddb801091d30dd384dcb9b8728046ddcdb39b571337126d1d2342e106cdd966c9c6c5cd838406bdc00d73900122c35aea2e2e358e9ab7279afb0d1b806a9c26a5cd439405b5c589c4c9c4681c0d3b8002010034ce4234ae408d238d1b879a689c685c681c122f4e48b039497b92a4a467dd0220679d5a6a99d752671d69aa99b7334eaa9997599a96074cc3a19770100cb390a8a86680655c0651c0c9b8040c938000a80193700800000000000000000=true:=by decide +kernel
theorem a16:R 256 16 0x21a705040090424502fb2494000000000200000d638f3000100102042021971356e5f6500cc0000000000010cb80861d0bb83a938400401aa70080042ce400855c8900200120a70000800396e6f9cd8b80b638010a3884dc424e845d083a41ee20e7504ba08753fee9fd754a7d9d3e6e9e974f2b9e2753bee8ecb9d573a2e729cdeb9b07552eae5add276ea4b5cd3b99f7197720a045020d720400000000000100819c07e9c20c703e4e8000e4b9bc735ee005a5c4f9c00049249505b92bec42000000805185390e0044820a7412e821c2207742067043d2dc0fc38200ef384ebb9d471bb70a40ae4811d44501ba0272402e009d388cf38410000a49115200727a5b80200eeb853a6e004481ff7040015084a0a550ff389cb934c027f5c0003f8e491fb7214844210a715c10b9b91232ce200fd3889f97007e1c128544091f770a711c04a821152490027d9c0003eae4a9247d1c854450424a73dc2859dc894ce387cdc07c9c010f8b9f070013d21c0771c2739ce1b88b23dee011ee73dae7b1c4e1c491a57083d6e9ea7=true:=by decide +kernel
theorem a17:R 272 16 0x8f1c000001d3001376e0000476e000008e9c0008000000002100000011cba387000200008002327000000000000237746ce0080374e02317000000000000400401b6700022d711ab8011a3a337008464e04118b8a30745ee486ddcdab81447000000000010008b9c1b470116b80011638010042050814a910330456e00454e114b81160000000000000001b17008a1c113b9133a2571160889c0220700869c200360e0110b820448e4580000035ee000040088dc000000001000000444e040885c0000042000d738001103800021f70021e7022c000004000020000043ae0021c7436e04580001000000000000000100006b5c03cc00=true:=by decide +kernel
theorem a18:R 288 16 0x130b80008000001283a4c700400800ef380000000084000000280200eeb8002981c52002a5f700952f384bae0a40415082020010025c7012db80010050040041000001004b4e000049ee92dc0008915c0025971dc7012c3800095dc00004ace012ab8400000140100edb804a8e04004a6ea52721024a052358928ba0012941d554aa93dd557da55223aa377430eaab132f6eaab4e269b24e754935d025263aaa92dd5382ea8d9d0bbaa929d24b8cd000000248700005004002080048ee00084027a61d49c21974ed392d320332923382095555522baaa44755555f6bd355579a0121b8484e000000000000000006f9c000120b9203a3f70011e38476e00274c06f5c046ae0458e1023e70000378e008d1c0000047ae0004000000020008cdc0=true:=by decide +kernel
theorem a19:R 304 16 0x800004000208080000010000020040081000000000100004eee00040915c00000a4f0e8102aaa953bbaaaaa55223aaaaa97d74a3ba94674202280408442781c08bf3a4a3390276702020000820020020108105148c63d29c209d5c20013a384e6e0008000000000000004e4e9c5d3839026f74dce9b5c9b1c26974cee4985c53038257752a3a51749ae123b85233813bee40a65704d6e10000000000999c989c025c709a9d000000000080100000000002802028c004d2e00134380000200294dc0008008080099dc081333800800042002014cae44c8e00552938490e040a05204c6e04c4e812122a28ae=true:=by decide +kernel
theorem a20:R 320 16 0x24c00802101082891080142ba0a847506e4a24aee1e97324e6314f70284700000000212ab804207a1c02a8370940942504e1e774c629ce10004080840a05c4f3397d940330002408000400000002000000000000000000014039013f3810082795c04fae04f8e00027f74000000000027e70000100000004040827d7008002402502a90cc5480000000101198080000000000113c8e20660a53827c7004212149e3753db8004f4e829e5c909153c38412919dd31e270521c09e5c08000800108003c2e0=true:=by decide +kernel
theorem a21:R 336 16 0x2967002004b8e0526e0fd38022a6e029770040a5dd0a55c522496dc3f2e98c549c00a59c252ae00014a384107e1c00008502008202000149b808000420201f770080080488108a4631424a0012aaa95557daa55472e871d5552feeaaa952812aaaafb551c3a1b7554938cd100042084822c29174940199029070040000f9b80a25c093004250458518e7c9c014438000a3dc014738000003e2e028b7024c40a35d024492d387c1d318a8b8001463800004200965c1ef7000000145b80000000a29c01ed7000228970028874020810961c45a87750ce10f739ec70c62a0e=true:=by decide +kernel
theorem a22:R 352 16 0x542e0400290880aa84205201503800000008420020170000000000014040000000000020800000000000100380a7dc0814f380200013fee029c700000000028080202052122a198204001400014eb800000000021002100a71c02000920241548662a40000000000103313fce201029b74aa69d5553f3aa607476e881cfeba63306e559d260a69c0000000802103f8e04a0102aaaa955552f3a54cba3a743ceaaaa605d2aaea551d0808a011084bae22c29873f6e04609d2551c=true:=by decide +kernel
theorem a23:R 368 16 0x15d38ad1c556e000001120ba2772137020f72bc720576e15d380acdc2aa70000137b8572e901d1339093883dc189715e702ac7552e53ce536e05483942ba8074f4e9d9d373a6d72b8747ee895d08ba107328eaddd5b39917310e575cae392972b570ad1c566e0550e00004a6c71161593a0e704ac5c0930000040000106b82560e05052ee95533aaa554feea9a9d1f3a247418e98cc3395b749a50012aaa5555f6a5547ae88dd5530aeaaa943180108402558055ee92803322000404042055ce282dcbeca019802ad700008400081053800ab1c008400042a170412e0155b9553aa9755438930b91e38aa572a471503a087326e641c569c0a9dc000000084103b80052ce12a670000801040ce001552b8014080a51d02a10174c815c159702a4700020000000151baa270000200408e0=true:=by decide +kernel
theorem a24:R 384 16 0x10000400020010400000000000001001673963b82000000000002166b80022001653963381000000000000198012c570134c000598e0596e04002908055423320a46b2000000000000102ca708196004040258588e200b25c80042c87200032163b96338ac57222540896018b11c92c370248800000000000000d600010961b8cb1ac085018584e00400582e00000310b05c0020042a815240000000000000012c080208000000000002000004000800800000022437454e00480000002055ae000027470b01d213a297216700c638afb800000100004a73711615fba15704af9c080aedc0054ee0800042bd70428e0=true:=by decide +kernel
theorem a25:R 400 16 0xc10bd1c0000000002db700001015e6e000000000000008001793800000000c0bc5c000000040039f2c2e4704000000000c05783800000000040000000000d602ea702e375b2e000000002eff023309b000000000000000c65aeef0002800084b61c2ed70000c60206b2bb3d358cd75f821733a94d60000000000005d4e00412c0ba5c080450b85c000000000000d600004b0196ba1c0101096ab800000000000000173380d6000012d270973b800000000002e6700569385cae00400000642e47022e37288cc8a879ab89c4b00c2e1710b81d5bee501905bceb75c0b71c5b6e000305b4e2d970cc662d87359a9ad775ace2585aae5a8eb4dcb49c93000b45c001683804000c080400b2dc000b25c42002d0700cc000000000800b3dc001643820=true:=by decide +kernel
theorem a26:R 416 16 0x614e00c25c08c21c04400c1dc2582200f30000030670c15c0304702211d07c0110001840c0dc8000818139000190980b98038b4c92a51157fb8112c031d11d5fce092e77280c8017eb81005f8e0000006000000000000017e38100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010857db80000000000002fb7002010024c080000000010500400000000000000598e44d7d380000212f9700000000000000817cb826b004002c3708d6000018017c38000000000000000000b79c001a0305eeebd9c00117938000bb5c000180c5caeb75c0405eae00000000005b8e=true:=by decide +kernel
theorem a27:R 432 16 0x41358010009ac2e7700308d60cfdc00041091282954332f4e58ae5a6698cf9c000067ae420219e392294842b0d7276249249100400012100cb2676e1e6b0c7012b3a70488a332920ce5c1000919c399bb8000c0312140666ce66ae29110225806496c3922668e280aaccdd993aaacc5d983aaaaacbdd55584bb047557cbaa465ce0000265ae420f3201932c731f72a495290ba0f958ab8960194956bb94064a6b2aff74cadc1023334aacb4e6a034069638ecb35aaa3354d6d365af3525a0354d6cb5c4e6b5aceaa0000000000080420200135819538018400000329710ca1c4102012c018213a1780b85c0184000000022327703cc040326701011110325720002648e646e4000300c953227321714924292c84225806496ab92000000640e31f718f38c75c41111042580310442580302d4700613a23890080092124091158e3958db958d3927992cb3584292c832c92525940612e072e88e31972000098c39082403262ee62ce5492a54ac55c844b00ca4ab4dca032519957f3a628ea626e0624e8fed622eb10755540680d61eeb0e75586bac31d596c2dd549680d519ab7dd01a33=true:=by decide +kernel
theorem a28:R 448 16 0x36b70201b0b80030019c381002044080003081b53b6976d0e46cee81b338200d65c135472698e45365726c8ea22d8ddb13940c91c2c61d88b80300b21c4c09c0000008031b0b808019bb81020021041000122924454b607001240c8dc2b107002241afb8100001a138d31c403337020425802044018000c20001100084b100001993810200210000000000008042008005035e7003080d75c00d71c40018800041020402e47108035b70d69c06b2e0005980111ac380e601008080888806aee006ace2080062000104440805b4e211000d55c6a8e02cc00cc5c08810003537006040106a4e006a2e35070843cc040598019838102002100000068ce019b3810212c010200c00061069eed39c2069ae0034c720080644e163cec6dcc29c0314d2dc9a53a88b497690e01b47700b1dc4c05c000000081096346700cd5c0808018000c20d15da23920686e0093427002458524d05d452c7dd8e3ba57b4070ca1c642e163aec69dd2bcc15c0b8dcb65cb19c4c01c=true:=by decide +kernel
theorem a29:R 464 16 0x38670000e15c201008698802200e11c800007338372042006399c139c0b8a5966b11659ac90b2c2cb6f2e09601915b4d6659743915b4d665855b1c0390005d9bfb908019766fce6fae5358664b0b704b00d26b37c72358dedc80004de9c840019249524f3256f2e2892cb17a17922490000000802c29c000000000000001bc3b777000440612e01bb380100000000248101843800000000000001021bb3800081030770025800000000010860ce000000002000c15c00000000000059ce037576e8e020003047001000dcdc0003104000011b538005a7bb457000002580c0b79c003727037171b83b6f76dce36d700326d2edaddb43935f706bae05abba0196a4e0334e73447167ee67ce4ce5d668e22cb9d95b8192b858cbb14712c0304b95cb75cac97019280cc0dc212281140000002000000c4dc000008881012c40000000000001006cce00d6dc36c7000cb334d73437000000000312712c03000b6dc00c0000=true:=by decide +kernel
theorem a30:R 480 16 0x110039070030010000000000000000090038f75c73803038d700038b700030080712e03847700e02580dedc0192b8a3002010200100000000000000000000000000000000000000246b008100000000000000000038d702000000000100e31c00e0ddbfb8037a700c91c0100010010080000014010191b80000000020010166e19c04b0000401100000d600008400004400c0716e0002201c538018000040108000000000000065b8570000801008000000000108008000000000000e09dbf380200200c89c000000000000042001c0bb7d7074af040190b8038970020008a400ae21c025e6e1dc29659ac24881220800000000008cc01e60032c19600=true:=by decide +kernel
theorem a31:R 496 16 0x2199020221000000000000008400400cb358102100000000000202004595388000399700730e00000402072ee01cb39ca3810037b71d0bc000301cc381000000000810083937000de9c0000000000210800652e00e5dc0100122c284a951194385d4e800000000080008820080000000000801003cc1530000072ce04000290ab002b95700a950bccae49c20891090728e40001393720040324924ae49c45722e050ade5c90425d2e5019280c8000000000040080000040800000000000000000200000000000001400082000000000001240064ee0eb5e00000000000008040002040c99c04=true:=by decide +kernel
theorem a32:R 512 16 0x76ee040ed9c0040002100100bb5723b4700055748e14204148c641d9b81d93a04848a903b1700020000000023a1773ae0001d8380199b80000000010ab0000000280033270000baf714800aeb9c02acaeb5c20a40404a85008480200758e03ab70002000a000082000000001d53800001d03b9c7000400198b80752e00401d4380000b3dc3a770800000028001983800000000000045d1b8000200400000000010108201d3381001d2bae91c840e8dc91994148d64a744e8004ba175552aba075552ae7dd5bc3b757555898cd7d3aebf555a713199539e740973aeaab9c755cdbab7776e8eaafa75d7e334734e00084027980432eb2f725a6400000000001000100408=true:=by decide +kernel
theorem a33:R 528 16 0x1e8380018c00002080000000001240a980cedc02002010810cb119922ce9c12000079ee0003ce700800180f35de538006010003397100079ce001000000003cc7792e0008000670e000000000402000000014000cddc0079ae40000399e6390210031ccf1dcf15c52cb3588b2cd64842cb796e09601915b4d6659777915b4d665848f29c8002ecf25c8400cbb3c673c4729ac3325e43825806935977792000000000000f1dde338000200cd9c00000000000000840000f15de2380403357000f0dc2001e13800020000000000000001e0bbc0777ee40ef9ddebbbc703b9776ee4ec5c5d7b83a870ae99dd13b9e71d4fdcd39cb382cd1c976bba9f82ed5c1ddb84000000000000090000000000000000001db39d9380758e1dd380000000000ee5c003b870000040005d2b8002000100=true:=by decide +kernel
theorem a34:R 544 16 0x3dc7007b4e04001ecb82cfdc01ebb80001edb8000000000003da7000010000000f61c0802000000000092010820000000000a0085dee0f65c040f61c85454bbdc661ebb80400120120aa4331524d80000000000033b1897a700003d67417aae4f51c2442bd37098c3897276cf9c44b05c1eab81000100021000cf5c00f51c002000000009e9380000209d80000008000004000080200000020000004008000000020000000200420678e04f4dd0205e93aaa95579af370ee9e6f45d5555519a3355a6a=true:=by decide +kernel
theorem a35:R 560 16 0x1000000001000c00000000000103467100300003eb70fa9c08b0000000000000000034570003e973e877cee22c103e470f89c0092072ee03447000207cce458080000343700000207cae000000000100200007c8e00000000f8dc0684e0003e2700000403e17022c0000024000004000000803e077bee04580000200400000000001020a0240000000000010020000000408008010022a8b35c000000000000f79deeb83a57840080682e00000000040d01c02fce0400000000000008400001966b020420000000000001ac00515cee=true:=by decide +kernel
theorem a36:R 576 16 0x1021d4b800201381035370400c000802e01001c3ff700021d4380352710030200381000000084006a2e007fee00000000043a77006a0e20060000000000000402000cb358100011000003fe70ff5c00000000000000000d3dc003fc73fb77f4e007eee0fd5c0001f8b87d8e1a7380040fe5c0001f8380069ae0000004fe1c0000000000080001fbb8040000003f6708698e0007eae0000009fa38000000004001000000023f377e4e00000003ef70000fc5c00fc1d0207dee0542024b4b704000000000003ee77dae0000200d29c01f6381000a42015503308148000000008400d1dc0=true:=by decide +kernel
theorem a37:R 592 16 0x84004400000000000000420000281021000000000000d600422d79c08040d7425031c84493f573e273da7231aebdc38b712c036bae25e4e80c840c70000000010800d71c012000024804249fa39f0b924aeb5c45816e0e29c225806084bc5ca032501904097000000000eb1c004067040035b700100301029c00000205380408700804021d5b8035a7100300204b85021c04077082000d65c000000100000000200000080001019c04000021001ac383ad78000000000000100800102040412000024810849f9b9f038a54454908412c0321525e0e42a4244800248424fc9cf7dca8c6482580695015c9000808e0100dc0008043aa7006aae200600004037000400d51c00=true:=by decide +kernel
theorem a38:R 608 16 0x20e38008408044137001b4b80836e834f065d0fddc60bba0b394e61ce35c01b6875f8e96838200380000004200367700204b85061c0018c000006cce000b05dc0063408101dd02a1038c7276d95c104167000800000001055e0a380010000d91c0209b81000a42202aa066105200000000000d85c000000000014020000000000020800000080000360700c138102093a08bc10700601f2387eee07a8e1d8b8025840f700036bee00c00c081ee00000000000207c6e01d838102001d0bc00030000000000000080400659ac0800088000000000008401108000012000000012000040e70000=true:=by decide +kernel
theorem a39:R 624 16 0x10adc4542af2153840000014c628463a10a9c008000000000000000000000000000000000000000000000000042970000000000000000000000000429700000000c6000c60118c0518c146306663531a008800000000007fce7d6e0004000258060000800000000000041d7000001feb9f53801e1380850e0e41c04b00cdcdc017c3801800084ce01001c020201109dc006e4e0000212b800c106dc4127000003fc73e97000200012c0337170436d70200213380212b8000c041a71045c00007f6e7d0e0077ce02123838f7012c0337071b6b817bb801800838f079e0cb8820e5035c08064017019fd39f3baf71cf59cf41cf3dddebbbc7108dd732eae39d089c4b00db7bb6e7610bc20700d5ece01ad17019613883ee4040a704a0c39050493f973e673db7518cee9c825806db1ca5e8e0191200004900424fe1cf95c5222a480825806092f372152120083ce000879ce0408036b7100301075c000108010006d4e0=true:=by decide +kernel
theorem a40:R 640 16 0x200024880b0e66492c4a7241004d0db125d882eb0ef12ce43456a243a015561b7b558698dc6aa8263b0db0b7382e9b881e3388fe8ac400012012241251013436c3576237ac37d81a2b100100090e304802413436f3868eb0cf4868ad01a88ae08106223b10dd5969cd40680d884ec417659ad880e9ad19ab2d79a92d01aa6b65ae2735ad6755e98f0fde1f3bee1eb8878f4b21dbc3a77dc397870f4b86ef0d9df70d5e1a3b0cde193ab0c5faab8cd430f2183800000000a6bf5ccabafdf32beecbe0580c464400000000000534ca3a653d0adc0b08c03010c1c080000000006c64dcbf3d0bfd0a9c0b08c217b800000000000000000000000000022000004c6210000000000085ce000000000000000000000000983685ae85ce852e058460000000000216b8000000000000000000200030b1c42000000000810209836e94e5f7e859e15a03=true:=by decide +kernel
theorem a41:R 656 16 0x1048d8e00404c1b46b74657316f04770ac03100800924092482c399924b0c9c6404d0db17dd8d5eb15f89c0d15a8d2e00aab0d5673eeceac331aac331aaa098ec37191e2f3c64f8bde33818cc564687000008cee420f32019466746572a49521741f2c64712c03292ad77280c957fba8c6e8102313aaaafb630bc60755557db17dd8bcf175e2e3aab16dd8b4eac597408008b0e4408010400000760187687ee397e218562457722b3c5578a8eb149d6283ab139d54e7123d556f6a3b098ec77115e1f3b14f395e269c860315908408020000001d65dd37c1b43d7313f10c2b1d61135c4537000003b0da1e3b12f393e2185601862938466600a225584824924004d0db111d8a2e9c7f132e43456020024b3324940080013476e0d886e9c6f4868ac58a0e046661d60a3a4384920092442686d876eb11f627fa43018ac8200249248a01000268edf5b0e9d621e90d158062738009249201040009a3b706c3974e2fa4345620089ae23131cab3a4384a1560902424137c673870e9c4f48680d01881000481625390049202686d884eb0ff625f897721a2b=true:=by decide +kernel
theorem a42:R 672 16 0x209221c040404c1b489731f731ff04f70ac03000488700882220260da41398f7a43b8273856018000420889219c0080983690ae902e63be09ae15806484720000483721079900ca413a40b9524a95f65359485d07cb1a9c4b00ca4ab9dca9280201201c42258fee4409204e6bb081cc920268ed3aaec79f595f8a072da2b163fb81149875810e309204124884d0da751d8f1ec7ef13ee5b456410008922491001000268edecaec7774e9fa4345620000910161eec2163e3841004d0db1f5d638eb1cf13ae5b456204001202c7c720092404d0db1d9d637ec7b7138e4345624001208044619248202009a1b63d3b1d5d635e26dc868ad47977a63881063c3b1ddd5969cd4ac76763abb2cd6a6b466ad4fa63b2d79a901abf3658d6a8008e8e04737238b89096373842424b1a5ca09a3b8d0f18dd8cf9d1f4263a2b40647370800201044408098368cee8e4e3a1e096e158064717080000441123838098368c4e631e8dfe094e15806018dce002492ccc92401040009a3b706c6174e7fa434560008d8e011044404c1b4667317f46df04870ac03=true:=by decide +kernel
theorem a43:R 688 16 0x24eb840808040809836678e653e93de144e1580600104249d700809836938e934e651e142e15a7649b70000010100c9269ca150a6b2908588ce25806255cee492a00000804080404c1b33b7499f327f05d70ac03100000000810804d0db267e94eb3af64c7a2b406092ee00496f124a3822201204209bd25d92b9df76d6ce7d9a7a171d019259c100400000983615999b9927a4af82db8060000000137497765732375acccbc169c0324a3810000001306c779d6b338f493f059700c000000004dd25deb1dd75accdfc161c03000491700001306cc89d6b336f4927056700c0008004917000260da483990bad666be0aae018091ee091ce2463808011044110130ec765d213ccbbc151c2b00c91ce100000210081020260d8ec3a46f996f829b856019231c20000820888098363aee907e917e0a4e1580600090ce10204020404c1b32c7320f48af05070ac03=true:=by decide +kernel
theorem a44:R 704 16 0x800008016662cb6700549961eec20004d0dad21d9a0eb48f14ef03456000096ae0401810960267b810001842673ccd701331c0100040324bff97ef2d1c124bc321de3db80732fc1249c321fe3df89732dc14ca74c973321d2519a63b8098ce0004be7076031dcb1768aed17c32b8ac061315e623a61bcc2708983e4c170201024bd70101076130ed2c1cd11cd13c191c2b00c0000004bc7000000da57b9a1b9a1f831b856018064c17000092edc040404c1b4ae734274c0f06270ac030000025d38009836e99e966e682e683e0c2e018000101245c08080983695ae68de97ee0bee1580697cf2f5c04bc700976e00412e9c3221e3e38972e4b870cb7796ce006131d86e593cac796af2d1c53385e7018ac0603000000966e04964e0212c04018000c212c5e5838095ee00a57792b9c009295bf2b5e563849c724878642bc7a712e55b8939e49070c85f8f5e01cabf04a5539952e032552a1d29dc0094ce0000400202015d8261d8f2b99ffa52f85680c94ae00002948e0359e89e8127a26ca946eca2706619bd0dc3304a1704a0700802008404c3b1e2749bf33ef0a570ac0325038400200801020404c1b1e1749ff33df0a470ac03=true:=by decide +kernel
theorem a45:R 720 16 0x13a1c00002a4c09dd0359539fc26ca9cee219bbb0cc001399c09cbe4e570108589ce421627788268edaeb9fd76bbe7f7d156e8ad019395c0000101008101306c7f1cd73d393c2a9c2b00d38bc9c4e0100026ff844d70137dc226f8009c6e0029b5b73f4ed6fcfd783d3806018062009c6e04e1f270b820540216263810b133c02694dad39f976b5e7e7d0f2e80d0189c4e4e1700748700e3010e300263f0e6b3e9c1e0f0e0180601826fb820001008100809bd63eee9bde6b1e0eee018060009bae04dcf26e389021258dce424b1bbca09a3b6aee7d9dabf9f6f43b3a2b4064dc7000004080408098363eae6ade9b7e0eae1580626d3804be70076031db4f769ff339c35b8ac064d979b0e9aef359c1355c0497ae040804083b0987669ce69de99ae0d4e1580600978e0000000001b34d734df4cc706970ac0300c9aae1004bb702040209a8e0260d9a639a67a69b8343856018000972e040020260d9a5ba6939a5f854385601800970e000004c1b34a70acd2bd33dc19dc03000125bb8108820404c1b34974d17349f06670ac03=true:=by decide +kernel
theorem a46:R 736 16 0x1413e807a823d007274ba733826ebcd77986e94df287d41bd23fe407c7478a8e94cf285d419d23de403c74f8a9e00eca6db9d083b6ef421e2bdc43380c06030180027ff93fdc0026b3cc270010010130edb6ba0f76dbe83fc0b08c0300271b813f7c9fae0902a010b14dc0858a7e41da3b6d8e831db67a0cf441ba2b4061415c0000402040406c0320a736af4f2f08270ac031411c000080204020404c3b2097369f4f1f08170ac03050372813d017a00e4ff70982e9aae049670c7178a0e0928e1918f1fdc4fc727d3867cbcf7703b0db5f7410edafdb47cf5f9e1e2b9c40380c56030193f9c000040804080983640ee6cfe9e9e0fee1580609c4e4fd7001d603ac0000eb003640ce6cde9dfe0fce158060193f1c0000200101306c815d3efcd97c2b5c2b00c9f4e080000001306c811d6b364f4f3f07d700c9f2e000011c1c2208101306c80dd3e3cd8fc1f1c2b00c59eee001d60220e304402a4cb0f76100213436a02767b7ad8bc56396d1593d5c4f47000c0003011004f37020400018413c9e78bcf07013bdc1277388f6d7027038201e4c980e0926e1916f1f9ca092ae18def13dc4b20a76ba76399d6e928cd3a9c00010001306dd2dcd87dd2ddd4dddbfc03013a5c00040040100a098763fee3ffe9d0e15a03=true:=by decide +kernel
theorem a47:R 752 16 0x28db828d38000800400020104000105441c1465c00450205026b20d654f9ab43dca000007ec0000018a30e200002010ac00000007ec000000c2000451871002000615800a8bb8814ad16755555569a9ad35aaaced54d6aa9455c001ac081ac26b0e88e08cc5051470000281002a11103d11ca2b08d62888a488a00000080001040000113089810289b800001000020040040004150e7051270003445c082883b43dc281482873a8a50d7004154555536a8000001417ca0ae0026d3cc67050cf08b0e0a18e1163c00018a6dcdd0b3b73f42de116e018060a12e027f38080204020404c3b2147372f50bf08970ac030050870140fca06e001365e62b80115dc008afe014130edb8ba1376e3e84fd429c2b00d427c50970508700a05e50270009b0f311c141fc22b38283b8456f000761db707424edc3d097844380601a80f9405c00200000455700022af80014db7ba1176dfe847c21dc0300c03=true:=by decide +kernel
theorem a48:R 768 16 0x14a1c149dc0004002000060010082000080052670003fb02006a140a400350d6aa000001fb000000c00800001009000a4ae007cc6c6041acbb6c61409ac8cc1aca954a52470200148102ad8c2911401002300000400000000000000001023a46e23051b75481ca3ee3475c0d1a74345dc003a2aea28e001a2b0c6b449e86b8081000040000000000000000408c5227000000000001485ca36e000212a1409ac835953e6ad117285207004001000081000100800560000000100800100010200002b00028fb80100100008028b380001479c0000c2b0002002020100080008200002b00003475c000a1097acf846b140105410280488a000046051c702008020800000208101=true:=by decide +kernel
theorem a49:R 784 16 0x2aace2055555587335555504f861b35d557797ee7fc6643457d07d551fa0bab60186154dce7549ce75b199cf96b361accc36a8bd507ad8cde7d13c66acb3d07ea75b19c4df6b36266a7bf41769aa33adfcfa7faa0054e72a6b952dc57606a33862438813318edc03a4d7795ee7bea27d3bf4561535c06ec00000400eb01004c1b37f754c739dfa85f4e7c2b0a96e00dd8000002081001306c931cf27d52bea1fd3af0ac00000005487104080098366fce78dea92f503e9bf8560000000040548710401306d51dcdf5cf13e9ffd36f0ad5467102aac375aafb3faab0d31aa827c30d9aea2bbc8f737e33a7de8afa0faa23f41756c030c2a1b9cea139ceb63339f2d66c359d41761aeea03d3f7ad8cde7d13c6711dd5962ebd16ffd07ea75b19c4df633a7ceb36274f5da78fd05da6a8cd519f75f53b7eb0ef12e3a8394e9f974e5f974bea0f4e1f974dde9b3ad35fa69fd13df6d337a64efb466000a62e225307085a5ce0a12ab010268eda58ed1776f7e91bd21bd27ca60e0804010009836a56ea2ce6f5ea5fe21ba4faa5ce20555555873355554131d86cd74b5dbcfa44f1990d15aa58e28115a56eab55555555555554d66b5514a9c00759f00062943800800180d257010006004152470294b8102000500000000=true:=by decide +kernel
theorem a50:R 800 16 0x2ac3d4870449170260dab6ba8c7ab738d37059b60000000000002b6b8405577a8ee040404907100801000202b5f8202004c3b56a73897514f396f10cdb100001002ccc4084b0f76104013436b8876b67ae57de64345656b7000400240401204fa4b86d15ae49d70fecb2da032b53804000290021511094b2cd6122d31012045360ad2e00ad0e02b3b80400bd8208130ec951d497ce9bdac5e6d82b3b805d800008002004040130ec94dd59bce97d47587cdb0acae00098c08526204dc33a527ac9f934dba4f19d60f5b60000000040040401306ce15d58dce8fde757fc2b2b1383a83801585dac0eea0e0155f72aa028546b0001579cabae55b704e6bb09cd0084e7559c0dec273a5de10809acc76e11d28bbcdf745eb31a4eb3aa9e8acabae1860000201d60401004c1b383755c73a1f0d17552f0acab6e1860000080810200260d92839e67aad78683aa9f8560001561c080810200260d9c139e3faacb8673aa8f8560000040855870840401306d55dce05cf17c335d543c2b=true:=by decide +kernel
theorem a51:R 816 16 0x42000004cae01b933b5f02c230200af6e0000a3acae010410264c8ea4deaf5e769e82cdb0015e9c00000b3ac8e0018004010000440015e5c00020204c98dd5dfcecfd0580c46410015e1c001ad313d76fc99d97816118060aeee02bb3800008400004400c02005757000055b7a96e0811251c0d930ba9079e77aba78d57059b615d1c000000000002ad3d4a70204000493710002b9b900ae4e05ae2e020804e6bb0410268edc5ba60768efaebfd3dadb0d71700002201c608012c3dd841004dc1a97ddae1ebaef519ed6d88000240080410409b83714e979de99ebadf4f680c80000000000056f714d4b8e959d67ba0780601800015bdc00020001cd7608204c5325b751cf3abf4160180000000000100032eb1b8110044000000000080044200000000000015b9c01565ea4b81101249c40=true:=by decide +kernel
theorem a52:R 832 16 0x80000002b4b802b7b8001d938ba957ac4f9e078166d82115cdc2080024bb91d9383d88fb0febbff1b0e0b0188c8000585f0000000000ec3b71ee9bdd2b3bef740f00c85797000040200000029a9b9d48fcef7c0b00c036c2795edc575715c9c40ac37ab43d5e7a9ce298f80eca6e39d36bf4cf95bcff779e35dfa0780c0604015bdc00020001cd760820ec3b26b7529f3bbf4166d82bf3802b7b800040000e6bb0410761d9353a9179dd7a0b36c800b0aed84700055dfa9be00530700583f1259c3b0da8fb9d8b9c6fac078d6705ba4f960dc00005827008075801306d605ce31d47bcec3c4336c2c03800000000000002ae3d4c7012c0a5ee01255ce82e0010057b7000051d677008209d7dc9a5d4a3d5ffcee7d059b6004015bdc00020001cd7608204c3b2687527f3b8f4166d82bfb8000000000200059d667020800022000af2e0001013afb933babef9dbfa0b0188c00000000000057e70001da999d5f3cedbc0b08c03057d7015f1c00004000000884=true:=by decide +kernel
theorem a53:R 848 16 0x596708001008101009836726eb2ae7a5e2d85601880000900480b0f76104804d0daf45db29eb91f1b4e5b4560164dd025927090a9641c498d2c72bb15a9c326dc0b635c2c93801000000163dc0814adc000040200000080000000100004022c8b80000100000200408000000004b20e0082c7b8204a844864d3810000000000004400080458e702c6b8004010811d51c486989b512400000200000005353b39e8781611806018000000000010200000001631c000000004000932e21040100084050842c987028cc0000000000000000000061da9d5d62fcf0fc0b08c00000040000000000314dc83a7474acf0bdd03c0300002000000000001d876a72758af3c1f02c23=true:=by decide +kernel
theorem a54:R 864 16 0x100a2081695c0409091944e920000003aa7802001024665a4f0b44e00040b3fe082cbb800298f84a17029b9974f4eb27e7ade379cb611806001691c002cb781679c014c1c00036b24e7a8e731eb47e2180c46168dc00000000001675c02cab810052f71d0bc00802d138000204a070364f2eb43e7abe375c16031185a1700000080000024fb8840000000000000041681c081020000000059c7100024f388400259f7000b3ce0000400004dc359b75907397f10e76230b3ce0000000000009836b34eb1eeb3be21cec46000000124eb81306d665d673c6db82e76232cdb802059a7042b32e44125938e22a000000000000041661c084204002cbb81659c42040ad6e10285a5de0809a3b728e9e1d7a7e96d15a03=true:=by decide +kernel
theorem a55:R 880 16 0x10501080000b66e002204dc35b273d9f1bee0b446016cdc0000400000009b86c1ad8b9ec78f688c00000000021991011092d938082d8b90a45433405b07016bdc0008000080e6bb08098764fae7afeb5de82cdb2d7380006681021404815199f351980000000020177e014662200000000828084000016b5c000000000000000000000b58e5ab7002d4b82d3b804002d2b8ca5711000b54eb4ce0000000000002d4b80000082d4380000000210205a7701699c040000000ca47040cc00000000281000000000000010b28dc1033=true:=by decide +kernel
theorem a56:R 896 16 0xb98eb96f729c02e3f85c771715c022e038b36e02cdf82583863090105c97016fdc000012bdc006600002e4380c6000000000b7ce100802005c770000002deb8b34e02e37825738002e2b8000001711c0630000016f1c0000012100000000b86f709c063000002ddb84020080000000008adae040cad702e0bdc0705bf7b7ce2deb96f1d6edc36e9d6e5cb2b1e16bab6ef6d5c00000016e1c020956e000000000000000180c6553800000000016ddc2016d9c402db7a54b884080000000000b6ae10004005b470204880000000001299c02d7b80a6a8075ee7816b59e11806000000000082000ec3b27f73dbf416b55e118000000016cdc0104130ec9f9cf6bc7b5a9f446000000000108101109=true:=by decide +kernel
theorem a57:R 912 16 0x105f17005e470978e0761b5bf75db71cee0b0188c030005f07000000020018260dadf3aed38e670580617bdc000005ee725db81306d6f5d7b5c72b82c062300bd8e000017adc000000130ed835bc75d971ec0623080000017a9ef4b8000178dc0130ec1b5bb75d871c8e0b0ac0000000010000260dae8baebb8e3705846018000000002f43de770408974e04c1b5e675d075d671c4e0b36cbcae02f23a0178dc0552e5c09f0c36dba76f138e1781cec4600000000001785ef038212e1c09836b72ebbeebbce381c16eb4e000000000108bbcf2d5c400c5dd7bb8e0bb6f769c1765d761c8b1baef759cb2d1e173abaaf751c0000000000ba2e10004000081020000000000174dee93811741c2010259b88040000000015d175d071032c9c400d73dc000000000021022e7b8801000180002e738b9ae000000000000000b82e0000962e00=true:=by decide +kernel
theorem a58:R 928 16 0x405f1710403b0ed725cf99cf9bc77b82c2300000085f0702040260dae439f2b9f2f87738061583013b00be00700bdee2cf385fff260b8761b5c773e475fdf1dae0b0188c2ffb80000000000004c1b5c675fe73e3f10e76230bfae000000002ceb81301c000005fc700000048bd8e00009876b8ae7c4e7c5e3d80c46000004097adc00026c1ae239f0b9f0f8f601806000004085ea708421004c1b5c373e073e0f0ec75fb70ac0000000080bd2e2080260dae139efb9effdfa7eb6e1580000000066000cc0233110cc00000810bd0e10842009836ba6e7bce7bde1d4ebf2e158000000010179dc41004c1b5d273dd73ddfbf0f7ddc2b00000769700001da9c20045e671012c400374cf00000000000108adce25fb80002fb38beae000000000025f383b00c3b5c175dd71d2e0b0188c17d1d7cdef9380bdee2f63805e5725eb876130ed701d771c74382c0623=true:=by decide +kernel
theorem a59:R 944 16 0x185dc000334073023342024054f9a8cfa2b8000000000000bbce0006167c2ae040133dc40001851c6137000c0000000000002eeb8001339c001849d845f08380300306b8042ee38001335c498404183dc0302edb800004cc70000000c1ce04000000002ed380001000306b800001831c003000002ecb800000e604000000305be0a7000c00001761c00008000000000304bccb700000000000baae0000a4ca7992e0000000000ba8e000000990e21001000000002fb3800001306d739cfadcfafc0b608708c0000000000005f570098ce00629ae6b9f539f578f470584601800c0ce0602f3013800002fa388084c57984e04c3b5cc73e973e9f02d81dc0623000303380300f9805c0000be6e01311e61383b0ed72dcfa1cfa3c79382c2300c01803c30038bf8e0000302b8be4e59f70167fc0986ec08f80dc535ca73e773e7f1e2e0b08c0603=true:=by decide +kernel
theorem a60:R 960 16 0x2f83800040098367f0e7f1ec1ce1f2e0185618a9d8a5f14382f7b80189dc9aae1d86cfddcfdfd895c7c382c06230c4ee000000002f73800800098367ecec4ce7ede1eee031186257000000017b5c0009a6e210000624700002f638000bd8098767eae7ebec1ae3d80c4600017adc10417b0201360cfd1cfd3d831c7b00c030000bd4e000e90e04004c1b3f373f3f60b70f6762370ac00000005e97001d21c004c1b3f273f2f60a7c44fd6dc2b000c42e0000005e57000e60004c3b3f1761e73f1f40c06230003103805e47000000001d86cfc1d875cfc3d0308c0310061f701d21c0178dc004c3b06cfbdd871cfbfd030acc3ce030eba0030e3845bc4e08410cd27028cc0002f0b810204080098367dce7ddec2ce1eaec36e1580000000bc0e2081001306cfb5cfb7d855f0d3e1970ac00001fb000000c5df70000020042b00008030c38000bd8000039aec010261d9f63b0bb9f67a0b75a7=true:=by decide +kernel
theorem a61:R 976 16 0x31b798d9c00815bfc0adee271b814e053a977815ea5fc88b82c2300c004000000009c4e00c6ce52ce813ec69e441c1611806018018d9c00009385cee4e52ae811ec67e43dc160311800120000000004ca51d8d7d01fc5b7988d9b018d1c2c66e0000004e070000000000000000137dc3d6526ec65e80de439c161180600632700000020004de710820080110810842a0519a5201055526aa9711bdfb7466aa9519aaa55526aaa4a4020aaa4d5557113dfa7466aae31f5466aae31755466a8cc0000017d9c00000098367fce7fdec28e05b183846000000002fab800001369c00c533fd73fdf61371fee0b08c030062e70c54e005f47000026cbcd670261d9fe39fe7b093816c5ee03118018b9c06297017cdc000009b0f359c1d8767f6e7f7ec22e3f5c161180600c50e1891c017c9c062d7018b7c62170618704d7762c7c56e299fd39fd7b0838fc70584603018000000017c5c006207003b0ecfe5cfe7d83dc7d382c23=true:=by decide +kernel
theorem a62:R 992 16 0xc7ce00000000000000000275b884000000000000046622110000000004e97000029aa79d53de05b1db846018081d6eb0000006e073a9d781dea77d8f5c0b08c00000000080044200000001000000a10130eca71ca73d8f1d05bb2398f1c00419a048210240a98c546600000000415c00004662200c76e18e9c008083380000ce871100408500000000000001400000000000000000001673b82066c73e639703123dfc70ae5e057271399c0a7035d4dbc0df537e451cf611b36006397000209395c0d94d3a067b1c791370580c4618e1c000000010004e47108200004480240587bb0824026e0d532ee37f605f91273dadb=true:=by decide +kernel
theorem a63:R 1008 16 0x5cace00c68006357425fe70422c0b867db81506557006547000006537ca2e00427d381b2a4764df416f649f22ce0b36cca6e18600000810204004c1b2a37415f648f1157652f0ac328b80376000001941c10200260d9513a0a7b23fe4ffc9de15864d70080020000400002004002b00015f9c01931c000200000735d80204c3b2a1764bf413f4166d992dc00450220a1012054f9aa801929c006002011925c027ab880181901c000000000013d1c420649700000000000006487c8ee040000279b880006467000084000004f27000645700180021000004f171081911d90df213a01e4cbfae55d1cab46eb00e25a783c2f758fdf1f38018d1c2c82e0000004ef7000000001901c000009dce000063f7000000000000a4ed79d8e=true:=by decide +kernel
theorem a64:R 1024 16 0x1000001420261d95e395e7b343a0b7647000cc8e0cbde65e7000419cc5ef81dc01005429c00366770031b380000080000666702a12e03b2bb7426f665f24ae0b08c0365df32eb80003173e067000cc7e00198dc508700000a7095d5d3c25f575e05b32384601810198dc00032e3800007300050773a6f876572ecc5e849e491c1611b2df85797065a7000b02bb16f82c33800adee0028339981c29c227570ecc3e847e489c1611806cb3e65970000c58f811c0660f00066070000a7085d5bbc21f56fe0584601806cb1e6587000315be0370000000000a7081d5b3c20f56decbee3d846018000000001000005057001956ba0efb23791e7058460180200000080000c98e0afcea08e03b2ac741cf645f23ae0b08c03001975c602762a700000000503727fb80dc127556e837ec89e05b2f380c4600cbae0300bb14b82c2b8001971c00502727fb81dc117554e835ec87e471c1611806600762873691d6c23b2dba2bab9969d657732a39955e80bd00772cbe587820eaa5e0f7c19fc95f90bc8db82c06230180c06367000024fe703654ee801ec81e465c1603118063670000227eb81b2a67418f641f230e0b0188c006577417ffc583f0819f8e06e07baa5772b7b05fc8bb96c0623=true:=by decide +kernel
theorem a65:R 1040 16 0x1d19c000000842108ceae0000000cdee6747008202902102155d61c25280001d19c02000000000080026c00330737380567374840ce5ee727552b9c5dce0f9bdd54af44f7377aaa55f6e6e75554660080002011846958462b1580c0600000019b5c0020006d1b46eb9ed1e8f46018000000080cdae208006d1b363b46eb9fa3d180600336b8000402308d9adc23158ac06030019b1c000019adc20100424000000100000008c2308c034ad158060001004020000002308c234ad1580615800000000001184611bbdba568ac2b02200000018c1f0438020080066000000000000c300050c73a6fbd6580ecd5e851e499c161181006667000080000735d80204c3b2bd7669f427f4166d80332b8001000000285b884=true:=by decide +kernel
theorem a66:R 1056 16 0x1a0dc0028102a1108a515d1dc4000000d04e00000000003300810ac02000330d02e0005080548054866554d30000d00e48a0cffe67f7054211cfce4084210842128ac24cb3cb8a488ac2501a52000aaa4d5549ae7d7cf8e8cd55cf5ea8cd55cf4eaa8cd51999fdc20040008000000810204158000000c33f380001260400002000000010ac024006601000cfae00067b7000002040810560000003000cf8e0000111110267b70800400158000000c420000081021020446648095a61084a2b088ac000033d3810000000000040215804800cc02679700033400233481ac744f226c3ecba7ff4ff7e6919a033c39228cefe6777042cece833a78ec5e467471d47ca85631b9cdc33bb80100080000800000000201080ce4e19d9c00018c020000c620000000031800660e71700800001d19c00000675700000009b008406707=true:=by decide +kernel
theorem a67:R 1072 16 0x349381000080001000804020000158000000001a45c0000000008040202b0000000003483800000108421020001580000d1ee0404148402aa023320546b03473900010804fb5035ae88e08ac8000000000000201000346b80001588000001000008004080358000080779f07cc0000000d18e0000000035800000400cc085601345b8001408150a04d640a9f3550004648a34538a10890db1a21c4565a0dd53a3b8d02e2500aaaabed5d0cfa11d5d04e3343453804000800008000080402015800000000804000000002b001a25c00200134439000108150d0ee1088ac800003433800000040005600342b8004002000006847000001020100000560000=true:=by decide +kernel
theorem a68:R 1088 16 0x34e38004076c536917691f69d7cfafd19da300000d3ae00000069b700000002b008100330000000002034e38820ed8a6d34ed20ed21f9f1fa33b4600001a71c000000200d2ce000629b4cbb4dbe7b7ceae00001a69c000000699708001000d2ae01021084080000020001cd7601001d8766da56d1fee74700c001a61c0002000000276670eda21c0368ef7a8f8460009697f34bb821500174a3880ba53c400768ec562bb5dad15a2b406697708000204004201587615ad6b585615806000d2ce0810010805629856b5856158560180000084d2ce04040158a6d2ae15ad61585601ad28e214cd555558733555542b1d94cd62bb5dac662b4062000001008000bb33bdb9c562b406dad15a2b00693701004020000000130eda0dda0fdcf2e11846380011804069270080010080d1ee0347380001580400301a2dc04800248425a45da41ca8c6482580695a31c9=true:=by decide +kernel
theorem a69:R 1104 16 0x800008102047447020d52e5d50e10ad3091d4ee08293ec0000000020a2020d4de6a67016a5706a4f11a91c46a1700b0582ee773678702c88b80c1a99c0000000b02d7302f3bb8ac8cb80c1a95c00000c600b02d73cece2b48338160000000005816eb7e05e75715ea07018101a91c000000000000581605b51fae6ce8e80cd46e000500854029e86e10a198119bd15c06a2706a17000000000000581605ae6cf2e15a231c00445d0119f08cb82a4483390242121414b9265118e0465c00800000000000000108040a1c000000000001a81c000000210081338000000000000049008d40e0400080012b80d3fe69f701001a63c0d30e349b84231188e572bd00f9e1c2300c01a7dc0200000008034bb801db453b497b4f7e7f7ceee1a79c00008000001000000000560102010=true:=by decide +kernel
theorem a70:R 1120 16 0x10000003aedc401200000000000000000401ae9c005b008040000000000000800408360b8000d72e01b01c80002d7ee4021af9cb5ebb5e392a22f4371d76e44296c35d3b5cb8175bb905e86e424330000000000000804080008080d6035b38200002010210210942046b872eb770bd0dc24c8eb6714866000000004001119888035aba035a382a4759b910908eb1723185d54e881ad1c02000000000000420106b0700000d66e000800000757b88080000001000000006ae70001ec0080040002000008756b8809000000000000040035638000b6004002000000000008106b270000355b8000116b174201d60eaa5757bbab9d552a5b756bbab1f55baabaa1d5569a954d54e004011481088aa94198d4ee=true:=by decide +kernel
theorem a71:R 1136 16 0x1b39c20000810408023685b583b5ffb66f856ce4e0186cc7000000010040204dd39dabddabfc2b738b876000d94e0810408023685b5ebb5efb65b856ce0e0180002040d94e0804023685b64bb5e3b5e7856cdee01ad90e21155555547da1d55575efe8dfdc1fa1bf50f2190d158cc060000000020034b05d90260db56bb5df856e6e72e7f006c7706c6700200000004009ba2fb553b557a0b00c2b00000000000000008106c570001b11c023d17c000050b2859244547a739042f46f05b13c42f64f05b11c09054848660e8be0000000080400000000808100000000000000233110006c37000d84e0020004002100bb0001b01c08010201b09c080000000000420100006bf70000000000800000000000d7ce003d8040200000000000000042010d7ae00000000000000004900802000d78e00004=true:=by decide +kernel
theorem a72:R 1152 16 0x40a03b75c06dc70004201210aedb725210000000000032c0006da76d971020000800000000200db0e04090000000001b5dc4080020538040070080402165b806d671003000000000000020101966b0202008806d67200009a8b900100c983398438a495114d6042b79712c0304973b94064a6b236a79b51c0011b49c000400106cf7001b19c053d86fad5f61feb5f68076d57006d47000000000401b39c042dad1db0bdb4ff3fb8ac369b8000000000000000006cd7020040800da4e000076638804dacddacfd05e7e71187600000000001b45c0000006cb70200408000000000000200d94e023685b683b68be7b7158000000000036838080002001b25c080121001b3dc01b3bcd9ce02a3b31c085d90e042ec8f0011b7a2fec07d62fb03f58fa2b739ba03=true:=by decide +kernel
theorem a73:R 1168 16 0x40000260da46d76e15bbc9cb9dc06f170004004002080136e7748d05ba3b806d1ce00000001000406ef700260db787b6d3ea9705ba3b806200000021bbdc000809a1bdb2f237543bd1dd01a2b06ee7405bb5c2dd8e8ccb74bee77237338376b800000020100140080800820000000000084001ba9c04776380000836452488abaebba43810bbadc2dd4e012dd0e449215216e570dd2e000000000080ee8700373b80000008000dd80004108000201b99c000000000372b881001b91c00dc6e0804046e170dc0e20db9e001b8dc080000042036fb8000000100000dbce06e2f0206e17020014901542fb22928806e072000236fb9005b7bc829254455d4bd2304b6eb82edbf2db2e2a4246d876d77=true:=by decide +kernel
theorem a74:R 1184 16 0x2882000000000000406fd7001360d2370571ef44b88c0300000000042001bf1c00000000100a208040007047000100a008080136ed7703f6e174166d806703700028402a500f437522aa020000000000101be9c004c1b752f702716f42b88c4b00000000210081be5c00000000001be1c0701f02003803806ff7040a8810bbedc00890137763ee0791bac5d15bbddf6b380cdfee10001004080009836dbeedfced60e15b7b380601001006fd700041375d748dab9c2b6f5700dbf1d6fb7012aaaaaaaaaa827badc36c8d2da2b6f2e030000100df4e08014609836ea5ed58e15b7a3896df2e00021080200009836df1e91b55b856de6e01adeee8103bd9d5552ef5755552aef47de6eaaaaef2755e8eea8ce96ba=true:=by decide +kernel
theorem a75:R 1200 16 0x1004389b81306c865da37dc33f5c382cdb100000002502713701013436b2f7e16fb6ddd6ee80d15803893800047117080038838803b00640707117000000040200028020001020000e20e0000d880013262cc0081137e381000040810270f70c80e00000000000387b88400000000840e1ce0016e1c00000000490386b8000c12e00000000000011408008011000000000038739c35c0204df1e6f97008137c39be7c00385f8e16e1020e14e709700000000000000040070cf70b7108010000000005b8708041c29c4240000000304b8001c25c42383b80101c11c1c01c16f170ddcfb91e47ad5c1611b843c0a7018383b80020dfee006db8ddc19f5a382f45388c030e0ce00000000037f388100=true:=by decide +kernel
theorem a76:R 1216 16 0x3903802001c75c00db733b71fec2705e927118060000000000001cc71c7026c18c13b717b62f8f6031180038fb8000800500040013711768176e1f416d1ee0180000040000202000200122000020000000000000238d381306c5f9dc07db07c5b2588c1c79c0e3ae0108010204004201371076e0f6c070adc65ce3ae1000010201000260db72bb6ffb5fb856e30e018040020101c71c0209b266c0edbced7ce158060180002004080009836e1cedaeed7ae15b8bb80600000810040001306db61dc35daf1c2b716700c4800248049249241212482686de37e96d1580000401071a7081c609836680edf0ed74e158962580000088420080983668ee01b7cfb5cb856019c65c80002e30e4004032e2eee2ce2925445e98e04444b00c012e2ae0a0325359000000000033300401306c5e9db77c093c2b78ab8038a380010080000220261d9cd3b6e3a0b00c03=true:=by decide +kernel
theorem a77:R 1232 16 0x394f80394b81c9dc1c91c0e24fbb9f897eeef2982c2314c030200e52e000016663020804006dbb5dca3dc47d058760183943800080001000820000008020008001c9dc0002179339010bc9bc80b91b8480df107dd8fc43f767bd17d1da3b40610003ac0eb002075800360d8360da161da160191e4ce000249d6492420902424904de4aeeebf7a37a3b00000088100404c1b6ea700dbf3db11c0300c00e48e00001e46e06dba5dba7c419d058ec461c8dc0000000010040260db743b747813b8768ec000010722700360d8370b0594c46018072270204020400360d8360da1629a16018001021c89c040200360d8360da1629a16018811555555556aaa836c2c361b7b83a531d80c0001102008006c1b64c1b42c5342c0300000010010020360d836e9ce29be0bc3b1c81c00000001c7dc0101c79c04714701c49db93f61b82c237217=true:=by decide +kernel
theorem a78:R 1248 16 0x40472b77227735773676ca7696772d70001cd5c04010010804c1b6d876d8f6c97695772c700c00e68e221020073377933bcc9ddf7eec8774a3ae64e811555555555998d51be4af0be36f237df50f4566b01801cc5c0e61e73070411008881110011b477c65f7bbf19fdefee73745680ce60e10000000081011b42dbd9dc63dcbfd9c9c2b00c001cb5c0000204046d0b7177717f72e767070ac0300000409cb5c000011b42dcb1dc59dc5bd9bdc2b00c080000e56e1ca9c0d82609c6c160311806100040000000000000003ac0eb0003ac000d826098268d8568d80601cadc000000000d826098268d8568d80600000072b7000000d826098268d8568d8063ac04cc000000986d1b0984dd7bc2b00c0000e54e00000000dbb6edbb7d79c160180600000001ca9c000006ddb76ddbebce0b00c03=true:=by decide +kernel
theorem a79:R 1264 14 0x39ff9cfdc0081cf7c0e7ae39d38029f217e10fc87f847ed5705846018008000073970e0eee41ee7dfb51f533b4fbb9fb809400039c3800d8360dc2c163b11806039f38000039bb800db733b837ed3705e9e7118060000001cd9c004c1b48f68b82f4db88c03000000839ab801306d23da0fd6ff4cbe6b700c800000000e52ef04773cf71ff6a4773d720000000000000001b426e77e098161d80600e78e02008041000040073b7728768177037751b84601b9cf9ce5c00000e68e00e69e0393bf1e7e00fc7bf807b67bb9d3b98bb9c79ce1c0004000e66e000e67e00000d84c261309a361da36018e72e0040808e70edfeee3bee6fed9ced2eee60e7377000002010010804c1b6e576fef6cd70adcbdc03000736702010010804c1b6d776d7f6cb70adcb9c03=true:=by decide +kernel
theorem safe:∀ i t,p13d3 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (s a36)) (A (s a37) (A (s a38) (s a39))))))) (A (A (A (A (A (s a40) (s a41)) (A (s a42) (A (s a43) (s a44)))) (A (A (s a45) (s a46)) (A (s a47) (A (s a48) (s a49))))) (A (A (A (s a50) (s a51)) (A (s a52) (A (s a53) (s a54)))) (A (A (s a55) (s a56)) (A (s a57) (A (s a58) (s a59)))))) (A (A (A (A (s a60) (s a61)) (A (s a62) (A (s a63) (s a64)))) (A (A (s a65) (s a66)) (A (s a67) (A (s a68) (s a69))))) (A (A (A (s a70) (s a71)) (A (s a72) (A (s a73) (s a74)))) (A (A (s a75) (s a76)) (A (s a77) (A (s a78) (s a79))))))))
end Cp13d3
namespace Cp13d2
def R:=m3f B p13d2 p13d3 1278 12
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d2 i n:=f2f Cp13d3.safe ok
theorem a0:R 0 16 0x111ae0020444638082c94a205c043201df829f845f82d900edc14dc22dd04ae4d95281972a08a7112e221c008774990433d06f00857508474067f05af048f00c19dc169c121c0306ae091d548837104e0200204925059502549440b819920a9e43324151ca92a100e1fdc0800fce1f5c001f1c83d83db801837786e70dae1059f084165c238b21e9e0643cba0517088e5a65e0d1c11b81601818700ee0f0e1ddc90007670eae0483a781d1c0f60e6e00620c165439387170e0e886f73aba03e0dde1b9c36b8432b90c163c0a5e11fc8432f96c161c0a4e11dc8337044e0580605dc03381b1c0082000f649033010c835fa1a9c8d5952210dcaa98f952a54181a5c00040068722903920cee419bc8197c5b2411bca191c9431b95292a83272500ae062700120004921010da62e4187c00c2a85042ea13e494b65004e294303a0bee81500805ef0baeaaa171c2dbb434f6a85a7536aa165c2c3b43486a845f692baa0c2bbaaaaad0e8f3b4354b6aa109d082eaa8207686ad0d002e0567001022155c01ec80a8e0a6e40a4e086403a70517050f10592941cba075d427ca940b395504f709ce0026b84c7204b7a0de0094e092e090e408ee08ce08ae088e01821ba8213841705ee071d54840707ee0f9c1eb80f1c1401009143240edc96ac50c903af25059a86f43254941cba92a81c3a402000dfd06eeaa0d9d55506aea0d1c19baa0cbd55418fa0c1d05feaa8327555062e830f417baab8b55554173a0b5c163a0afd056e054e800a7c1478297050e09dd504ce8257048e8237044e087d041ea07fc86079c86077c0e7a085d040ea07dcb607bcb6075c0e3aa8007400382d01b748014400d7a069d5069ed5555032ea061c0bba83486aead540b7aa834b6ad0d540b3aaa055d55078b55d58147026f43025e83024e0045c334041c6603fc07780f701ce8301ae031c05b80a7012e3340438cc03b806741805f009e00ff57407c017eac00fa0c02b8047006f43a3ce009e86005d0180074003a0d=true:=by decide +kernel
theorem a1:R 16 16 0x878ba8282698f071dee8ee75551dae3b1d1d6eaaa3a9c74bd09fd9aad0875170ea1d0e817cd41cee634c6399d4c6a635a3be395d55a3be391d5a5ffb341a8b6750e371c4e0385c40e071bee01bce4375c371c0db70da70d970d8706bb8d671aae351c69b91a4e345d697fecc5bb8563eac6838cf7a18ce70335c661983346638cb7194e325c6438cc63b8c6718ae8c47461b8c27182e301c5fb8be717ae8bc7176e2e9c5cb8b87418b77418b6716ae2d1dc5a0b370022049859392058b8583857b8ae74456b9542b1dc5a420058055b902a9c04840008005178289c0004538201c3c3816009fe40b004f7205ae0028e2a7c2a5c0582a1c53ba14ce0a1f141e8a17140ea0b512ee7b5444b88d7110ea1fdc3bb86cf05869f21862f0bfe15bc27783cf0186c70586972d86270bee159c27383c7018387058e82d0181b7026e424716010295c5008000024c02100800056e0024e27bc279c05824dc0a47087758c3f3876702c004df546f02c004d7543f02a700010705555555451baaaaaaa52000aaa4d5549a87d70eae8cd55099ea8cd55098eaa8cd5198289c50b8a070209f74213ce843445c2122e840e8e0f8e410c179c00c20b8e11c5913ae5b2271d029b84872d32f06ee0a5c0b00c0d380f72080081220b2a136ea2269ca8688b8484082ef8420b6e1414381601a039c400889971002a4442b9053672131e46ac52072130e450d4d32a54a830089770010096f212ce512ae4a251c0a949507b2412bc8f648253941b39280d710009374889270091f048b829ed51108e404324243c00c16c90907003413b936494f65010e29447b8aa9480415555511ceaaaaaaaaa4d55550f6e1cdd19aaa127d519aaa125d5519aa33=true:=by decide +kernel
theorem a2:R 32 16 0x9254a5ddc880809089a3841dda7f30cc17672eae5d1c2173748b93a1a12e4575d0897b88fb8a5c5c97072dee45b9c8338f071cee198e208082daea2d8ea2d6e4d09724225ce10571dee630cb705a9c842d2e5a1c59dd054827ee4599c89047514b2b91647194e044b1ba04a589d52c2ea960755552b8ea9467525ae479c89390374c6375c64ba4c4057dd22579c15d712b8ea8529c4f9c4b1c8adb8409d295a71cce190e24554a04aaa95972b0ea9577555555f6a91d7222ea8dc719a1567015574215472a6e126c627ae256e22c8a9390071dae895172a0e31dc529ee114a7384a129ae531ca94a5b908a53a6c644a9c1fee3b1cc618ce1497290e0414777d80a33927d8a911fcea294572288e50dca138c372282e081294075527ee93e749eba93c7549dba369d55248ef4d1faed1df1b2e309c58b9274e02402490ad33707e3a5272e395c305c57392938726ee13672a04d5d1347266e4c9c98b9307525ee4b9d25ae4b1d256e4a9d252e4a1c93ba926724ae8af75248eb4cdc8e390c747dba8d87180e891b922701217240e1047dc23ce23ae127a6238e51ece3a9d1236e469c5fb89197230e22ee459c2022ae451c113720893888b916220e43dc369c87390d70af72218e51eae3a5d0d7717ce485b90a7484b8210e8083b906720ae9047206e409d5202e90071fee8fe71fae3f1d1f6ea3e9c7cb8f871eee3d9c7abad08746938d17174e2e5d45b38f471e6e8f27=true:=by decide +kernel
theorem a3:R 48 16 0x1fc72000847edc84080644fd395253f2e3f0e47ddd3ece9f570a4b201893b8e5a01e4db388cbba0318572000000000003e8e3e6e3e4e107c5c006d5c0f83806006308e108f7b9ee723dae1ec7101eb70fd8f538f4b87a1cf3b90799c00c030f2b9e472a3c6e3c4e53c2e3c0e53bee779ceeb825a4b20193b8e04b00d368e68632ce01a860000000000076dc083b4e0ecb88135ee203b0e25810000000000075dc0759c20eab9080135ce20062751ce9ba8e93a745c1d07407f673dce739cd7398e72dce53a725ce439c7751c674e2b80ce2380ce1b9c27382e701d37ee9be74deba6f1d376e9ba74ad1df372e6e1d36ee6d9cdaba6d1d1b37364e6c5cd839af7259ae701a9a6754c9b9a37324e80cc4b80d5756034d6b90d639000011ab71aa70000300c6a5c6a1ca63e69dc525427c8009601925401d4d33920190000000000001a57050691c00051346e2a03e310e0d139a1700d038833ee679c003233ae338e19b700ccd78cd7a8ccb998712c031977196732ae651c06035007326e649d0c8bb5600084641c63dc20060184639c635c631d441a4a62dc8258060c53a625ca310eeac924c3b842a2f8a993a0403242619ce2d8b5185712c03308f43406a00ea418370609c8c0b91200422ece00949724e1c91b9177216e0e371a0e300e2fee2fce5f5d2f8e97572e8e96a74b1ba95674a739487282e4e9c9bb922722ce429c78b8e871c4e33dc59b908117b7204004001097419ce2e4e2cee2bee0bd395574a3b84d5c242e455c84380e0719ae155552f2ea632f0ea9402aaaafb549039147546fb8cd=true:=by decide +kernel
theorem a4:R 64 16 0xa5c72008492db950a969c280c92404ace9248ae470e458e463505383cce25806721c4675d0190004b2e025870095dc02567000180444e104b84255700038ee0951c030030211489000492a154a6e949c280c924209244723772a319209601a519c7240000025170941c0058c02104384000e2b88127b806040127380000935c24c7084020058c02103b801c4710030000000000023e70842ee00960424b7003386e20061253a497081243a47702467248ae488e11e371db700ca90dca427482e01a407384e6a5d18e700000000000247ee412c23e70842ce20006705c400c23d7478e4811dba3a709239711c391bb9162367546ae8d1d19baa11e8c9c9f971e27508f1d67380e6a1d19b731ae00000000000142010137ee2a03e0462e1183806117ba2e702116ba0458e4907e1c915ba2a7452e44df3aecc66bca8a1c66bd13b98c7244ce0812a2575448ea2375113aaa21755103aaecd003a7d1cf0bacecdebaaaa619c43ee018c80318c6483eee7cdcf03921e70de3d09f3427d0ebd0c8358b62f1621c70240011490db90d38400c030aa197430e140642ee42ce545209601a6edca332e4950aba147109b95424e108ba5083a0f741ce835d5063a0b75053a0975043a07740ce815d5408e80dd013ab447d00ba7d9cf93a769ceaba6e9d4d239987688fbb321405c01493c0000000400e107fdc22026ddc4180ff3841fd700c=true:=by decide +kernel
theorem a5:R 80 16 0x4040cd500e04c1b0eb71a7f281f4160311893000024c10a03c14a01c14134d86cd33d08734df4e3d369e9d074e9d01a4fee900cd454fde9f7d3f3a7d75466e2d53e3a7b75756e2d55a1b8b554f4eaa8305ce84009e5c27872006101000080427070000925391eb917b810aba4f7b896019d4711a2700c93bb8276727574e8e80649bdd38ba6e724c8e2971c806527380c925c8f1c8b9d44ce43ee871d0a38fe38f73896019d37358e80c685cc8b80c61dc849020000441405c3dae1d2700042408258400000040000424e00745c400c936382607259709cdc0358c921c8edc8b5c0845c292787adc12c033a0e1515c67dc03532700976a03e542a7270a0324480024842491dc8e9ca8c6482580694679c904e2e0040004d0e0000c008436e0108400e7b8801827074dee9b9c89b5d09363a0495dd2507248ce4a9adca6a74d2e51fb71ea7006739cd5ba320e00000002100309a1c002010869c00e6b8801841010926775266752995c24923d2e1cc7354e6318f702647000800000008e5c246708448e106380258131b84c4e1003396e00c00c0000002108412c2000002105b801ca71003004804c2e4c0e000000111b8425f708002725c41812f38425d700c=true:=by decide +kernel
theorem a6:R 96 16 0x5aceb55c0816a3800b4dc80258feb1dd633815af85573aa7702b570aaef54fe2332d2725a2ea22b41d67b80184c761b386e709ce1f9c2f59ceb35c1a38237018ac06032cc7596e480594e024b27c592e00446649643a8a557baa872c7f58eeb19c2be715a78556baa670afbc568e155bea9bc00c263b0dac57588e705ce039c1f381e0cdc11380c5603018b0dc00006608198661aca26cb4d066332336c6098ec366ddc7f39bff37de83585e8315a03160b800002c0721012bff22bef210aa35c8a5150ad3104c761b36ce3f5d57be9bdf4193a2b4062002000090806592bcf1409d518e0a15360955db88a82686cdab8fc74de7a085d15a0340695d3a140ae7d5c3aaaddd5b3a9b55556aead1d4daaaaa9b54a09d0770d9b471f6edacddf9baf4103a03159b804000564e4ac5c90a04e4ac3cabdcabbcab7c85511caa79ca9254a9254a9b28263b0d9b371f4eaacf4dcfa07dd15a034aadd02d30154aaaa7554fc4d71a9550eaa7f5537c4da04ec4da633b1aaac4da6335a6a6d54131d86cd938f97a13ea97e84f9b8f062e5b45695238810546eaa27555466aa17540ea7dd55555535aa79d53aea8263b0da9c7536e6c7c7c7a079d15a03a9a9a7532e5017530e14bbccd4b3a957528ea4dc66a49d48bccd483a8f719a8efa9a8cd46ba8c74da80c263b0da8b7514e6c3c7bf83072180c560144b814438a1fc50ee01000005498268ecd638f17359e3c7d4fee82c0623050ee00400000000000000000098361e0e357e50de4fce05846000000000000000000009876f5877b8d5793eb8161180020004400000819a930262987738777942ba0b0188c0000000000a0dc000000000260d8d4b8d4f942393e381611800000000000000506e0000004c1b28271a871a8f27b702c23=true:=by decide +kernel
theorem a7:R 112 16 0x652e0376003287593bb7610c99c85361428131d86cefb92975867a813d64beb6e7ff9923cff756c0030d91b9cd9139ceb63339aeeb639ab361b217640f5b19bcea75b3cea63363eeb36b63389b4c675b44da633627eaa8cd5198263b0d9de7250e867d01fa0c2bba0d8f7a2ba24e63af417d437c1bb638ebb636ebb19aecc7bb634ec65c6753630e6b466d351cea8cc131d86ceeb9277431e80bd8bfb16f45698ab82815558a3aaad4d626eaaaaaa33555504c761b5893abedcee7924f486d07f188b8620e40047f661eeb0e7204201a0330d72ab0c721414064201a8aac2dcaac29d84ba5843860eea8c19ff6c15d823b037604e83602ec01d55feeafe701afd75f8e8357dbaecd406be9d06be5d7c3d0d25af7701a2b41bb355ecebd5d521000bd1c80090801002ecf176380016b3acc7000a69c0029af01d8061d9d47216e753c85f816b85601af3f2f3717938bc5d783aef74bb9c5d7ebabd5d6eba9d5703ab79d52ad8756abacb7561fac1f5575e959faabf548ea65d586eb05d55d3a566eaadd527a99f5498ec263b1d9d37214e74fc8578387058e031580c064244660450008000000000a61c00028bba85f836745c84b8e97815b85601ae8f2e8702dc70bb5c16a3aca70002977000297f000761b3a0e421ce87908f02a70ac0300c5d8ebadd75381174ba17438215c2e0b69c1164b969b902b970aa27528e056ee1562eaa9c4665cee4b99d44572bae47003098ec3672dc8339cff39deb8fd7178377052e031580c0641000122332488a8570b802015c785526e056ce1554f804d1dbeb394e415ce6f9ccf4143a2b4062e070066000a819835943309b28a4caa098ec36725c8239c9f209e835bee8315a0300ade700016ef92dd724814844210aa49c842a92f104d1db83390e40dce47903f41b3a2b4062005b8e22b6dc0b6bc5b4e0942a0125b3e156a917024b65c38d523e09511504d299c77204e71fc817a09dd01a03406015b0e0002d7f25aee4a9240a88a0849550b9092aa1f28268edc19c67202e71bc80fa099d15a03=true:=by decide +kernel
theorem a8:R 128 16 0x690e0001000000004647ec73c003147001a3f815cb81306cc0dc831c7abcd1bc2f382d41fc000000080400000001cd76082b870261da91b8f4b9817905f85d7059b6068ae04034470000010000051b2870020208130ec4cdcc3fcd0fc843d059b60684e01034170004000008410261d89939a07907fa0b0188c0cfdc8cf9c00408a3364ee042850267a1c98bac3bd9efe4d41de82d6d833c7033b7408c6124a82679dc983b3afc9a837d0580c460ce5c00010000000001913b1b704040addc0983625ee60be437e671e171c166d8000000010800000000735d820ad9c09876f58973982790d785b7059b60166ee010012b36700959ab80a4041009cd7608204d1db833cce4b5d603ea0af4f6b6c0000668e03337000100000b331820082098a6258e601e413e82c0300c0000000000244d9378004002040983661ae40ce3cbe665e82d41fc000000000026c213681306c815c793ccc7d0580c4600000000000065ee03217634e080815ab81306c78dcbf7c85fccc1c2cb82cdb000000000000210000cbdc41903b1970415a381306ccb9c789cbf3c85bc2c382cdb196b800400414805658e012b2bf02a2225e7530410263b0daca9d3c2eaf9f4fb7a435b6000000000002cd360200065832c1306cbe1c7c9c783e98b82d41fc03=true:=by decide +kernel
theorem a9:R 144 16 0x400000000400810200262989f39ad791178b688c03000000006c6e0404084dabf70260d910b8fd79b3786670580c46365700101b238228199526c6e4255f3813e186d6c4eb5974fcf865721cec460000000000400088082098366b0e400e3f1e219b0fa234d81d2041afbaaaa9555595ba5af7a9b5552d3589faaaa098ec367d5c9e3a883c32396d15a034d75d20415ae3ad6dd6b4ea03556b2ed01fc5aac49d680fb5875aabb2a749680d5ebaa307a03eab57700d59c0008000010509876274e43fe189c160311806000000000040080204000260d9aab8fa38fbf88688c0300000000000000000002098363e6e3e7e82c2300c030000000000092215e381306c879cd53c7c7c30b82c0623100040210219610552abb702686cf83939750efad4fd2d80c4601a93840035170000400000000000000ec030ecf7b938730af215f02cdb0d41da7bb4e72069aed31da5b8d23c3457684e4ce5c59bb810cb5c594bb24763ae162be1574e1d84c763b3dce4ddd88fb09f439e853c2fb82c06db00081000000000000000028bba9ef8363dae611e425e059b6133f70694e00000000003b0d9ec726ce621e01909f8166d8682e676e019a38692e00000000761b3d6e4d5cc1fc847c0b36c03=true:=by decide +kernel
theorem a10:R 160 16 0x2728e726e1c93880962001ac5710033917390771ee01c73b8d709c678e31c716e714e49c4fb897710e2d89ccbbc4b70ee5b179973806e1fd623a82776670cee15c06e11d000000000000000000000000ec030ed292e45fe059bb7846001c1b801c0b81000df9c11586e0de9c76130ec521c8bbc36382cdd7c06230001c138000000003b0dd24f28ee45be059ba78460180381700000100000037d7004104c3b60c519c8b3c7b373f446000000000020490850260d915b9c078fff86b705a23000000000446603304c1b37f722af4166f1e83118df9c01037d721529504f861b6f8ededd453e1a9c1688c6f4e004001201204a1198cec6546604c761b3fce515d18fa28f41b79f416836d800000000020087e01bc381bbb8a0c5407c20c830dd9dbab84374719840dcdc3337272156ac18fdb8f9b0ba866e0edbddb7395613ab407d069b6b80036c74dafc2da5c90908d97c32df5b038258afac170268ecfe394175aefa89bc34b96c062306d6e000400000004d7fc06c8e040c51c0020260d9ae391238fdf9b5788603118369700800040000084160381306c501cda3c897c34382c062300000800000002001208260d89fb9adf911fa9039b3ba23=true:=by decide +kernel
theorem a11:R 176 16 0x780e010006ba06e45ec084054d8cec610a04c761b496e905e86efdd25fa41f41743a30e0000000001cb380018025843be759ce20061debbbc700eedddd3840ee5cee1c0323a2f744ee55c9987806edfc9983896eddd66ba84771676ceed5d5007000003b470ecdc000000000000000e85c00598e0ec030ece41c8f5c8f7c3c382c0623001d939d8bbb07040eb7c1d6b8754e0490e81c6cae0d97c596e1d84c3b38f723c723cf0eee0b0188c0040ebdc0330039f7000165381d86ce39c8edc8efc3b382c062300c0020075ce00000000100e79c41000c1306ce35c8e9c8ebc3ab82c03075ae000000039d70d91c1d678b25c09836718e472e757e1d1c160311803aa7000004000ea5c000002439c700004c3b60ce2dc8e1c8e3c7b0188c20000004000750ee9dc0000100e6dc41004c3b06ce29c8ddc8dfc39b82c2b000000000cc08066044662198260d91b391b7a0c1674ce83118000000000100e69c40080001306ce51c8d5c8d7c39382c2300c400cc00400802011542686d1fba34747fe8d3c38b82d11a030000000000074aee91c080732e208590e04c1b3a3739372337233f0e0e0b36c0000000010cbdc458ee04c1b389723ef3a270dce0b0188ce85dd038073eee79c39d71ce39cdb9734ee65cb987397758cea0dc06131d86dc93b88772cee55c36b82c0623=true:=by decide +kernel
theorem a12:R 192 16 0x201efba7bbe3dd71484ccfc999badb74134a6961caf3a58f2bde249c160311800f79c27bae000003dc7082b69c0262bae4afe7b7e245c1603118060021404020440134a6959cae3a56f2b9e9ed11b9b0001ed3808000002110b65c09bd62b6e7b3e4abe241c16031188002012204210a95026e0d2a395a74a9e56bd7b0e9ec06234a4002aaaa955e4bba87466a95519aa555696a8cc1343694dcacba53f2b3e88e75ebba2b4a40aaaabc8774ee335466aa3304d0da5272b0e94bcac7bd67a32e8ac0000f55c3d470000000000003a1700005ace0ec030ec929c92bcef5c40382c0623007a6e7a4ef45c0079ce0f2dc0e81c003c770f01d6ab876130ec925c927cef1c3fb82c06230040f41c39f700003c67005a8e0761b2487248f3bb70fce0b0188c03000009e7b800000001cf38004000c1306c91dc91fcee9c3eb82c03079ce004000073ae001e6b84dad370260d923392379e6387c70580c4600f2dc00000013ca700000e71c0005ec04c3b60c915c917cee5c7b0188c2000000004792ef21c0000736e001e2b80098760d922392279dc387b7058563c77000f19d02078ae115cc382146602b49c098ec36a4375e23a90fc3d3c0c0623000000000000e5dc003c37784e00205a2e04c1b24273c17242f3be70f2e0b5187=true:=by decide +kernel
theorem a13:R 208 16 0x7eaefd1df9b813f2747e2e234adc27b6e807931d5b9338729b539a338965713a8677167e0efbdd20000000000008cc066098362dae4cfe82cfbbd062300000000000020826f58b63933789b705a2300c0000000005c2e04c1b5097268f5097a22e0ba80f4b7c03ed700200000ae0707d4e098762d4e2d5e82cf9dc062300000000008cc066098362d2e2d3e82cfa1d062310040a4249504d0da6172d0e987cb47899705a2306ec0a800000000fb1c1b4c0e59dd307967f02cf99c2300c0000000000210281306c599cfafc97fc4c382d118fa9c0080024809024466a552604c761b4bce595d2f7965f41be9741683a44e0003e87000600008570000001418ac61064183e7724c930f99d263e57102a4251e86386cfed59f279367750cf91cab7dd5b1a0d50070903e3757c5eaf89d5796eea9dc0fab37f702eacddd6f3a09a3b4b8e58dd2e7963f12ee7b0188c1f1380000000002042b75c098362c4e4b7e7c3e259c160311a52010554c6aa95e53ba975566be97c1eaacd5d2f81d55504dc1a5a72c2e96bcb0f89573da034067bde3de700200cd3c0f6bc19a381ed396e38003df714d2cb95f74b3e57fc49b82c2300c03=true:=by decide +kernel
theorem a14:R 224 16 0x280fe4077000f51dd9b8351f104bc1a8b8824e5e8e000c534f0e609d3c7982f156e0b08c030081ae00201382000008822ebcdc09876300e4efe821e2a5c160311800818e405f202b8000f4ddd938080217938bb9d03dc130ed3b397f74ede5ffc0b40e70188d037c40d71031c0809e4047000f49dd8b834df102fc1a6b8816e5e2e2ee703b0ed3ab97e74ebe5fbc54382c2300e037c03f4067806e7dae7c6e05e8bbb07707edb3dab7b4cf697e815ee0ddb63b567698ed2dd029d783aef7510f025e0438eca69d1cbeba74f2fbe29dc16031180c06907beeb007d600baaa5e83baf7705ead27dc13ab4975dae8768ed39b97a74e7e5ebc52382c06234a400555a5a955e7bbae7466a55466a555a5aa82686d39397974e5e5e7d146e80d15804077000021000045d8e06c031767270f3f5f144e0b0188c0406700084000043fa75d6e04c3b175726ff3f4f142e0b0188c202ba023c037475ae79ce36b734872672e60039ff3aea750ee3b0da6472e8e9c7d377bf8f7e7e281c16031184027000000000215d2e04c1b173726df3f7f13ee0b0188c01ef385005c0000054c00ae8700d8b9393679f9789e70580c46018b001c0054d0203dc7423acf0d1fc2a02b9dc84d0da6372e2ebfff535f89d72d80c460ff9c000200000000000ff5dfe38008173381306c5c1cfefc9abcfdbc4e382cdb1fd380400290882102a33b18428131d86d31396f75fcfa9a7d05adb07f0e01fbb800030000030010087ece00b8dc400c=true:=by decide +kernel
theorem a15:R 240 16 0x144874804c47f623ba8cd4ab119e22ba3353536223ac43f466a5a6c44f5886e8cd550ac7653158aed76b4568ad019109c00033408119a10d62a644d869a332504c761b872f0bde1cfc2ff6123a0c468305ce4417200123101c287ee421080650f9d0f5ca883c5961e38ecceae1db90db10e9c4b00d1594397554387280c92c377254367402a8c35730d1d55555866eaaadb56193c317860e8ad585eeac2e741d057716c2d741ecd42c7480154615b842af6153aa0d55555852eb0a1e13ba8355556137b097d541aaaab099d84aeaa8ad5078b541c24755555068ad41aaa03508dd20551a08e422f6113aaaab085d840f07dd583dead20f83beab079d5a1ff075d5418ad07b360e380941bf20db8a4282de5059e0aba11a231188e572b158ac06034a42ad2d5834f065c66a8cd519a01ba3d1e8e8d7d1afd1e8d01841b7002080100001081184611a56118ac560301800094b00000002108c2308d2b45611a0c0600020d38000830e001081184611a56118ac5603018000832e0000491061c41008c23417708d2b158ac0603000033000002082108c2308d2b45695a0c0641670802042042066a420a3a1188c462311a036562b15a0320ab800cc06681023342414f153241470d354231188c462395cad15a0c06831581100100000f55dda380802003304c1b4f2e60dd3cf983f02d04dc23=true:=by decide +kernel
theorem a16:R 256 16 0x22eba22e79171c516dd1167ca2cb962bb81682c160bb9dce11b8ae2b380c22e3801000000002100b02c0b5cc0b844e2b8aae0308b6e0002004000018c0660581605ae7085c56894702c000000045a70009b080581605ae605c20715c547018000000048445a700002c0b519f02d7383ee2b8a6e0322cb804002902102aaa2ce0a9360582c160b05b163db9b079d0180001000000209b019ac60581605ae7075c5686375cc8aee0040026ec6420a67e1ac8a2ce26cb437d02c160b0582ee77341c247418ad05cea2b3a4021157d8aaea0b5544a3ac5478a6e82d550c7ea82d550c6ea8157716a82e7004527245451f228b8a108444af1127c8894e224bb121ca213a8768ee20bc367883f0dbe163c2374a4055a5ab13de26b8cd519aa8cddb4a7101e1abc40f86bf0ade823ba308a2e00400080000800000008040288ee00061da1a3a1ffa287c2a7844e00000113dc00001131c0000020136014467000314d0f9d0fbd139e143c20700000089ae000001084211131c400401115c000c5344b743d743df84ef07dc894e0101052102114676301424da6d8eca6db6db2b61e7b079d019125c2000210210335042c43729238ee963c3a7864e80d877f099e87fa23=true:=by decide +kernel
theorem a17:R 272 16 0x2326dc04020d906d4aa8dbac65269c2932f261d199525de4b3949495724a390108926e49492f2246aa00ec917510f48e483aa91efab323bcc8d72463a45b9229c802124d72120191d771d971a5756cd316e5225c4b00e443aa460e80c80243ba090de48670548c84720484242c80724cb1e5d1b681fc7478d0f1d3e347c2c71584867002000000000000000420147f7011b42d19dd1cfd217e1538ac00100000000019892602c0b02d7302d062b4061211c00040000000c7e71019826a18e8cce8cde82e14b88c3b00000000001209c0000002100a3eb808da168e2e8e3e906f0a1c5600000000000049008904e040008023e3808da16902e8e0e8e1f09dc560000000010000cc4d301605816b98168315a0300002000000058f4e2033503704c1b464746ff417095c46461ea403a42047ff63fbaa958fcec7d78f8eaa6817b1edd8f5eaa97db1efd8f4eaa334663346e3bbc2e363c6178d9f187d15b071d0191e5c002008d3a25e408a24e1ac8a0be26d4668cc8271d9c371ade303c6bf8c1e82d0603418ac8d03f00100285942c882ca951a18e5b1812128f1e12128f0ec77726ca902cb1d9d49528eae47472002014737204851c9ca38ba383882caa86a31bdcb407c2428dce8daec6c752572a40b2c6b7635392a51a5d46874020633ba82d558cceb195d416aac64758c6f189d8c2eaecd05ab181e2fbaac5e7=true:=by decide +kernel
theorem a18:R 288 16 0x994e400014c972002990e531dd319c524a88a6b021662ba623a61b825305cb2f9c94d6404e5db86e5b3c90f6363a2b6613800000000006b0014660b81306c89dd23fc18fd05c387119301c0010204212904bf765f3935904c761b500bcb5791cf1a9c1680d01825eb80000006c20108c98b18044bc70895ae0012edc4207610225d3800000000000972e25c3844b77129fc4a870896fe253b8951f2d9c4225af896ae0968e259b82593a258b8a44a55b9299d31a4f381364dbc94791c68705c36711c8a70184b17008000000421295c009836926e960f19dc170d1c46018002000000a0200260da4682d2bdd118060000400002523812b9c0826a36e91c65705c3371180695ae000000020a020404c1b48d05a563a2300c956e040029082a842814804e4d386d955ec917416b6e44b80c000000020944e04a970209836a21f18dc170c5c4625a543800000008401285c004c1b4a7f48e31382e18388c035299d020652baaaa5948eaaaa5651bca27942eaac9f764e3ab4d4827261c37241e46c617456ca07910e030000000000033b18c9f7000983691a37ba0b85ce23230724f380021009e6024ebb271c9699009c9670dc8d791c5f705a0e82ba03d5c3b7=true:=by decide +kernel
theorem a19:R 304 16 0x866404d67100826a3801b06c1b06e160b2988c030000002020bec07d800d8360da0b06ea2788c03008001082a8542814806c361b72686d05a531d80c000000010802693801b06d9306e160b2988c03481019aaf351d7daaa5669bc4e697afb554acd3f89cd2757dacd175540d86c361b0db0b4a6c2c76030000000000119a2e2206c1b06d431d0594c461d802683804cf70080402266b804ca711301c04d2f5d253e3a382e20b88c267b8100000008400992e004c1b4957493f8e6e0b87ee2300c000080000004c87099ce104d93265749278e4e0b0188c030000000000844c7700260da5cba45bc71705c3e71180600000000490204c67001306d231d2e1e38382e1eb88c0300000000082802004c1b48d05a2f3a2300c99ae04002908055423320a46b20272f1c36c2d796ef247d05b0f1d018000000000000402032cd60404011001306d333d2dfd059b6000000000024c470996e104c1b23274a778dce0b2588c4b00000000010840986e04c1b240700d2a3e36b82c0623=true:=by decide +kernel
theorem a20:R 320 16 0x15300272b854c0d826098271b0580c4601800280000000000da1342605826118060080273b8000004e4709c2e06c1304c138d82c062300c004000cc0139dc0009c6e1381c0d826098271b0580c4601800000000000021b426098160984601800020000000000130d84c269cde098166d807397d395c0019c8f38dc004e270004e2f0000261b0984c261346c2b46c035daa6019c2f381c00001bedf6fb7dba38e0b00c030137dd014def229bce5371d5361d0372f5e4dbcbdf937f40fc163b11a0300200000000a9844db70a981b06c1b06e160b1d88c0300080000002803ec00d8360da0b06d1180609bce0000000080400001666302020088009a4d3a6efa5e7a0b0ec000000000021026cb81306d265c034adf8f0e0b0188c8cdc7000014dbf29b6e452488a8042cda729b3e042cdaf29b2e094d7724a9013976f261e5dfc98f63bba3b4761361c00000000000119aee04c1b4977497f09474163b11800009ace00011429c26ab801b06c1b06e160b2988c03=true:=by decide +kernel
theorem a21:R 336 16 0x9f7e4fb70084cf6f133d9c9e6e0036130984c271b058ec4601809f8e000049e4e4fb74b174cff4faf90cf171e28bc1b709f4e00000000000278b88404c1b49574b0f90ae0b8a0e2300c0000000000008cc4404c1b4af74aff4168311806000000013e5c0009e0e2101306d22dd22fe41b82e27388c03000000093bdc9cee9ace9f0e9f2f209e2d3c4c7830e000000009f0e100827738848260da463a467c817a33f12de0bb806000000004001119888098368bce959e82d062300c08027bb8000400039aec1049ece9bce956e9ebe99bec59744a727ab8001408150a04d640a9f35509ccf375f26c2d7998f2a9d8b0e88d018013d1c09e5e4f27040a8042ced7021676f84f3766e3cca794cf32be537b201d890eceb727938400008100811395d36dd295d327d3c7d1fdd11dd3a9c0013bdc08100811391d355d31dd31fd3c1d1f5d119d3a5c00001024ef70101138dd351d3b9d319d31bd1f1d115d3a1d4ed7102aaaaac399aaaaa9c4f369e69b9ae763cc5f947e338f6ec44753add2042757b3a9d466aa59d2f3a1d19aaa56a68cd552ad355268cc66aa363b85cc27940f30be507b071d15a03=true:=by decide +kernel
theorem a22:R 352 1 0x9f9e4fc700204f7f027bb89e8e137de683cb279a1f2cbe43bc5d745274fd7=true:=by decide +kernel
theorem safe:∀ i t,p13d2 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (A (s a12) (s a13))) (A (s a14) (A (s a15) (s a16)))) (A (A (s a17) (A (s a18) (s a19))) (A (s a20) (A (s a21) (s a22))))))
end Cp13d2
namespace Cp13d1
def R:=m3f B p13d1 p13d2 353 10
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d1 i n:=f2f Cp13d2.safe ok
theorem a0:R 0 16 0x8200926f3a9baea16e392123bc910e74731b8268edf5945c5ae54f29f851c1603118db752d4b08da76cb9b0f4b0548507ac6e6bfb56503ac6e6bba869cdd2836b380c263b0d941c58e50f16784dc16d576a380c4608b4dd205697aad2755a2eaaaaacd7586eb77557aa1fd54ea877393a09a3b7064f715b93fc57e1273d80c46201a0e9167b99de339c59aea84ff90de4ccf27dc86726639c5d2b2dc134a64e715393bc55e1170580c4680c554a40aaaaab29d92eaaaaab09d6ce335466aa3304d1da1b26b8a5c9be29f08382d15990ec77020633b15c0c47261b984e58fac5d60e483f241bac6eb05cb01d7ee6f730b80c263b0d929c92e4af24faf9d7ae0c70580c465e3aedc900ba75cb925c78b8716ee5b396aeab4759bac9d2c7d62eb0729d720bca77c827373981c06131d86d5eeae724391dc91e47f05b82c06232b5d58e40855b8cc0aa758dc866138eb1b953ea8753bb56aa869b5d28353380c263b0d901c4ce46f22f829c16a5f52780c46946e8102a2f550baaa81d4fbaa7bd553be9cf531e81f536eaaa9f3cd8e8263b0d8fdc4aea6bd227825cb6031194cb8024024909874bba01c92de5702e6b74a95704c761b1f3891d21f821c160311a03528e937524e245ca8241d47fa39d1ae8c745ba29d512e887a1a1dd0cea17d09ea837413d0d02e80fc43a7f73f39f5d6869f3d702e9a9e8603098ec363d711b9efcf5e42f20f81dc16036da7973c3a77f4eee0ece81d7ce9e7573a3a7373939c5d5383a6f7373a6df3679afd357a9a7cd1e677333a6d73639add353a9a5cd0e67f337a979c06131d86c74e2071d7883c06e027018ac06034657481406664f31f991cc6e989d5519985cc0e97fd55d5a5f755686a5e704c761b1cb87dc73e1ff4bae82c06234b8e5b75169d2cb82c395dc7f65672ab951ca6e52728b941c9ee4e726b931c064b701929c92e48723b919c8ae911d21b909c82e4071fb8f9c7ae3c7258edc063a71cba031c38ddc6ce0346ae8d1c66e8c9c0c5c60e17b8b9c5ae2c715b8a9c52e28713b899c4ae24711b889c42e2070fb879c3ae1c70dba1a70cba18f430e00bb859c02be14f0ab851c26e0b0939ec22e10707b839c1ae0306382dc15e0b04f90c11e07f037817c09e0305382c12e5b04381dc0ce05702380c06e02741680c02e007=true:=by decide +kernel
theorem a1:R 16 16 0xaaae902154f6a8ea33552d4dea4e8cd553536a2e8cd552d36a3ea93525e84f3b797bc89e5ff22f628ebfdda83d3fd4f7539c0d35e98f4bf295e52dca5394970a438261b0984c26138d82c062300c8d1dc0102a379519ca8aea542a27950fca88e5437a13aaa0ba904e58f1f7967c7fe24e0b1d88d204680f3f79f7acf7f673cf9f3acf5f673c79dbbb39d3a8361b0d86c370b0594c463b019397200853872129bb94d9d3574d1d5b3666e53274c5d30797baa973b2d7209cb1c372b78f7c45c16fd711a953a04ca5d943ab27764ceb257923c8de44eece42f207c58271f70dc79e4710705bf1c471d701a8e3a40211bf636eb1a755632eb1878bbb16f5562beac59d558abab147716ac4dd1b893c2e22f10788fc43df6e2b50f7484877b0e7561aec31e16ec2be13eb0a784bac21c0b0582c160bb9dcdf4e2b83b80d419d2015460af04f608ea0d555581bc09d06ab01f5601e835580bab0075fee83506fe7500c76537ebbf1dfbefcf7dbbe9d3e5d213e1defebddd7b3aaf577a3bcfd5e5ef375793bc5d08c46231188e572b158ac0603210f070ef72242004e8f1d0e0321d78eadf294f56b94a39e5c1d8061d971c68e5cf1a7869c160311bbbcee73b5cec775bae7f737ae77733adb75a6eac775dbab3d47e99f49fab1d46e99749b9e1ccae3b098ec765b719b96fc67e1970580c464256370201002960449781ddcbd3adde0d965c64e2d7861c160311b93ce47361cd070ea7633ae9d57e243c55b89070ece0761b2c38c5cb1e31f0bb82c062300d55555574baa5202ad2d562bae5c66a8cd546680c1343657718395fc61e16705a031d0ee77733811cae9391d0b71c99ce8b87311c944e47b9225d6375c6e5c4ee173ab991c06131d86ca4e2e72b7957dc1edff0ab82c0623=true:=by decide +kernel
theorem a2:R 32 7 0x2c0eabde579c52155fcaaef55755f768ef397953ce7e55f1c787bc19df2e15e7002000000004354729eea33a52e9c7abbf1b7873c11deee00020000000233019a9cea2ba50e947b1a7571d06f67000000015a700084dd4dca6ba80e9b3a6deadbc61e18f0377ab80000000124569c412a4e531d3f7565d3574d7e2ef0b7813bd1c00000000082233019a96e9f3a4ce9a7b167563d06f372aee01000a4204228cec614294a7a23cf5e64f2576adeccfd853b017=true:=by decide +kernel
theorem safe:∀ i t,p13d1 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (A (s a0) (A (s a1) (s a2)))
end Cp13d1
namespace Cp13d0
def R:=m3f B p13d0 p13d1 39 8
theorem s {i n v:Nat} (ok:R i n v=true):j5 p13d0 i n:=f2f Cp13d1.safe ok
theorem a0:R 0 2 0x24ce90297d4aea47551ba2743ea83d0baa073ee8f39d738e6dcd39bf35e65cc39772ce95728e93f49b824e45c878ff20e3dc738d718e2dc5389711e1fc3785f10e1dc3385708e0dc06131d86c1381705e07c0382c0623=true:=by decide +kernel
theorem safe:∀ i t,p13d0 i=some t->¬c2 full b4 t:=by
 apply f1
 exact (s a0)
end Cp13d0
theorem close11u2:¬c2 full b4 (b7.s1 11 2):=Cp13d0.safe 0 _ (by decide +kernel)
theorem close10u3:¬c2 full b4 (b7.s1 10 3):=Cp13d0.safe 1 _ (by decide +kernel)
end w3
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14:Circuit:=⟨[⟨.or,[4,5]⟩,⟨.and,[0,6]⟩,⟨.and,[0,1]⟩,⟨.not,[3]⟩,⟨.or,[2,8]⟩,⟨.and,[2,4]⟩,⟨.or,[1,9]⟩,⟨.and,[6,8]⟩,⟨.or,[7,10]⟩,⟨.or,[9,11]⟩,⟨.and,[12,14]⟩,⟨.not,[16]⟩,⟨.and,[15,17]⟩,⟨.or,[13,18]⟩],19⟩
theorem upper14:HasCircuitSize 6 (fun x:Fin 6->Bool=>(13298435416962957319:ℕ).testBit (tableIndex x)) 14 :=
 ⟨witness14,by simp [witness14,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127679__k14
open PEqualNP.Outside.V_meta_127679__k14 in
theorem PEqualNP.Outside.V_meta_127679__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13298435416962957319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13298435416962957319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
 refine ⟨upper14, ?_⟩
 intro s ok
 obtain ⟨b,u,total,bm,um,run⟩:=jn.b7.kf ok
 by_contra! short
 by_cases h2 : u ≤ 2
 · apply w3.close11u2
   exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
 · apply w3.close10u3
   exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
