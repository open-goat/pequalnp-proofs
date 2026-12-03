import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127207__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 64
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a &&& ~~~b else ~~~a&&&b
def ei (a:Sig):Prop:=a≠zero∧a≠one
def ej (u:Bool) (d:Nat):Prop:=d < 2∨(u=true∧d < 4)
def fX (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
theorem ek {u d} (h:ej u d):d=0∨d=1∨(u=true∧d=2)∨(u=true∧d=3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d=0∨d=1∨d=2∨d=3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem hD {u d} (h:ej u d) (a b:Sig):bin d a b=bin (fX d) b a:=by
  rcases ek h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,fX,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem jx {u d} (h:ej u d):ej u (fX d)∧fX (fX d)=d:=by
  rcases ek h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def es (u:Bool) (target:Sig):Nat→Finset Sig→Prop
  | 0,S=>S={target}∧ei target
  | k + 1,S=>∃ (U:Finset Sig) (a b:Sig) (d:Nat),ej u d∧S=insert a (insert b U)∧
      ei a∧ei b∧a≠b∧
      bin d a b ∉ insert a (insert b U)∧es u target k (insert (bin d a b) U)
theorem es.stop {u} {target:Sig} (hp:ei target):es u target 0 {target}:=⟨rfl,hp⟩
theorem es.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:ej u d)
    (ha:ei a) (hb:ei b) (hab:a≠b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:es u target k (insert (bin d a b) U)) :
    es u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem es.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),es u target k S→Prop}
    (stop:∀ (hp:ei target),motive 0 {target} (es.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:ej u d)
      (ha:ei a) (hb:ei b) (hab:a≠b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:es u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail→
      motive (k + 1) (insert a (insert b U)) (es.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:es u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma g3 {u target k S} (h:es u target k S):∀ a ∈ S,ei a:=by
  induction h using es.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gC {u target k S} (h:es u target k S):S.card≤k + 1:=by
  induction h using es.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma eB (i):bit i zero=false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma eK (i):bit i one=true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma fk (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma f6 (i d) (a b:Sig):bit i (bin d a b) =
    (if d=0 then bit i a&&bit i b else if d=1 then bit i a||bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a)&&bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem eA {a b:Sig} (h:∀ i,bit i a=bit i b):a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u&&bit 0 a then neg a else a
theorem jy (a:Sig):nrm false a=a:=rfl
theorem jY (a:Sig):bit 0 (nrm true a)=false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,fk,Bool.not_true]
theorem j6 {u} {a:Sig} (h:bit 0 a=false):nrm u a=a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a)=a:=by simp only [neg,BitVec.not_not]
theorem jn (a:Sig):nrm true (neg a)=nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,fk,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem j7 {a:Sig} (h:ei (neg a)):ei a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem j8 {u} {a:Sig} (h:ei (nrm u a)):ei a:=by
  unfold nrm at h
  split at h
  · exact j7 h
  · exact h
def f3 (d:Bool) (a b:Sig):=if d then a|||b else a&&&b
theorem f2 (i) (d:Bool) (a b:Sig):bit i (f3 d a b) =
    (if d then bit i a||bit i b else bit i a&&bit i b):=by cases d <;> [simp only [f3,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [f3,bit,ite_true,BitVec.getLsbD_or]]
theorem jz (d:Bool) (a b:Sig) :
    ∃ e,e < 4∧nrm true (f3 d a b)=bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply eA
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,f2,ha,hb,f6,fk,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (f3 false) one
  | .or=>xs.foldr (f3 true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def eZ:List Gate→List Sig→List Sig
  | [],w=>w
  | g::gs,w=>eZ gs (w++[gv w g])
def ep (w:List Sig) (v:Sig):Prop:=v ∈ w∨¬ei v
def fy (u:Bool) (w:List Sig) (v:Sig):Prop:=ep w (nrm u v)
private lemma hF (a:Sig) :
    bin 0 a one=a∧bin 1 a zero=a∧
    bin 0 a zero=zero∧bin 1 a one=one∧
    bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a∧
    bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a∧
    bin 0 one a=a∧bin 1 one a=one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply eA <;> intro i <;>
    simp only [f6,eB,eK,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jK:neg zero=one∧neg one=zero:=by decide
private lemma fD {w:List Sig} {a:Sig} (h:ep w a) :
    a=zero∨a=one∨a ∈ w∧ei a:=by
  by_cases hz:a=zero
  · exact Or.inl hz
  by_cases ho:a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def fu (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,ej u d∧a ∈ w∧b ∈ w∧ei a∧ei b∧a≠b∧z=bin d a b
private lemma jo {u w a b} (d:Nat) (hd:ej u d) (ha:ep w a) (hb:ep w b)
    (no:u=true→a≠one∧b≠one) :
    ep w (bin d a b)∨fu u w (bin d a b):=by
  have rz:ep w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:ep w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=hF a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=hF b
  by_cases he:a=b
  · subst b
    left
    rcases ek hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases fD ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases ek hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases fD hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases ek hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem g4 (a:Sig):nrm true a≠one:=by
  intro h
  have:=jY a
  rw [h,eK] at this
  exact Bool.noConfusion this
theorem gD {u w a b} (d:Bool) (ha:fy u w a) (hb:fy u w b) :
    fy u w (f3 d a b)∨fu u w (nrm u (f3 d a b)):=by
  cases u
  · have e:f3 d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=jo (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold fy
    simp only [jy] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=jz d a b
    unfold fy
    rw [eq]
    exact jo e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨g4 a,g4 b⟩)
theorem f4 {u w} {v:Sig} (h:v=zero∨v=one):fy u w v:=by
  refine Or.inr fun hp => ?_
  have:=j8 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma fK {u} (w:List Sig) (i:Nat):fy u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact f4 (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jL {w a} (h:fy true w a):fy true w (neg a):=by
  unfold fy
  rwa [jn]
def el (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma jM (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono:u=false→el g=false) :
    fy u (w.map (nrm u)) (gv w g)∨(el g=false∧fu u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):fy u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (f3 d) (if d then zero else one))∨
      fu u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (f3 d) (if d then zero else one))):=by
    have unit (v:Sig):f3 d v (if d then zero else one)=v:=by
      apply eA
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,f2,eK,Bool.and_true];simp only [ite_true,f2,eB,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (f4 (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (fK w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact gD d (fK w i) (fK w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact f4 (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jK]))
    | cons i l=>exact jL (fK w i)
private lemma gE {u target} {w:List Sig} {z:Sig} {k S c} (h:es u target k S)
    (hz:ep w z∨(c=1∧fu u w z)) (sub:∀ a ∈ S,a ∈ w++[z]) :
    ∃ k' S',k'≤k + c∧es u target k' S'∧∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w∨a=z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=g3 h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:es u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu:∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,es.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a≠z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma jZ {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono:u=false→∀ g ∈ gs,el g=false)
    (hp:ei target) (hout:target ∈ (eZ gs w).map (nrm u)) :
    ∃ k S,k≤gs.countP (fun g => !el g)∧es u target k S∧∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,es.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w++[gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=jM u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':ep (w.map (nrm u)) (nrm u (gv w g))∨
        ((if el g then 0 else 1)=1∧fu u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=gE ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:el g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma jN (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (eB _).symm
  | some a=>rfl
private lemma k0 (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g)=g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,jN]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact eK _
    | cons a l ih =>
      change bit i (f3 false _ _)=(_&&_)
      rw [f2];exact congrArg (fun x=>bit i (w.getD a zero)&&x) ih
  · induction l with
    | nil=>exact eB _
    | cons a l ih =>
      change bit i (f3 true _ _)=(_||_)
      rw [f2];exact congrArg (fun x=>bit i (w.getD a zero)||x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [fk,eB]
    | cons a l=>exact fk _ _
private lemma gO (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (eZ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (eZ gs (w++[gv w g])).map _=_
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,k0 i g w (hg g (List.mem_cons_self ..))]
abbrev ed (R:Type):=R→Bool
def inv {R} (a:ed R):ed R:=fun r => !(a r)
def eh {R} (isOr:Bool) (a b:ed R):ed R :=
  if isOr then fun r=>a r||b r else fun r=>a r&&b r
def fY {R} (d:Nat) (a b:ed R):ed R :=
  if d=0 then eh false a b else if d=1 then eh true a b else
    if d=2 then eh false a (inv b) else eh false (inv a) b
def e8 {R} (a:ed R):Prop:=∃ b:Bool,a=fun _=>b
noncomputable def f0 {R} (a:ed R):Nat:=by
  classical exact if e8 a then 1 else 0
noncomputable def ga {R} (xs:List (ed R)):Nat:=(xs.map f0).sum
def e4 {R} (u:Bool) (pool:List (ed R)) (v:ed R):Prop :=
  v ∈ pool∨e8 v∨(u=true∧inv v ∈ pool)
def gg {R} (u:Bool) (pool xs:List (ed R)):=∀ a ∈ xs,e4 u pool a
def eg {R} (u:Bool) (roots:List (ed R)):Nat→List (ed R)→Prop
  | 0,b=>b=roots
  | p + 1,c=>∃ (op:Bool) (bank:List (ed R)) (a b:ed R),eg u roots p bank∧e4 u bank a∧
      e4 u bank b∧c=eh op a b::bank
theorem eg.start {R u} {roots:List (ed R)} : eg u roots 0 roots:=rfl
theorem eg.two {R u} {roots:List (ed R)} {p bank a b} (op:Bool) (h:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b):eg u roots (p + 1) (eh op a b::bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem eg.ind {R u} {roots:List (ed R)} {motive:∀ p bank,eg u roots p bank→Prop}
    (start:motive 0 roots eg.start)
    (two:∀ {p bank a b} (op:Bool) (h:eg u roots p bank) (ha:e4 u bank a)
      (hb:e4 u bank b),motive p bank h→
      motive (p + 1) (eh op a b::bank) (eg.two op h ha hb))
    {p bank} (h:eg u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def kept {α : Type} (save:Bool) (x : α) (xs:List α):=if save then x::xs else xs
def Run {R} (u:Bool) (goal:ed R):Nat→List (ed R)→Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs=>∃ (op:Nat) (ka kb:Bool) (a b:ed R) (rest:List (ed R)),ej u op∧(a::b::rest).Perm zs∧
      Run u goal s (fY op a b::kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:ed R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:ed R} {s:Nat} {xs zs:List (ed R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:ed R} {s:Nat} {a b:ed R} {rest:List (ed R)} (op:Nat) (hd:ej u op) (ka kb:Bool)
    (h:Run u goal s (fY op a b::kept ka a (kept kb b rest))):Run u goal (s + 1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:ed R} {motive:∀ s ws,Run u goal s ws→Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h→motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:ej u op) (ka kb:Bool) (h:Run u goal s (fY op a b::kept ka a (kept kb b rest))),
      motive s _ h→motive (s + 1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ff {R} (a:ed R) (xs):ga (a::xs)=f0 a + ga xs:=by simp only [ga,List.map_cons,List.sum_cons]
theorem gF {R} (a:ed R) (xs) (k:Bool):ga xs≤ga (kept k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem eL {R} {a:ed R} (h:e8 a):e8 (inv a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:ed R):inv (inv a)=a:=by funext r;simp only [inv,Bool.not_not]
theorem hG {R} (a:ed R):f0 (inv a)=f0 a:=by
  have:e8 (inv a)↔e8 a:=⟨fun h=>inv_inv' a ▸ eL h,eL⟩
  by_cases h:e8 a
  · simp only [f0,h,this.mpr h,ite_true]
  · simp only [f0,h,show ¬e8 (inv a) from fun x=>h (this.mp x),ite_false]
theorem fg {R u} {bank:List (ed R)} {a} (hu:u=true) (h:e4 u bank a):e4 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (eL h))
  · exact Or.inl h
theorem gy {R} {a b:ed R} (op) (h:e8 a) (g:e8 b):e8 (eh op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem gz {R u} (op) {a b:ed R} {bank}
    (h:e8 a∨e8 b) (ha:e4 u bank a) (hb:e4 u bank b):e4 u bank (eh op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [eh,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [eh,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [eh,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [eh,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [eh,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [eh,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [eh,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [eh,ite_true,Bool.or_true]⟩)
theorem eM {R u} {bank v} (w:ed R) (h:e4 u bank v):e4 u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem j9 {R u} (roots:List (ed R)) {p bank a b} (op) (hp:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ q next,eg u roots q next∧e4 u next (eh op a b)∧
      (∀ v,e4 u bank v→e4 u next v)∧q + f0 a + f0 b≤p + 1 + f0 (eh op a b):=by
  classical
  by_cases c:e8 a∨e8 b
  · refine ⟨p,bank,hp,gz op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:e8 a <;> by_cases cb:e8 b
    · simp only [f0,ca,cb,gy op ca cb,ite_true];omega
    · simp only [f0,ca,cb,ite_true,ite_false];omega
    · simp only [f0,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬e8 a:=fun h=>c (Or.inl h)
    have cb : ¬e8 b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,eg.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>eM _ h,?_⟩
    simp only [f0,ca,cb,ite_false];omega
theorem gh {R u} {bank:List (ed R)} {d a b} (hd:ej u d) (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ op x y,fY d a b=eh op x y∧e4 u bank x∧e4 u bank y∧f0 x=f0 a∧f0 y=f0 b:=by
  rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,fg hu hb,rfl,hG b⟩
  · exact ⟨false,inv a,b,rfl,fg hu ha,hb,hG a,rfl⟩
theorem hH {R u} (roots:List (ed R)) {p bank a b} (d) (hd:ej u d) (hp:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ q next,eg u roots q next∧e4 u next (fY d a b)∧
      (∀ v,e4 u bank v→e4 u next v)∧q + f0 a + f0 b≤p + 1 + f0 (fY d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=gh hd ha hb
  rw [e,← cx,← cy]
  exact j9 roots op hp hx hy
theorem fL {α : Type} {k:Bool} {x a : α} {xs} (h:x ∈ kept k a xs):x=a∨x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem g5 {R u} {goal:ed R} (nc : ¬e8 goal) {s ws}
    (h:Run u goal s ws) (roots:List (ed R)) {p bank}
    (hp:eg u roots p bank) (hs:gg u bank ws) :
    ∃ q next,eg u roots q next∧e4 u next goal∧q + ga ws≤p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [ga,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f0,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have hsub:gg u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [ga,← (eq.map f0).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hH roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:gg u T (fY op a b::kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases fL hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (fL hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=gF a (kept kb b rest) ka
    have hlen':=gF b rest kb
    rw [ff] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ff,ff]
    omega
def e6 (a:Sig):ed Row:=fun r=>bit r a
def eX (f:ed Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem eH (f:ed Row) (r:Row):bit r (eX f)=f r:=by
  simp only [bit,eX,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem fa (v:Sig):eX (e6 v)=v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact eH (e6 v) ⟨j,hj⟩
theorem gA (f:ed Row):e6 (eX f)=f:=by funext r;exact eH f r
theorem k3 (a:Sig):e6 (neg a)=inv (e6 a):=by funext r;exact fk _ _
theorem jp (d:Nat) (a b:Sig):e6 (bin d a b)=fY d (e6 a) (e6 b):=by
  funext r;simp only [e6,f6,fY];split_ifs <;> rfl
theorem hJ {α β : Type} (f : α→β) (d:Bool) (a : α) (l:List α) :
    (kept d a l).map f=kept d (f a) (l.map f):=by cases d <;> rfl
theorem fv {α : Type} (k:Bool) (a : α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem fM (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma f7 (a b:Sig) (U:Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)=U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j=a then Or.inl ha else if hb:j=b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j=a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j=b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem hK {u} {T:Sig} {k S} (h:es u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset=S):Run u (e6 T) k (v.map e6):=by
  classical
  induction h using es.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset=(U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=fv kb b rest hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,kept];rw [h];exact ar
      · dsimp only [mid,kept];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=fv ka a mid bm am
    have ht:tail.toFinset=U:=by
      change (kept ka a (kept kb b rest)).toFinset=U
      rw [fM,fM,er]
      exact f7 a b U
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map e6) at progress
    rw [List.map_cons,hJ,hJ,jp] at progress
    have perm:(a::b::rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha'=>Or.inl ha') (fun h=>h.elim (fun hb'=>Or.inr (Or.inl hb')) (fun hj=>if ha':j=a then Or.inl ha' else if hb':j=b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem jA (f:ed Row):eX (inv f)=neg (eX f):=by
  rw [← fa (neg (eX f)),k3,gA]
theorem hO (d:Bool) (f g:ed Row):eX (eh d f g)=f3 d (eX f) (eX g):=by
  apply eA;intro r;rw [eH,f2,eH,eH];cases d <;> rfl
theorem fb {u} {bank:List (ed Row)} {a} (h:e4 u bank a) :
    fy u ((bank.map eX).map (nrm u)) (eX a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply f4
    cases b
    · exact Or.inl (eA fun i=>(eH _ i).trans (eB i).symm)
    · exact Or.inr (eA fun i=>(eH _ i).trans (eK i).symm)
  · have:=jA a
    refine Or.inl ?_
    rw [← jn,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem gi {u} {roots:List (ed Row)} {p bank}
    (h:eg u roots p bank) {T k S} (run:es u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map eX).map (nrm u)) :
    ∃ l V,l≤p + k∧es u T l V∧∀ a ∈ V,a ∈ (roots.map eX).map (nrm u):=by
  induction h using eg.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hO] at sub
    have rep:=gD d (fb ha) (fb hb)
    obtain ⟨k',S',hk,run',sub'⟩:=gE (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm'=>List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def et (a:Sig):Bool := !(bit 0 a)
theorem jq {u} {w:List Sig} (h:w.all et=true):w.map (nrm u)=w:=by
  have e:w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact j6 (by have hw:=List.all_eq_true.mp h a ha;simp only [et,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem jc {u} {roots:List Sig} {p bank T} (hp:ei T) (nT:et T=true) (nR:roots.all et=true)
    (h:eg u (roots.map e6) p bank) (hit:e4 u bank (e6 T)) :
    ∃ k S,k≤p∧es u T k S∧∀ a ∈ S,a ∈ roots:=by
  have hm:=fb hit
  rw [fa] at hm
  unfold fy at hm
  rw [j6 (by simp only [et,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=gi h (es.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(roots.map e6).map eX=roots:=by simp only [List.map_map,Function.comp_def,fa,List.map_id']
  rw [e,jq nR] at hs
  exact hs
theorem eY {u T k S} (h:es u T k S) {r s:Row}
    (diff:bit r T≠bit s T):∃ a ∈ S,bit r a≠bit s a:=by
  induction h using es.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a=bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [f6,f6,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem fN {u T k S} (h:es u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T≠bit s T)
    (isolated:∀ v ∈ roots,v≠a→bit r v=bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=eY h diff
  by_cases veq:v=a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem fA {u T k S} (h:es u T k S) (none:u=false) {r s:Row}
    (pos:bit r T=true) (negRow:bit s T=false):∃ a ∈ S,bit r a=true∧bit s a=false:=by
  induction h using es.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [f6] at hp hn
      subst none
      rcases ek hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [ite_true,Bool.and_eq_true,Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a,Finset.mem_insert_self ..,hp.1,hn⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a,Finset.mem_insert_self ..,hp,hn.1⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp,hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def kh (u:Bool) (roots:List Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e6 T)→L≤p
def e7 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop:=∀ k,k≤cap→¬es u T k S
def fZ (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T≠bit s T∧∀ v ∈ roots,v≠a→bit r v=bit s v
theorem g0 {u roots T L} (hp:ei T) (nT:et T=true) (nR:roots.all et=true)
    (essential:∀ a ∈ roots,fZ T roots a)
    (noRun:e7 u T L roots.toFinset):kh u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=jc hp nT nR h ha
  have he:roots.toFinset=S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact fN run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem eC {v:Sig} (hv:ei v) : ¬e8 (e6 v):=by
  rintro ⟨b,h⟩
  have hr:fy false [] v:=by
    apply f4
    cases b
    · exact Or.inl (eA fun i=>(congrFun h i).trans (eB i).symm)
    · exact Or.inr (eA fun i=>(congrFun h i).trans (eK i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gP (w p:Nat):tbF w p=w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1)=(w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem jd (r:Nat):Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by
  change (r % 2 == 1)=r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def gQ (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat→Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem ea (r:Row) (a:Nat):bit r (W a)=a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem ee (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem ey (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem fr (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem k4 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem f8 (w p:Nat):gQ w (Nat.pow 2 p)=w.testBit p:=by
  unfold gQ
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p)=0:=Nat.eq_of_testBit_eq fun i=>by
      rw [ee,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p=i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p)≠0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [ee,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [k4 hnz];rfl
theorem jO (o a b:Nat):W (nb o a b)=bin o (W a) (W b):=by
  apply eA;intro r;rw [f6,ea,ea,ea]
  by_cases h0:o=0
  · subst h0;exact ee a b _
  by_cases h1:o=1
  · subst h1;exact ey a b _
  by_cases h2:o=2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val=_
    rw [fr,ee];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [k4 h0,k4 h1,k4 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [fr,ee];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem jP (u:Bool) (o:Nat) (h:(u||Nat.blt o 2)=true):∃ e,ej u e∧∀ a b,bin o a b=bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o≠0:=by omega
      have h1:o≠1:=by omega
      have h2:o≠2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem km:W full=one:=by
  apply eA;intro r;rw [ea,eK];revert r;decide +kernel
theorem ki {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a=W b):a=b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def ex (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def Lw (u:Bool) (R:List Nat) (T L:Nat):Prop:=kh u (ex R) (W T) L
def bOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0)&&(E.map Prod.fst == R) && !R.isEmpty&&decide (ex R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev kq (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64∧et (W T)=true∧(ex R).Nodup∧(ex R).all et=true∧
  (∀ a ∈ ex R,fZ (W T) (ex R) a)∧ei (W T)
theorem eI {T R E} (h:bOK T R E=true):kq T R:=by
  simp only [bOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ ex R,fZ (W T) (ex R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [ea,ea];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [ea,ea]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T)=false:=(ea 0 T).trans h0;simp only [et,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i))=false:=(ea 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [et,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,eB,eB] at hd;exact hd rfl
      · intro hh;rw [hh,eK,eK] at hd;exact hd rfl
theorem kj {u T R E K} (hB:bOK T R E=true) (h:e7 u (W T) K (ex R).toFinset) :
    Lw u R T (K + 1):=by
  have b:=eI hB
  exact g0 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lCt {u T R E K} (hB:bOK T R E=true) (h:K + 2≤R.length):Lw u R T (K + 1):=by
  apply kj hB
  intro k hk run
  have b:=eI hB
  have:=gC run
  rw [List.toFinset_card_of_nodup b.2.2.1,ex,List.length_map] at this
  omega
theorem fh:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val=q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def eD (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b::kept ka a (kept kb b ((ws.erase a).erase b))
theorem gG {l:List Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset=l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem jB {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,ej u d→∀ ka kb,a≠b→bin d a b ∉ ws→
      ei (bin d a b)→(eD ws a b d ka kb).length≤cap→
      e7 u T (cap - 1) (eD ws a b d ka kb).toFinset) :
    e7 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset=S at h
  induction h using es.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=g3 tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset=(ws.toFinset.erase a).erase b:=by
      rw [show rest=(ws.erase a).erase b by rfl,gG (hn.erase _) b,gG hn a]
    have her:((insert a (insert b U)).erase a).erase b=(U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(kept ka a (kept kb b rest)).toFinset=U:=by
      rw [fM,fM,er,he,her]
      exact f7 a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=fv kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb;exact ar;simp only [kept,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(eD ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,fv ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(eD ws a b d ka kb).toFinset=insert (bin d a b) U:=by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset=_;rw [List.toFinset_cons,ke]
    have sc:=gC tail
    have len:(eD ws a b d ka kb).length≤cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def gR (u:Bool) (o:Nat):Bool:=u||Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def eR (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z::kept ka (W a) (kept kb (W b) (rest.map W))
def f1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def ez (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z::(bif ka then a::(bif kb then b::rest else rest) else bif kb then b::rest else rest)
theorem fG (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((ez rest a b z ka kb).map W).toFinset=(eR rest a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gj (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (ez rest a b z ka kb).length=(eR rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem je {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ ez rest a b z ka kb) :
    x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [ez,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gH {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(eR rest a b z ka kb).Nodup) :
    ((ez rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((ez rest a b z ka kb).map W).toFinset.card=(eR rest a b z ka kb).length:=by
    rw [fG,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gj]
def nth:List α→Nat→Option α
  | [],_=>none
  | x::_,0=>some x
  | _::xs,n + 1=>nth xs n
theorem gd:∀ {l:List α} {n:Nat} {x : α},nth l n=some x→x ∈ l
  | [],_,_,h=>by cases h
  | _::_,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _::_,_ + 1,_,h=>List.mem_cons_of_mem _ (gd h)
def asc:List Nat→Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x::y::l=>Nat.blt x y&&asc (y::l)
theorem jQ {l:List Nat} (h:asc l=true):l.Pairwise (· < ·)∧∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem jC {l:List Nat} (h:asc l=true):l.Nodup∧(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=jQ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ki (h2 x hx) (h2 y hy) e⟩
def LN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,e7 u (W T) k (s.map W).toFinset
theorem LN0 (u T k):LN u T k []:=fun _ h=>by cases h
theorem LNa {u T k D1 D2} (h1:LN u T k D1) (h2:LN u T k D2):LN u T k (D1++D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma eJ {z:Nat} {s:List Nat} (hnot0:W z≠zero) (hnot1:W z≠one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0||Nat.beq z full||f1 z s)=false:=by
  cases h:Nat.beq z 0||Nat.beq z full||f1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact km))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem lSr {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W')
    (h:W'.contains (R.map xN)=true):Lw u R T (K + 1):=by
  apply kj hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [ex,List.map_map,Function.comp_def] using this
def e5 {R S:Type} (rows:S→R) (a:ed R):ed S:=fun r=>a (rows r)
theorem gB {R S:Type} (rows:S→R) (k:Bool) (a:ed R) (ws) :
    (kept k a ws).map (e5 rows)=kept k (e5 rows a) (ws.map (e5 rows)):=by cases k <;> rfl
theorem fE {R S:Type} (rows:S→R) (d) (a b:ed R) :
    e5 rows (fY d a b)=fY d (e5 rows a) (e5 rows b):=by unfold fY;split_ifs <;> rfl
theorem gS {R S:Type} {u} (rows:S→R) {goal s ws} (h:Run u goal s ws) :
    Run u (e5 rows goal) s (ws.map (e5 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,gB,fE] at ih ⊢;exact Run.two op hd ka kb ih
theorem gb {R S:Type} {u} (rows:S→R) {goal s ws} (h:Run u goal s ws)
    (nc : ¬e8 (e5 rows goal)) {roots:List (ed S)} {p bank L}
    (hp:eg u roots p bank) (hs:gg u bank (ws.map (e5 rows)))
    (hl:∀ q bs,eg u roots q bs→e4 u bs (e5 rows goal)→L≤q) :
    L + ga (ws.map (e5 rows))≤p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=g5 nc (gS rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SD:=Nat × Nat × List Nat × Bool
def SP (u:Bool) (R:List Nat) (T:Nat) (s:SD):Prop :=
  (∃ (f:Row→Row) (roots:List Sig),(∀ r,bit (f r) (W s.1)=true)∧
    (∀ a ∈ ex R,e4 u (roots.map e6) (e5 f (e6 a)))∧
    ¬e8 (e5 f (e6 (W T)))∧
    ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e5 f (e6 (W T)))→s.2.1≤p)∧
  ∀ v ∈ s.2.2.1,v ∈ R
def gk:List Nat→Bool
  | []=>true
  | x::xs => !(xs.contains x)&&gk xs
theorem gI {l:List Nat} (h:gk l=true):l.Nodup:=by
  induction l with
  | nil=>exact List.nodup_nil
  | cons x xs ih =>
    simp only [gk,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def eQ:List Nat→Nat→Nat→Nat
  | [],w,_=>w
  | v::vs,w,r=>eQ vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem fl (v i:Nat) (b:Bool) :
    (if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_testBit,Bool.false_and]
  · simp only [↓reduceIte,Bool.true_and,show Nat.pow 2 v=2 ^ v from rfl]
    by_cases h:i=v
    · subst h;rw [Nat.testBit_two_pow_self,decide_eq_true rfl]
    · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h),decide_eq_false h]
theorem hS (vs:List Nat) (w r:Nat) (hw:w < 64) (hv:∀ v ∈ vs,v < 6) :
    eQ vs w r < 64:=by
  induction vs generalizing w r with
  | nil=>exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx=>hv x (List.mem_cons_of_mem v hx))
    have hv6:v < 6:=hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem eS (vs:List Nat) (w r i:Nat) (hi:i ∉ vs) :
    (eQ vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil=>rfl
  | cons v vs ih =>
    have hne:i≠v:=fun h=>hi (h ▸ List.mem_cons_self ..)
    have hni:i ∉ vs:=fun h=>hi (List.mem_cons_of_mem v h)
    rw [eQ,ih _ _ hni,ey,fl,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem fm (vs:List Nat) (w r j:Nat) (hj:j < vs.length) (nd:vs.Nodup)
    (hw:∀ v ∈ vs,w.testBit v=false) :
    (eQ vs w r).testBit vs[j]=r.testBit j:=by
  induction vs generalizing w r j with
  | nil=>exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [eQ,List.getElem_cons_zero]
      rw [eS vs _ _ v hv_not,ey,fl,hw v (List.mem_cons_self ..),jd,decide_eq_true rfl,Bool.and_true,Bool.false_or]
    | succ j =>
      simp only [eQ,List.getElem_cons_succ]
      have hj':j < vs.length:=by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj
      have hw':∀ x ∈ vs,(Nat.lor w (if Nat.beq (Nat.mod r 2) 1=true then Nat.pow 2 v else 0)).testBit x=false:=by
        intro x hx
        have hxv:x≠v:=fun h=>hv_not (h ▸ hx)
        rw [ey,fl,hw x (List.mem_cons_of_mem v hx),decide_eq_false hxv,Bool.and_false,Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw',← Nat.pow_one 2,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def hU (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat) (w:Nat) (flip:Bool):Bool :=
  (!flip||u) &&
  Nat.blt w 64 &&
  R.all (fun i=>Nat.blt i 6) &&
  vs.all (fun v=>R.contains v && !(tbF w v)) &&
  gk vs &&
  (List.range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j) &&
  (List.range 64).all (fun r=>let q:=eQ vs w r;tbF d q&&((tbF T q ^^ flip) == tbF G r))
theorem mS {u R T E R' E' G d L vs w flip} (_hB:bOK T R E=true) (hB':bOK G R' E'=true)
    (hL:Lw u R' G L) (h:hU u R T R' G d vs w flip=true):SP u R T (d,L,vs,flip):=by
  have b':=eI hB'
  simp only [hU,gP,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu,hw64⟩,hR6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6:∀ v ∈ vs,v < 6:=fun v hv'=>hR6 v (hvs v hv').1
  have nd_vs:vs.Nodup:=gI hnd
  let f:Row→Row:=fun r=>⟨eQ vs w r.val,hS vs w r.val hw64 hv6⟩
  have fe (r:Row) (a:Nat):bit (f r) (W a)=a.testBit (f r).val:=ea _ _
  have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
  have hav:∀ a ∈ ex R,e4 u ((ex R').map e6) (e5 f (e6 a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have hi6:i < 6:=hR6 i hi
    by_cases hiv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj6,hjR'⟩:=hR' j hj
      have e:e5 f (e6 (W (xN vs[j])))=e6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j]))=bit r (W (xN j))
        rw [fe,ea,fh ⟨vs[j],hi6⟩ (f r),fh ⟨j,hj6⟩ r]
        exact fm vs w r.val j hj nd_vs (fun x hx=>(hvs x hx).2)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e:e5 f (e6 (W (xN i)))=fun _=>w.testBit i:=by
        funext r
        change bit (f r) (W (xN i))=w.testBit i
        rw [fe,fh ⟨i,hi6⟩ (f r)]
        exact eS vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
  refine ⟨⟨f,ex R',hdom,hav,?_,?_⟩,fun v hv'=>(hvs v hv').1⟩
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact eC b'.2.2.2.2.2
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs];exact fun hc=>eC b'.2.2.2.2.2 (by rw [← inv_inv' (e6 (W G))];exact eL hc)
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact hL
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=fg hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0||Nat.beq m d||P.any (fun x=>Nat.beq x m||(u&&Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0||Nat.beq m d then 1 else 0
def hV (d:Nat):List Nat→Nat
  | []=>0
  | v::l=>Nat.add (cn d v) (hV d l)
def jf (u:Bool) (P:List Nat):List (Nat × Nat × Nat)→List Nat
  | []=>P
  | c::cs=>jf u (bif gR u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def hX (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row→Row) (v:Nat):ed Row:=e5 f (e6 (W v))
def PS (u:Bool) (f:Row→Row) (bank:List (ed Row)) (P:List Nat):Prop:=∀ v ∈ P,e4 u bank (RF f v)
theorem fs (f:Row→Row) (v:Nat) (r:Row):RF f v r=v.testBit (f r).val:=ea _ _
theorem gT {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat):RF f (Nat.land v d)=RF f v:=by
  funext r;have h:=dom r;rw [ea] at h;rw [fs,fs]
  have:(Nat.land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem gU {f:Row→Row} : RF f 0=fun _=>false:=by funext r;rw [fs];exact Nat.zero_testBit _
theorem jR {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true):RF f d=fun _=>true:=by funext r;exact dom r
theorem kn {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (m:Nat):RF f (Nat.xor d m)=inv (RF f m):=by
  funext r;have h:=dom r;rw [ea] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [fs,fs]
  have:(Nat.xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem jS {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (v:Nat):cn d v≤f0 (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d) then 1 else 0)≤_
  cases h:(Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:e8 (RF f v):=by
      rw [← gT dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,gU];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,jR dom];exact ⟨true,rfl⟩
    simp only [f0,c,↓reduceIte];exact Nat.le_refl 1
theorem ks {u} {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v=true):e4 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← gT dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,gU];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,jR dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,kn dom] at e
    have e':=fg hu e;rwa [inv_inv'] at e'
theorem jT {u} {f:Row→Row} {roots bank p P} (o a b:Nat) (ho:gR u o=true) (hr:eg u roots p bank) (hP:PS u f bank P)
    (ha:e4 u bank (RF f a)) (hb:e4 u bank (RF f b)) :
    ∃ next,eg u roots (p + 1) next∧PS u f next P∧e4 u next (RF f (nb o a b))∧∀ v,e4 u bank v→e4 u next v:=by
  obtain ⟨e,he,heq⟩:=jP u o ho
  have hn:RF f (nb o a b)=fY e (RF f a) (RF f b):=by unfold RF;rw [jO,heq,jp,fE]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=gh (d:=e) he ha hb
  refine ⟨_,eg.two op hr hx hy,fun v hv=>eM _ (hP v hv),?_,fun v hv=>eM _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem jr {u} {f:Row→Row} {bank P} (hP:PS u f bank P) (i:Nat):e4 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,gU⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem jD {u} {f:Row→Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:eg u roots p bank)
    (hP:PS u f bank P):∃ next,eg u roots (p + cs.length) next∧PS u f next (jf u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big:∃ next,eg u roots (p + 1) next∧PS u f next (bif gR u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:gR u c.1
      · refine ⟨_,eg.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>eM _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=jT c.1 _ _ ho hr hP (jr hP c.2.1) (jr hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1)=p + 1 + cs.length by omega];exact o1,o2⟩
abbrev fB:=Nat × Nat × Nat × List Nat
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  let dm:=Nat.xor d m
  P.any (fun x=>Nat.beq x m||(u&&Nat.beq x dm))
def fp (u:Bool) (d:Nat) (P:List Nat):List Nat→Nat→Option Nat
  | [],acc=>some acc
  | v::vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0||Nat.beq m d then fp u d P vs (Nat.add acc 1)
    else if avD u d P m then fp u d P vs acc
    else none
def g6 (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def gV (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:fB):Bool :=
  match fp u c.1 c.2.2.2 rest 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0||Nat.beq ma c.1
    if ka && !(ca||avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0||Nat.beq mb c.1
    if kb && !(cb||avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0||Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka&&ca then 1 else 0) (bif kb&&cb then 1 else 0)))
    if cz||avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca||avD u c.1 c.2.2.2 ma)&&(cb||avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem fH {u} {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) {v}
    (h:(Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d||avD u d P (Nat.land v d))=true) :
    e4 u bank (RF f v) :=
  ks dom hP (by simpa only [av,avD] using h)
theorem fI {u} {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),fp u d P l acc=some s0→
      (∀ v ∈ l,e4 u bank (RF f v))∧acc + hV d l=s0
  | [],acc,s0,h=>by
    simp only [fp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [hV,Nat.add_zero];exact h⟩
  | v::vs,acc,s0,h=>by
    unfold fp at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=fI dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact fH dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d then 1 else 0) (hV d vs))=s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=fI dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fH dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0||Nat.beq (Nat.land v d) d then 1 else 0) (hV d vs))=s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem k5 {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:List Nat) :
    hV d l≤ga (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ff];exact Nat.add_le_add (jS dom v) ih
theorem gJ {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:List (ed Row)) :
    g6 d ka a + ga l≤ga (kept ka (RF f a) l):=by
  cases ka
  · simp only [g6,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (jS dom a) _
theorem jt (f:Row→Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((eR rest a b z ka kb).map e6).map (e5 f) =
      RF f z::kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def k6 (u:Bool) (_R:List Nat) (T:Nat) (c:fB):Prop :=
  ∃ (f:Row→Row) (roots:List Sig) (bank:List (ed Row)),(∀ r,bit (f r) (W c.1)=true)∧
    ¬e8 (e5 f (e6 (W T)))∧eg u (roots.map e6) c.2.2.1 bank∧PS u f bank c.2.2.2∧
    ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e5 f (e6 (W T)))→c.2.1≤p
theorem jE {u R T c k rest a b o ka kb} (hc:k6 u R T c) (ho:gR u o=true)
    (nd:(eR rest a b (nb o a b) ka kb).Nodup)
    (h:gV u k rest a b (nb o a b) ka kb c=true) :
    e7 u (W T) k (eR rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold gV at h
  cases hr0:fp u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=fI dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0||Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0||Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0||Nat.beq mz c.1
    have hka:ka=true→(ca||avD u c.1 c.2.2.2 ma)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(ca||avD u c.1 c.2.2.2 ma)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca||avD u c.1 c.2.2.2 ma))=false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb=true→(cb||avD u c.1 c.2.2.2 mb)=true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb||avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb||avD u c.1 c.2.2.2 mb))=false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka&&ca then 1 else 0) + (bif kb&&cb then 1 else 0))) =
        (hV c.1 rest + cn c.1 (nb o a b)) + (g6 c.1 ka a + g6 c.1 kb b):=by
      have e1:(bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl
      have e2:(bif ka&&ca then 1 else 0)=g6 c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb&&cb then 1 else 0)=g6 c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key:∃ q bank',eg u (roots.map e6) q bank'∧PS u f bank' c.2.2.2∧e4 u bank' (RF f (nb o a b))∧
        (∀ v,e4 u bank v→e4 u bank' v)∧
        k + q < c.2.1 + ((hV c.1 rest + cn c.1 (nb o a b)) + (g6 c.1 ka a + g6 c.1 kb b)):=by
      cases hz:cz||avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=jT o a b ho hr hP (fH dom hP ha') (fH dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,fH dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:gg u bank' (((eR rest a b (nb o a b) ka kb).map e6).map (e5 f)):=by
      rw [jt]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),e4 u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact fH dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact fH dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=gb f (hK run _ nd rfl) nc r1 supp lo
    rw [jt,ff] at bound
    have m1:=gJ dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=gJ dom kb b (rest.map (RF f))
    have m3:=k5 dom rest
    have m4:=jS dom (nb o a b)
    omega
def mC (u:Bool) (Z:List SD) (c:Nat × List (Nat × Nat × Nat)):fB :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,jf u (hX s.1 s.2.2.1) c.2)
theorem cG {u R T} {Z:List SD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,SP u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true):∀ c ∈ C.map (mC u Z),k6 u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (roots.map e6) (hX (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [gT dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=jD q.2 (eg.start (u:=u) (roots:=roots.map e6)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mC,Nat.zero_add] using b1,b2,lo⟩
def fF (vs:List Nat) (src dst r:Nat):Nat :=
  if tbF (eQ vs 0 r) src then Nat.lor (eQ vs 0 r) (Nat.pow 2 dst) else eQ vs 0 r
theorem jU (vs:List Nat) (src dst r:Nat) (hv:∀ v ∈ vs,v < 6) (hd:dst < 6) :
    fF vs src dst r < 64:=by
  have hq:eQ vs 0 r < 2 ^ 6:=hS vs 0 r (by decide) hv
  unfold fF
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem gW (vs:List Nat) (src dst r i:Nat) (hi:i≠dst) :
    (fF vs src dst r).testBit i=(eQ vs 0 r).testBit i:=by
  unfold fF
  split_ifs
  · rw [ey]
    have hp:(Nat.pow 2 dst).testBit i=false:=by
      have htb:=fl dst i true
      simp only [↓reduceIte,Bool.true_and,decide_eq_false hi] at htb
      exact htb
    rw [hp,Bool.or_false]
  · rfl
theorem gX (vs:List Nat) (src dst r:Nat) (hd:dst ∉ vs) :
    (fF vs src dst r).testBit dst=(eQ vs 0 r).testBit src:=by
  have h0:(eQ vs 0 r).testBit dst=false:=by
    rw [eS vs 0 r dst hd];exact Nat.zero_testBit dst
  unfold fF
  rw [gP]
  cases hb:(eQ vs 0 r).testBit src
  · simp only [Bool.false_eq_true,↓reduceIte,h0]
  · simp only [↓reduceIte,ey]
    change ((eQ vs 0 r).testBit dst||(2 ^ dst).testBit dst)=true
    rw [h0,Bool.false_or,Nat.testBit_two_pow_self]
def gl (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat)
    (src dst:Nat) (flip:Bool):Bool :=
  (!flip||u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i=>Nat.blt i 6&&(vs.contains i||i == dst)) &&
  vs.all (fun v=>R.contains v) &&
  gk vs &&
  (List.range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j) &&
  (List.range 64).all (fun r=>let q:=fF vs src dst r;tbF d q&&((tbF T q ^^ flip) == tbF G r))
theorem mEq {u R T E R' E' G d L vs src dst flip} (_hB:bOK T R E=true) (hB':bOK G R' E'=true)
    (hL:Lw u R' G L) (h:gl u R T R' G d vs src dst flip=true):SP u R T (d,L,vs,flip):=by
  have b':=eI hB'
  simp only [gl,gP,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq,decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu,hdst⟩,hsrc⟩,hndst⟩,hR⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6:∀ v ∈ vs,v < 6:=fun v hv'=>(hR v (hvs v hv')).1
  have nd_vs:vs.Nodup:=gI hnd
  let f:Row→Row:=fun r=>⟨fF vs src dst r.val,jU vs src dst r.val hv6 hdst⟩
  have fe (r:Row) (a:Nat):bit (f r) (W a)=a.testBit (f r).val:=ea _ _
  have hdom:∀ r,bit (f r) (W d)=true:=fun r=>(fe r d).trans (hr r.val r.isLt).1
  have hav:∀ a ∈ ex R,e4 u ((ex R').map e6) (e5 f (e6 a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hi6,hid⟩:=hR i hi
    by_cases hiv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj6,hjR'⟩:=hR' j hj
      have hneq:vs[j]≠dst:=fun e=>hndst (e ▸ List.getElem_mem hj)
      have e:e5 f (e6 (W (xN vs[j])))=e6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j]))=bit r (W (xN j))
        rw [fe,ea,fh ⟨vs[j],hi6⟩ (f r),fh ⟨j,hj6⟩ r]
        change (fF vs src dst r.val).testBit vs[j]=r.val.testBit j
        rw [gW vs src dst r.val vs[j] hneq]
        exact fm vs 0 r.val j hj nd_vs (fun _ _=>Nat.zero_testBit _)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst:i=dst:=by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js,hjs,hs_eq⟩:=List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6,hjsR'⟩:=hR' js hjs
      have e:e5 f (e6 (W (xN i)))=e6 (W (xN js)):=by
        funext r
        change bit (f r) (W (xN i))=bit r (W (xN js))
        rw [fe,ea,fh ⟨i,hi6⟩ (f r),fh ⟨js,hjs6⟩ r]
        change (fF vs src dst r.val).testBit i=r.val.testBit js
        rw [hidst,gX vs src dst r.val hndst,← hs_eq]
        exact fm vs 0 r.val js hjs nd_vs (fun _ _=>Nat.zero_testBit _)
      rw [e];exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f,ex R',hdom,hav,?_,?_⟩,fun v hv'=>hvs v hv'⟩
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact eC b'.2.2.2.2.2
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs];exact fun hc=>eC b'.2.2.2.2.2 (by rw [← inv_inv' (e6 (W G))];exact eL hc)
  · cases flip
    · have obs:e5 f (e6 (W T))=e6 (W G):=by
        funext r;change bit (f r) (W T)=bit r (W G);rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_false] at hq;exact hq
      rw [obs];exact hL
    · have hu:u=true:=hfu.resolve_left (fun hh=>Bool.noConfusion hh)
      have obs:e5 f (e6 (W T))=inv (e6 (W G)):=by
        funext r;change bit (f r) (W T) = !(bit r (W G));rw [fe,ea]
        have hq:=(hr r.val r.isLt).2;simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=fg hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def eN (f:Row→Row) (a:Sig):=eX fun r=>bit (f r) a
theorem eE (f:Row→Row) (a:Sig) (r:Row):bit r (eN f a)=bit (f r) a:=eH _ _
theorem jg (f:Row→Row) (d:Nat) (a b:Sig):eN f (bin d a b)=bin d (eN f a) (eN f b):=by
  apply eA;intro r;simp only [eE,f6]
theorem jh (f:Row→Row) (onto:Function.Surjective f):Function.Injective (eN f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a=bit ⟨j,hj⟩ b
  rw [eE,eE,hr] at he
  exact he
theorem g1 (f:Row→Row):eN f zero=zero∧eN f one=one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (eE f zero ⟨j,hj⟩).trans ((eB _).trans (eB ⟨j,hj⟩).symm)
  · exact (eE f one ⟨j,hj⟩).trans ((eK _).trans (eK ⟨j,hj⟩).symm)
theorem hY {u T k S} (h:es u T k S) (f:Row→Row) (onto:Function.Surjective f) :
    es u (eN f T) k (S.image (eN f)):=by
  have inj:=jh f onto
  obtain ⟨fz,fo⟩:=g1 f
  have pp (v) (p:ei v):ei (eN f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using es.ind with
  | stop hp=>simp only [Finset.image_singleton];exact es.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:eN f (bin d a b) ∉ (insert a (insert b U)).image (eN f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,jg] at fresh ih ⊢
    exact es.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat→Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM:Nat→Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM:Nat→Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM:Nat→Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def fi (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i)<<<shM i)) (Nat.land v (loM i)>>>shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def gK (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val=true∧(sig i r).val=r.val∧(decide (shM i≤r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i + r.val)=false)∨
  ((keM i).testBit r.val=false∧shM i≤r.val∧(sig i r).val=r.val - shM i∧(hiM i).testBit (r.val - shM i)=true∧(loM i).testBit (shM i + r.val)=false)∨
  ((keM i).testBit r.val=false∧(sig i r).val=shM i + r.val∧(decide (shM i≤r.val)&&(hiM i).testBit (r.val - shM i))=false∧(loM i).testBit (shM i + r.val)=true)
theorem fJ:∀ (i:Fin 5) (r:Row),gK i.val r∧sig i.val (sig i.val r)=r:=by
  unfold gK;decide +kernel
theorem gf (i:Nat) (hi:i < 5) (v:Nat):W (fi i v)=eN (sig i) (W v):=by
  apply eA;intro r;rw [ea,eE,ea]
  have e:(fi i v).testBit r.val=(((v.testBit r.val&&(keM i).testBit r.val) ||
      (decide (shM i≤r.val)&&(v.testBit (r.val - shM i)&&(hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val)&&(loM i).testBit (shM i + r.val))):=by
    have s1:((Nat.land v (hiM i)<<<shM i).testBit r.val) =
        (decide (shM i≤r.val)&&(Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2:((Nat.land v (loM i)>>>shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold fi;rw [ey,ey,s1,s2,ee,ee,ee]
  rw [e]
  rcases (fJ ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val=r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i≤r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val=r.val - shM i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val=shM i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (shM i≤r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def eT (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>fi i v) v
theorem gL:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (eT l a)=W (eT l b)→W a=W b
  | [],_,_,_,h=>h
  | i::l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (fi i a)=W (fi i b):=gL l hl' h
    rw [gf i hi a,gf i hi b] at e
    apply eA;intro r
    have e':=congrArg (bit (sig i r)) e
    rw [eE,eE,(fJ ⟨i,hi⟩ r).2] at e'
    exact e'
def j0 (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5)&&Nat.beq (eT l T) T
theorem ji {u T k} (l:List Nat) (hT:j0 T l=true) (s:List Nat)
    (h:e7 u (W T) k ((s.map (eT l)).map W).toFinset):e7 u (W T) k (s.map W).toFinset:=by
  simp only [j0,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:e7 u (W (eT l T)) k ((s.map (eT l)).map W).toFinset),
      e7 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (eT []))=s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':e7 u (W (fi i T)) k ((s.map (fi i)).map W).toFinset:=by
        apply ih hl' (fi i T) (s.map (fi i))
        have e1:(s.map (fi i)).map (eT l)=s.map (eT (i::l)):=by rw [List.map_map];rfl
        have e2:eT l (fi i T)=eT (i::l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(fJ ⟨i,hi⟩ r).2⟩
      have r2:=hY run (sig i) onto
      rw [← gf i hi T] at r2
      apply hs' k' hk
      have e:((s.map (fi i)).map W).toFinset=(s.map W).toFinset.image (eN (sig i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,gf i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Unit
def mK (_:KwD):KwM:=()
def k7 (_:Nat) (_:KwD):Bool:=false
def jV (_:List Nat) (_:KwM):Bool:=false
theorem jW {T k:Nat} {l:List Nat} (_nd:(l.map W).Nodup) (_size:l.length=k + 1) (_lt:∀ x ∈ l,x < 2 ^ 64) (q:KwD)
    (hT:k7 T q=true) (_h:jV l (mK q)=true):e7 false (W T) k (l.map W).toFinset:=by
  cases hT
def oL:List Nat→Nat
  | []=>0
  | x::xs=>Nat.add x (Nat.mul (oL xs) 1152921504606846976)
theorem fC (x y:Nat) (h:x&&&y=0):x + y=x^^^y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x=0
    · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0=false∨y.testBit 0=false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x&&&y) / 2=(x / 2)&&&(y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x^^^y) / 2=x / 2^^^y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2=0∨x % 2=1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2=0∨y % 2=1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x^^^y) % 2=(x + y) % 2:=by
        have hb:(x^^^y).testBit 0=(x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have:(x^^^y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have:(x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc:(x + y) / 2=x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x^^^y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem gm (a b:Nat):b - (a&&&b)=(a&&&b)^^^b:=by
  have h0:(a&&&b)&&&((a&&&b)^^^b)=0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a&&&b)^^^((a&&&b)^^^b)=b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=fC (a&&&b) ((a&&&b)^^^b) h0
  rw [h1] at hadd
  omega
theorem f9 {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem eU (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i && !(b.testBit i)):=by
  change (a - (a&&&b)).testBit i=_
  rw [Nat.and_comm a b]
  have he:=gm b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem g7 {K v:Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem gY {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v=v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [ee,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem g8 {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← gY hv]
  rw [eU,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem eW {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1)=false) :
    ∃ idx < K,m.testBit idx=false:=by
  by_contra h
  have hm_eq:m=2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq;intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt:idx < K
    · simp only [hlt,decide_true]
      cases hb:m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def ew (N:Nat):Nat→Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (ew N m) (Nat.pow 2 N))
theorem fP (N:Nat):∀ (m x:Nat),x < 2 ^ N→Nat.mul x (ew N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [ew,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=fP N m x hx
    change x * (1 + ew N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (ew N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * ew N m + 1≤2 ^ (m * N):=ih
    calc x + ew N m * x * 2 ^ N < 2 ^ N + ew N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _=ew N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _=(x * ew N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (ew N m) x,Nat.add_mul,Nat.one_mul]
      _≤2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _=2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem fQ (N:Nat):∀ (m x:Nat),x < 2 ^ N→∀ i j,i < m→j < N→
    (Nat.mul x (ew N m)).testBit (i * N + j)=x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (ew N (m + 1))=2 ^ N * Nat.mul x (ew N m) + x:=by
      change x * (1 + ew N m * 2 ^ N)=_
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (ew N m)]
      rw [Nat.mul_comm (ew N m) x,Nat.mul_comm (x * ew N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N≤Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact fQ N m x hx i' j (by omega) hj
def eO (blkM pow2N:Nat) (w:Nat):List Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then blkM else 0) (Nat.mul (eO blkM pow2N w ms) pow2N)
theorem j1 (N w:Nat):∀ P:List Nat,
    eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,eO,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p::ps=>by
    have ih:=j1 N w ps
    simp only [List.map_cons,eO,List.length_cons,Nat.succ_mul,f8]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem j2 (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j)=w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p::ps,i,j,hi,hj=>by
    simp only [List.map_cons,eO,ey,f8]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j=false:=by
        change (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j=false
        rw [show eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))<<<N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp only [show ¬(j≥N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j=true
        rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j)=false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j)=_
      rw [show eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))<<<N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j≥N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i' * N + N + j - N=i' * N + j:=by omega
      rw [hsub]
      exact j2 N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ef (w:Nat):List Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then 1 else 0) (Nat.mul (ef w ms) 2)
theorem ft (w:Nat):∀ Q:List Nat,ef w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ef,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q::qs=>by
    have ih:=ft w qs
    simp only [List.map_cons,ef,List.length_cons,Nat.pow_succ,f8]
    change ((bif w.testBit q then 1 else 0)|||(ef w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2=2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem g9 (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (ef w (Q.map (Nat.pow 2))).testBit j=w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q::qs,j,hj=>by
    simp only [List.map_cons,ef,ey,f8]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ef w (qs.map (Nat.pow 2))) 2).testBit 0=false:=by
        change (ef w (qs.map (Nat.pow 2)) * 2).testBit 0=false
        rw [show ef w (qs.map (Nat.pow 2)) * 2=ef w (qs.map (Nat.pow 2))<<<1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1)=false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (ef w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1)=_
      rw [show ef w (qs.map (Nat.pow 2)) * 2=ef w (qs.map (Nat.pow 2))<<<1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1≥1)=true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact g9 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem gn {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q))=true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1)=false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j)=false→
      if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true) :
    e7 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=eW hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length=0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j=idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=fA run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ea];exact hpi.2) (by rw [ea];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ea] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=eY run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ea,ea,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [ea,ea];exact hw0 x hx
def go:Nat→List α→List α→List (List α)
  | _,acc,[]=>bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x::xs=>acc.reverse::go 15 [x] xs
  | n + 1,acc,x::xs=>go n (x::acc) xs
def t16 (l:List α):List (List α):=go 16 [] l
theorem jF {l:List α} : ∀ {k:Nat} {acc:List α} {b:List α} {x : α},
    b ∈ go k acc l→x ∈ b→x ∈ acc∨x ∈ l:=by
  induction l with
  | nil =>
    intro k acc b x hb hx;unfold go at hb
    cases he:acc.isEmpty
    · rw [he,Bool.cond_false,List.mem_singleton] at hb;subst hb;exact Or.inl (List.mem_reverse.mp hx)
    · rw [he,Bool.cond_true] at hb;cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold go at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h;subst h;exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold go at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem jG {l b:List α} {x : α} (hb:b ∈ t16 l) (hx:x ∈ b):x ∈ l:=by
  rcases jF hb hx with h | h
  · cases h
  · exact h
def fR (cs:List (List α)) (i:Nat):Option α :=
  match nth cs (Nat.div i 16) with
  | some blk=>nth blk (Nat.mod i 16)
  | none=>none
theorem g2 {l:List α} {i:Nat} {x : α} (h:fR (t16 l) i=some x):x ∈ l:=by
  unfold fR at h
  cases hb:nth (t16 l) (Nat.div i 16) with
  | none=>rw [hb] at h;cases h
  | some blk=>rw [hb] at h;exact jG (gd hb) (gd h)
abbrev Tb:=List fB × List KwD × List (List Nat) × List Nat × List Nat
def Tb.cuts (t:Tb):List fB:=t.1
def Tb.kws (t:Tb):List KwD:=t.2.1
def Tb.perms (t:Tb):List (List Nat):=t.2.2.1
def Tb.mts (t:Tb):List Nat:=t.2.2.2.1
def Tb.xts (t:Tb):List Nat:=t.2.2.2.2
def gZ (u:Bool) (k n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match fR cuts i with
    | some c=>gV u k rest a b z ka kb c
    | none=>false)
  else bif Nat.blt i n1 then
    if !u&&Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match fR kwms (Nat.sub i n0) with
      | some q=>jV (ez rest a b z ka kb) q
      | none=>false
    else false
  else
    let d:=Nat.sub i n1
    match nth perms (Nat.div d nl),fR nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=ez rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>f1 w s) else kd.all (fun w=>f1 (eT l w) s))
    | _,_=>false
def en:List (Nat × Nat × Nat × Nat)→List Nat
  | []=>[0]
  | (_,_,_,kw)::ws=>match en ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def fS (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h::hs'=>if gZ u k n0 n1 nl cuts kwms perms nx (prefWs++bsWs) a b z ka kb h then some hs' else none
    | []=>none
def eo (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor kRest kz
  match fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>none
  | some hs1 =>
  match fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none=>none
  | some hs2 =>
  match fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none=>none
  | some hs3 =>
  fS u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def eV (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0||Nat.beq z0 full||f1 z0 s then some hs
      else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0||Nat.beq z1 full||f1 z1 s then some hs1
      else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0||Nat.beq z2 full||f1 z2 s then some hs2
      else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0||Nat.beq z3 full||f1 z3 s then some hs3
    else eo true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0||Nat.beq z0 full||f1 z0 s then some hs
      else eo false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0||Nat.beq z1 full||f1 z1 s then some hs1
    else eo false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def jj (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM)::bs,_::bsWs,_::sfs,prefK,hs =>
    let sfAfter:=match sfs with | x::_=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs'=>jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b::prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def jH (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM)::as,_::asWs,_::sfs,prefK,hs =>
    match jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs'=>jH u allM k rlen n0 n1 nl cuts kwms perms nx s (a::prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def kt (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=eO blkM pow2N w PM
  let vw:=Nat.mul (ef w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def k8 (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:List (List fB)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s hs:List Nat):Option (List Nat) :=
  if !(asc s && !(f1 T s)) then none
  else
    let winfo:=s.map (kt u blkM pow2N repM allM PM QM)
    jH u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (en winfo) 0 hs
def fw (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:List (List fB)) (kwms:List (List KwM)) (perms:List (List Nat)) (nx:List (List (List Nat))) :
    List (List Nat)→List Nat→Bool
  | [],_=>true
  | s::ss,hs =>
    match k8 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs'=>fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TP (u:Bool) (R:List Nat) (T:Nat) (t:Tb):Prop :=
  (∀ c ∈ t.cuts,k6 u R T c)∧t.kws.all (k7 T)=true∧t.perms.all (j0 T)=true∧
  t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n))=true
def gp (T:Nat) (t:Tb):Bool :=
  t.kws.all (k7 T)&&t.perms.all (j0 T) &&
  t.mts.all (fun p=>Nat.blt p 64&&tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mTP {u R T t} (hc:∀ c ∈ t.cuts,k6 u R T c) (h:gp T t=true):TP u R T t:=by
  simp only [gp,gP,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem jk {u R T t k next o rest a b ja jb i} (ht:TP u R T t)
    (hn:∀ s ∈ next,e7 u (W T) k (s.map W).toFinset)
    (ho4:gR u o=true) (nk:(eR rest a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ ez rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:gZ u k t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) rest a b (nb o a b) ja jb i=true) :
    e7 u (W T) k (eR rest a b (nb o a b) ja jb).toFinset:=by
  unfold gZ at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2:Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1] at hi;exact Bool.noConfusion hi
      | some l =>
        cases hn1:fR (t16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩:=hi
          have hall:∀ x ∈ ez rest a b (nb o a b) ja jb,f1 (eT l x) s=true:=by
            cases hel:l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0:l=[]:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
              subst hl0;exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (gd hp1)
          have hlt5:∀ j ∈ l,j < 5:=by
            simp only [j0,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
          rw [← fG]
          apply ji l hsym
          have hsub:(((ez rest a b (nb o a b) ja jb).map (eT l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp:(((ez rest a b (nb o a b) ja jb).map (eT l)).map W).Nodup:=by
            have hgen:∀ kr:List Nat,(kr.map W).Nodup→((kr.map (eT l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil=>intro _;exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,gL l hlt5 he⟩
            exact hgen _ (gH nk)
          have hcard:(s.map W).toFinset.card≤(((ez rest a b (nb o a b) ja jb).map (eT l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (g2 hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu:(!u&&Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k)=true
      · simp only [hkwu,ite_true] at hi
        cases hg:fR (t16 (t.kws.map mK)) (Nat.sub i t.cuts.length) with
        | none=>rw [hg] at hi;exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← fG]
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (g2 hg)
          have hqok:k7 T q=true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen':(ez rest a b (nb o a b) ja jb).length=k + 1:=by
            rw [gj]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact jW (gH nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi;exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg:fR (t16 t.cuts) i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact jE (ht.1 q (g2 hg)) ho4 nk hi
def fT (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.2 < 2 ^ (P.length * Q.length)∧
  x.1 < 2 ^ 64∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i]∧
    x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j]))∧
    x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def e9 (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length)∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j)=false→
    if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem gq (u:Bool) (P Q:List Nat):e9 u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem em {u P Q m1 m2 l1 l2} (h1:e9 u P Q m1 l1) (h2:e9 u P Q m2 l2) :
    e9 u P Q (Nat.lor m1 m2) (l1++l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [ey,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem eP {u P Q x} (hx:fT u P Q x):e9 u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem k9 (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ef w (Q.map (Nat.pow 2))) (ew Q.length P.length)
    let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    fT u P Q (w,eO (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (eO (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (eO (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=eO (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ef w (Q.map (Nat.pow 2))) (ew N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=j1 N w P
  have hvw:vw < 2 ^ (M * N):=fP N M (ef w (Q.map (Nat.pow 2))) (ft w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1=2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact g7
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=j2 N w P i j hi hj
  have etv:vw.testBit (i * N + j)=w.testBit Q[j]:=by
    rw [fQ N M (ef w (Q.map (Nat.pow 2))) (ft w Q) i j hi hj,g9 w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _=(i + 1) * N:=by rw [Nat.succ_mul]
      _≤M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,g8 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,ee,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,fr,etu,etv']
    simp only [↓reduceIte]
theorem gM (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,fT u P Q x)→
    e9 u P Q ((en ws).headD 0) (ws.map Prod.fst)
  | [],_=>gq u P Q
  | x::xs,hxs=>by
    have ih:=gM u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=eP (hxs x (List.mem_cons_self ..))
    unfold en
    cases hs:en xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0=x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [ey,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact em hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using em hx ih
theorem gr {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u=true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    e9 u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem h6 {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j)=z.testBit P[i]∧vz.testBit (i * Q.length + j)=z.testBit Q[j]) :
    e9 u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ g7
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _=(i + 1) * Q.length:=by rw [Nat.succ_mul]
      _≤P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [ee,g8 hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [fr,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem eF (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest++z::kept ja a (kept jb b [])).map W).toFinset=(eR rest a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem fU {u:Bool} {R:List Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TP u R T0 t) (hn:∀ sx ∈ next,e7 u (W T0) k (sx.map W).toFinset)
    (ho4:gR u o=true) (nk:(eR (prefWs++bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ ez (prefWs++bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2=(prefWs++bsWs).length) (hfit:(prefWs++bsWs).length + (bl ja + bl jb)≤k)
    (hmc:e9 u t.mts t.xts m ((prefWs++bsWs)++extra))
    (hefin:(((prefWs++bsWs)++extra).map W).toFinset=(eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:fS u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs=some hs') :
    e7 u (W T0) k (eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold fS at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:gZ u k t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) (prefWs++bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact jk ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact gn ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem h7 {u:Bool} {R:List Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TP u R T0 t) (hn:∀ sx ∈ next,e7 u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:ej u o)
    (hperm:(a::b::(prefWs++bsWs)).Perm s)
    (hfit:(prefWs++bsWs).length + (bl ja + bl jb)≤k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:e9 u t.mts t.xts kRest (prefWs++bsWs))
    (hka:e9 u t.mts t.xts kaM [a]) (hkb:e9 u t.mts t.xts kbM [b])
    (hkz:e9 u t.mts t.xts kz [nb o a b])
    (hchk:eo u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs=some hs') :
    e7 u (W T0) k (eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:gR u o=true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [gR,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a::b::(prefWs++bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(eR (prefWs++bsWs) a b z ja jb).Nodup:=by
    have n1:=fv jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((prefWs++bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,fv ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a::b::(prefWs++bsWs)).map W:=by
      rcases fL hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases fL h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ ez (prefWs++bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases je hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold eo at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2=(prefWs++bsWs).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=t16 t.cuts
  set kwms:=t16 (t.kws.map mK)
  set nx:=t16 next
  set m0:=Nat.lor kRest kz
  cases h1:fS u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:fS u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:fS u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact fU ht hn opk nk sub rlen_eq hfit (em hkR hkz) (eF (prefWs++bsWs) a b z false false) hchk
        · exact fU ht hn opk nk sub rlen_eq hfit (by have h:=em (em hkR hkz) hkb;rwa [List.append_assoc] at h) (eF (prefWs++bsWs) a b z false true) h3
        · exact fU ht hn opk nk sub rlen_eq hfit (by have h:=em (em hkR hkz) hka;rwa [List.append_assoc] at h) (eF (prefWs++bsWs) a b z true false) h2
        · exact fU ht hn opk nk sub rlen_eq hfit (by have h:=em (em hkR hkz) (em hka hkb);rwa [List.append_assoc] at h) (eF (prefWs++bsWs) a b z true true) h1
theorem j3 {u:Bool} {R:List Nat} {T:Nat} {t:Tb} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TP u R T t) (hn:∀ sx ∈ next,e7 u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:ej u o)
    (hperm:(a::b::(prefWs++bsWs)).Perm s) (hfit:(prefWs++bsWs).length + (bl ja + bl jb)≤k)
    (ha:fT u t.mts t.xts (a,ua,va,kaM)) (hb:fT u t.mts t.xts (b,ub,vb,kbM))
    (hkR:e9 u t.mts t.xts kRest (prefWs++bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b)≠zero) (hnot1:W (nb o a b)≠one)
    (hpk:eV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs=some hs_out) :
    e7 u (W T) k (eR (prefWs++bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    h7 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (eP ha) (eP hb) (kz:=kz) hkz (hs:=hs1) (hs':=hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold eV at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s then some hs
        else eo false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o=0∨o=1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=eJ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=gr (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [ee,ee,ey,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ee,ee];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=eJ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||f1 (Nat.lor a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=gr (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [ee,ey,ee,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [ey,ey];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s then some hs
        else eo true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||f1 (Nat.lor a b) s then some hs1
          else eo true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0||Nat.beq (Nat.xor a (Nat.land a b)) full||f1 (Nat.xor a (Nat.land a b)) s then some hs2
            else eo true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o=0∨o=1∨o=2∨o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0||Nat.beq (Nat.land a b) full||f1 (Nat.land a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=h6 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.land a b).testBit _∧_=(Nat.land a b).testBit _
              rw [ee,ee];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0||Nat.beq (Nat.lor a b) full||f1 (Nat.lor a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=h6 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.lor a b).testBit _∧_=(Nat.lor a b).testBit _
              rw [ey,ey];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0||Nat.beq (Nat.xor a (Nat.land a b)) full||f1 (Nat.xor a (Nat.land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=h6 (u:=true) (z:=nb 2 a b) (@f9 ua ub _ ha.1) (@f9 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [eU,eU,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(Nat.xor a (Nat.land a b)).testBit _∧_=(Nat.xor a (Nat.land a b)).testBit _
              rw [fr,ee,fr,ee]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=eJ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0||Nat.beq (Nat.xor b (Nat.land a b)) full||f1 (Nat.xor b (Nat.land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=h6 (u:=true) (z:=nb 3 a b) (@f9 ub ua _ hb.1) (@f9 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [eU,eU,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _=(Nat.xor b (Nat.land a b)).testBit _∧_=(Nat.xor b (Nat.land a b)).testBit _
              rw [fr,ee,fr,ee]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem ju {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List fB)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ w ∈ ws,∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
      (w.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
      e9 u P Q kRest (pW++bW)∧
      eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs'=some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:fT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,fT u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=gM u P Q tl htl
      unfold jj at hgo
      cases hst:en tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold en;cases en tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:en (hd::tl)=(Nat.lor hd.2.2.2 sf)::sf::sfs:=by
          unfold en;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:e9 u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=em hkP hsf_cov
        cases hpk_eq:eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP':e9 u P Q (Nat.lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=em (eP hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1::prefWs) tl tlWs (en tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1::prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem kc {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List fB)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jH u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1→
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1::y.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
        e9 u P Q kRest (pW++bW)∧
        eV u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r)∨
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (y.1::x.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
        e9 u P Q kRest (pW++bW)∧
        eV u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs'=some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:fT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ z ∈ tl,fT u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold jH at hgo
      cases hst:en tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold en;cases en tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:en (hd::tl)=(Nat.lor hd.2.2.2 sf)::sf::sfs:=by
          unfold en;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:jj u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf::sfs) prefK hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:jj u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (en tl) prefK hs=some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ju tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ju tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP':e9 u P Q (Nat.lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=em (eP hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK=Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':jH u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1::prefWs) tl tlWs (en tl) (Nat.lor prefK hd.2.2.2) hs1=some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1::prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1::prefWs)++tl.map Prod.fst).Perm (prefWs++(hd::tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem ko {u R T E t k next s hs hs_out} (hB:bOK T R E=true) (ht:TP u R T t)
    (hn:∀ sx ∈ next,e7 u (W T) k (sx.map W).toFinset)
    (h:k8 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ew t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) s hs=some hs_out) :
    e7 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=eI hB
  unfold k8 at h
  dsimp only at h
  cases hpre:asc s && !(f1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=jC ha
    have lt:=(jQ ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ki (lt x hx) b.1 e;subst this
      have:f1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let winfo:=s.map (kt u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ew t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:winfo.map Prod.fst=s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ winfo,fT u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact k9 u t.mts t.xts (lt w hw)
    apply jB ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a≠c:=fun h=>hab (by rw [h])
    have ha_ex:∃ xa ∈ winfo,xa.1=a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex:∃ xc ∈ winfo,xc.1=c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1≠xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1=2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':jH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
        s [] winfo s (en winfo) 0 hs=some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=kc winfo s [] 0 hs hs_out hfst.symm hwinfo (gq u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        fT u t.mts t.xts (p1,u1,v1,k1)→fT u t.mts t.xts (p2,u2,v2,k2)→
        (p1::p2::(pW++bW)).Perm s→
        e9 u t.mts t.xts kRest (pW++bW)→
        eV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs'=some hs_r→
        ej u o→W (nb o p1 p2)=bin d (W a) (W c)→
        ((pW++bW).length + (bl ja + bl jb)≤k)→
        e7 u (W T) k (eR (pW++bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact j3 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW++bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW++bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW++bW).length + (bl ka + bl kb)≤k:=by
        have h:=hlen;unfold eD at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (jO d a c) fits
      have e:(eD (s.map W) (W a) (W c) d ka kb).toFinset=(eR (pW++bW) a c (nb d a c) ka kb).toFinset:=by
        unfold eD eR;rw [jO];ext v;cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW++bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length=(pW++bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW++bW).length + (bl kb + bl ka)≤k:=by
        have h:=hlen;unfold eD at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=jx hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [jO];exact (hD hd _ _).symm) fits
      have e:(eD (s.map W) (W a) (W c) d ka kb).toFinset=(eR (pW++bW) c a (nb (fX d) c a) kb ka).toFinset:=by
        unfold eD eR;rw [jO,hD hd];ext v;cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem fV {u R T E t k next} (hB:bOK T R E=true) (ht:TP u R T t)
    (hn:∀ sx ∈ next,e7 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    fw u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ew t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) Ws hs=true→
    LN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s::ss,hs,hl,st,hst=>by
    unfold fw at hl
    cases h1:k8 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ew t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (t16 t.cuts) (t16 (t.kws.map mK)) t.perms (t16 next) s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ko hB ht hn h1
      · exact fV hB ht hn ss hs' hl st hst
def jX (t:Tb) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length&&Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ew t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2))&&(QM == t.xts.map (Nat.pow 2))
def DC (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tb)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:List (List fB)) (kwms:List (List KwM)):Prop :=
  bOK T R E=true∧TP u R T t∧
  n0=t.cuts.length∧n1=t.cuts.length + t.kws.length∧
  M=t.mts.length∧N=t.xts.length∧
  pow2N=Nat.pow 2 t.xts.length∧
  blkM=Nat.sub (Nat.pow 2 t.xts.length) 1∧
  repM=ew t.xts.length t.mts.length∧
  allM=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1∧
  PM=t.mts.map (Nat.pow 2)∧QM=t.xts.map (Nat.pow 2)∧
  cuts=t16 t.cuts∧kwms=t16 (t.kws.map mK)
theorem mDC {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB:bOK T R E=true) (ht:TP u R T t)
    (hc:jX t n0 n1 blkM M N pow2N repM allM PM QM=true) :
    DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM (t16 t.cuts) (t16 (t.kws.map mK)):=by
  simp only [jX,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,rfl,rfl⟩
theorem lSF {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LN u T k next) (hnl:nl=next.length) (hnx:nx=t16 next)
    (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
    LN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact fV hB ht hI Wpart hs h
def jl (cs:List (List Nat)) (i:Nat):Nat :=
  match fR cs i with | some v=>v | none=>0
def kp:Nat→Nat→List Nat→List Nat
  | 0,_,a=>a
  | k + 1,w,a=>kp k (Nat.div w 16) (Nat.mod w 16::a)
def uWs (lk:Nat):List Nat→List Nat
  | []=>[]
  | [w]=>kp lk w []
  | w::ws=>kp 128 w (uWs lk ws)
def h8 (v:Nat):Nat→List Nat→List Nat
  | 0,acc=>acc
  | n + 1,acc=>h8 v n (v::acc)
def fW (pal:List (List Nat)) (prev:Nat):Nat→List Nat→List Nat→List Nat
  | 0,_,acc=>acc.reverse
  | _ + 1,[],acc=>acc.reverse
  | n + 1,b::bs,acc =>
    if Nat.blt b 11 then
      let h:=jl pal b
      fW pal h n bs (h::acc)
    else if Nat.blt b 14 then
      match bs with
      | x::rest =>
        let h:=jl pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        fW pal h n rest (h::acc)
      | []=>acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r::rest =>
        if Nat.beq r 15 then
          match rest with
          | r0::r1::rest2 =>
            fW pal prev n rest2 (h8 prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _=>acc.reverse
        else fW pal prev n rest (h8 prev (Nat.add r 2) acc)
      | []=>acc.reverse
    else
      match bs with
      | a::rest =>
        if Nat.blt a 13 then
          match rest with
          | b2::rest2 =>
            let h:=jl pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            fW pal h n rest2 (h::acc)
          | []=>acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0::n1::n2::rest2 =>
            let h:=Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            fW pal h n rest2 (h::acc)
          | _=>acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0::n1::n2::n3::rest2 =>
            let h:=Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            fW pal h n rest2 (h::acc)
          | _=>acc.reverse
        else
          match rest with
          | n0::n1::n2::n3::n4::n5::rest2 =>
            let h:=Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            fW pal h n rest2 (h::acc)
          | _=>acc.reverse
      | []=>acc.reverse
def dH (pal:List (List Nat)) (tokens lk:Nat) (ws:List Nat):List Nat :=
  fW pal 0 tokens (uWs lk ws) []
def fO (T:Nat) (x:Fin 6→Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def h9 (T:Nat):Nat:=if T.testBit 0 then T^^^full else T
def ec:List Sig:=ex [0,1,2,3,4,5]
def fc (r:Row) (i:Fin 6):Bool:=bit r (ec.getD i.val zero)
theorem kf:List.ofFn (fun i:Fin 6=>ec.getD i.val zero)=ec:=rfl
theorem kg (r:Row):List.ofFn (fc r)=ec.map (bit r):=by rw [← kf,List.map_ofFn];rfl
theorem jm:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0=true then 2 ^ 0 else 0) + (if p.val.testBit 1=true then 2 ^ 1 else 0) +
    (if p.val.testBit 2=true then 2 ^ 2 else 0) + (if p.val.testBit 3=true then 2 ^ 3 else 0) +
    (if p.val.testBit 4=true then 2 ^ 4 else 0) + (if p.val.testBit 5=true then 2 ^ 5 else 0)=p.val
  have hp:=p.isLt
  have hb:∀ (k:Nat),(if p.val.testBit k=true then 2 ^ k else 0)=(p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem gN (r:Row) (i:Fin 6):fc r i=r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (ea r (xN 0)).trans (fh 0 r)
  | ⟨1,_⟩=>exact (ea r (xN 1)).trans (fh 1 r)
  | ⟨2,_⟩=>exact (ea r (xN 2)).trans (fh 2 r)
  | ⟨3,_⟩=>exact (ea r (xN 3)).trans (fh 3 r)
  | ⟨4,_⟩=>exact (ea r (xN 4)).trans (fh 4 r)
  | ⟨5,_⟩=>exact (ea r (xN 5)).trans (fh 5 r)
theorem jI (r:Row):PEqualNP.MetaComplexity.tableIndex (fc r)=r.val:=by
  have he:fc r=fun i:Fin 6=>r.val.testBit i.val:=funext (gN r)
  rw [he];exact jm r
theorem j4 (T:Nat):∀ r:Row,bit r (W T)=fO T (fc r):=by
  intro r;rw [ea];simp only [fO,jI]
theorem jv (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((eZ C.gates ec).getD i zero)=(C.wires (List.ofFn (fc r))).getD i false:=by
  rw [← jN,gO _ _ _ (fun g hg=>(h g hg).1),kg];rfl
def jw (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hA (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    fc (jw b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [gN]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val=_
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1:(bif b1 then 2 else 0)=2 * a1:=by cases b1 <;> rfl
  have h2:(bif b2 then 4 else 0)=4 * a2:=by cases b2 <;> rfl
  have h3:(bif b3 then 8 else 0)=8 * a3:=by cases b3 <;> rfl
  have h4:(bif b4 then 16 else 0)=16 * a4:=by cases b4 <;> rfl
  have h5:(bif b5 then 32 else 0)=32 * a5:=by cases b5 <;> rfl
  have c0:a0≤1:=by cases b0 <;> decide
  have c1:a1≤1:=by cases b1 <;> decide
  have c2:a2≤1:=by cases b2 <;> decide
  have c3:a3≤1:=by cases b3 <;> decide
  have c4:a4≤1:=by cases b4 <;> decide
  have c5:a5≤1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0)=b0;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2=a0 by omega];cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0)=b1;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2=a1 by omega];cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0)=b2;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2=a2 by omega];cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0)=b3;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2=a3 by omega];cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0)=b4;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2=a4 by omega];cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0)=b5;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2=a5 by omega];cases b5 <;> rfl
theorem j5 (x:Fin 6→Bool) :
    fc (jw (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=by
  funext i;rw [hA]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem wOK {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((eZ C.gates ec).getD C.output zero == W T)=true) :
    ∀ x:Fin 6→Bool,C.eval (List.ofFn x)=fO T x:=by
  have heq':(eZ C.gates ec).getD C.output zero=W T:=eq_of_beq heq
  intro x
  rw [← j5 x]
  change (C.wires (List.ofFn (fc (jw (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false=_
  rw [← jv C h C.output (jw (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',j4]
theorem gu {T_raw:Nat} {E} (hB:bOK (if T_raw.testBit 0 then T_raw^^^full else T_raw) [0,1,2,3,4,5] E=true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u=false→∀ g ∈ C.gates,el g=false)
    (h0:T_raw.testBit 0=false∨u=true)
    (computes:∀ x:Fin 6→Bool,C.eval (List.ofFn x)=fO T_raw x) :
    ∃ k,k≤C.gates.countP (fun g => !el g)∧es u (W (if T_raw.testBit 0 then T_raw^^^full else T_raw)) k ec.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw^^^full else T_raw
  have b:=eI hB
  have goalEq:(eZ C.gates ec).getD C.output zero=W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:Row:=⟨j,hj⟩
    exact (jv C legal C.output r).trans ((computes (fc r)).trans (j4 T_raw r).symm)
  have hnorm:nrm u (W T_raw)=W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp=T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw)=false:=(ea 0 T_raw).trans hb0
      rw [ht,j6 hbw]
    · have hu:u=true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp=T_raw^^^full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw)=true:=(ea 0 T_raw).trans hb0
      rw [ht];unfold nrm;simp only [hbw,Bool.true_and,ite_true]
      apply eA;intro r;rw [fk,ea,ea]
      have hfr:full.testBit r.val=true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=fK (u:=u) (eZ C.gates ec) C.output
  unfold fy at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jZ (u:=u) C.gates ec legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ec at sub
  rw [jq b.2.2.2.1] at sub
  have eq:S=ec.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact fN run ec a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gw {u:Bool} {T L:Nat} {E} (hB:bOK T [0,1,2,3,4,5] E=true) (low:Lw u [0,1,2,3,4,5] T L) :
    ∀ k,k < L→¬es u (W T) k ec.toFinset:=by
  intro k small run
  have nd:ec.Nodup:=(eI hB).2.2.1
  have steps:=hK run ec nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=g5 (eC (eI hB).2.2.2.2.2) steps (ec.map e6) eg.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem jJ (g:Gate) (hg:g.op=GateOp.and∨g.op=GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false=true→b.getD i false=true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false)=true→
    g.op.eval (g.inputs.map fun i=>b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem eG (gs:List Gate) (hgs:∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or)
    (a b:List Bool) (hlen:a.length=b.length) (hle:∀ i,a.getD i false=true→b.getD i false=true) :
    ∀ i,(gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false=true→
    (gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false=true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg'=>hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j=a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact jJ g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma f5 (gs:List Gate)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (hno:∀ g ∈ gs,el g=false) :
    ∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [el,h,Bool.true_eq_false] at this
private lemma gc (gs:List Gate) (h:gs.countP el=1) :
    ∃ pre g post,gs=pre++g::post∧el g=true∧
      (∀ x ∈ pre,el x=false)∧(∀ x ∈ post,el x=false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:el g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g::pre,g',post,by rw [eq];rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h'=>False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP el=0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:el x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma fx (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length=a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma fj (p q:Nat) (hle:p&&&q=p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false=true→
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false=true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn];omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p&&&q).testBit i=p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma gx {wa wb:List Bool} {va vb:Bool} (hlen:wa.length=wb.length)
    (hle:∀ i,wa.getD i false=true→wb.getD i false=true) (hveq:va=vb) :
    ∀ i,(wa++[va]).getD i false=true→(wb++[vb]).getD i false=true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i=wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma fd (g:Gate) (hg:g.op=GateOp.not) {wa wb:List Bool}
    (hle:∀ i,wa.getD i false=true→wb.getD i false=true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false)=true→
      g.op.eval (g.inputs.map fun j=>wa.getD j false)=true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval];decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false=true:=by cases hq:wa.getD idx false;exact absurd hq hwt;rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma fq (gs:List Gate) :
    gs.countP el + gs.countP (fun q => !el q)=gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases el g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def kk (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1)&&T.testBit p2 && !(T.testBit p3)
theorem tS2 {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (h9 T) Tp=true)
    (hnm:kk T p0 p1 p2 p3=true)
    (hB:bOK Tp [0,1,2,3,4,5] E=true)
    (hf:Lw true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T^^^full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':bOK (if T.testBit 0 then T^^^full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [kk,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0&&&p1=p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1&&&p2=p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2&&&p3=p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have twoNots:2≤C.gates.countP el:=by
    by_contra hlt2
    have hle1:C.gates.countP el≤1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct];unfold fO;have:=jm ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP el) with h0 | hpos
    · have hno:∀ g ∈ C.gates,el g=false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false=true :=
        eG C.gates (f5 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (fj p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP el=1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=gc C.gates h1
      have lgpre:∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost:∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op=GateOp.not:=by cases hgo:g.op <;> simp only [el,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w++[q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit:∀ p:Nat,C.wires (x p)=post.foldl stepW (preW p++[gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01:∀ i,(preW p0).getD i false=true→(preW p1).getD i false=true :=
        eG pre (f5 pre lgpre hpre) (x p0) (x p1) rfl (fj p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false=true→(preW p2).getD i false=true :=
        eG pre (f5 pre lgpre hpre) (x p1) (x p2) rfl (fj p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false=true→(preW p3).getD i false=true :=
        eG pre (f5 pre lgpre hpre) (x p2) (x p3) rfl (fj p2 p3 h23)
      have l01:(preW p0).length=(preW p1).length:=by
        dsimp only [preW,stepW];rw [fx,fx];simp only [x,List.length_ofFn]
      have l23:(preW p2).length=(preW p3).length:=by
        dsimp only [preW,stepW];rw [fx,fx];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2=false:=by
          by_contra hv2t
          have h2t:gval p2=true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=fd g hgop hpre12 h2t
          change gval p1=true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3=false:=by
          by_contra hv3t
          have h3t:gval p3=true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=fd g hgop hpre23 h3t
          change gval p2=true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=gx l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false=true:=by
          rw [wsplit p3]
          apply eG post (f5 post lgpost hpost) (preW p2++[gval p2]) (preW p3++[gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3)=false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0=true:=fd g hgop hpre01 hv1
        have hstep01:=gx l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false=true:=by
          rw [wsplit p1]
          apply eG post (f5 post lgpost hpost) (preW p0++[gval p0]) (preW p1++[gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fq C.gates
  have lt:C.gates.countP (fun q => !el q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gu hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gw hB hf k (by omega) (hTpEq ▸ run)
theorem zN {P:SD→Prop}:∀ s∈([] : List SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:List SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)
def mDGo (W:List (List Nat)) (p c:List Nat) (a:List (List Nat)):List Nat→List (List Nat)
| []=>a.reverse
| x::r=>if Nat.blt x 16 then let s:=c.reverse++(if Nat.beq x 0 then [] else p.drop (x-1));mDGo W s [] (s::a) r else mDGo W p (jl W (x-16)::c) a r
def mD (W P:List (List Nat)) (t k:Nat) (ws:List Nat):List (List Nat):=mDGo W [] [] [] (dH P t k ws)
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:List SD} {C:List (Nat×List (Nat×Nat×Nat))} {mts xts:List Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (C16:List (List fB)) (K16:List (List KwM)) (h1:C16=t16 t.cuts:=by rfl) (h2:K16=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K16:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:List (List Nat)) (nl:Nat) (nx:List (List (List Nat))) (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by rfl) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def WD:=[[0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xaaaaaaaa00000000,0xffff00000000,0xff000000ff0000,0x3333000033330000,0xffffff00ffffff00,0xfff0fff0fff0fff0,0xf0f00000f0f0000,0xccccffffcccccccc,0xffffccccffffcccc,0xffffffffffff0000],[0xf0f00000f0f00000,0xfcfcfcfcfcfcfcfc,0x3333330033333300,0xf0f0f0f00000000,0xffccffccffccffcc,0xff00ff00000000,0x3030303030303030,0x3333333300000000,0x55550000ffff0000,0xffff000000000000,0xfffff0f0fffff0f0,0xf0f0f0f000000000,0xcfcfcccccfcfcccc,0xf0f00000f0f0,0xff00ffff00000000,0xffffffffcccccccc],[0xf000f000f000f00,0xeeeeeeeecccccccc,0xcfcf0000cfcf0000,0xfafafafaf0f0f0f0,0xf0f0ffff00000000,0xeeeeeeeeeeeeeeee,0xccccffff00000000,0xf0f0f000f0f0f00,0xfcfc0000fcfc0000,0xcc00cc00cc00cc00,0xff00cc00ff00cc,0xff00ffffff00ff00,0xc0c0c0c0c0c0c0c0,0xff55ff00ffffff00,0xa0a0a0a00000000,0xffaaffaaff00ff00],[0xffffaaaaffff0000,0x5555000055550000,0xcc00cc00cc00cc,0xf0f0c0c0f0f0c0c,4294901760,0xc0c0c0c0c0c0c0c,0xff000000ff00,0x3300330033003300,0xfcfcccccfcfccccc,0xf0f0f0f0f0f0000,0x4444444444444444,0xff000000ff000000,0x5500550055005500,0xccffccccccffcccc,0xffaaffaaffaaffaa,0x5555ffffffff0000],[0xff00ff00ffffff00,0xf0fffff00000000,0xcfcfcfcfcccccccc,0xf0f0a0a0f0f0000,0x5050505050505050,0xfafafafafafafafa,0xcccc0000cccc0000,0xcccc0000cccccccc,0xff00ff00cc00cc,0xcccccc00cccccc00,0x50505050f0f0f0f0,0xe0e0e0e0e0e0e0e,0x3330333033303330,0xf0fff0f0f0fff0f0,0xf0f0fffff0f0f0f0,0xf000f000f000f0],[0x303000003030000,0xf0f00000ffff0000,0xf0f0f000f0f0f000,0xf3f0f3f0f3f0f3f0,0x5550555055505550,0xaaeeaaeeaaeeaaee,0xff0fff00ff0fff00,0xffffffffff00ff00,0xffffcccccccccccc,0xa0a0a0a0a0a0a0a0,0xaa00aa00000000,0xaaaa000000000000,0xf0f0000ffff0000,0xff0fff0fff00ff00,0xee00ee00cc00cc,0xffff0f0fffff0000],[0xaaaa0a0aaaaa0a0a,0x8888888888888888,0xfff00000fff00000,0xfff0fff000000000,0x33000000330000,0xf0f0c0c0f0f0c0c0,0xf0fffff0f0f0000,0xff00f000ff00f0,0xa0a0a0a000000000,0xf0f00000f0f0f0f0,0x2222222200000000,0xfcfcfcfccccccccc,0xffffff00ff00ff00,0x33ff000033ff0000,0xfc00fc00fc00fc,0xfcfc0000fcfc],[0xddddccccffffcccc,0xffff0000cccc,0xffffffccffffffcc,0xcccc0000cccc,0xf000f000f000f000,0xaa00aa00aa00aa,0xdddd0000ffff0000,0xfafa0000f0f00000,0xfafaf0f0f0f0f0f0,0xffffffff33330000,0xfffffffff0f0f0f0,0xff33ff00ff33ff00,0x3333000000000000,0xffffff0000000000,0xff00000000,0xa0a0a0a0a0a0a0a],[0x3030000030300000,0xccccccffcccccccc,0xfff00000fff0,0xaa00ff000000ff00,0xaa0aaa0aaa00aa00,0xccccccccffffcccc,0xffffcccc00000000,56294136348672,0x2222222222222222,0xf000f0f0f000f0f0,0xf5f5f5f500000000,0xf0f0a0a0f0f00000,0xfcfcfffffcfcfcfc,0xffffffff00ff0000,0x5454545454545454,0xffc0ffc0ffc0ffc0],[0xcccccc00cccccc,0xfffcfffcfffcfffc,0xffffaaaaffffaaaa,0x3333303033333030,0xaaaafafa0000f0f0,0xccccfcfcccccfcfc,0xffffffff0f0f0000,0xfcfcffffcccccccc,0x3333333333330000,0xccffccffcccccccc,0xff00ff00ff0000,0x3322332233223322,0xcfcccfcccfcccfcc,0xeeaaeeaaeeaaeeaa,0xfcf0fcf0fcf0fcf0,0xf0000000f0000],[0x33003300000000,0xf0f0f0f0f0f00000,4042322160,0xf5f5f0f0fffff0f0,0x55555555ffff0000,0x3030ffff30303030,0xcfcfcfcfcfcfcccc,0xfffff0f0ffff0000,0xffccffffffccffcc,0xf0f0f00ffffff00,0x303030003030300,0xffccffffcccccccc,0xfcfcfcfc00000000,0xffff0000ff00,4294954188,0xffff3333ffff0000],[0xfffff0f000000000,0x3232323232323232,0xafaaafaaafaaafaa,0xffcc0000ffcc,0x5050f0f0f0f0f0f0,0xf0f0fffff0f00000,0x5f5f0000ffff0000,0x3232323230303030,0xaaaa00000000,0xcfcfffffcccccccc,0x3030000030303030,0x3333333333003300,0xcfcfcfcf00000000,0xf0f0f0f0fffff0f0,4294967040,0xfffffcfcfffffcfc],[0xfffff0f0f0f0f0f0,0xcc0ccc0ccc0ccc0c,0xcc00cccccc00cccc,0xee00ee00ee00ee00,0x33cc33cc33cc33cc,0xfcfcfc00fcfcfc00,0xc0ccc0ccc0ccc0cc,0xfafa0a0af0f00000,0xf5f5f5f5ffff0000,0x5050f0f0f0f0000,0xf0f0f5f500000000,0xfcfc0000fcfcfcfc,0xffccffffff00ff00,0xffff3030ffff3030,0x3030ffff00000000,0xcfcfcf00cfcfcf00],[0xfffff00000000,0xfff0f0f00ff0000,0xffff00ffffff0000,0xf0f0f0f0f000f00,0xf0f0f0f0c0c0c0c,0xcccc0000ffff0000,0xfffffff0fffffff0,0xffff0f0f00000000,0xff000000000000,0xffffcc00ffffcc00,0xaaaaffaaaaaaffaa,0x5544554455445544,0xee00ee00ee00ee,0xf5f0f5f0f5f0f5f0,0xbbaabbaabbaabbaa,0xeaeeeaeeeaeeeaee],[0x88cc88cc88cc88cc,0x7700770077007700,0xffddff00ffffff00,0xa0a0f0f00000f0f0,0xcccceeeecccccccc,0x303ffff00000000,0xffccffff00000000,0xf0f0c0c0ffffcccc,0xf0f0f000ffffff00,0xf000f0f0f000f00,0x5555f5f500000000,0x3333333330303030,0xf0f0f0f03030000,0xcfcfcccc00000000,0xf3f3f0f0f3f3f0f0,0xffffffffffffcccc],[0x30f030f030f030f0,0xff330000ff330000,0x5f005f005f005f00,0xaafaaafaaafaaafa,0xaa00aa00aa00aa00,0xcc88cc88cc88cc88,0xbb00bb00bb00bb00,0xfff0ccc0fff0ccc0,0x4400440044004400,0x3f003f003f003f00,0x3f3f00003f3f0000,0x5050f0f0f0f00000,0xff550000ffff0000,0x1111000033330000,0xfafaaaaaf0f00000,0xeeeecccccccccccc],[0xff0aff0aff00ff00,0xf5f50000ffff0000,0x55554444ffffcccc,0xf0a0f0a0f000f00,0x3030000033330000,0xf0000ffff0000,0xfff00000fff0fff0,0xcfcf0000cccc0000,0xfcfcccccffffcccc,0x3030300030303000,0xcfcfcfcccfcfcfcc,0x3030333330303030,0x3300333333003300,0xff000000ffff0000,0xf0f0f0c0f0f0f0c,0xf0f0f0f0f0f0c0c],[0xffff0000cccc0000,0xff33ff33ff00ff00,0x3030333300000000,0xff000f00ff0000,0xf0f0f0f0f0f0f00,0xffffffffffffff00,0xf4f4f4f4f4f4f4f4,0xc8c8c8c8c8c8c8c8,0xeaeaeaeaeaeaeaea,0xa8a8a8a8a8a8a8a8,0xc000c000c000c0,0xaaaaeeeeaaaaeeee,0xaa00ff00aa00ff00,0xffff00ccffff00cc,0x5555550055555500,0x7070707070707070],[0xccfcccfcccfcccfc,0xa0f0a0f0a0f0a0f0,0xfc00fc00fc00fc00,0xfbf0fbf0fbf0fbf0,0x3300ff003300ff00,0xccccffccccccffcc,0xfc00fcfcfc00fcfc,0xccc0ccc0ccc0ccc0,0xf0fcf0fcf0fcf0fc,0xf0fff0fcf0fff0fc,0x2020202020202020,0x5540554055405540,0x5f5f5f5fffff0000,0xee00ee00cc00cc00,0xccccffffcccc0000,0xff11ff00ff33ff00],[0x55555500ffffff00,0xfffc0000fffc0000,0x303ffff03030000,0xcfcfffffcfcf0000,0xffffff00cccccc00,0xeeee0000cccc0000,0xe0e0e0e0c0c0c0c,0xf2f2f2f2f0f0f0f0,0xececececcccccccc,0x5555ffff00000000,0xcececececccccccc,0x3322332233003300,0xbabababa30303030,0xaaaa0a0a00000000,0x3030000ffff0000,0x30300000ffff0000],[0xfcfcfffff0f0f0f0,0x3333333033333330,0xfff0ffffff00ff00,0xf0fff0f000ff0000,0xfff0fffff0f0f0f0,0xf000ff00f000f0,0xcf00cc00cf00cc,0xff00ff00ff00cc,0xffffcfcfffffcccc,0xff00ff3300000000,0xf0fff0fff0f0f0f0,0xf0f0ffffc0c0cccc,0xff00ffffcc00cccc,0xcfcf0000cccc,0xff0fff0fff0fff00,0xf0f0fff00000000],[0xf0f0f0ff00000000,0xf0f0f0fff0f0f0f0,0xffff0000f0f0,0xffff0000fffff0f0,0xffff00000f0f0000,52982716575792,0xff00ff00f000f0,0xf0f0000000000000,0xb0b0b0b0b0b0b0b0,0x4c4c4c4c4c4c4c4c,0x8888cccc8888cccc,0xf0f0f000f0f0f0,0xff55ff00ff55ff00,0xa0aaa0aaa0aaa0aa,0xfaaafaaafaaafaaa,0xddccddccddccddcc],[0xc0f0c0f0c0f0c0f0,0xff44ff44ff44ff44,0x5555444455554444,0xc0c0ccccc0c0cccc,0xccff0000ccff0000,0xfcfcf0f0fcfcf0f0,0xc000c000c000c00,0xf300f300f300f300,0xf8f8f8f8f8f8f8f8,0xaaaa00aaaaaa00aa,0xaaaa0000aaaa,0xaeaeaeaeaeaeaeae,0x5450545054505450,0xfefef0f0fcfcf0f0,0xa0a0ffff00000000,0xafafa0a00f0f0000],[0xcdcdcccccfcfcccc,0xcfcfcececfcfcccc,0xee00ff00cc00cc,0xcfcfcf00cccccc00,0xf0f0fafaf0f0f0f0,0xfefefefefcfcfcfc,0xff22ff22ff00ff00,0x5f5f5f5f00000000,0xfafa0000f0f0,0xdcdcdcdcfcfcfcfc,0xafaf00000f0f0000,0xffaa0000ff000000,0xcceecceecccccccc,0xf0faf0faf0f0f0f0,0xffaaff00ff00ff00,0x54545454fcfcfcfc],[0xffffffffcfcf0000,0xf0f0ccccf0f0cccc,0xf0f0c0cffffcccc,0xcfcfffff00000000,0xfcfcffff00000000,0x30300000f0f0f0f0,0x303000033330000,0xfffcfffccccccccc,0xfff0fffffff0fff0,0xcfcfccccffffcccc,0x3033303030333030,0xeeeeffffcccccccc,0xfcfcccccfcfcfcfc,0x3303330033033300,0xffffcfcfffff0000,0xff00ff0f00000000],[0xcf00cf00cc00cc,0xff00fc00ff00fc,0xf0f0f0f0f0f0c0c0,0xa0aaa0aaa0a0a0a0,0xfff0fff0ccc0ccc0,0xf000f000c000c,0xff00ffffff00ffcc,0xf3f3f3f3f0f0f0f0,0xffccff00ffffff00,3486502092,0xf0f0fffff000ff00,0xfcfc0000ffff0000,0xfff0fff0fffffff0,0xaaaa0a0aaaaa0000,0xf0f0f0f0fffffff0,0xff00ff00ff33ff00],[0x3333333333333300,0xfffffcfcffff0000,0xffcfffccffcfffcc,0xff00ff33ff00ff00,0x3300333300000000,0xfffffff0ffff0000,0xf000f00000000,0xf0f000000000000,0xff00cc00cc00cc,0x2a2a2a2a2a2a2a2a,0x5500000055000000,0x55000000550000,0xf0f000f0f0f000f0,0xff0f0000ff0f0000,0xfaf0faf0faf0faf0,0x3222322232223222],[0x5444544454445444,0x5000500050005000,0x5554555455545554,0x3000300030003000,0xfcccfcccfcccfccc,0xe0e0e0e0e0e0e0e0,0xfefefefefefefefe,0xffeeffeeffeeffee,0x1100110011001100,0xfa00fa00fa00fa00,0xdcdcdcdcdcdcdcdc,0xf0c0f0c0f0c0f0c,0xffffee00ffffee00,0x11ff000011ff0000,0xaaaeaaaeaaaeaaae,0x33cc000033cc0000],[56951266358220,0x333f0000333f0000,0xf1f0f1f0f1f0f1f0,0xeeee0000eeee0000,0xeeee0000eeee,0xaaffaaaaaaffaaaa,0xeeeeaaaaeeeeaaaa,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xfff0f0f0fff0f0f0,0xf0f0fff0f0f0fff0,0xaa22aa22aa22aa22,0xffff3300ffff3300,0xffccff00ffccff00,0xff00cc00ff00cc00,0x44004400440044],[0x300030003000300,0xffcc0000ffcc0000,0xaaa0aaa0aaa0aaa,0xf500f500f500f500,0x5f5f00005f5f0000,0xaaaaaa00aaaaaa,0xaaaa0000aaaa0000,0xff005500ff005500,0x8c8c8c8c8c8c8c8c,0x4c0c4c0c4c0c4c0c,0xccc0ccc0ccc0ccc,0x500050005000500,0xc000ff00c000ff00,0xffc0c0c0ffc0c0c0,0xc0ffc0c0c0ffc0c0,0xfff00000fff0000],[0xfe00fe00fc00fc,0xeeee0000cccccccc,0x2222ffff00000000,0x2200ff000000ff00,0xaaaaf0f00000f0f0,0xcdcd0000cfcf0000,0x3332333233303330,0x505ffff0f0f0000,0xff05ff00ff0fff00,0x5f5f0a0affff0000,0xff55ff55ffff0000,0xcfcf8a8acfcf0000,0x5555aaaaffff0000,0x75753030ffff3030,0xfcfcfffffcfc0000,0xf2f2f0f0f0f0f0f0],[0xd0d0f0f0f0f0f0f0,0xcfcfffff03030000,0xfffff000f0000,0xfff0fffffff00000,0xffaaffffff00ff00,0xaa0aaa0aaa0aaa00,0xffeeffeeffccffcc,0xffff2222ffff0000,0xfffafffafff0fff0,0xfa00fa00f000f0,0x505ffff00000000,0x50500000f0f0000,0xfafa0000f0f0f0f0,0xa0affff00000000,0x55000000ff0000,0x3232303030303030],[0xf0f5f5f00000000,0xff00aa00ff0000,0xff00ffaaff00ff00,0xfffffffffcfc0000,0x30ff303030ff3030,0xf0fcccc0f0fcccc,0x2222000000000000,0x3330000033300000,0x55505550fff0fff0,0xfffcccccfffccccc,0xfffffffffff00000,0xaaaafffa0000fff0,0xff0fffffff00ff00,0x55555050fffff0f0,0x2222323200003030,0xafafaaaa0f0f0000],[0xfcfc0000cccc0000,0xaaffaaaa00ff0000,0xf00000f0f0f0f0,0xff00ffffff000000,0xff03ff0300000000,0xffcfff00ffcfff00,0xcfcfcfcfcfcf0000,0x3333330033003300,0xffff0033ffff0000,0xf0f0f0c0f0f0f0c0,0xf0f3f3f00000000,0xf0f3c3c0f0f3c3c,0xf0f0f0f0fffffcfc,0xaaaa8a8aaaaa8a8a,0xf0f0f3f300000000,0xffffccccfffffcfc],[0xffffcccc0f0f0c0c,0xff00cf00ff00cc,0x3033303330303030,0x2a2a0a0a2a2a0a0a,0xf0fffff0c0ccccc,0x3f3f0f0f33330000,0x3303330333003300,0xff0fff0fff0cff0c,0xffff0f0fffff0c0c,0xf0f00000f3f30000,0xffff0000cccccccc,0xf0f0fffff0f0fcfc,0xf0f00000f0f03030,0x2222aaaa0000aaaa,0xcccfcccccccfcccc,0xf0fffff0f00ff00],[0xfff0fff0fff00000,0xfff0fff00000fff0,0xff0fff00ffffff00,0xcfcfffffcfcfcccc,0x3333333303030000,0xffffffffcfcfcccc,0xff0fff0000000000,0x303030033333300,0xffffcccccfcfcccc,0x3030300033333300,0x3333030333330000,0xfcfcfcccfcfcfccc,0xf0f0f0f03030300,0xfcccfcfcfcccfcfc,0x3333333300330000,0xfff0f0f00000000],[0xf0f0f0f000f0000,0xffff030300000000,0xff03ff00ff03ff00,0xfcfffcfcfcfffcfc,0xffff0000ff000000,0xffff0000f0f00000,0xffcfffcfffccffcc,0xffccffccffffffcc,0xff0fff0cff0fff0c,0xfffffcfcffffcccc,0xff00cc00000000,0xf0f0f3f3f0f0f0f0,0xc0c0f0f0c0c0f0f0,0xf030f000f030f00,858980352,0xff000000cc],[0x303333300000000,0x3333330000000000,0xaaaa000aaaaa000a,0xffff000f00000000,0xf000ff00000000,0xff00fffff000f0f0,0xff00ffffff00fff0,0xccccccccfcfcfcfc,0xfff0ff00ffffff00,0xccccccff00000000,0xccffcccccccccccc,0xf0f0c0c0c0c0c0c,0xf0f0f000f000f00,0xcc00ff00cc00cc,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0],[0xecececececececec,0xffc000c0ffc000c0,0x88cccccc88cccccc,0x50f000f050f000f0,0x5555440055554400,0x5555004455550044,0x5555005055550050,0xc0cccc00c0cccc,0xc0c0c000c0c0c0,0xcc0c0c0ccc0c0c0c,0xc0ccc0c0c0ccc0c,0x4444000044440000,0xffff00f0ffff00f0,0xcccc00cccccc00cc,0xffa0ffa0ffa0ffa0,0x50f050f050f050f0],[0xaa0aaa0aaa0aaa0a,0x1f001f001f001f00,0x10f010f010f010f0,0x3332333233323332,0xefccefccefccefcc,0xecfcecfcecfcecfc,0xefaaefaaefaaefaa,0xeafaeafaeafaeafa,0x1010101010101010,0xfffafffafffafffa,0xfa00fa00fa00fa,0xff50ff50ff50ff50,0xaf00af00af00af00,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0a0f0a,0xbabababababababa],[0xff30ff30ff30ff30,0xcf00cf00cf00cf00,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c0,0xffff0e00ffff0e00,0xf1ff0000f1ff0000,0x5150515051505150,0x5550545055505450,0xbbbf0000bbbf0000,0xa0e0a0e0a0e0a0e,0xe0a0e0e0e0a0e0e,0xe000e000e000e00,0xe000e000e000e,0xe0e00000e0e0000,0xe0e00000e0e,0xf0e0f0e0f0e0f0e],[0xeeeeee00eeeeee,0xeeeeee00eeeeee00,0xeeee00eeeeee00ee,0xee00eeeeee00eeee,0xff444444ff444444,0xbbbbbb00bbbbbb00,0x4444ff444444ff44,0x44ff444444ff4444,0x3322ffaa3322ffaa,0xffaacc88ffaacc88,0xdd55cc00dd55cc00,0xaa88ffccaa88ffcc,0x55dd00cc55dd00cc,0x7755330077553300,0xfcfcfc00fcfcfc,0xfcfc00fcfcfc00fc],[0x33ff30f033ff30f0,0x33ff330033ff3300,0xffccf0c0ffccf0c0,0xccffcc00ccffcc,0xfafefafefafefafe,0xffffaaeeffffaaee,0x5511000055110000,0xff33f030ff33f030,0xfbfafbfafbfafbfa,0xfffff3f0fffff3f0,0xc0f00000c0f0000,0xccffc0f0ccffc0f0,0xf0c0f000f0c0f00,0xbbaaffaabbaaffaa,0xf3f0fff0f3f0fff0,0x3330fff03330fff0],[0xcfcc0f00cfcc0f00,0xf0ffc0ccf0ffc0cc,0xffaaeeaaffaaeeaa,0xfff0fcf0fff0fcf0,0x4440444044404440,0x1110111011101110,0x5550000055500000,93802085766480,0xaaeeeeeeaaeeeeee,0xf0fcfcfcf0fcfcfc,0xffff0000ffff00,0xbbbbbbaabbbbbbaa,0x4444554444445544,0xeeaaeeeeeeaaeeee,0xfcf0fcfcfcf0fcfc,0xffff4444ffff4444],[0xbbbb0000bbbb0000,0xffaa0000ffaa0000,0xffaa0000ffaa,0x3333222233332222,0xff0cff0cff0cff0c,0xc000c000c000c,0xffff0f00ffff0f00,0xf0ff0000f0ff0000,0xff00f000ff00f000,0xf000ff00f000ff00,0xffaaaaaaffaaaaaa,0x88aa88aa88aa88aa,0xff88ff88ff88ff88,0xa2a2a2a2a2a2a2a2,0x22aa22aa22aa22aa,0xffffa0a0ffffa0a0],[0xffff00aaffff00aa,0x5500ff005500ff00,0xff00ffaaff00ffaa,0xf050f050f050f050,0x4040404040404040,0x404040404040404,0xabaaabaaabaaabaa,0xffc00000ffc00000,0x3f0000003f000000,0xc0ff0000c0ff0000,0xff3fff00ff3fff00,0xcc000000cc000000,0x50505f5ff0f00000,0x505f5f50f0f0000,0xfefe0e0efcfc0c0c,0x1111ffff33330000],[0xfefef0f0fcfcfcfc,0x5f0a5f0aff00ff00,0xfefe0a0afcfc0000,0x5050fffff0f00000,0x50fa50faf0f0f0f0,0x55ffff00ff0000,0x3030ffff30300000,0xddddffff33330000,0xcfcfffff0f0f0000,0xff0fffff0f0f0000,0xaafaaaaaf0f0f0f0,0x3333cfcf3333cccc,0x30303333cfcfcccc,0x3030cfcf3333cccc,0xfefe0000fcfc0000,0xf1f10000f3f30000],[0xf0f0e0e0f0f0c0c,0xff00ee00ff00cc,0xf2f20000f0f00000,0xf2f22222f0f00000,0x2222f2f20000f0f0,0xddddddddffff0000,0x1313000033330000,0xdfdfccccffffcccc,0x5f5f4c4cffffcccc,0x3232000030300000,0xfafac8c8f0f0c0c0,0xfffa0000fff00000,0xfefeccccfcfccccc,0xfffffffff0f00000,0xfafafa00f0f0f000,0xfa00fafaf000f0f0],[0x3131000033330000,0xfdfdccccffffcccc,0xf5f5c4c4ffffcccc,0xdcdc0000fcfc0000,0xefefcccccfcfcccc,0x5050fffff0f0f0f0,0xf0f50000f0ff0000,0x3333332233333300,0xf0f0f0a0f0f0f00,0xffaa0000ff00ff00,0x3032303230303030,0xf0fa0000f0f00000,0xf0f000a0f0f0000,0xffddccccffffcccc,0xbaba303030303030,0x5555ccccffffcccc],[0xfcfca8a8fcfc0000,0xfff0aaa0fff00000,0xf0f0aaaaf0f00000,0xf0f0a0affff0000,0xf0f0a0a0ffff0000,0x3030101030303030,0x3030323230303030,0x3030baba30303030,0xffff555500000000,0x3131303033333030,0xa8a8fcfc0000fcfc,0xaaa0fff00000fff0,0xf5f5f0f0ffff0000,0x5f5f0f0fffff0000,0xfcfc0c0cfcfc0c0c,0xbaba000030300000],[0xb0b0a0a03030000,0xf00fff00f00fff0,0x3232222230300000,0xfafafffff0f0f0f0,0x50505555f0f0f0f0,0xfafaaaaaf0f0f0f0,0x303ffff0300ff00,0xfcfcfffffc00ff00,0x3030300ffffff00,0xfcfffcfc00ff0000,0xcfcf0f0fcfcf0000,0x3030ffff3000ff00,0x30303000ffffff00,0xcfffcfcf00ff0000,0x303030ff30303030,0xff30ffff30303030],[0x3030ffff3030ff30,0xcfcf00cfcfcf0000,0xcfcfcf00cf00cf00,0xcf00cfcfcf00cf00,0xf0f0f0cffffffcc,0xffccfffff0c0f0f0,0xf0f0f0c0ffffffcc,0xf3f0f0f00330000,0xffcfffcfffcfffcc,0xf000cffffcccc,0xf0f03333f0f00000,0xffffcccc0000cccc,0xf0f33330f0f0000,0xf0f3f3f0f0f0c0c,0xf0f0f3f3f000f300,0xf0fff0fc00ff00cc],[0xff00ff33f000f030,0xff00ccf0fff0fc,0xfff0fcf00ff00cc,0xf0f0c0c0f0ffc0cc,0xf0ffc0ccf0f0c0c0,0xf0f0c0c0f0f0cccc,56298431302860,0xc3c3f0f0c3c3f0f0,0xf030f00ff33ff00,0xf030f000ff33ff00,0xccccffff33330000,0xccccffffffff0000,0xfffff000ccccc,0xfff0ffffccc0cccc,0xf0fffff0f0fcccc,0xf0f0f000f3f3f300],[0xfff0f0f0cff0c0c,0xf0f0f0ffc0c0c0cc,0xfff00000fff30000,0xf0fff0f0f0fcf0f0,0xf0f0f0fff0f0f0fc,0xf300f3f3f000f0f0,0xf03ff330f00ff00,0xf030ff33f000ff00,0x3300330033333300,0xf0ffff00f0ffff0,0xcccfffffcccccccc,0x5555fff500000000,0xcccfccccffffcccc,0x3333000033333330,0xfffcfffffffcfffc,0x3330000033303330],[0xff00ff00fc00cc,0x303333303003300,0x303333303030000,0xf0fff000f0fff00,0x303330003033300,0xf0f000fff0f00000,0xcfcfffffcfccffcc,0xf0f00ff0f0f0000,0xf0fcccc0c0ccccc,0xfcfcfffffcfccccc,0xffccffcfcccccccc,0xff00cf00cc00cc,0xff00ff00cf00cc,0xcfcfcccccf00cc00,0x3030333330003300,0xcfcfcccc0000cccc],[0xffcfffcccccccccc,0x3030330030303300,0xfcfcfffffcccffcc,0xfcfffcfcccffcccc,0xcfcfcfccffffffcc,0x3300333330003030,0xccccccffccccccfc,0xffccfffffcccfcfc,0x3333330033303300,0xccffccccfcfffcfc,0xaa8aaa8aaa88aa88,0xaaaa8a8aaaaa8888,0xcfffcfcfccffcccc,0xcf00cfcfcc00cccc,0xcfcf0000cccccccc,0x55f555f500000000],[0xffcfccccffcccccc,0x3333330333333300,0xfcfcfcccffffffcc,0x333030300330000,0x333333f0333333f0,0xccccccffcccccc00,0xcfcfcfff00000000,0xfcfcfcff00000000,0x2a2a2a0a2a2a2a0a,0xf0f0f0f030303000,0xf0f0f0f0f3f3f3f0,0xfcfcfcfff0f0f0f0,0xf0f0fff0f0f0f00,0xffffffff00,0xfcfcfcfffcfcfcfc,0x3030300030303030],[0xff00ffffffff0000,0xfcfcccccfcffcccc,0xfcffccccfcfccccc,0xf0fcccccccccccc,0xcf00cf00cf00cc,0x2a2a0a0a2a2a2a2a,0xfc00ff00fc00fc,0xff0cff0fff0cff0c,0xf0c0f0f0f0c0f0c,0xf0fcf0fff0fcf0fc,0xffffeeeeffffcccc,0xeeee0000cccc,0xffffa0a0ffff0000,0xfffffafafffff0f0,0xffff0a0affff0000,0xffff5050fffff0f0],[0xffffffaaffffff00,0xffaa0000ff00,0xffff00aaffff0000,0x3333222233330000,0xaaaa888800000000,0xbbbbaaaa33330000,0xfffc0000fffc,0xffff00fcffff00fc,0xfc000000fc,0xff030000ff030000,0xfc00fc00000000,0xfffcff00fffcff00,0xfcfc000000000000,0xff00fffcff00fffc,0xfffcfffcff00ff00,0xffff0000fffffcfc],[0xffff000003030000,0xfcfcfcfcfc00fc00,0xfcfcfcfcfcfc,0xfcfcfcfcfcfc0000,0xfcfcfcfc0000fcfc,0xffff303000000000,0xcfcf000000000000,0xffcfffcfff00ff00,0xcfcfc0c0cfcfc0c0,0xcfcfcfcfcf00cf00,0xffff303030303030,0x30303030ffff3030,0x33003000330030,0x33003300300030,0xffffffcc00000000,0xffcc0000ffff0000],[0xffffffccffccffcc,0x33003300330000,56281251459888,0xf000c000f000c,0xffffccccf0f0c0c0,56294136361008,0xf000f030f000f030,0xffffffff00ff00cc,0xffffccccff00cc00,56294136361728,0xff00cc00ffffcccc,0xffffffccff00ff00,0xff00ff00ffffffcc,0xf300f000f300f0,0xf030f000f030f000,0xff33ff0000000000],[0xcc00ff00000000,0xff33ff00ff00ff00,0xf0f0f0f030300000,0xff00ff00330000,0xccc0fff0ccc0fff0,0xf3f3f0f033330000,0x3333000030300000,0xccccffffc0c0f0f0,0x33330000f3f3f0f0,0x3333000003030000,0x3333000033000000,0xccccffffcc00ff00,0xfffff0f0ccccc0c0,0xffff0f0fcccc0c0c,0xff000000cc0000,0xffffff00ffccff00],[0xcfcf0000ffff0000,0xf300f300f000f0,0xf3f30000f0f00000,0xf3f30000f0f0,0xff03ff03ff00ff00,0xffff0303ffff0000,0xff330000ff000000,0xff330000ff00,0xff003300ff0000,0x3330333000000000,0x3333303000000000,0x3333030300000000,0x3f3f33330f0f0000,0x33ff333300ff0000,0xffff3330ffff3330,0xcccf0000cccf0000],[0xcccfcccf00000000,0xfff0000000000000,0xccccfffcccccfffc,0xffff0000fffffff0,0xffff0000000f0000,0xfff0fff0fff0,0xfcfccccc00000000,0xfffffffffcfccccc,0xff33ff30ff33ff30,0xcccccfcf00000000,0xccffccfcccffccfc,0xff00f000000000,0xfffff0f0ff00f000,0xf0f0fffff0f0,0xfffffcfccccccccc,0xfffffff0ff00ff00],[0xff00ff00fffffff0,0xccccfcfc00000000,0xffffcfcfcccccccc,0xffff0f0fff000f00,0xff00ff000f0000,0xfffff0f00f0f0000,0xfff00ff0f0f0000,0xfcfc0000cccc,0x3333303033330000,0xffffff00f0f0f000,0xff000000f0,0xffffccccfcfccccc,0xffffff00fff0ff00,0xccccffffccccfcfc,0x3333000033333030,0xffffff000f0f0f00],[0xff0000f0fff0f0,0xff0f0000ff000000,0xffffff0fffffff00,0xff0f0000ff00,0xf3f3f3f0f3f3f3f0,0xc0c0c0f0c0c0c0f0,0xffffffff33333300,858993408,0xffffffcccccccccc,0x3000303030003030,0xccffcccc00000000,0xffffffffccffcccc,0xcfcfcfcfcfcccfcc,0xffff0f0fffff0f00,0xf0f00000f0ff0000,0xffffccccffcccccc],[0xccccffffccccffcc,0xf0f0fffff0f0fff0,0xf0f00000f0f000f0,0xccff0000cccc0000,0xccff0000cccc,0xf0ff0000f0f00000,0xf0ff0000f0f0,0xffff000fffff0000,0xfff00000ffff0000,0xf0fff0f0f0f0f0f0,0x3333003333330000,0xf0f000f0f0f0000,0xffccccccffffcccc,0xf0f0c0c0c0c0c0c0,0xfcfccccccccccccc,0x3333303030303030],[0xff00f000f000f0,0xaaaa0a0a0a0a0a0a,0xcfcfcccccccccccc,0xff0fff00ff00ff00,0xf0f0f000f000f000,0x3030303033333030,0xf000f000ff00f0,0xc0c0f0f0c0c0c0c0,0xc0c0f0f0c0c0c0c,0xf000f0f0f000f000,4244438268,0x3030303000000000,0x303030300000000,4293984240,4294963440,0xf0f0f0f0f0f0]]
def WP:=[[17,18,20,16,19,0,22,7,6,5,21,23,4,8,2,24],[25,28,29,26,27,31,3,32,33,34,37,30,35,38,40,39],[36,41,43,42,45,44,48,46,49,50,52,57,56,51,55,53],[58,54,60,62,66,59,47,68,65,70,71,73,69,75,67,74],[76,61,63,77,81,72,83,82,84,86,87,89,90,88,85,92],[79,93,64,95,78,94,96,97,98,80,91,103,99,106,107,108],[109,105,101,110,100,113,114,102,115,116,112,104,117,111,119,120],[118,121,122,125,127,129,131,132,133,126,134,135,123,140,124,141],[142,143,136,128,137,144,146,147,148,145,149,150,151,152,153,155],[156,157,130,158,160,163,154,166,138,168,169,170,171,161,165,175],[167,176,177,178,159,174,180,164,182,185,186,188,189,190,192,193],[172,195,173,196,179,181,198,199,183,200,184,187,202,203,204,139],[205,206,210,194,211,213,215,217,218,219,197,222,224,201,226,227],[228,229,207,230,231,232,208,209,234,235,236,237,162,214,241,216],[243,220,245,223,246,247,225,249,250,251,252,253,255,256,233,258],[260,261,238,212,239,263,264,240,265,266,267,242,268,269,270,271],[273,274,275,221,276,277,279,248,281,282,283]]
def s0T:=0x1818181818181818
def s0R:=[0,1,2]
def s0E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s0d2:=mD WD WP 52 112 [0xf2ad41520fd26e520fd26f520fd12652fd168052fd27015fd1692bb2fd127bbf742bbf46f0d050fd12815fd1b90bbfd129b3f58b3f01c225]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 44 71 [0xf2a201520d4b1f5220b1f04b3f26b3201f135f462015f0db32d7bb201bd5f012015c2b3]
def s0x3:=t16 s0d3
def s0d4:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 5:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s0C1 s0K1
  have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
  have n2:15=s0d2.length:=by decide +kernel
  have l3:=lSF2 s0d3 15 s0x2 (dH s0P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s0d3.length:=by decide +kernel
  have l4:=lSF2 s0d4 12 s0x3 (dH s0P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s0B l4

def s1T:=0x2ca02ca02ca02ca
def s1R:=[0,1,2,3]
def s1E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:=[(43605,5,[1,2,0],false)]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0]]
def s1d4:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 5:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zE 0 3 s1B s0B s0L (zN)
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,64,128,512] [1,4,16,32,256,1024,2048,4096,8192,16384,32768] s1C1 s1K1
  have l4:=lSF2 s1d4 0 [] (dH s1P 2 3 [225]) c (LN0 true s1T 3)
  exact lSr2 s1B l4

def s2T:=0xacf4acf4acf4acf4
def s2R:=[0,1,2,3]
def s2E:=[(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:=[(52428,5,[2,3,0],true)]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0]]
def s2d5:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 6:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zS 2 s2B s0B s0L (zN)
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,16,32,64,128,1024,2048,8192,32768] [1,2,8,256,512,4096,16384] s2C1 s2K1
  have l5:=lSF2 s2d5 0 [] (dH s2P 2 5 [61312]) c (LN0 true s2T 4)
  exact lSr2 s2B l5

def s3T:=0xacacacacacacacac
def s3R:=[0,1,2]
def s3E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:List (List Nat):=[]
def s3d2:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 3:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s3C1 s3K1
  have l2:=lSF2 s3d2 0 [] (dH s3P 0 0 []) c (LN0 true s3T 1)
  exact lSr2 s3B l2

def s4T:=0x2e2e2e2e2e2e2e2e
def s4R:=[0,1,2]
def s4E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:List (List Nat):=[]
def s4d2:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 3:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s4C1 s4K1
  have l2:=lSF2 s4d2 0 [] (dH s4P 0 0 []) c (LN0 true s4T 1)
  exact lSr2 s4B l2

def s5T:=0x9898989898989898
def s5R:=[0,1,2]
def s5E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 10 [0xf7425f5805]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 16 22 [0x20f135f0d20520bd5c2205]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 4:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s5C1 s5K1
  have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
  have n1:2=s5d1.length:=by decide +kernel
  have l2:=lSF2 s5d2 2 s5x1 (dH s5P 2 2 [1]) c l1 n1
  have n2:4=s5d2.length:=by decide +kernel
  have l3:=lSF2 s5d3 4 s5x2 (dH s5P 4 4 [291]) c l2 n2
  exact lSr2 s5B l3

def s6T:=0x88b888b888b888b8
def s6R:=[0,1,2,3]
def s6E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:=[(43605,4,[0,1,2],false)]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0]]
def s6d3:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 4:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zE 0 3 s6B s5B s5L (zN)
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,32,128,2048,32768] [1,2,4,64,256,512,1024,4096,8192,16384] s6C1 s6K1
  have l3:=lSF2 s6d3 0 [] (dH s6P 1 1 [0]) c (LN0 true s6T 2)
  exact lSr2 s6B l3

def s7T:=0xaabfcc0caabfcc0c
def s7R:=[0,1,2,3,4]
def s7E:=[(0,22,23),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:=[(1347440720,5,[1,3,4],false),(3435973836,5,[2,4,3,0],true),(2779096485,6,[0,1,4,3],false),(3233857728,3,[0,3,4],false),(251662080,3,[0,1,4],false),(5570645,3,[4,1,2],false),(4278190335,4,[0,3,1,2],false)]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[(3,3,1)]),(2,[(3,0,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(1,0,1)]),(3,[]),(1,[(2,0,2)]),(4,[]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(0,0,1)]),(5,[]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,1),(3,3,2)]),(0,[(0,1,2),(2,0,3)]),(6,[]),(0,[(1,1,2),(0,0,3)]),(0,[]),(1,[]),(0,[(0,0,2)])]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[2,3,10,11,14,15,16,17,18,19,20,21,23,25,27,29,31],[0,1,4,5,6,7,8,9,12,13,22,24,26,28,30])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,11,4,15,21,1,6,22,10,7,9,14,13,30,24,31],[12,43,44,53,32,33,34,36,37,41,2,26,27,29,35,38],[39,42,51,52,23,25,28,40,8,45,46,47,48,50,54,57],[19,3,5,49,55,18,56,58,62,63,67,16,17,20,59,60],[61,64,65,66,68,69,70,71,72,73]]
def s7d3:=mD WD WP 5 9 [8855384389]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 156 72 [0xddfd16ad7345ddfd2721b1f18fd1badd09fd1bbf18bbfd273dd039dd03f699fd12add039f3bddd7b1fb2dd0b1dd013fb35f38dd0135ddf9c0345f18dd0f029f1,0x8b4dd09f59dd139fd16bdd0b1dd0fd1bcb1f3b23f699de20b1f3bfd12a239fd12a20f029f3bfd12bd739f592bbf9dd70b1fd27401b1fd275b32f9cf0eb1f18fd,0x12b0b12f9c0f029b42f9c09f18fd276039fd277f182b1fd278f59bb2fd2790b1fd27a2bb]
def s7x4:=t16 s7d4
def s7d5:=mD WD WP 238 35 [0xfd27bdd01345ddfd16abbfd1baddbbdd013fd16c8fd1bbdd0138ddfd12cbbddd709ddd001b1d9ddbbddf0ebbf3bddbbf18dd09dd01f02b1dd0134b85dedd0134,0x5b4b3203f698fd12a2039f3b2d7b12d70f02b1de2d709fb22b120134fb35f38201345b42d001820134fd12d52013fd10145f3bd92138d9201f028f3b2f0e138f,0x182f0e09f3bfd12b019b3f3bf1820b1f182f9cb1b3f182034fd27c5f18203fd1bd45f1820f028f18b4209f5920139f592b1fd16b20b1201f024b85fd12e01345,0x2f10b3f9dbb2fd27db320fd1bc92f8701b1]
def s7x5:=t16 s7d5
def s7d6:=mD WD WP 49 71 [0xdd013452d70b12d001b1d92bb2f0ebbf3b2bbf18209201f02b120134b85de201345b4b3]
def s7x6:=t16 s7d6
def s7d7:=mD WD WP 6 6 [2102085]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 8:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zS 4 s7B s0B s0L (zS 2 s7B s1B s1L (zE 0 2 s7B s2B s2L (zS 6 s7B s3B s3L (zS 8 s7B s3B s3L (zS 0 s7B s4B s4L (zE 3 4 s7B s6B s6L (zN)))))))
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 24 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,16,32,64,128,256,512,4096,8192,4194304,16777216,67108864,268435456,1073741824] s7C1 s7K1
  have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
  have n3:1=s7d3.length:=by decide +kernel
  have l4:=lSF2 s7d4 1 s7x3 (dH s7P 5 8 [96449459]) c l3 n3
  have n4:35=s7d4.length:=by decide +kernel
  have l5:=lSF2 s7d5 35 s7x4 (dH s7P 229 73 [0xd6b32ca0d70c05c10cb2b30e1c2b22b40b9babbb20bfb4b2c300c0c100bcbd2c40c5bc690ccbdcdacdc2aa00abe8a1c618acd1b5b5b28b6b71ceb1002bfb1b4b,0xeb6ae01b72cfd00a1c688001b0b0b931ba0d12bb1f000d8102f013013b6b720d20ce0022b1c7c7013b618b0e1c3180081d28c8b80d31508d9501b7c8635e0bc3,0x310e01b81100150bd10cfdadbda3c4331d4005c5d5001991f0200d0663106e0cc1dc00311]) c l4 n4
  have n5:50=s7d5.length:=by decide +kernel
  have l6:=lSF2 s7d6 50 s7x5 (dH s7P 388 7 [0xb322cad7004c0c1cbc20e04b20042b42b92ba2bb24044c304040bcbdc4c50a010204010404404b20e01acc1bea1a1a72127277c62b61b710b00b0e1b41e0b00e,0x31ce223cf3d07b02112b033d10b5101b011be01001221d81d21b5b5b91b512217c711c810c90c9c9bab8b1100131132d67727b82c9d30d9b1dbb1b100b87100,0x131132bfb1e0bb7b1c6b1b17c7b8227b1d404101be88dcf030e01f041f05080401403404404c33818d38d483dd131de05055bcb653237f063f0723c8505053f0,0x805e03dd36101df319e0bd0909091f0919f0a2129190901df110161036f0b6600322f0c660e036f0d35196e0c4b7663311d50e1122f0e0e119150c510d110e01,232906965]) c l5 n5
  have n6:11=s7d6.length:=by decide +kernel
  have l7:=lSF2 s7d7 11 s7x6 (dH s7P 43 55 [0x4040e240404404b34ca0044c07c17cb7c274044b204040b4b9babb]) c l6 n6
  exact lSr2 s7B l7

def s8T:=0xbcbcbcbcbcbcbcbc
def s8R:=[0,1,2]
def s8E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0,1,2,3]]
def s8d1:=mD WD WP 6 14 [0xfd12f05fd16915]
def s8x1:=t16 s8d1
def s8d2:=mD WD WP 10 21 [0xf2a015f04b3f26b3f0db3]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 4:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s8C1 s8K1
  have l1:=lSF2 s8d1 0 [] (dH s8P 0 0 []) c (LN0 true s8T 0)
  have n1:2=s8d1.length:=by decide +kernel
  have l2:=lSF2 s8d2 2 s8x1 (dH s8P 2 2 [1]) c l1 n1
  have n2:4=s8d2.length:=by decide +kernel
  have l3:=lSF2 s8d3 4 s8x2 (dH s8P 4 4 [291]) c l2 n2
  exact lSr2 s8B l3

def s9T:=0xbebebebebebebebe
def s9R:=[0,1,2]
def s9E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,1,2,3]]
def s9d1:=mD WD WP 6 13 [0xf0dd45f04f135]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 15 23 [0x2d415f042bb20f135f0d205]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 4:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s9C1 s9K1
  have l1:=lSF2 s9d1 0 [] (dH s9P 0 0 []) c (LN0 true s9T 0)
  have n1:2=s9d1.length:=by decide +kernel
  have l2:=lSF2 s9d2 2 s9x1 (dH s9P 4 4 [272]) c l1 n1
  have n2:4=s9d2.length:=by decide +kernel
  have l3:=lSF2 s9d3 4 s9x2 (dH s9P 4 4 [291]) c l2 n2
  exact lSr2 s9B l3

def s10T:=0xaff8aff8aff8aff8
def s10R:=[0,1,2,3]
def s10E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(13107,4,[0,2,3],false),(50115,4,[0,1,3],false),(52428,4,[0,2,3],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(2,[(1,0,1)]),(0,[(3,0,1)]),(2,[(3,0,1)]),(0,[(0,0,2)]),(2,[(1,0,2)]),(0,[(3,0,2)]),(2,[(3,0,2)]),(2,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[3,2,5,17,12,13,14,15,16,18,19,20,21,0,1,4],[6,7,8,9,10,11,22,23,24]]
def s10d3:=mD WD WP 35 70 [0x201fd27e5fb4201520fd1be35fd27f20b120f3cb95fd1030135fd280b3f88b3fd16db3]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 52 79 [0xf2620135201f139f462019f0db3fb5b32013f195f3d20135f05b320f3cb12013b95f1820135cbb3]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 6:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 0 s10B s8B s8L (zE 1 2 s10B s8B s8L (zS 2 s10B s9B s9L (zN)))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 13 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,256,512,1024,2048,8192,32768] [1,2,4,4096,16384] s10C1 s10K1
  have l3:=lSF2 s10d3 0 [] (dH s10P 2 4 [45747]) c (LN0 true s10T 2)
  have n3:9=s10d3.length:=by decide +kernel
  have l4:=lSF2 s10d4 9 s10x3 (dH s10P 42 51 [0x1056b42121210b5b62078b7b8020220b9ba1032139a10b0b121]) c l3 n3
  have n4:12=s10d4.length:=by decide +kernel
  have l5:=lSF2 s10d5 12 s10x4 (dH s10P 26 34 [0xe140567839ab00041e00040e0b1bbbcbd]) c l4 n4
  exact lSr2 s10B l5

def s11T:=0xaaecffecaaecffec
def s11R:=[0,1,2,3,4]
def s11E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(84215045,3,[1,3,4],false),(1347440720,3,[1,3,4],false),(3435934515,6,[0,2,1,3],false)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,16,17,20,24,26,28,30])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,2,1]]
def s11d5:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 6:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 0 s11B s4B s4L (zS 4 s11B s4B s4L (zE 1 4 s11B s10B s10L (zN)))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 3 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824] s11C1 s11K1
  have l5:=lSF2 s11d5 0 [] (dH s11P 10 11 [966905634833]) c (LN0 true s11T 4)
  exact lSr2 s11B l5

def s12T:=0xe8e8e8e8e8e8e8e8
def s12R:=[0,1,2]
def s12E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:List (List Nat):=[]
def s12d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 4:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s12C1 s12K1
  have l3:=lSF2 s12d3 0 [] (dH s12P 0 0 []) c (LN0 true s12T 2)
  exact lSr2 s12B l3

def s13T:=0xeff8eff8eff8eff8
def s13R:=[0,1,2,3]
def s13E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:=[(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(61455,4,[0,1,2],false)]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[(0,0,1)]),(2,[]),(1,[(3,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(1,[(3,0,2)]),(0,[(3,0,2)])]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,14,15],[0,1,2,12])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,3,5,6,9,11,12,7,10,20,22,23,34,16,18,15],[31,37,45,13,14,17,24,25,26,32,36,40,42,44,46,67],[85,19,21,28,29,30,38,39,41,43,72,75,27,33,35,47],[52,53,59,60,61,62,68,69,70,78,79,80,86,87,93,94],[97,98,99,106,107,1,2,4,8,48,49,50,51,54,55,56],[57,58,63,64,65,66,71,73,74,76,77,81,82,83,84,88],[89,90,91,92,95,96,100,101,102,103,104,105,108,109,110,111]]
def s13d2:=mD WD WP 7 17 [0xfd1bf2b95fd1c00bb]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 176 69 [0xd4f13bd35d41f19c55fd2812015fd2822035f050f13b95f7423b1f18f742352fd130f13b1fd28321b1fd1c120b952fd284135f0d0f19b95f0d2fd13035f6121b,0x95cbf612152f751f1952fd285135f052f7515f5803b95f18f58035df2bdb95fd1030bd35fd1c201b1fd1c320b950fd286135c22c5b95c2fd103035f9e01b95cb,0xf9e015f8801c550fd287135dff88015fd1bf213520fd16eb95fd1c0013520fd1c4b95]
def s13x3:=t16 s13d3
def s13d4_0:=mD WD WP 332 32 [0xd41f13350d413f1952d41bd352d413c5520fd1c5135201fd1c69f1f2019fd288b320f89b12013fd1c75f9f20135fd1c8b3f0d01f139f05b320f13bd9c220f13,0x92fd1271b1f742019f7421f139f7421920f133b95f1820f1335201fd1c992013fd2895fd28a2013520fd1cab1fd1c120b12013fd28b52fd28c0135f0d013f195,0xf0d20bd35c2f0d209f0d203b95f18f0d2035f05013f195201f19c55df201f1952fb6139f6120135f61213f195f612135201f19b95cb201f19520fd28d135fd28,0xe20b120fd16fb1201fa09fd1312019f05201c55dff052015f05201b95cbf052015fd12901bd35f582019f5801bd9f58019c221bdb1dfb320bd3b95f1820bd352,0x1fd13292013f625f3e201352fd28fbb]
def s13d4_1:=mD WD WP 179 25 [0xfd1c3201352013fd290520fd291135c2213c55c2203b95f18c22035fd292013c55f9e20135f9e013c55f9e0135df213c55201c5b95cb201c5520fd293135fd1c,0xb20b12fb7bb201f2192fd170019df201b95cbdf2015201fd16e35201fd1c4920f3c1b9520f3c3920f3c9f2920135f14b32fd103bbb320fd130bb2bb20f3cbb20,0x13b952f880135b320f75bb2bb]
def s13d4:=(s13d4_0++s13d4_1)
def s13x4:=t16 s13d4
def s13d5:=mD WD WP 68 89 [0x20d4135201f139f0d20192013f195f0520135201bd9c220192013c55df2013520f3cb12013b95f1820135cbb3]
def s13x5:=t16 s13d5
def s13d6:=mD WD WP 5 5 [131381]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 7:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zS 0 s13B s8B s8L (zS 0 s13B s8B s8L (zE 2 3 s13B s12B s12L (zN)))
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 11 15 12 4 16 18764998447377 0xffffffffffff [8,16,32,64,128,256,512,1024,2048,8192,16384,32768] [1,2,4,4096] s13C1 s13K1
  have l2:=lSF2 s13d2 0 [] (dH s13P 0 0 []) c (LN0 true s13T 1)
  have n2:2=s13d2.length:=by decide +kernel
  have l3:=lSF2 s13d3 2 s13x2 (dH s13P 8 12 [0xf0af0b5566]) c l2 n2
  have n3:36=s13d3.length:=by decide +kernel
  have l4_0:=lSF2 s13d4_0 36 s13x3 (dH s13P 128 32 [0x511611500600f0c102b8373f0d102b94840324b45071371b2bab4b2200b3ba021c62392c71023a30039a0b0046081481bbbcabb200bdbc02242d11040049b40c,0x8370c9ca0728b5c9b521be1ca120d227]) c l3 n3
  have l4_1:=lSF2 s13d4_1 36 s13x3 (dH s13P 68 100 [0xb1d302127bfb1bf1b6480cbcc08cbbf21c01cc1228cd021b1b51c11cec20b7c322c29c3b122beb622b3b02e1c0c122bdc822]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:101=s13d4.length:=by decide +kernel
  have l5:=lSF2 s13d5 101 s13x4 (dH s13P 310 26 [0xe11015060e0b81b91b4b2bab3c69c7a50e1b00b00bbbcbd1d11b21c8c9ca00b5bed2b1d32b001bfb3100b6cb2cc030b000c00cdc1cec2600c00e0b70b7c3d41,0xf0e191f0ff10f11d5d6f12b12f1300b701f14a1b6f152f160e04bb00b700d7d8d9dab81bccd0f170b20f18f19f1a1e0c41c41db11dcddf1bcff1c20f1db30c41,0xe0d0f1e2f1f17bdc11c411de1dff00b91c3d70f20090f21f22f231de1e0c51c5f01f02f24cf2f25110f26a0c51d0f272f281e08d4d8db11c511f03f040f290b6,0x1f2a1d02e1f05f06f0722b5ced5d90b10f2bdcdff01f031cf1f2cf05f06f072e302f2df2e220012f2ff3022112f082f09bec2ddf002e102f31f32220012f33f3,0x422112f092f08d6daf02f042e1]) c l4 n4
  have n5:13=s13d5.length:=by decide +kernel
  have l6:=lSF2 s13d6 13 s13x5 (dH s13P 24 33 [0x501060b80b90b41b21ba1b31c69c7ab0]) c l5 n5
  exact lSr2 s13B l6

def s14T:=0xeaecffeceaecffec
def s14R:=[0,1,2,3,4]
def s14E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(3435934515,7,[0,2,1,3],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,30,31],[0,1,4,16,17,20,24,26,28])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0]]
def s14d6:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 7:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zE 1 4 s14B s13B s13L (zN)
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,16,65536,131072,1048576,16777216,67108864,268435456] s14C1 s14K1
  have l6:=lSF2 s14d6 0 [] (dH s14P 2 5 [61345]) c (LN0 true s14T 5)
  exact lSr2 s14B l6

def s15T:=0xeaeceaeceaeceaec
def s15R:=[0,1,2,3]
def s15E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(3855,3,[0,1,3],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0]]
def s15d4:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 5:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 0 s15B s3B s3L (zN)
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,2048,8192,16384,32768] [1,2,16,256,1024,4096] s15C1 s15K1
  have l4:=lSF2 s15d4 0 [] (dH s15P 2 2 [0]) c (LN0 true s15T 3)
  exact lSr2 s15B l4

def s16T:=0x8b808b808b808b8
def s16R:=[0,1,2,3]
def s16E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(43605,5,[0,1,2],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0]]
def s16d4:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 5:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zE 0 3 s16B s0B s0L (zN)
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,16,32,128,2048] [1,2,4,64,256,512,1024,4096,8192,16384,32768] s16C1 s16K1
  have l4:=lSF2 s16d4 0 [] (dH s16P 2 3 [225]) c (LN0 true s16T 3)
  exact lSr2 s16B l4

def s17T:=0xa8eca8eca8eca8ec
def s17R:=[0,1,2,3]
def s17E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:List SD:=[]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:List (List Nat):=[]
def s17d3:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 4:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zN
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s17C1 s17K1
  have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
  exact lSr2 s17B l3

def s18T:=0x606060606060606
def s18R:=[0,1,2]
def s18E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 13 [0xf13bd5f46f015]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 16 23 [0x1f135f4601521bd5f01215]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s18C1 s18K1
  have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
  have n1:2=s18d1.length:=by decide +kernel
  have l2:=lSF2 s18d2 2 s18x1 (dH s18P 4 4 [257]) c l1 n1
  have n2:4=s18d2.length:=by decide +kernel
  have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2 n2
  exact lSr2 s18B l3

def s19T:=0xead8ead8ead8ead8
def s19R:=[0,1,2,3]
def s19E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(61680,4,[0,3,1],true),(13107,4,[0,3,2],false),(61455,4,[0,1,2],false),(255,3,[1,2,0],false)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[]),(1,[]),(3,[])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[0,1,3,5,4,2,6,7]]
def s19d3:=mD WD WP 5 7 [258023733]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 17 23 [0xf0d20352013f195f3d20135]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 6:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zS 4 s19B s18B s18L (zS 0 s19B s5B s5L (zE 2 3 s19B s12B s12L (zS 0 s19B s3B s3L (zN))))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,64,128,512,2048,8192,16384,32768] [1,2,4,32,256,1024,4096] s19C1 s19K1
  have l3:=lSF2 s19d3 0 [] (dH s19P 0 0 []) c (LN0 true s19T 2)
  have n3:1=s19d3.length:=by decide +kernel
  have l4:=lSF2 s19d4 1 s19x3 (dH s19P 7 8 [1966853]) c l3 n3
  have n4:3=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 3 s19x4 (dH s19P 21 24 [0x12210e2346740e11221220e1]) c l4 n4
  exact lSr2 s19B l5

def s20T:=0xeac8eac8eac8eac8
def s20R:=[0,1,2,3]
def s20E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:List SD:=[]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:List (List Nat):=[]
def s20d3:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 4:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zN
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s20C1 s20K1
  have l3:=lSF2 s20d3 0 [] (dH s20P 0 0 []) c (LN0 true s20T 2)
  exact lSr2 s20B l3

def s21T:=0xeaecfbe0eaecfbe0
def s21R:=[0,1,2,3,4]
def s21E:=[(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,2,18)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(84215045,5,[1,4,3],false),(858993459,4,[0,3,2,4],false),(1426085120,3,[4,1,2],true),(3435934515,7,[0,2,1,3],false),(202116108,3,[0,4,3],false),(65535,5,[2,3,0,1],false),(4294901760,5,[0,1,2,3],false),(4042264335,6,[2,0,3,1],false),(16711935,4,[1,2,0,4],false),(21845,3,[2,3,1],false),(252641280,3,[0,1,3],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(2,0,2)]),(2,[]),(0,[(0,0,2)]),(0,[(0,0,2),(3,3,1)]),(3,[(1,0,2),(2,4,1)]),(3,[(1,0,2),(1,3,2)]),(4,[]),(0,[(0,0,2),(1,3,1)]),(5,[]),(0,[(0,2,1),(2,0,3)]),(0,[(1,2,1)]),(0,[(3,2,1)]),(0,[(3,0,2)]),(3,[(3,0,2),(1,3,2)]),(6,[]),(3,[(1,1,3),(3,0,4)]),(3,[(3,2,3),(1,4,1)]),(7,[(3,0,2)]),(3,[(1,1,3),(1,3,2)]),(3,[(3,1,3),(1,3,2)]),(8,[]),(0,[(1,0,1)]),(0,[(2,2,1)]),(3,[(1,0,2),(3,0,3)]),(3,[(1,0,2)]),(5,[(1,2,3)]),(3,[(2,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,2,1)]),(0,[(1,0,2)]),(3,[(3,0,2)]),(5,[(3,2,3)]),(0,[(3,0,1)]),(3,[(1,0,3)]),(9,[]),(3,[(3,0,2),(3,4,3)]),(3,[(1,2,3)]),(3,[(1,2,1)]),(3,[(2,2,3)]),(3,[(0,2,3)]),(3,[(1,1,3)]),(10,[]),(3,[(3,2,3)]),(3,[(3,1,3)]),(0,[(1,0,2),(2,3,1)]),(3,[(2,2,3),(1,4,0)]),(3,[(1,1,3),(0,2,4)]),(3,[(3,1,3),(1,4,2)]),(3,[(1,1,2),(3,3,4)]),(3,[(0,3,2),(1,0,4)]),(3,[(1,3,2),(3,1,4)]),(3,[(3,0,3)]),(3,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[5,6,7,8,9,11,12,13,14,15,18,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,10,16,17,20,24,26,28])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0,3,1,8,10,16,22,2,4,14,24,6,12,29,31,5],[44,13,26,23,55,32,57,56,58,7,37,33,59,15,67,68],[30,39,42,60,65,66,71,81,27,135,142,41,45,61,62,63],[69,73,74,76,78,79,130,146,157,178,179,250,9,64,70,72],[17,19,75,77,96,131,139,148,161,212,239,80,86,88,90,93],[95,98,34,101,35,104,106,109,111,112,114,116,117,119,127,129],[40,132,133,136,143,144,145,147,150,151,152,153,154,158,43,162],[168,169,170,171,172,176,180,181,182,183,185,187,188,198,204,208],[209,211,214,222,223,227,228,237,18,82,84,87,89,91,92,94],[97,99,100,103,105,107,36,110,113,115,118,120,121,122,123,125],[126,128,149,155,156,159,160,163,164,46,165,166,173,174,175,177],[184,186,189,190,191,193,196,197,199,200,201,202,203,205,206,207],[210,215,216,217,218,220,221,224,225,226,229,230,231,233,234,235],[236,238,241,244,245,248,249,251,252,11,20,21,83,85,102,108],[124,134,137,138,140,141,167,192,194,195,213,219,232,240,242,243],[246,247,54,253,254,263,264,265,266,268,274,278,285,25,28,38],[47,48,49,50,51,52,53,255,256,257,258]]
def s21d4:=mD WD WP 142 33 [0xd4fd133345f1ff270b1f1ff382035f1f203fd1cc5f1ffd1cd2035f1f203fd2945f1f20fd29535f1ffd1ce0345fd2960fd133b1f04f9df0e135fd12cf270145f,0x290f2139f38f290135fd1cffb82015fd1d0b3fd1cffb82135fd1d0b3f270f21345fd134f29019fd2970139fd1d1f290135f29fd298bbf290fd1d23450fb93b99,0xfd2990fb9392f87fd135135fd29a20345]
def s21x4:=t16 s21d4
def s21d5_0:=mD WD WP 324 97 [0xfd1060d41345f27b3f270b1f05f0ed4bbf1ff050d49f050f89d418f9ff050b1f3820d4135f1f2d00345d9f1f2b1d9f1f2d49f1f2f0e09f1f2f0ed49de2f0ed41,0x35f1f20f89345f9ff1f209f1f20fd1d39fd1d4f1f209fd29bb3fd29cb3fd29db3fd29eb3f1f20f029f1f2034b85def1f20345b4b320d413fd1cc5fd1cd20d413,0x520f8914b85fd29f20345def9f201920fd1d238f592d41b1fd2a020b1fd12e0d4b120fd2a1b120fd2a2b1fd1d50d4b120fd2a3b1201f02fd1718f0420fd13338,0xb3b42fd106019f76f0420135f0420f21345def042f0e1352013fd2a4452fd2a50138bef042b1fd2a620b1f04f9dbbf042fd135b1fd2a720b1f61f05bbf382013,0xf19520f213f1945fd1342019fd2a820138fd172013f1982013fd2a98f050fd1d6138201fd1d7c58f270134fa1520f21b1]
def s21d5_1:=mD WD WP 359 111 [0xfd1d8df201452f87013fa152d001fd16c45d9fd12c201820fd2aa138fd2ab20b1fd2acb3ddf27bbfd2ad2bbddfb7bbdd20f219f3ef01209f38201bd35f2701bd,0x345fd1c201920f21b1fd2ae201b1201f8a9201fd2af920f16bd9201fd1369fd1ce01920f213b99f01f290b1f012fd137b1f01f142b1f0120b94b85def0120b94,0x5f01203fd1d98f0120fd1da3820f7713fb35f3820f77135201f6a3fb35f38201f6a35f382013c55f382013b95fb8201345f762d00135fb820145fb82139f29d0,0xbbfd2b02bbf5a2d0b1fd2b120b1f76201b95f76cb20135f76cb20152013fd2b2452fd17313c58fd2b320138f2701fd1389f270134fd12d5f27013fd10145f27,0x1fd2b438f270134fd2b55fd2b6f2701345dfb3f270134c05cbf2701345f270134c85b6f2701345f2701f029def27019fd1db0134fd12d5]
def s21d5_2:=mD WD WP 361 121 [0x20fd13834c85d920f213452013fd2b782fb70f213820f2134fd1dc520fd174f2134520f2134c85b620f2134520f21fd2b892f0e0f21920f2134fd2b95fd2ba20,0xf2134520f2134b85b420f213452fd1700fd1749dff29019dff2901b9820fd2bb138cb20fd1759de201fd17535cb201fd1dd45fd2bc201382fd2bdbb201fd2be9,0xfd134201b98f29f0e0138fd2bf2bbf142f0eb1de2f0e01b9520fd2c01345decb2f0e0152f9df0e0135b4fd1722b1f290134c05f03203b9452013fba82fa2134c,0x5201fd2c1345b6201fd1de35201f163c052013fd2c2452013fd2c38201fd13938f29fd137019f14f29bbdef2901b98f29013f2b8f4bf290138fd2c4b3fd2c5b,0x3fd2c6b3fd2c7b3f2901f029def29019fd1d12013b952fa203b945cb0fb9138b32fd2c80bb201fd2c99d3201f0235fd2ca20182fd2cb01345fd2cc2bb]
def s21d5_3:=mD WD WP 30 49 [0xb420fd135135de2f8709de201f16820fd2cd1345201fd2ce9]
def s21d5:=((s21d5_0++s21d5_1)++(s21d5_2++s21d5_3))
def s21x5:=t16 s21d5
def s21d6_0:=mD WD WP 342 30 [0xf040d41345f05b32d0b32d413c57d920d4138d92b12f0e0bb2f0eb1f1f20d49f1f20920f89d41b120f8992013fd1c78f9f20d4138f9f209fd1c8b320fd1d3d4b,0x1fd1d420b120d41f02820d4134b85de20d41345b4b3fbb209f042013fd1718b3fd1df20138f042fd106bbb3f0420134fd2cf5f042fd2d001345f042013c57f04,0x2b1d9f042138dff0420b1f042f0e9f0420134c05f04201f02345f0420134b85def04201345b4b3f05013f1972d0b3df2bb2fb6bb2fb60137f612013f198f6120,0x1372f0e013f1982013f194c05201f023f1945de20192013fd2d18fd2d22013820fd16f137fbc20b1f052f0ebbf0520134c052d00134fa152013c58d920138dfb,0x32f0e0137fd2d3201345b42013fa15]
def s21d6_1:=mD WD WP 358 11 [0x201fd1d7345fd1d82019fd16ab32013fd16c8fd12c20138dd2d0bbdd2013c57d9dd20137dfb3dd2013b85f0120bd3452d001b1d92bb2f0ebb201fd1329201fd1,0x3282013f628f3e201bd38f3e2018fd1e0b3201d1bd9f392019201bdf028201bd34b85de201bd345b4b3fd17620182013fd2d48fd2d520138201fd1779f01203b,0x98f01201f0238f0120134b85def01201345b4b32d00f7792bbd92d0b1d920b12d001f6a92bbdf2d0018df201382d00134fb352d00137f382d001345f382d0013,0x5f382b12d0013c5452d00182d01392d00134c052d0013b9452d00134c85b62d0013452d00134b85b42d001345f9e2b1d9201c58df21392f0e0bb201c5b97cb20,1358699372568]
def s21d6_2:=mD WD WP 387 50 [0xfd1cb2013452013c54c85b62013c545201f029de20192013fd1e182013fd1e1c55f762013c545f762013c55f7620135d9f27013452b3b3d9fd1dbb32d0bbd920,0x1fd1389b32013c58d920134fd12d5d92013fd10145d9df20137d9df2017d9df2138d920134c05d9cb201345d920134c85d9b6201345d9201f028ded92018df2f,0xb7b1b3df20f219201b120b1df2fd1700b1df20134fd1dc5df20fd1741345df2f0e09df2013b97df2018cbdf2018df20134c85b6df201345df20134b85b4df201,0x34520fd1d69201fd17592013fd1dd8fd134201382f0e013b98cb2f0e0137de2f0e0135fd1722013452013b94c05cb20138b620137f03201345b42013c05201fd,0x1de345d52019f29013b98f2901382fd137013b992fd1370137]
def s21d6_3:=mD WD WP 228 86 [0xf142013b945f1420137cb203b98201f02b1201b94b85de2013b945de20182013f2b9f4b20138cb20f75137b3cb2fa20b1b3cb20134fd2d65cb201fd2d7345cb2,0x134b85cb2018decb20145b4cb20138f5abb201f023c85201fd2d8345f3320192fd173bb2013f2c820fd2d9138deb6201352013fd2da45f59201382013fd1d98,0x201f023b85fd12e201345beb3d3b32f9dbb20fd135b1201fd1da9deb4201352fd1d5013452f87bb201f169]
def s21d6:=((s21d6_0++s21d6_1)++(s21d6_2++s21d6_3))
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 122 28 [0x20d41345f0420b12013f198f052013820134fa15dd201345201bd9f0120192d0bb2013c58d920138dfb32f0ebb20134c052013b945cb2013820134c85b620134,0x5201f02920134b85de201345b4b3]
def s21x7:=t16 s21d7
def s21d8:=mD WD WP 6 6 [2102085]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 9:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 0 s21B s0B s0L (zS 0 s21B s17B s17L (zS 8 s21B s4B s4L (zE 1 4 s21B s13B s13L (zS 2 s21B s3B s3L (zS 0 s21B s15B s15L (zS 16 s21B s15B s15L (zE 2 4 s21B s19B s19L (zS 0 s21B s20B s20L (zS 0 s21B s3B s3L (zS 16 s21B s3B s3L (zN)))))))))))
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 56 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [32,64,128,256,512,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,8,16,1024,65536,131072,1048576,16777216,67108864,268435456] s21C1 s21K1
  have l4:=lSF2 s21d4 0 [] (dH s21P 2 2 [0]) c (LN0 true s21T 3)
  have n4:27=s21d4.length:=by decide +kernel
  have l5_0:=lSF2 s21d5_0 27 s21x4 (dH s21P 61 97 [0xbc27bb10bb8b4bdb0bdbb00be0c1c8bb007d2d3d400b03b0f01c1b4c84f9e2b1f012b60b4bcbc99f0299c9c23c903252]) c l4 n4
  have l5_1:=lSF2 s21d5_1 27 s21x4 (dH s21P 50 74 [0xb44ca1210021ca329c3c3083b034b0b4c445b05d5f03cbf04f05c42521e13e01e2411cad67]) c l4 n4
  have l5_2:=lSF2 s21d5_2 27 s21x4 (dH s21P 58 100 [0x2d69f4d3b03f4d3c30e12f06f06d71d7f9ffa0f06c963b8020f0120f070f05d8c3009f05f08d900ab4d8da06da727f10da72]) c l4 n4
  have l5_3:=lSF2 s21d5_3 27 s21x4 (dH s21P 7 13 [0xccb0b0cc10f4e]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:197=s21d5.length:=by decide +kernel
  have l6_0:=lSF2 s21d6_0 197 s21x5 (dH s21P 860 120 [0xe42bc0e13223032112211bbbd0e511c1fc20e0c80d21d310e0277b7d48f021331e001013e01e0010011313711b7b711bb08217c90170018771e0cd227e017ca,0x112fc33b0b2c33b00022b2e0c1b7cdcdc5b2cd11b0b0b2c4355b0cdd5030e53030c8003cac4b0f033cb3f043d6b00e5d73f073d83f0830e9f023c93c33b0b0d9,0xdaf10cc02d20737f4efa18f033308028820802103113088033465e0644f4f61e131130101031fa27114411551bb0708d317cb13017bd270200207701e05147e0,0x1131f113911033f50330038b05341133b70b05b2f043b00b743c5d63e0f12cdb3d943f51b0450f13beb73b1daf4f15bef521133b7533f53d5af106f1145f1401,0xe031f54cdb6cc542822082029225522442212e092101101012201031ba010ba22f151415127bd220720212524bc12210f09020903bc9e0011390e069f5599002,0x245542121996f1622420c25220c22932c0f5631e091001ba1ba221c0c01120e02022072212f17272e01e0f5702b70202025220202b2e02122c2f17f18f192c22,0xfa324f156c02f1754212f58c22f1a2f5952f1b0f5a2f182fa412211f1654f170e21f1c0e39f5bf5cf1d08312080282e0082020032524122f1c11093011033030,0x2b0534399f1c11331f1e212f5d450f1ff5e131ab351141e1010131e0013001201441155113027bd2202207200120252472e11216245f200c11654613154252b,0xff21145bf151f5f011252bff22054353bf6f6000b7b244b0b0b24114535b03bf504b003303303116b030e0323f193e05335bf001f61b61e15145bf11]) c l5 n5
  have l6_1:=lSF2 s21d6_1 197 s21x5 (dH s21P 840 36 [0x404b362323f216bf50b3065b355450e01e0551011023120b6101e00041e0f60150520220c52021260320c5224110101f62121231b1010b11141014005502332,0xa60440114400a66f634fc4a6a4411442fa542f62654411f64452f6524f2301e0f63b0f6634f240db05441c6be114100c011b11b1110e83f0a7f25f26f2708c5,0x7330808202033080288334554110101011fa63e013171144115518f0a130770200207201e05147e0f0a137709303e1ce38b053453b043343f28b045fa71133f2,0x5533fa845f0b0131fa908202e08232255224422681101012201031301032214411551027faa22002e0721252472e00903010322033ce03e06332235340e16336,0x633cfce0e5f2933f2a33f2b00dcf2c232345f0c0542123dc233232f67045f2c2312542210f2df2e2e18e062020110880800345542e1021122122027bd2200220,0x72021252472e112203f2ff308808082e00203322868003455432032332232e0093011033ce330022b053421213322d042f2df012e1f2f2f01262d04262252d02,0xd0252f2eb42e1f302b4262622b444b42442b444b44e12d4b42b4e2f5cb462f262b42f3126b4f68b46f69c6f3123c7dd223223f322e03e0113161f6a66221154d,0x8f6b0633f33f6854252f0d2f342b5425454f6cb75411013001ba00120415131131e0ba2e1322101221e23e01310131e1d1451e53e012121010131100201e0b5,0xf6d731f6ef6f2211733ba3ba33003e0b5f70]) c l5 n5
  have l6_2:=lSF2 s21d6_2 197 s21x5 (dH s21P 1028 16 [0x3ba0033011012043533ba11331145fab1513f35411b545f3645b74551d11e431e03113311311d1154d111d1141e331e0311331131e0551533535535115131f5,0x61fc5131e13e1dd11331f6d1f6ff702702e0f3727212f382f3912e112e0bb727e21717f5f7f2320020770017015142bb727f711771e1f721f732f2727212f3a2,0xf742fc6717de7df7f3bf3c1f3d127bd220720212f3e2bf72772e010802e0082023225522442122f37722037707072e0020332217f75701704554110101212131,0x1301032214411551f38f3e224f39bf522f69f3a9f3f72123f322e132123316f6a1e36622f74b822c73de03df0f75054252f762b524f3b054d02f3cb3b711f36f,0x3da113301f4093e1969f24013009909002455411993f40393e10363f413f773e063e09930903e20103e1cf363f783f7930023534933f573fac939f1d969f229d,0xb3e163f3f3f7a3f4d33cf363fad3fae6f7b6f7c093033ce3e083b53f423e46f41b5be345f77f42b03c6f7ab2b03cf089f7d1693110330038b53939f7e3322360,0x302023626393e00330b53f7803e053f7fd13b0b543f79033f7bb1be5b7f6cf7cb6452e1b2e0f204420200b2b206116400b0b2e10b20b2b242e00203322b2f804,0x46116400b04f811e10101e02e0123c6be1f43010f8222141e04411410f836021320f846022b0144f1e622f44644b2f451f44212f852f46f0e452faf62f800f43,0x6f47f86554c63344d5f1845f81411f0ef473303b000b8b80611605203e1f1fb855c05c2c25b85f87b8f880f89b51354fb01313f8a54633f8bb5332243b54433b,0x83300f48303b8003b0033611303203b833f8935322f4944545c75f8744650f8c06232b033c750f8d065f483345e02615e06011023120f8e101e05241315010e3,0xf291f7ef4a11f4b0e0101001f8ff901f911fb11f9210e5f931f9410e1f6b11f7df45f88f05f050e5f951f4c18f4a06033f33f96f2a1120802e00820220e02322,0x55224482212e0fc7]) c l5 n5
  have l6_3:=lSF2 s21d6_3 197 s21x5 (dH s21P 810 12 [0xcf03029f4bf2b1e0093011033ce3303002b05343e111f463006f0f0e51160016b3f95aa1e7b1dcb5f9f13b110101141101001a1b3af4c61e1aa3300b5b311ae0,0xf8faf2cf0eb566aa4114b3f900a1511a04af911e06323303ba030ba3e1633fc801300120435b0326f0ffb20306072f97020272e007200212200252472e16f8a2,0xf0f76546b10b146b106b6161144b6b5b1e1b5fa033006640e04a63306606b16a4664f47b5af06b1b160f19303303b003116b00023f1933f34335b3433c75004e,0x54b6110b30623230404b36554001550110231204101e10e014115fc91b61e050c502c5422052021260232200c52f352e144b50101e02123b541b1010b11e041,0xe00011400a0623230550440140a64454a533004e0b5454141af06664e123234fca0b30b3b3450501140010fb320220fb42021252324f1222f9e2624b3b30b30b,0x3b3f0c2323664e150504e0001e0c6bec711f984141f991e1213201b1001100150f1311b111511b10fb5301103303112b05323f1a331135330b1b102332110110,0xb150b1b15fcb115b1f985e0af1baa665523320aa040040150f865aa5a113f5a030fb63e163e0bebe0330412b0321355b03e15f9aaa0a0aaf672323556655400,0x4015051f9911f9a5411f9bf001e3611f1411b61e0423120b610011010040f9c02f614220f9d202123223224412e144f9b110b60b6b64f0bb62323f4941e14401,17867145801732]) c l5 n5
  have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3))
  have n6:233=s21d6.length:=by decide +kernel
  have l7:=lSF2 s21d7 233 s21x6 (dH s21P 1205 101 [0xe3bc00bc0e8bb0eabd3c1c8d23d3d43b73b70e4f020c900cac33c4d5f033cbf04435d65340e5d7f07d8f080bc0e92d9daf102ccf4efa124f4f525fa240e0bc0,0xef302f11f502f12f512f13f522c0c00e5f53f14f54f150ebf0900f090e5f5511f16f56f571c41ccf18fa3f58f1af5bf5b0ef30f591f1b1f5a415fa45140f0906,0xd91f1c6cb1f5c0e86415651400bb0e9f090e86116f1df1efb7fb70e761610ef0040040e1f5df1ff5ef204f215e045b95e2f5f0ef0045e04f225f605e2f610e14,0x4e0b94e0f620e54e0f634e0fa50ef0040e4f64f65f23f664e1c040e744f244e00efc0db0e2f0a3f263f273f25300db0e5fa6ce3f28fa7fa83f0bfa9435faa53,0x4cff29f2af2b0e9db02dc3f2c2f0c3f67243525340ef50db0e02323232300f2d0e4f2ef2ff30f3120f68f69802d92bd828e2f55868f5d8f642ddf3220f6af6b2,0xdc806f0df3424f6cf6d5b925f6ff704fab2f0a28f35f36f372dd6f0d2f382c78f39868f718f726f736f3a13c11f11f501ba131e201c4101f741f1f1f653e1f35,0xf36f371de3df3f34dff3b3c6331f3c1f3df3e301f28103f753f3f3f761f32def401f411f77f784b915f79fac5f7a14201fadfaef7b2cc7f7c002ddf4220f7df7,0xe2f0c701def7f24f80525f8142c8d272f127e21717f5e7f232f26272dd1def43f82f832f842d0717f447f457f85f461f0e130faff473cb903dff7f303f86f87f,0x883f0b3f89006f0df4234fb0535f8a4933f5139939f16969f209f663e16f0d3dff43f82f83f8b3d133f48f4936f8c3f8d3f8e6f4a6f4b204f8f40242d3d4b22f,0x13b2e2f58b2f1d44f214e0245204f902440244f91244fb14e02f272b22f3b2f8b4b9424e0b2f92b2f934e5f944b833f523b8b83b8f1ab8f1e45545035305f953,0xe1f383f8434b9455343443f4c3f9635534f0f3035303fb245e04f975fb335355fb45e00ef80f98f990e5f2d0f391f3c1f48f49fb5fb61f281f0cf9af9bf92f4c,0xf33f330e3f0000f000e4f9c1f9dfb8fb91fcc415fcd5140e56dcfcefcf6f0bfd103fd1040f000e164fd105565fd10640ef406f3df3ef446f8cf93f96f6ef6e0e,0xf000e46fbafbb6fbcfbd0efc0f71f3ff45f8d45e04f255b95e2fd10b0e740044fbe5e045fd10d5e2fd10e0e84e0b94e0fd10f0404e0fd1104e0fd1110ef70f7,0x2f76f85f8e44f0f4e00e440e04e1fbf4b3d7b3f53b3e1404fd11340446f59b364e1b3cff2eb34e0b94fd114446f40f4664e1c74404fd11540446f9cb3644fbe4,0xe254e1fc04e21f071f141b11b11e25514f241015101fd117b1f29f2fb1f7311f4a45e04c65b915155fd118b11f9d1fbafbb45b14b1015105fd1194fc04551414,0x45e105fd11a5e005e0fd11b5e0b9505fd11c5e004e05e0ad8af54ae16f1ba64554af2af30a6f41f0e64f945e046fb8fb9a6fbc45e04fbf44554fc14101fd11e1,0x410144b9144fd11f104fd12014401454e01f081f151b61b61e24f22144b6f2bf31b6f3a11f4b44f974e0b611fbd4e3144fc14]) c l6 n6
  have n7:22=s21d7.length:=by decide +kernel
  have l8:=lSF2 s21d8 22 s21x7 (dH s21P 37 67 [0xbc0bb0e2bd0c10c80d20d3d40f02c9cac3c4d5b9b90f030cb0f040d6d7f07d8f08]) c l7 n7
  exact lSr2 s21B l8

def s22T:=0x8ff08ff08ff08ff0
def s22R:=[0,1,2,3]
def s22E:=[(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(43690,4,[1,2,3],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0]]
def s22d4:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 5:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 1 s22B s8B s8L (zN)
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [16,32,64,128,256,512,1024,2048,32768] [1,2,4,8,4096,8192,16384] s22C1 s22K1
  have l4:=lSF2 s22d4 0 [] (dH s22P 2 3 [234]) c (LN0 true s22T 3)
  exact lSr2 s22B l4

def s23T:=0x6a6a6a6a6a6a6a6a
def s23R:=[0,1,2]
def s23E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:List SD:=[]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[0,1,2,3,4]]
def s23d1:=mD WD WP 3 4 [11637]
def s23x1:=t16 s23d1
def s23d2:=mD WD WP 19 25 [0x2d7052d7152d75f01205c2215]
def s23x2:=t16 s23d2
def s23d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 4:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zN
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s23C1 s23K1
  have l1:=lSF2 s23d1 0 [] (dH s23P 0 0 []) c (LN0 true s23T 0)
  have n1:1=s23d1.length:=by decide +kernel
  have l2:=lSF2 s23d2 1 s23x1 (dH s23P 2 2 [0]) c l1 n1
  have n2:5=s23d2.length:=by decide +kernel
  have l3:=lSF2 s23d3 5 s23x2 (dH s23P 5 5 [4660]) c l2 n2
  exact lSr2 s23B l3

def s24T:=0x2c2c2c2c2c2c2c2c
def s24R:=[0,1,2]
def s24E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:List SD:=[]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0,1,2,3]]
def s24d1:=mD WD WP 6 14 [0xfd1c55fd1ca15]
def s24x1:=t16 s24d1
def s24d2:=mD WD WP 11 21 [0xd415f520bbf26b3f0db3]
def s24x2:=t16 s24d2
def s24d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 4:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zN
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s24C1 s24K1
  have l1:=lSF2 s24d1 0 [] (dH s24P 0 0 []) c (LN0 true s24T 0)
  have n1:2=s24d1.length:=by decide +kernel
  have l2:=lSF2 s24d2 2 s24x1 (dH s24P 2 2 [1]) c l1 n1
  have n2:4=s24d2.length:=by decide +kernel
  have l3:=lSF2 s24d3 4 s24x2 (dH s24P 4 4 [291]) c l2 n2
  exact lSr2 s24B l3

def s25T:=0x87a287a287a287a2
def s25R:=[0,1,2,3]
def s25E:=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(65280,4,[2,0,1],true),(43690,4,[3,1,2],true),(52428,4,[0,2,3],false),(13107,3,[0,3,2],false),(3855,3,[3,0,1],false),(42405,4,[1,0,3],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(2,[(3,0,2)]),(1,[(3,1,0)]),(3,[]),(0,[(2,1,2)]),(1,[(0,2,0)]),(2,[(3,1,2)]),(4,[]),(0,[]),(2,[]),(5,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[1,0,4,2,8,10,9,6,7,11,12,5,14,15,3,13],[20,21,22,16,17,18,19,23,25,28,29,31,35,38,39,24],[26,27,30,32,33,34,36,37,40,41,42,43]]
def s25d3:=mD WD WP 18 45 [0xfa321fd1785fa3f2afd2db15fd1e2f2a135f2afd16dbb]
def s25x3:=t16 s25d3
def s25d4:=mD WD WP 158 22 [0x201fd17835fa32019fa32015f2a21fd17835fd12ff2a219f2a21fd2dc5fa3f2a2135fa3f2a215f2a2f3c135cbf2a2b1f522f3cb1cbf522b1fb420b1cbf262092,0x1fd1e39201fd1e35f4620f3c35f46cb209201fd1be9cbfb52015fd1b920135fbdb3fbd2015cb2d7035fd2dd2019201fd1779f0120f3c9f01cb209fd2de20192,0x1f6a9fd1e22019fd16db3]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 36 65 [0xf2a20135f2a2b1f52b3f2620bbf46b3fb5b32d7bbf012bb2d0bb20f3cb1cb20b1]
def s25x5:=t16 s25d5
def s25d6:=mD WD WP 5 5 [131381]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 7:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 8 s25B s23B s23L (zS 1 s25B s24B s24L (zS 2 s25B s5B s5L (zS 0 s25B s4B s4L (zS 0 s25B s4B s4L (zE 0 2 s25B s8B s8L (zN))))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,32,128,256,512,1024,32768] [1,4,8,16,64,2048,4096,8192,16384] s25C1 s25K1
  have l3:=lSF2 s25d3 0 [] (dH s25P 1 1 [1]) c (LN0 true s25T 2)
  have n3:4=s25d3.length:=by decide +kernel
  have l4:=lSF2 s25d4 4 s25x3 (dH s25P 49 60 [0x1e231b3b3332a22b0b31eab433a20b110b217711002288210218027b1b2]) c l3 n3
  have n4:32=s25d4.length:=by decide +kernel
  have l5:=lSF2 s25d5 32 s25x4 (dH s25P 243 40 [0x30e02a24221612b4b10e035011252521150502b22b821b91babb0e21e10b511b605035353b0350e5b7b0b0bc40233200411c40e1404bd40233200991619c5c60,0x40e0bebf1123324c7940e21106c020c80252233221612c9ca34234c1200cb2233211cc25233425c2c320cd025112ce2433523113b5b740cf04be7723234c211,0x464114900d023321144b6bcbdbfc06c1c3884141]) c l4 n4
  have n5:11=s25d5.length:=by decide +kernel
  have l6:=lSF2 s25d6 11 s25x5 (dH s25P 26 36 [0xab405b10b20b80b9060ba5bb5b5665b666b7]) c l5 n5
  exact lSr2 s25B l6

def s26T:=0x80aadf8a80aadf8a
def s26R:=[0,1,2,3,4]
def s26E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(808464432,5,[0,4,3],false),(2863311530,5,[3,4,2,1],true),(202116108,3,[0,3,4],false),(2852170240,3,[4,2,1],true),(572662306,3,[3,2,4],true),(13107,3,[3,0,2],false),(2863289685,5,[1,2,0,3],false),(3435934515,7,[0,2,1,3],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(1,0,1)]),(1,[(0,0,1)]),(2,[]),(1,[(2,2,3)]),(0,[(2,0,2)]),(3,[]),(0,[(2,0,1),(1,3,2)]),(0,[(2,0,1),(3,3,2)]),(0,[(0,2,1),(2,0,3)]),(4,[]),(1,[]),(5,[]),(6,[]),(0,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,2,1)]),(0,[(3,1,2)]),(0,[(1,2,1)]),(7,[(2,0,2)]),(0,[(3,2,1)])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[1,3,7,8,9,10,11,12,14,15,17,19,21,23,31],[0,2,4,5,6,13,16,18,20,22,24,25,26,27,28,29,30])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0,6,2,3,12,11,18,5,22,23,27,28,29,13,24,25],[26,1,10,30,31,17,7,8,14,33,35,16,39,40,19,4],[9,32,34,15,36,37,38,41,42,20,43,21]]
def s26d4:=mD WD WP 33 87 [0xf52fd1791345fd13afb42b1fd13afd1e4bbf3dfd13af26b1f3dfb4f2609def3dbbfd1e5f26039f26fd179bb]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 124 92 [0xf5221f02345def52219fd13af2629fb4f2620b1f262034fd2df5fd1e4f2620345f3df26b1f2620f02b1def26209defb5201820134fd2e05def3d20145fd2e120,0x138defd1e620135201fd2e245201fd1e739201fd1e78fd17a201f0235fd17ade2018fd1e5201345fd179b320f539]
def s26x5:=t16 s26d5
def s26d6:=mD WD WP 42 69 [0xf5221345f2620b1fb5201b1f3db3fd1e6b3fd17ab3201f02920134b85de201345b4b3]
def s26x6:=t16 s26d6
def s26d7:=mD WD WP 6 6 [2102085]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 8:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 4 s26B s0B s0L (zS 1 s26B s16B s16L (zS 2 s26B s4B s4L (zS 9 s26B s4B s4L (zS 1 s26B s3B s3L (zS 0 s26B s4B s4L (zE 0 4 s26B s22B s22L (zE 1 4 s26B s25B s25L (zN))))))))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 22 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,128,256,512,1024,2048,4096,16384,32768,131072,524288,2097152,8388608,2147483648] [1,4,16,32,64,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824] s26C1 s26K1
  have l4:=lSF2 s26d4 0 [] (dH s26P 4 5 [46594]) c (LN0 true s26T 3)
  have n4:8=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 8 s26x4 (dH s26P 66 87 [0x280e4393b3c4b420309b5b60330b300227b41b51a2b022b1a22a1e1bbbb1e32e1bcbc122c5b08b113313311]) c l4 n4
  have n5:22=s26d5.length:=by decide +kernel
  have l6:=lSF2 s26d6 22 s26x5 (dH s26P 283 93 [0xe6313b73b73b7050e1121252520e581910e4b30313b43b53a0e1501251b0252520e5b11b8117033030032241b21e22112bdbd1b91103303003221c6147117b0,0x771221771be4503303003411c7225e125424c84bf4503303003b2b21c91b2cacb2b65e14225c0c0c1c248b1ba42cc2e04c14ba03034430304ba461e0441e5212,0xc3c303033030141e161b222cd03303003441169b86b9bebfc26e341141221013ce3100310e013cf1e041e34d01e04]) c l5 n5
  have n6:10=s26d6.length:=by decide +kernel
  have l7:=lSF2 s26d7 10 s26x6 (dH s26P 22 34 [0xe180090e1b35b45b55a50ef40b0b1b8b9]) c l6 n6
  exact lSr2 s26B l7

def s27T:=0x24e024e024e024e
def s27R:=[0,1,2,3]
def s27E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0,2,1,3]]
def s27d3:=mD WD WP 10 13 [0xf462035d92015]
def s27x3:=t16 s27d3
def s27d4:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 5:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 0 s27B s4B s4L (zS 0 s27B s4B s4L (zN))
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,64,512] [1,16,32,128,256,1024,2048,4096,8192,16384,32768] s27C1 s27K1
  have l3:=lSF2 s27d3 0 [] (dH s27P 0 0 []) c (LN0 true s27T 2)
  have n3:2=s27d3.length:=by decide +kernel
  have l4:=lSF2 s27d4 2 s27x3 (dH s27P 4 4 [291]) c l3 n3
  exact lSr2 s27B l4

def s28T:=634186281140426
def s28R:=[0,1,2,3,4]
def s28E:=[(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(3284386755,5,[0,1,3,4],false),(16711935,5,[0,1,2,4],false),(11141290,3,[4,2,1],true),(65535,5,[1,2,0,3],false),(52428,3,[2,0,3],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,3)]),(0,[]),(1,[(2,0,2)]),(2,[]),(3,[(2,2,3)]),(3,[(0,0,1)]),(4,[]),(1,[(2,1,3)]),(1,[]),(3,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[1,3,6,7,14,17],[0,2,4,5,8,9,10,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[2,3,4,6,11,8,10,9,1,12,13,14,0,7,5,15]]
def s28d3:=mD WD WP 10 22 [0xf3dfd12f045f3bf3df2a15]
def s28x3:=t16 s28d3
def s28d4:=mD WD WP 29 49 [0xfd12f20345f3df2a019f3bf2a2135f3df260145f3bf3d2015]
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 28 41 [0xf2a201345f26b3f46b3f3d20182d70139f3b20135]
def s28x5:=t16 s28d5
def s28d6:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 7:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zE 1 2 s28B s27B s27L (zS 0 s28B s1B s1L (zS 1 s28B s3B s3L (zS 0 s28B s16B s16L (zS 2 s28B s4B s4L (zN)))))
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 10 67108863 6 26 67108864 (oL [4503599694479361,17592186306560,1024]) (oL [0xfffffffffffffff,0xfffffffffffffff,68719476735]) [2,8,64,128,16384,131072] [1,4,16,32,256,512,1024,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s28C1 s28K1
  have l3:=lSF2 s28d3 0 [] (dH s28P 0 0 []) c (LN0 true s28T 2)
  have n3:2=s28d3.length:=by decide +kernel
  have l4:=lSF2 s28d4 2 s28x3 (dH s28P 6 7 [107262276]) c l3 n3
  have n4:5=s28d4.length:=by decide +kernel
  have l5:=lSF2 s28d5 5 s28x4 (dH s28P 26 33 [0x8649a0e041a1122b0b32293b2b03b13b2]) c l4 n4
  have n5:6=s28d5.length:=by decide +kernel
  have l6:=lSF2 s28d6 6 s28x5 (dH s28P 44 46 [0x613141910511a02171b038803502733b42055027720502]) c l5 n5
  exact lSr2 s28B l6

def s29T:=0x8282828282828282
def s29R:=[0,1,2]
def s29E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:List SD:=[]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,2,3]]
def s29d1:=mD WD WP 6 14 [0xf46f2a5f52f265]
def s29x1:=t16 s29d1
def s29d2:=mD WD WP 12 22 [0xf2a215f52b3f26205f46b3]
def s29x2:=t16 s29d2
def s29d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 4:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zN
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s29C1 s29K1
  have l1:=lSF2 s29d1 0 [] (dH s29P 0 0 []) c (LN0 true s29T 0)
  have n1:2=s29d1.length:=by decide +kernel
  have l2:=lSF2 s29d2 2 s29x1 (dH s29P 4 4 [272]) c l1 n1
  have n2:4=s29d2.length:=by decide +kernel
  have l3:=lSF2 s29d3 4 s29x2 (dH s29P 4 4 [291]) c l2 n2
  exact lSr2 s29B l3

def s30T:=0x1a1a1a1a1a1a1a1a
def s30R:=[0,1,2]
def s30E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:List SD:=[]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,1,2,3]]
def s30d1:=mD WD WP 6 14 [0x2fd1685fd12815]
def s30x1:=t16 s30d1
def s30d2:=mD WD WP 13 21 [0x2d415f042bb2d7bbc22bb]
def s30x2:=t16 s30d2
def s30d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 4:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zN
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s30C1 s30K1
  have l1:=lSF2 s30d1 0 [] (dH s30P 0 0 []) c (LN0 true s30T 0)
  have n1:2=s30d1.length:=by decide +kernel
  have l2:=lSF2 s30d2 2 s30x1 (dH s30P 2 2 [1]) c l1 n1
  have n2:4=s30d2.length:=by decide +kernel
  have l3:=lSF2 s30d3 4 s30x2 (dH s30P 4 4 [291]) c l2 n2
  exact lSr2 s30B l3

def s31T:=0xa8d8a8d8a8d8a8d8
def s31R:=[0,1,2,3]
def s31E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(255,3,[1,2,0],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,2,1)]),(1,[]),(2,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0,1,2,4,5,3,6]]
def s31d3:=mD WD WP 9 16 [0xf61213520fd2e3b1]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 17 23 [0xf5221352013f195f3d20135]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 6:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 0 s31B s29B s29L (zS 4 s31B s30B s30L (zS 0 s31B s3B s3L (zN)))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,64,128,2048,8192,32768] [1,2,4,32,256,512,1024,4096,16384] s31C1 s31K1
  have l3:=lSF2 s31d3 0 [] (dH s31P 0 0 []) c (LN0 true s31T 2)
  have n3:2=s31d3.length:=by decide +kernel
  have l4:=lSF2 s31d4 2 s31x3 (dH s31P 8 8 [1114900]) c l3 n3
  have n4:3=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 3 s31x4 (dH s31P 20 22 [0xe130211254650e5221221]) c l4 n4
  exact lSr2 s31B l5

def s32T:=0xeaaac8f8eaaac8f8
def s32R:=[0,1,2,3,4]
def s32E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,1,17)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(858993459,4,[0,4,2,3],false),(1347440720,3,[4,3,1],true),(4278255360,4,[0,1,2,4],false),(3342387,3,[0,2,4],false),(65535,4,[1,2,0,3],false),(4042322160,5,[3,4,1,0],true),(3435934515,6,[1,0,2,3],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[3,4,5,6,7,11,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,8,9,10,12,13,16,18,20,22,24,26,28])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[1,0,2,3,5,4,7,8,6]]
def s32d5:=mD WD WP 14 17 [0x20d4134520134fa15]
def s32x5:=t16 s32d5
def s32d6:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 7:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 0 s32B s6B s6L (zS 4 s32B s4B s4L (zS 8 s32B s20B s20L (zS 0 s32B s3B s3L (zS 0 s32B s17B s17L (zS 4 s32B s27B s27L (zE 1 4 s32B s31B s31L (zN)))))))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 7 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,16,32,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456] s32C1 s32K1
  have l5:=lSF2 s32d5 0 [] (dH s32P 0 0 []) c (LN0 true s32T 4)
  have n5:2=s32d5.length:=by decide +kernel
  have l6:=lSF2 s32d6 2 s32x5 (dH s32P 39 40 [0x16010e2203070510141213181534024050403232]) c l5 n5
  exact lSr2 s32B l6

def s33T:=0xeaffff88eaffff88
def s33R:=[0,1,2,3,4]
def s33E:=[(0,2,3),(1,1,3),(2,26,30),(3,0,8),(4,0,16)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(4042322160,7,[0,1,3,4],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,29,30,31],[0,1,2,4,5,6,24,26,28])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0]]
def s33d7:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 8:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 4 s33B s13B s13L (zN)
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [8,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,16,32,64,16777216,67108864,268435456] s33C1 s33K1
  have l7:=lSF2 s33d7 0 [] (dH s33P 2 5 [61409]) c (LN0 true s33T 6)
  exact lSr2 s33B l7

def s34T:=0x24a024a024a024a
def s34R:=[0,1,2,3]
def s34E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(52428,4,[0,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,3,1],false),(255,4,[1,0,2],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,1,2)]),(2,[]),(1,[(2,1,2)]),(3,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,1,5,7,6,2,3,4,8,9]]
def s34d3:=mD WD WP 9 18 [0xfd1692135f46f0d0b1]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 18 27 [0xf2620135201f139f462019f0db3]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 6:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 2 s34B s18B s18L (zE 0 3 s34B s0B s0L (zE 1 2 s34B s30B s30L (zS 0 s34B s24B s24L (zN))))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 6 4095 4 12 4096 68736258049 0xffffffffffff [2,8,64,512] [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768] s34C1 s34K1
  have l3:=lSF2 s34d3 0 [] (dH s34P 0 0 []) c (LN0 true s34T 2)
  have n3:2=s34d3.length:=by decide +kernel
  have l4:=lSF2 s34d4 2 s34x3 (dH s34P 10 10 [17538488115]) c l3 n3
  have n4:4=s34d4.length:=by decide +kernel
  have l5:=lSF2 s34d5 4 s34x4 (dH s34P 12 16 [0xe143891e10e72e1]) c l4 n4
  exact lSr2 s34B l5

def s35T:=0xe8ace8ace8ace8ac
def s35R:=[0,1,2,3]
def s35E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(52428,4,[2,3,0],true),(21845,4,[1,2,3],false),(255,3,[0,1,2],false),(65280,4,[0,1,2],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,0),(3,2,1)]),(1,[(2,0,1),(0,0,2)]),(0,[(1,2,0),(1,2,1)]),(1,[(3,2,0),(0,0,1)]),(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,2,1)]),(1,[(2,0,2)]),(1,[(0,0,2)]),(0,[(3,2,1)]),(0,[(3,2,0)]),(1,[(2,0,1)]),(0,[(1,2,0)]),(1,[(0,0,1)])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[2,3,5,7,11,13,14,15],[0,1,4,6,8,9,10,12])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[5,4,6,7,8,9,10,16,11,25,17,18,21,0,1,23],[24,28,12,13,19,20,22,26,27,30,31,32,33,47,14,15],[34,35,29,44,45,49,50,2,3,36,37,38,39,40,41,42],[43,46,48,51,52,53,54,55,56,57,58,59,60,61,62]]
def s35d3:=mD WD WP 94 68 [0xfbbf0d015f01fbb2b1d92fd127b10f771f135fd1e82d015f0dfbc0b1f0df050fa05f0df05fd13105f0df270150fd1281f195f012fb615fd1e92135fbc2d715fd,0x1e9f052b1f05fd17b0b1f012f77b1f012d0f6a5f01fb22d05fd17c0135fd17cd0015]
def s35x3:=t16 s35d3
def s35d4:=mD WD WP 217 128 [0xfd2e420135201fd1269fd2e520192fd168bbfbbf042015fbbbbfd1dff04b3f04f0d0135f01f042b1f0d01f1392fd1270192d001f135d92bbfd1e820135f0df05,0xbbf0df05015f0d2d0bbd9f0d2b12d701f195f012bb2fb6015fbc20135201fa09fd1312019f05fbc2015b3f05201fa05f05fd1312015f052d7b1f01f052b120fd,0x128135f012d7b12fd17b0b1f012d0b1f012d01520f77135201f6a9fb220192d00f77152bb2d001f6a5fb22d00152f27b1201fd16e35fd1ea20192f88bb2fa2bb]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 62 87 [0xf0420135201f139f0d2019201f195f0520135f0520152d70135f012bb2d0bb2d0015d92bb20f3c135cb20b1]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 5 5 [131381]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 7:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 2 s35B s18B s18L (zS 0 s35B s29B s29L (zS 0 s35B s3B s3L (zS 8 s35B s12B s12L (zN))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,128,2048,8192,16384,32768] [1,2,16,64,256,512,1024,4096] s35C1 s35K1
  have l3:=lSF2 s35d3 0 [] (dH s35P 8 16 [0xb2b3ccb2b2cdb3b3]) c (LN0 true s35T 2)
  have n3:20=s35d3.length:=by decide +kernel
  have l4:=lSF2 s35d4 20 s35x3 (dH s35P 158 74 [0x1023202450405678a08617b73ab813b0b9c3b013ba2e1337b1bbb4b2b21ba7b7b593bc4046224bc1002001bd0e022005e0b1b680bb320328c7b4b6c4be3ab891,0x1be12e111bfab3b3c0c10123c50121004400b96224bf6c60c012120c122585b55002100210]) c l3 n3
  have n4:47=s35d4.length:=by decide +kernel
  have l5:=lSF2 s35d5 47 s35x4 (dH s35P 281 122 [0x11317ab0b9ba0b12bb22031e03b4331b5113e093933c3c3bc1b01bdb633022093711c73302203b4393e2bebfb7b7c0c13e5232c54c642ce2e502011cf0d00d10,0x3be020220022002202e00b180d2d30d40d53e6bfc88c983d637c4c4c5c8c21e0022011c21e03d7b03c21e002201b5b8b8c6c9c21e1cacb110d8300220010d90,0xda1e0ca1e002102200dbdc60b11e16bd6c01210dd0de1e1cb122df2e01212e11e15b65c11e10f00302001f01102020020e1f0203011f03020020020020]) c l4 n4
  have n5:13=s35d5.length:=by decide +kernel
  have l6:=lSF2 s35d6 13 s35x5 (dH s35P 28 38 [0x31173a3b032b92bab1bb1b41b5912bc1bd22b6]) c l5 n5
  exact lSr2 s35B l6

def s36T:=0xaefcaefcaefcaefc
def s36R:=[0,1,2,3]
def s36E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0,2,3,1]]
def s36d3:=mD WD WP 9 13 [0xf05013521bdb1]
def s36x3:=t16 s36d3
def s36d4:=mD WD WP 5 5 [131381]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 5:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 0 s36B s4B s4L (zS 0 s36B s3B s3L (zN))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s36C1 s36K1
  have l3:=lSF2 s36d3 0 [] (dH s36P 0 0 []) c (LN0 true s36T 2)
  have n3:2=s36d3.length:=by decide +kernel
  have l4:=lSF2 s36d4 2 s36x3 (dH s36P 4 4 [291]) c l3 n3
  exact lSr2 s36B l4

def s37T:=0x9a9a9a9a9a9a9a9a
def s37R:=[0,1,2]
def s37E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:List SD:=[]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[0,1,2,3,4]]
def s37d1:=mD WD WP 3 4 [49701]
def s37x1:=t16 s37d1
def s37d2:=mD WD WP 19 24 [0x2d71520bd5c2205c2215c225]
def s37x2:=t16 s37d2
def s37d3:=mD WD WP 4 4 [8213]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 4:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zN
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s37C1 s37K1
  have l1:=lSF2 s37d1 0 [] (dH s37P 0 0 []) c (LN0 true s37T 0)
  have n1:1=s37d1.length:=by decide +kernel
  have l2:=lSF2 s37d2 1 s37x1 (dH s37P 2 2 [0]) c l1 n1
  have n2:5=s37d2.length:=by decide +kernel
  have l3:=lSF2 s37d3 5 s37x2 (dH s37P 5 5 [4660]) c l2 n2
  exact lSr2 s37B l3

def s38T:=0xebecebecebecebec
def s38R:=[0,1,2,3]
def s38E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(65280,4,[1,2,0],true),(13107,3,[0,3,2],false),(52275,4,[0,1,2],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,1,2)]),(2,[]),(2,[(1,2,0)]),(0,[(3,0,1)]),(1,[(1,1,2)]),(2,[(1,2,1)]),(3,[]),(4,[]),(2,[(2,1,2)]),(1,[]),(2,[(3,2,0)]),(0,[(3,0,2)])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[2,3,5,6,7,8,9,11,13,14,15],[0,1,4,10,12])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[0,2,1,7,10,4,13,8,14,15,17,16,18,5,6,19],[20,21,25,26,22,23,27,3,24,29,31,9,28,34,35,40],[41,47,50,11,30,32,33,12,36,37,38,39,42,43,44,45],[46,48,49,51,52,53,54,55,56,57,58]]
def s38d2:=mD WD WP 4 8 [3422264277]
def s38x2:=t16 s38d2
def s38d3:=mD WD WP 79 21 [0xd4f13bd350d4f13b95cb2d4bd5f1fcb205cb20fd1265cbf042bd5cb20fa05cbfd1290bd5cbf58bbcb2f75b1cb2fa2b1fd17c0135cb20f6a5cb20f215fd1762f7,0x515cbfd2e60b1cb0fb9b1]
def s38x3:=t16 s38d3
def s38d4:=mD WD WP 234 119 [0xd41f1335f050d4192d41bd9f012d419201fd1c69f1f201920f89b120d41b95cb20d415201fd126352fd106019f0421bd9f04201b95cbf04201520f13bd35f74,0x201920f13b95201fd1c935fd1eb201920fd16fb1201fa09dff052015cbb3fd12901bd35f582019f5801bd9f58019cb20bdb1cb20bd5201fd132352fd17b01920,0x1fd177920f7719201f6a9cb2d00152fb70135201f219cbdf20152f88013520f75b1cb2f88015fd1ebcb2b1fd176b3cb20f759fd1e0cb209cb2fa2b1]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 52 70 [0x20d4135f0420b1201f139f052019201bd9f0120192d0bbdf2bb201b95cb20135cb2015]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 5 5 [131381]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 7:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 0 s38B s8B s8L (zS 0 s38B s37B s37L (zS 8 s38B s18B s18L (zS 0 s38B s3B s3L (zE 1 3 s38B s12B s12L (zN)))))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 13 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,32,64,128,256,512,2048,8192,16384,32768] [1,2,16,1024,4096] s38C1 s38K1
  have l2:=lSF2 s38d2 0 [] (dH s38P 0 0 []) c (LN0 true s38T 1)
  have n2:1=s38d2.length:=by decide +kernel
  have l3:=lSF2 s38d3 1 s38x2 (dH s38P 6 6 [140838]) c l2 n2
  have n3:17=s38d3.length:=by decide +kernel
  have l4:=lSF2 s38d4 17 s38x3 (dH s38P 108 17 [0x6081bc6095b028290b05a252b15a02b1628b200b2b3b2b32b31b4020b4025b52b6553121b9ba119b12b522b6002bdb7007b70b800b820c070c0202b4b32b7bbb,0xbb910c12b8be210ba]) c l3 n3
  have n4:46=s38d4.length:=by decide +kernel
  have l5:=lSF2 s38d5 46 s38x4 (dH s38P 244 68 [0x2323e06448229b0bcbc0ab10b4117b5b634220b930311ba232355bd3c83b7b8640020e0bb03a3c1020b3be00c911bf113ca730cbbf022844cc21211c21c39bdb,0xb02cd4a2cecfd00030e130e0c4c5d11172d2320030311d3b03030e12d423110d53031e131c62d672110d770311c231e1c7b2b5b2b700be0e01e30e11e10012d8,0xbf23d97310e12212c3c40c611c70011002dadb2dcdddedf0102b62b80e120e0c50e0]) c l4 n4
  have n5:11=s38d5.length:=by decide +kernel
  have l6:=lSF2 s38d6 11 s38x5 (dH s38P 26 33 [0x46480940411b00ab10b411b501b60b9ba]) c l5 n5
  exact lSr2 s38B l6

def s39T:=0xeabfee0ceabfee0c
def s39R:=[0,1,2,3,4]
def s39E:=[(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(1431655765,7,[1,2,3,4],false),(3435973836,6,[2,4,3,0],true),(4042322160,6,[3,0,4,1],false),(3435934515,7,[0,1,3,2],false),(808464432,3,[0,4,3],false),(3435921408,4,[2,3,0],true),(252645135,5,[0,1,4,3],false),(65535,4,[3,1,0,2],false),(4278190335,6,[3,0,1,2],false),(5570645,3,[4,1,2],false),(4042260480,4,[1,3,0],true),(50529027,3,[0,4,3],false),(4042264335,7,[0,1,3,2],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,2),(3,3,4)]),(0,[(0,0,1)]),(2,[(1,3,0),(3,1,4)]),(3,[(0,1,3),(1,4,2),(3,0,5)]),(4,[]),(2,[(1,3,0)]),(5,[]),(1,[(1,0,2),(0,4,1)]),(3,[(0,1,3),(3,4,2),(3,5,1)]),(3,[(0,1,3),(3,4,1),(1,5,2)]),(2,[(3,0,2)]),(3,[(0,1,3),(3,2,1)]),(0,[(0,0,1),(1,4,2)]),(6,[]),(7,[]),(0,[(0,0,1),(3,4,2)]),(2,[(3,3,0)]),(0,[(0,0,1),(3,4,3)]),(8,[]),(9,[]),(2,[(3,3,2)]),(2,[(0,0,2)]),(1,[(1,0,2)]),(3,[(0,1,3),(1,4,2)]),(8,[(0,2,3)]),(1,[(3,0,2)]),(3,[(0,1,3),(3,4,2)]),(2,[]),(3,[(0,1,3),(3,4,1)]),(0,[(0,0,1),(0,2,3)]),(0,[(0,0,1),(3,2,3)]),(0,[(2,0,1),(0,2,3)]),(8,[(2,2,3)]),(0,[(2,0,1),(3,2,3)]),(0,[(0,0,2),(3,4,3)]),(0,[(2,0,2),(3,4,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(3,4,3)]),(1,[(0,0,2),(3,4,1)]),(3,[(0,3,2),(3,4,1)]),(10,[]),(11,[]),(0,[(2,1,2),(3,4,0)]),(1,[(2,0,2)]),(0,[(2,1,2),(3,4,3)]),(3,[(3,2,1)]),(0,[(0,2,3),(2,0,4)]),(0,[(1,2,3)]),(8,[(3,1,0)]),(0,[(3,2,3),(3,4,0)]),(1,[]),(3,[(0,1,3)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(12,[]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(3,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[2,3,9,10,11,13,14,15,16,17,18,19,20,21,23,25,27,29,30,31],[0,1,4,5,6,7,8,12,22,24,26,28])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[7,5,14,6,15,0,1,20,2,11,41,3,28,42,51,19],[22,13,32,48,25,55,64,72,75,78,31,36,43,44,62,66],[33,38,56,12,16,17,18,69,70,73,74,76,77,79,82,85],[53,60,61,4,67,68,71,80,83,34,39,46,54,57,59,63],[9,30,81,84,37,86,87,58,91,94,95,99,8,10,21,23],[24,26,27,29,35,40,45,47,49,50,52,88,89,90,92,93],[96,97,98,100,101,65]]
def s39d4:=mD WD WP 6 12 [52578655103301]
def s39x4:=t16 s39d4
def s39d5:=mD WD WP 109 77 [0xfd13b013f6945fd13b01382013fd1ed92fd1ee0138fd13bd703f698fd13bd7038fbd203f699fbeb32d703fd2e78fd2e82d70382d7fd2e9b1fbe2d7fd17392d70,0x3fd2ea82fd1ecd7038b4fbe2d70352d703fd1ed45f592d7f0238f592d792d7fd1ee0b12d7f879]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 188 47 [0x2013f6945fbd20138fbeb32d701f029b42d70182d703f697fbd2d7038fbeb32d70f029b42d709f0120f029b4f01209d92d0192fd2eb0b1f382d0bbf382b1b42d,0xbbd92013fd1017b3d9201f0238d9b42018b42f0e0135fd1ea201345fd1efb3fd1ef20135b420f3c13452f9c092013fd1bd8f18201f0238f18b42018f59201f0,0x28f592018fd16b201f029201f023b85fd12e013452f87b3]
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 58 84 [0x2d7013452d709f012bb2d001b1d92bb2f0ebb20f3cb1f1820b120bcb1201f02920134b85de201345b4b3]
def s39x7:=t16 s39d7
def s39d8:=mD WD WP 6 6 [2102085]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 9:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 0 s39B s25B s25L (zS 2 s39B s34B s34L (zS 4 s39B s19B s19L (zE 1 4 s39B s35B s35L (zS 4 s39B s3B s3L (zS 18 s39B s18B s18L (zS 0 s39B s36B s36L (zS 0 s39B s17B s17L (zE 3 4 s39B s31B s31L (zS 0 s39B s4B s4L (zS 20 s39B s18B s18L (zS 0 s39B s3B s3L (zE 2 4 s39B s38B s38L (zN)))))))))))))
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 66 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [4,8,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,16,32,64,128,256,4096,4194304,16777216,67108864,268435456] s39C1 s39K1
  have l4:=lSF2 s39d4 0 [] (dH s39P 0 0 []) c (LN0 true s39T 3)
  have n4:1=s39d4.length:=by decide +kernel
  have l5:=lSF2 s39d5 1 s39x4 (dH s39P 50 71 [0x56e28b066d8613c4061f116161f05061f1201c41196b06c81b06d80c86b0f051b0116d8]) c l4 n4
  have n5:20=s39d5.length:=by decide +kernel
  have l6:=lSF2 s39d6 20 s39x5 (dH s39P 702 35 [0x3b65b65b65b6c4d9b631e06b06323e020b06b03231140045c9c95b06616cab0b02001140042ca112ca2e05cb45b006641360b0b00e04b4471140e01010f13220,0xe141da14b50121211cc41012112049c809b6b68b68b68b6cddb33121bc2bc2ce1e0616f14f1511cf00b98c9c98bcb61661e0bd00d02ca1bc12211f16f178cbcb,0x80010606d11b1bdbeb9d211cb020ce210101010f180dc8f068f06b501f071bd16001d3dd60e1b90e1b98bfb981f08b9110606b91d400b900bf900dc0e1c8b90e,0xb50b0b5b0b5e00b50b7e2161600c50e1c5b099b0b7dec5b7166100c50909e000de0de00c50e01151071105751e1b0b01101011040115f194516612b0b0260e0,0x1104001e1400400115c05440e01616112b02b040e1604110101604010e06406640e040e0940e25f09151e161b031b06131014f091e021e07125c64516619b0b0,0x9b0003224c674294dff1a4929e14a794c6474df4b29e2a997c67c69e17e1929e17dfb279e129a095c151c11121e161b03113b06101411211c211c221215f1b54,0x2b516162b02b022030b0b4429a23930b0043296d310f005f1c151e0b0b011610161001e0dd1e00100f00b0247e10e3a700b40b440e2ae1b8b8f1db80ef00ae10,0xe55f1e5101e1b0b011016161011d4110110]) c l5 n5
  have n6:36=s39d6.length:=by decide +kernel
  have l7:=lSF2 s39d7 36 s39x6 (dH s39P 769 56 [0x858e058ef40133100122c4122d91200102da1031b13b110101010a1a0221b1221b12210e01b1cc00cd8edb1e02db2bc200ceb30b30e0b30f1f0cf00bd3b13b1e,0x83b13b1303b1b70b30b3d5b7d5b7d5b700d5b30b30e2d000d1157f01751f011001711b27e200f011beb3121313120e01d20010dcf071b311b3100b31be00101,0x71b21b2101700d315baba1bac051beb3121313120e01b40010ddf0810b301bac011b2c0bac0bac000ba1b311b311be0e1b31010b21b21b2101d400f0a150e05,0x1c71001b211b2c7e10e1100121313101d2001b40e21011011010e110e0b21b2101010e2f0b7f027b2252f02252e03327e2a7f022e002f20202233b127f0cb27b,0x2aaf0c2e03e02e10f032022f21f2233b1223323237a7f0d252d62e052e00202f232e03e02e00202f24b2c2c1b223b1322c1d6c1d6c1aad62233b12b2c2b2c2b2,0xaac2223e1b122323b1f0eaaf0fb200b2252a252e0332d7e1400422002a002233b10b20b20e52e0a2e0a3e023b1223e00e0334004700c37b57c3457c3754c37e1,0x4004cccf0b5d004d200f25f260070d40e242b53f272437b5f0e740040e04b4b40f100e04b40e1ae1b8e30e2b805050e050b80f280ef60ae10e2a02030e030f10,0xe3b40e250f040e050e93b103002f0300c30e47a7a77f0477f040ef007aa70e6b4045b4bb4b4b454b40e1b4f29429393b420e04b4c3bf00bbbf99bbbfbbbfbb4,0xbb04bbcdbd09d10d30f0a00f0b00f000f0d9f0f94090994b40e0b40]) c l6 n6
  have n7:13=s39d7.length:=by decide +kernel
  have l8:=lSF2 s39d8 13 s39x7 (dH s39P 28 57 [0x5edc4d9b1b1dab3ccb3cdb3dbb3f2ab3bcb1ceb1cfb1f03b1bdd0d1be]) c l7 n7
  exact lSr2 s39B l8

def s40T:=0xe8a8e8ece8a8e8ec
def s40R:=[0,1,2,3,4]
def s40E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,2,18)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(4042264335,7,[0,1,2,3],false)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[2,3,5,6,7,11,13,14,15,19,21,23,27,29,30,31],[0,1,4,8,9,10,12,16,17,18,20,22,24,25,26,28])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[0]]
def s40d6:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 7:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zE 2 4 s40B s35B s35L (zN)
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 1 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [4,8,32,64,128,2048,8192,16384,32768,524288,2097152,8388608,134217728,536870912,1073741824,2147483648] [1,2,16,256,512,1024,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456] s40C1 s40K1
  have l6:=lSF2 s40d6 0 [] (dH s40P 2 5 [61186]) c (LN0 true s40T 5)
  exact lSr2 s40B l6

def s41T:=0xeaecfbeceaecfbec
def s41R:=[0,1,2,3,4]
def s41E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:=[(65535,7,[0,2,1,3],false)]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[2,3,5,6,7,8,9,11,12,13,14,15,18,19,21,22,23,25,27,29,30,31],[0,1,4,10,16,17,20,24,26,28])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0]]
def s41d7:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 8:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zS 0 s41B s13B s13L (zN)
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,8,32,64,128,256,512,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,16,1024,65536,131072,1048576,16777216,67108864,268435456] s41C1 s41K1
  have l7:=lSF2 s41d7 0 [] (dH s41P 2 5 [61377]) c (LN0 true s41T 6)
  exact lSr2 s41B l7

def s42T:=0xeacaee4eeacaee4e
def s42R:=[0,1,2,3,4]
def s42E:=[(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,2,18)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:=[(13369548,5,[0,2,4],true)]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[1,2,3,6,9,10,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,4,5,7,8,12,16,18,20,21,24,26,28])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:=[[0]]
def s42d6:=mD WD WP 6 6 [2102085]
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 7:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zS 2 s42B s0B s0L (zN)
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,4,8,64,512,1024,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,16,32,128,256,4096,65536,262144,1048576,2097152,16777216,67108864,268435456] s42C1 s42K1
  have l6:=lSF2 s42d6 0 [] (dH s42P 2 5 [61377]) c (LN0 true s42T 5)
  exact lSr2 s42B l6

def rT:=0xefcdfff5cfcfcc00
def rR:=[0,1,2,3,4,5]
def rE:=[(0,32,33),(1,8,10),(2,16,20),(3,2,10),(4,0,16),(5,0,32)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0xff00ff00ff00ff,8,[1,5,0,2,4],false),(0x3333000000000000,3,[2,0,3],true),(0x5555555555555555,6,[1,5,3,4,2],false),(0xf0f0f0f0f0f0f0f,7,[3,4,1,5,0],false),(0xa0a0a0a0a0a0a0a,5,[3,4,1,5],false),(9570295239278626,5,[2,5,4],false),(0x50005000500050,3,[1,5,4],false),(0xaa00aa00000000,3,[1,2,4],false),(0x3333333300000000,5,[4,2,0,3],true),(0x1100110011001100,3,[5,4,2],false),(2863311530,4,[1,4,3,2],false),(0xaaaaaaaaaaaaaaaa,9,[1,5,3,4,2],false),(0x3333333333333333,8,[5,3,0,4,2],false),(0xffffffff00000000,7,[0,4,2,3,1],true),(0xf0f00f0ff0f00f0f,7,[1,3,5,0,2],false),(0xf0f0f0f00f0f0f0f,8,[1,3,0,2,4],false),(0x2222000022220000,3,[2,5,3],true),(0xf00ff00ff00ff00f,9,[1,5,0,2,4],false),(0xff00ff00000000,5,[0,4,2,1],true),(0xffff00000000ffff,7,[1,4,3,0,2],false),(1431655765,4,[1,4,3,2],false),(844437815230467,3,[4,5,0],false),(0xaaaaaaaa55555555,9,[1,0,3,4,2],false),(4785147619639313,3,[5,4,2],false),(0xaaaa5555aaaa5555,8,[1,5,3,0,2],false),(0x33003300000000,3,[4,0,2],true),(0xa0a0a0a0a0a0a0a0,5,[1,5,3,4],false),(0xf0f00000f0f,4,[3,5,1,0],false),(0xff0000ffff0000ff,7,[3,5,2,1,0],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,2,1),(1,5,3),(2,3,4),(3,7,6)]),(1,[]),(0,[(0,2,1),(2,5,3),(1,4,1),(3,6,7)]),(0,[(0,2,1),(3,0,4),(1,4,1),(3,6,7)]),(2,[(0,4,3)]),(3,[(0,4,3),(3,1,3)]),(4,[]),(2,[(0,4,3),(1,3,1)]),(2,[(3,4,3),(1,5,0)]),(5,[(3,1,2)]),(6,[]),(5,[(1,1,2),(3,0,3)]),(7,[]),(8,[(0,1,0)]),(0,[(0,2,1),(1,5,3),(3,0,4)]),(9,[]),(0,[(0,2,1),(1,5,3),(2,3,4)]),(0,[(0,2,1),(1,5,3),(3,4,1)]),(10,[]),(0,[(0,2,1),(2,5,3),(3,6,1)]),(11,[(1,1,0),(0,4,1)]),(0,[(0,2,1),(2,5,3),(3,0,4)]),(4,[(1,2,3)]),(0,[(0,2,1),(2,5,3),(0,3,4)]),(0,[(0,2,1),(2,5,3),(1,4,1)]),(0,[(0,2,1),(2,5,3),(3,4,1)]),(12,[(0,2,0),(2,5,1),(3,3,0)]),(0,[(0,2,1),(3,0,4),(1,6,1)]),(0,[(0,2,1),(3,0,4),(3,6,1)]),(12,[(0,2,0),(3,3,0)]),(0,[(0,2,1),(3,0,4),(1,4,1)]),(8,[]),(0,[(0,2,1),(3,0,4),(3,4,1)]),(11,[(1,1,0),(0,5,3),(1,6,4)]),(3,[(0,4,3),(1,1,3)]),(0,[(0,2,1),(0,3,4),(3,6,1)]),(0,[(0,2,1),(2,3,4),(1,6,0)]),(0,[(0,2,1),(3,4,1),(1,6,0)]),(5,[(1,1,0)]),(2,[(1,3,1)]),(11,[(3,4,3),(3,5,1)]),(11,[(3,4,3),(3,5,1),(1,2,1)]),(11,[(1,0,4),(3,4,1),(0,5,3)]),(11,[(3,4,3),(1,5,0),(3,4,1)]),(13,[(0,0,2)]),(11,[(1,1,4),(1,4,3)]),(14,[(0,3,2)]),(3,[(0,4,3)]),(14,[(0,3,2),(1,4,2)]),(13,[(0,0,1),(1,5,2)]),(11,[(1,1,4),(3,3,1),(1,6,0)]),(11,[(3,4,1),(1,5,2)]),(11,[(2,1,4),(3,1,3),(1,5,6)]),(11,[(2,1,4),(3,1,3),(1,6,2)]),(11,[(2,1,4),(3,1,3),(3,6,2)]),(0,[(0,2,1),(2,5,3),(3,0,3)]),(11,[(1,0,4),(0,4,1)]),(11,[(1,0,4),(0,4,1),(0,5,3)]),(11,[(3,0,3),(0,4,1)]),(15,[(0,2,3)]),(11,[(3,4,3),(0,4,1)]),(11,[(3,4,3),(1,5,0),(0,4,1)]),(13,[(2,0,2)]),(0,[(0,2,1),(1,5,3)]),(12,[(0,2,0),(3,5,4),(2,5,1)]),(11,[(1,2,1),(3,4,5)]),(11,[(2,3,1),(1,5,2)]),(11,[(3,1,3),(1,5,2),(2,1,3)]),(11,[(1,1,2),(3,3,1),(1,6,0)]),(5,[]),(12,[(0,2,0),(2,5,1),(3,5,3)]),(12,[(0,2,0),(2,5,1),(1,3,0)]),(13,[(0,0,1),(3,5,2)]),(16,[]),(13,[(0,0,1)]),(11,[(1,3,1),(3,4,5)]),(11,[(3,4,1),(1,5,3),(3,4,6)]),(5,[(2,1,2)]),(12,[(0,2,0),(3,5,3),(3,3,0)]),(12,[(0,2,0),(0,4,3),(3,6,0)]),(11,[(1,0,4),(0,5,3),(2,3,1)]),(17,[(0,2,1),(1,0,3),(0,6,4),(1,4,1)]),(11,[(1,0,4),(2,5,3),(2,3,1)]),(12,[(0,2,0),(3,4,3),(3,3,0)]),(5,[(1,1,2)]),(15,[(0,2,3),(1,3,1)]),(5,[(0,0,2),(3,3,1)]),(13,[(0,2,1)]),(12,[(0,2,0),(3,4,3),(3,6,0)]),(13,[(3,4,1),(3,2,1)]),(13,[(3,2,1)]),(11,[(1,2,3),(3,0,5),(2,3,1)]),(13,[(3,4,1),(3,3,1)]),(18,[(3,3,1)]),(11,[(1,0,1),(3,3,1)]),(19,[(0,3,1)]),(12,[(0,4,3),(3,5,0)]),(12,[(3,4,3),(3,5,0)]),(20,[]),(3,[(3,1,3),(1,5,2)]),(11,[(3,0,4),(3,5,3),(3,3,1),(1,7,0)]),(3,[(1,3,0),(0,4,5)]),(12,[(1,1,3),(3,4,5)]),(17,[(1,0,3),(3,3,4),(1,6,0)]),(0,[(3,0,4),(0,5,3),(3,6,1)]),(0,[(3,0,4),(0,3,4),(3,6,1)]),(11,[(3,0,3),(1,0,1),(1,2,3),(0,7,6)]),(21,[]),(0,[(3,0,4),(0,3,1),(3,6,4)]),(12,[(3,4,0),(1,5,3)]),(22,[(3,3,1),(1,5,0),(1,5,2)]),(11,[(3,0,1),(3,4,3),(1,6,0),(0,4,1)]),(12,[(3,4,3),(3,5,0),(3,1,0)]),(13,[(2,2,3),(2,0,5)]),(12,[(0,2,0),(1,5,4)]),(0,[(0,2,1),(2,5,3)]),(23,[]),(12,[(0,2,0),(2,5,1)]),(2,[]),(0,[(0,2,1),(3,0,4)]),(11,[(1,0,1),(3,4,5)]),(12,[(0,2,0),(3,5,3)]),(0,[(0,2,1),(0,3,4)]),(0,[(0,2,1),(2,3,4)]),(18,[]),(0,[(0,2,1),(3,4,1)]),(5,[(0,0,2)]),(3,[(0,4,3),(1,5,0)]),(11,[(1,0,4),(3,4,1)]),(11,[(1,0,3),(3,4,1)]),(11,[(3,0,3),(3,4,1)]),(11,[(3,4,3),(3,4,1)]),(17,[(0,2,1),(1,4,1)]),(17,[(0,2,1),(3,4,1)]),(11,[(1,1,4),(3,3,1)]),(15,[(0,2,3),(3,0,3)]),(11,[(1,4,1),(0,3,5)]),(17,[(0,2,1),(1,5,3),(0,6,4)]),(15,[(0,2,3),(0,3,4)]),(17,[(0,2,1),(1,5,3),(3,4,1)]),(11,[(3,4,1),(1,5,0)]),(11,[(3,4,1),(3,5,3)]),(11,[(0,4,3),(3,5,1)]),(11,[(2,1,4),(3,1,3)]),(11,[(1,0,3),(0,4,1)]),(3,[(0,4,3),(2,5,0)]),(11,[(3,1,4),(3,0,1)]),(12,[(0,2,0),(3,5,4)]),(11,[(1,1,2),(3,3,1)]),(11,[(1,2,1),(0,3,5)]),(5,[(2,0,2)]),(11,[(0,3,1),(1,0,5)]),(11,[(0,3,1),(1,4,5)]),(11,[(0,3,1),(1,2,5)]),(24,[(3,1,3)]),(11,[(3,0,4),(3,3,1)]),(11,[(0,4,3),(3,3,1)]),(11,[(3,1,3),(3,3,1)]),(19,[(2,1,3)]),(11,[(1,3,1),(0,4,5)]),(17,[(0,2,1),(1,5,4),(3,4,1)]),(11,[(3,3,1),(1,5,4)]),(11,[(3,0,4),(0,3,1)]),(12,[(0,2,0),(0,4,3)]),(11,[(0,4,3),(0,3,1)]),(11,[(2,3,1),(1,5,0)]),(11,[(2,3,1),(1,5,4)]),(17,[(0,2,1),(3,5,4),(3,4,1)]),(17,[(0,2,1),(1,0,3),(0,6,4)]),(12,[(0,2,0),(3,4,3)]),(11,[(1,0,4),(3,5,3)]),(11,[(1,0,4),(2,3,1)]),(17,[(0,2,1),(1,0,3),(1,4,1)]),(17,[(0,2,1),(1,0,3),(3,4,1)]),(11,[(3,0,4),(2,3,1)]),(25,[]),(11,[(1,0,3),(3,4,5)]),(11,[(1,0,3),(2,3,1)]),(13,[(3,4,1)]),(11,[(3,0,3),(2,5,1)]),(17,[(0,2,1),(3,0,4),(3,6,1)]),(11,[(3,0,3),(2,3,1)]),(11,[(1,4,2),(3,4,3)]),(11,[(1,4,2),(3,5,3)]),(11,[(1,4,2),(2,3,1)]),(11,[(0,4,3),(2,3,1)]),(11,[(3,4,3),(3,3,1)]),(11,[(1,4,3),(3,2,5)]),(11,[(1,4,3),(2,3,1)]),(11,[(2,4,3),(2,3,1)]),(17,[(0,2,1),(3,3,4),(1,6,0)]),(11,[(3,4,3),(1,5,2)]),(17,[(0,2,1),(3,3,4)]),(11,[(3,4,3),(2,3,1)]),(17,[(0,2,1),(3,3,4),(1,4,1)]),(17,[(0,2,1),(3,3,4),(3,4,1)]),(11,[(1,2,3),(3,4,5)]),(11,[(1,2,3),(2,3,1)]),(11,[(3,2,3),(1,5,4)]),(11,[(3,2,3),(2,3,1)]),(17,[(0,2,1),(3,4,1),(1,6,0)]),(11,[(3,3,1),(1,5,0)]),(17,[(0,2,1),(3,4,1),(3,6,0)]),(11,[(3,1,4),(3,3,1)]),(17,[(0,2,1),(3,4,1),(1,6,3)]),(11,[(3,3,1),(1,5,2)]),(15,[(1,0,3),(0,5,4)]),(24,[(1,0,4)]),(11,[(1,0,4),(1,4,2),(0,6,1)]),(26,[]),(27,[]),(14,[]),(17,[(1,0,3),(3,5,4)]),(3,[]),(12,[(0,4,3),(3,4,0)]),(11,[(1,0,4),(2,5,2),(3,6,3)]),(17,[(1,0,4)]),(17,[(1,0,1)]),(3,[(1,2,3)]),(22,[(1,0,4),(0,5,3)]),(11,[(1,0,4),(0,5,3),(1,3,1)]),(17,[(1,0,3),(0,5,4),(1,4,1)]),(0,[(3,0,4),(2,5,3)]),(15,[(1,1,3)]),(11,[(1,0,4),(0,5,1),(1,6,2)]),(3,[(1,2,1)]),(11,[(1,0,4),(0,5,1),(3,6,3)]),(0,[(3,0,4),(0,5,3)]),(15,[(1,1,4),(3,0,5)]),(11,[(1,0,4),(1,2,1),(0,5,6)]),(19,[(1,0,4)]),(11,[(1,0,4),(1,3,1),(0,5,6)]),(11,[(3,3,1),(1,5,0),(1,6,4)]),(11,[(1,0,4),(3,3,1),(1,6,0)]),(17,[(1,0,3),(3,4,1),(1,6,0)]),(12,[(3,3,0),(1,5,4)]),(11,[(1,0,4),(3,3,1),(3,6,5)]),(22,[(3,0,4),(3,5,3)]),(3,[(3,1,3)]),(11,[(3,0,4),(3,5,3),(1,4,2)]),(12,[(1,4,1),(3,4,3)]),(0,[(3,0,3),(3,5,4)]),(5,[(3,0,2)]),(15,[(3,0,3),(3,5,4)]),(11,[(3,0,4),(3,5,3),(3,4,1)]),(12,[(3,4,3),(3,4,0)]),(11,[(3,0,4),(3,5,3),(0,3,1)]),(12,[(3,4,3),(0,3,0)]),(3,[(1,1,3)]),(12,[(3,4,3),(3,3,0)]),(11,[(3,0,4),(3,5,3),(3,3,1)]),(15,[(1,0,4)]),(11,[(3,0,4),(3,5,1),(3,6,3)]),(24,[(3,0,4)]),(11,[(3,0,4),(1,4,2),(0,6,1)]),(11,[(3,0,4),(1,4,3),(3,2,6)]),(3,[(1,0,3)]),(11,[(3,0,4),(3,4,1),(1,6,2)]),(0,[(3,0,3),(3,3,1)]),(3,[(1,0,1)]),(3,[(1,0,1),(3,2,5)]),(11,[(3,0,4),(3,2,3),(1,6,5)]),(12,[(3,1,3),(1,5,4)]),(17,[(3,3,4),(3,5,1)]),(0,[(3,0,3),(3,5,1)]),(11,[(3,0,4),(1,2,1),(3,5,6)]),(3,[(1,0,3),(3,2,5)]),(11,[(3,0,4),(1,3,1),(3,5,6)]),(17,[(1,4,1),(3,3,5)]),(11,[(3,0,4),(2,3,1),(1,6,0)]),(11,[(3,0,4),(3,3,1),(1,6,5)]),(17,[(3,4,1),(1,5,0)]),(11,[(3,0,4),(3,3,1),(1,6,0)]),(14,[(1,0,1)]),(11,[(1,0,2),(1,4,3),(3,5,6)]),(17,[(1,0,3),(3,3,4)]),(0,[(3,0,4),(3,3,4)]),(11,[(1,0,2),(3,4,1),(1,6,0)]),(0,[(3,3,1),(1,5,0)]),(5,[(3,0,1)]),(5,[(3,0,1),(1,3,2)]),(5,[(3,0,1),(3,3,2)]),(17,[(1,0,4),(3,3,5)]),(19,[(1,0,2)]),(11,[(1,0,2),(1,3,1),(0,4,6)]),(0,[(3,4,1),(1,5,0)]),(11,[(3,4,3),(3,3,1),(1,6,0)]),(22,[(1,0,3),(0,4,5)]),(5,[(1,0,2)]),(12,[(3,4,3),(0,4,0)]),(11,[(1,0,3),(0,4,1),(3,6,3)]),(11,[(1,0,3),(0,4,1),(3,6,5)]),(12,[(0,4,0),(3,5,3)]),(12,[(0,3,0),(3,4,5)]),(11,[(1,0,3),(3,4,1),(3,6,5)]),(12,[(3,4,0),(3,5,3)]),(0,[(1,0,4),(0,5,1)]),(11,[(1,0,3),(1,2,1),(0,5,6)]),(11,[(3,0,3),(0,5,4),(1,6,0)]),(22,[(3,0,3),(0,5,4)]),(12,[(3,4,3)]),(11,[(3,0,3),(2,5,4),(1,6,0)]),(12,[(0,4,3)]),(0,[(3,0,4),(3,5,3),(2,2,6)]),(22,[(3,0,3),(3,5,1)]),(0,[(3,0,4),(0,3,4)]),(0,[(3,0,4),(2,3,4),(3,6,2)]),(11,[(3,0,3),(0,4,1),(2,5,6)]),(11,[(3,0,3),(0,4,1),(1,0,6)]),(0,[(3,0,4),(0,3,1),(1,6,4)]),(11,[(3,0,3),(0,4,1),(3,6,3)]),(0,[(3,0,4),(0,3,1)]),(11,[(3,0,3),(3,4,1),(3,6,5)]),(11,[(3,0,3),(3,4,1),(1,6,0)]),(0,[(3,0,4),(3,3,1)]),(22,[(1,4,2),(0,4,3)]),(22,[(1,4,2),(0,5,3)]),(15,[(1,0,3)]),(22,[(1,4,2),(3,3,1)]),(22,[(0,4,3),(3,5,1)]),(0,[(0,3,4),(3,5,1)]),(17,[(1,0,1),(0,3,4),(3,3,5)]),(11,[(1,0,1),(0,4,3),(3,2,5)]),(12,[(0,4,3),(3,1,0)]),(3,[(1,2,3),(3,0,5)]),(22,[(0,4,3),(3,3,1)]),(0,[(1,3,4),(3,0,5)]),(0,[(2,3,4),(3,5,2)]),(0,[(2,3,4),(1,5,0)]),(22,[(3,4,3),(3,5,1)]),(15,[(2,0,3)]),(17,[(1,0,1),(3,3,4),(3,3,5)]),(12,[(3,4,3),(3,1,0)]),(11,[(1,0,1),(3,4,3),(3,2,5)]),(22,[(3,4,3),(3,3,1)]),(11,[(1,0,1),(3,4,3),(0,3,5)]),(11,[(1,0,1),(3,4,3),(3,3,5)]),(17,[(1,0,1),(3,3,4),(3,4,5)]),(22,[(1,2,3),(3,0,5)]),(11,[(1,0,1),(1,2,3),(0,6,5)]),(22,[(3,2,3),(3,5,1)]),(22,[(3,2,3),(3,3,1)]),(22,[(3,3,1),(1,5,0)]),(22,[(3,3,1),(1,5,4)]),(22,[(3,3,1),(3,5,4)]),(22,[(3,3,1),(1,5,2)]),(3,[(3,2,3),(1,5,1)]),(11,[(3,0,1),(1,5,3),(0,4,3)]),(11,[(3,0,1),(3,5,3),(0,4,3)]),(15,[(3,0,3)]),(11,[(3,0,1),(3,4,3),(1,6,0)]),(17,[(3,0,1),(3,3,4),(1,6,0)]),(11,[(3,0,1),(3,4,3),(0,4,1)]),(12,[(3,3,0)]),(15,[(0,3,4),(1,0,5)]),(24,[(0,4,3)]),(11,[(1,4,2),(0,4,3),(0,5,1)]),(24,[(3,4,3)]),(0,[(3,3,4),(2,3,4)]),(0,[(3,3,4),(0,3,1)]),(11,[(1,4,2),(0,5,1),(1,0,6)]),(11,[(1,4,2),(0,5,1),(3,6,3)]),(19,[(1,4,2)]),(11,[(1,4,2),(3,3,1),(1,6,0)]),(17,[(3,4,1),(1,5,3)]),(11,[(1,4,2),(3,3,1),(1,6,2)]),(11,[(1,4,2),(3,3,1),(3,6,5)]),(11,[(0,4,3),(1,0,5),(3,4,1)]),(22,[(0,4,3),(1,0,5)]),(3,[(3,2,3)]),(11,[(0,4,3),(3,5,1),(1,6,0)]),(15,[(1,1,4)]),(11,[(0,4,3),(1,4,3),(3,2,6)]),(14,[(3,1,2)]),(0,[(0,3,4),(3,3,1)]),(11,[(0,4,3),(3,4,1),(1,6,2)]),(11,[(0,4,3),(1,2,3),(3,0,6)]),(0,[(3,3,4)]),(11,[(0,4,3),(1,2,1),(3,5,6)]),(11,[(0,4,3),(1,3,1),(3,5,6)]),(11,[(0,4,3),(2,3,1),(1,6,2)]),(11,[(0,4,3),(3,3,1),(1,6,0)]),(17,[(3,3,4),(1,5,0)]),(0,[(2,3,4),(3,5,2),(3,6,1)]),(14,[(3,3,2)]),(12,[(2,4,3),(3,5,2)]),(3,[(3,0,3)]),(17,[(1,0,1),(3,3,5)]),(15,[(3,1,4)]),(15,[(0,3,4)]),(22,[(3,4,3),(1,5,0)]),(17,[(3,3,4),(1,3,4)]),(11,[(3,4,3),(1,5,2),(3,2,1)]),(0,[(3,3,4),(3,5,1)]),(11,[(3,4,3),(3,5,1),(1,0,6)]),(11,[(3,4,3),(3,5,1),(1,6,2)]),(15,[(1,4,3)]),(17,[(3,3,4),(3,3,1)]),(11,[(3,4,3),(1,2,3),(3,0,6)]),(28,[]),(11,[(3,4,3),(1,2,1),(3,5,6)]),(11,[(3,4,3),(2,3,1),(1,6,2)]),(17,[(3,3,4),(3,4,1),(1,6,0)]),(11,[(0,4,1),(1,0,5),(0,6,3)]),(0,[(0,3,1),(1,5,4),(3,0,6)]),(11,[(0,4,1),(3,5,3),(1,6,0)]),(11,[(0,4,1),(1,2,3),(3,0,6)]),(0,[(0,3,1),(3,5,4)]),(11,[(0,4,1),(1,2,3),(3,5,6)]),(11,[(0,4,1),(3,2,3),(1,6,5)]),(19,[]),(11,[(2,4,1),(3,5,3),(1,2,3)]),(11,[(3,4,1),(1,5,0),(0,6,3)]),(15,[(3,0,4)]),(11,[(3,4,1),(1,5,2),(0,6,3)]),(0,[(3,3,1),(1,5,4),(3,0,6)]),(11,[(3,4,1),(1,5,3),(3,2,3)]),(11,[(3,4,1),(1,5,3),(3,2,6)]),(11,[(3,4,1),(3,5,3),(1,0,6)]),(11,[(3,4,1),(3,5,3),(1,6,2)]),(0,[(3,3,1),(3,5,4)]),(11,[(3,4,1),(3,5,3),(1,2,3)]),(11,[(3,4,1),(3,5,3),(3,2,3)]),(11,[(3,4,1),(1,2,3),(3,5,6)]),(15,[(1,1,4),(0,0,5)]),(11,[(3,4,1),(1,2,3),(3,0,6)]),(11,[(3,4,1),(3,2,3),(1,6,5)]),(0,[(3,3,1),(3,4,1)]),(17,[(1,3,4),(3,0,5)]),(11,[(1,2,3),(0,0,5),(0,5,1)]),(11,[(1,2,3),(3,0,5),(0,4,5)]),(17,[(1,3,4),(0,0,5)]),(11,[(1,2,3),(3,0,5),(3,4,5)]),(11,[(1,2,3),(3,0,5),(2,5,1)]),(11,[(1,2,3),(3,0,5),(0,6,4)]),(11,[(1,2,3),(3,0,5),(2,6,4)]),(22,[(1,2,3),(0,4,5)]),(17,[(2,4,1),(1,5,3)]),(11,[(1,2,3),(3,5,1),(1,6,0)]),(22,[(3,2,3),(3,5,4)]),(11,[(3,2,3),(0,5,1),(1,6,0)]),(11,[(3,2,3),(1,3,1),(0,4,6)]),(11,[(3,2,3),(3,3,1),(1,6,0)]),(11,[(0,3,1),(1,0,5),(3,2,6)]),(0,[(0,4,1),(1,0,5)]),(15,[(2,3,4)]),(17,[(1,4,1),(3,3,5),(1,6,0)]),(11,[(3,3,1),(1,5,0),(1,5,4)]),(17,[(3,4,1),(1,5,0),(1,5,3)]),(11,[(3,3,1),(1,5,0),(3,5,4)]),(11,[(3,3,1),(1,5,0),(1,5,2)]),(17,[(3,4,1),(1,5,0),(1,6,3)]),(11,[(3,3,1),(1,5,0),(3,6,4)]),(11,[(3,3,1),(1,5,0),(1,6,2)]),(11,[(3,3,1),(3,5,0),(1,5,4)]),(17,[(3,4,1),(3,5,0),(1,5,3)]),(11,[(3,3,1),(3,5,0),(3,5,4)]),(17,[(3,4,1),(1,5,3),(3,0,6)]),(12,[(0,2,0)]),(0,[(0,2,1)]),(17,[(0,2,1)]),(11,[(3,4,1)]),(17,[(0,2,1),(1,5,3)]),(11,[(1,4,1)]),(11,[(0,4,1)]),(13,[(2,0,3)]),(11,[(2,3,1)]),(11,[(2,1,3)]),(17,[(0,2,1),(1,5,4)]),(11,[(1,3,1)]),(11,[(0,3,1)]),(17,[(0,2,1),(3,5,4)]),(17,[(0,2,1),(1,0,3)]),(17,[(0,2,1),(1,0,4)]),(13,[]),(17,[(0,2,1),(3,0,4)]),(17,[(0,2,1),(3,0,1)]),(11,[(2,3,4)]),(11,[(1,4,3)]),(17,[(0,2,1),(0,4,1)]),(11,[(1,0,4),(2,4,3)]),(17,[(1,0,3)]),(12,[(0,4,0)]),(12,[(3,4,0)]),(15,[]),(12,[(2,4,3)]),(11,[(1,0,4),(0,5,3)]),(17,[(1,0,3),(0,5,4)]),(12,[(1,4,3)]),(11,[(1,0,4),(2,5,3)]),(11,[(1,0,4),(0,5,1)]),(22,[(1,0,4)]),(11,[(1,0,4),(0,3,1)]),(12,[(0,3,0)]),(17,[(1,0,3),(0,4,1)]),(11,[(1,0,4),(1,3,1)]),(17,[(1,0,3),(1,4,1)]),(17,[(1,0,3),(2,4,1)]),(11,[(1,0,4),(3,3,1)]),(17,[(1,0,3),(3,4,1)]),(11,[(3,0,4),(1,5,3)]),(17,[(1,3,4)]),(17,[(3,3,4)]),(11,[(3,0,4),(3,5,3)]),(11,[(3,0,4),(3,5,1)]),(17,[(1,1,3)]),(17,[(3,3,1)]),(11,[(3,0,4),(1,4,3)]),(11,[(3,0,4),(3,4,1)]),(22,[(3,0,4)]),(17,[(0,4,1)]),(11,[(3,0,4),(1,3,1)]),(17,[(1,4,1)]),(17,[(2,4,1)]),(17,[(3,4,1)]),(15,[(1,0,1)]),(11,[(1,0,2),(0,4,1)]),(22,[(1,0,2)]),(11,[(1,0,2),(2,4,1)]),(0,[(3,0,4)]),(11,[(1,0,2),(0,3,1)]),(5,[(0,2,1)]),(11,[(1,0,3),(3,0,3)]),(11,[(1,0,3),(0,4,3)]),(11,[(1,0,3),(3,4,3)]),(17,[(1,0,4),(3,3,4)]),(11,[(1,0,3),(0,4,5)]),(11,[(1,0,3),(1,4,1)]),(22,[(1,0,3)]),(11,[(1,0,3),(2,4,1)]),(11,[(1,0,3),(0,3,1)]),(11,[(1,0,3),(0,5,1)]),(17,[(1,0,4),(0,5,1)]),(11,[(1,0,3),(2,5,1)]),(11,[(1,0,3),(3,5,1)]),(17,[(1,0,4),(3,5,1)]),(11,[(3,0,3),(0,5,4)]),(17,[(3,0,4)]),(0,[(3,0,4),(1,5,3)]),(11,[(3,0,3),(2,5,4)]),(0,[(3,0,4),(3,5,3)]),(0,[(3,0,4),(0,5,1)]),(11,[(3,0,3),(0,5,1)]),(22,[(3,0,3)]),(0,[(3,0,4),(3,5,1)]),(11,[(3,0,3),(3,5,1)]),(17,[(3,0,4),(3,5,1)]),(11,[(3,0,3),(1,0,1)]),(17,[(3,0,4),(1,0,1)]),(11,[(3,0,3),(0,4,3)]),(0,[(3,0,4),(1,3,4)]),(0,[(3,0,4),(2,3,4)]),(11,[(3,0,3),(3,4,3)]),(0,[(3,0,4),(0,4,1)]),(0,[(3,0,4),(3,4,1)]),(22,[(1,4,2)]),(11,[(1,0,1),(0,4,3)]),(22,[(0,4,3)]),(0,[(0,3,4)]),(11,[(1,0,1),(1,4,3)]),(22,[(1,4,3)]),(0,[(1,3,4)]),(11,[(1,0,1),(2,4,3)]),(22,[(2,4,3)]),(0,[(2,3,4)]),(11,[(1,0,1),(3,4,3)]),(22,[(3,4,3)]),(17,[(1,0,1),(3,3,4)]),(22,[(1,2,3)]),(22,[(3,2,3)]),(11,[(1,0,1),(3,2,5)]),(12,[(3,1,0)]),(22,[(3,3,1)]),(17,[(1,0,1),(3,4,1)]),(11,[(1,0,1),(0,3,5)]),(11,[(1,0,1),(3,3,5)]),(17,[(1,0,1),(3,4,5)]),(17,[(3,0,1)]),(11,[(3,0,1),(1,5,3)]),(17,[(3,0,1),(1,5,4)]),(11,[(3,0,1),(3,5,3)]),(11,[(3,0,1),(0,4,3)]),(11,[(3,0,1),(2,4,3)]),(11,[(3,0,1),(3,4,3)]),(17,[(3,0,1),(3,3,4)]),(11,[(3,0,1),(0,4,1)]),(11,[(3,0,1),(1,3,1)]),(17,[(3,0,1),(1,4,1)]),(11,[(3,0,1),(3,3,1)]),(17,[(3,0,1),(3,4,1)]),(11,[(1,4,2),(0,4,3)]),(11,[(1,4,2),(0,5,3)]),(11,[(1,4,2),(2,5,3)]),(24,[]),(11,[(1,4,2),(0,5,1)]),(0,[(0,3,1)]),(11,[(1,4,2),(0,3,1)]),(11,[(1,4,2),(1,3,1)]),(0,[(3,4,1)]),(11,[(1,4,2),(3,3,1)]),(11,[(0,4,3),(1,0,5)]),(17,[(2,0,3)]),(11,[(0,4,3),(1,4,3)]),(0,[(0,3,4),(1,3,4)]),(11,[(0,4,3),(3,4,1)]),(11,[(0,4,3),(1,2,3)]),(11,[(0,4,3),(3,2,3)]),(11,[(0,4,3),(1,2,1)]),(11,[(0,4,3),(3,2,1)]),(11,[(0,4,3),(1,3,1)]),(11,[(1,4,3),(3,0,5)]),(11,[(1,4,3),(3,2,3)]),(11,[(1,4,3),(1,2,1)]),(11,[(1,4,3),(3,2,1)]),(11,[(1,4,3),(0,5,1)]),(0,[(1,3,4),(0,5,1)]),(11,[(2,4,3),(1,5,0)]),(11,[(2,4,3),(3,5,1)]),(0,[(2,3,4),(3,5,1)]),(11,[(2,4,3),(3,2,3)]),(11,[(2,4,3),(1,2,1)]),(11,[(2,4,3),(3,2,1)]),(11,[(3,4,3),(1,5,0)]),(17,[(3,3,4),(1,5,1)]),(11,[(3,4,3),(1,2,3)]),(11,[(3,4,3),(3,2,3)]),(11,[(3,4,3),(1,2,1)]),(11,[(3,4,3),(3,2,1)]),(11,[(3,4,3),(0,3,1)]),(11,[(3,4,3),(1,3,1)]),(17,[(3,3,4),(1,4,1)]),(17,[(3,3,4),(3,4,1)]),(11,[(0,4,1),(1,0,5)]),(11,[(0,4,1),(1,5,3)]),(0,[(0,3,1),(1,5,4)]),(11,[(0,4,1),(3,5,3)]),(11,[(0,4,1),(1,2,3)]),(11,[(0,4,1),(3,2,3)]),(11,[(1,4,1),(3,0,5)]),(11,[(1,4,1),(1,2,3)]),(11,[(1,4,1),(3,3,5)]),(11,[(2,4,1),(1,5,0)]),(11,[(2,4,1),(1,5,3)]),(11,[(2,4,1),(3,5,3)]),(11,[(2,4,1),(1,2,3)]),(11,[(2,4,1),(3,2,3)]),(0,[(3,3,1)]),(11,[(3,4,1),(1,5,3)]),(0,[(3,3,1),(1,5,4)]),(11,[(3,4,1),(1,2,3)]),(11,[(3,4,1),(3,2,3)]),(11,[(1,2,3),(3,0,5)]),(11,[(1,2,3),(0,4,5)]),(11,[(1,2,3),(3,2,3)]),(11,[(1,2,3),(3,2,1)]),(0,[(0,4,1)]),(11,[(1,2,3),(0,3,1)]),(11,[(1,2,3),(0,5,1)]),(11,[(1,2,3),(2,5,1)]),(11,[(1,2,3),(3,5,1)]),(11,[(3,2,3),(3,5,4)]),(11,[(3,2,3),(0,5,1)]),(11,[(3,2,3),(1,5,1)]),(11,[(3,2,3),(3,5,1)]),(11,[(3,2,3),(0,3,1)]),(11,[(3,2,3),(1,3,1)]),(11,[(3,2,3),(3,3,1)]),(11,[(1,2,1),(3,3,5)]),(11,[(3,2,1),(1,5,3)]),(11,[(3,2,1),(3,5,3)]),(17,[(0,4,1),(1,0,5)]),(11,[(0,3,1),(3,5,1)]),(0,[(0,4,1),(3,5,1)]),(11,[(0,3,1),(1,3,1)]),(11,[(1,3,1),(3,0,5)]),(17,[(1,4,1),(3,0,5)]),(17,[(2,4,1),(1,5,0)]),(11,[(3,3,1),(3,5,0)]),(17,[(3,4,1),(3,5,0)]),(11,[(3,3,1),(3,5,4)]),(11,[(1,0,4)]),(12,[]),(11,[(3,0,4)]),(17,[]),(11,[(1,0,3)]),(11,[(3,0,3)]),(11,[(1,0,1)]),(22,[]),(0,[]),(11,[(3,0,1)]),(11,[(1,4,2)]),(11,[(0,4,3)]),(11,[(2,4,3)]),(11,[(2,4,1)]),(11,[(1,2,3)]),(11,[(3,2,3)]),(11,[(1,2,1)]),(11,[(3,2,1)]),(11,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[10,11,14,15,16,17,18,19,22,23,24,25,26,27,30,31,32,34,36,37,38,39,40,41,42,43,44,45,46,47,48,50,51,54,55,56,57,58,59,61,62,63],[0,1,2,3,4,5,6,7,8,9,12,13,20,21,28,29,33,35,49,52,53,60])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[1,10,15,9,18,6,12,31,69,5,210,107,209,4,124,213],[47,90,73,118,87,474,77,59,13,98,29,97,410,20,96,63],[225,399,17,99,34,353,39,259,95,37,238,178,242,260,300,75],[46,40,386,248,493,93,151,45,102,377,94,458,681,461,58,302],[56,484,51,126,256,43,50,201,598,688,11,66,285,42,125,483],[519,92,84,141,288,558,140,211,218,38,176,235,369,371,655,175],[65,196,216,222,228,482,136,170,279,388,469,186,251,459,467,14],[35,60,121,138,161,214,249,268,276,470,163,169,198,227,389,488],[501,133,466,485,564,149,271,192,349,561,183,191,295,477,478,53],[114,156,182,278,78,117,1544,240,245,463,481,699,701,702,708,26],[28,49,74,784,89,122,152,153,232,282,286,320,324,338,364,464],[502,595,646,706,707,711,718,738,61,786,847,853,856,132,135,972],[155,187,205,289,506,528,543,709,703,33,716,719,721,722,731,744],[766,67,769,780,783,788,801,831,837,839,844,872,134,1052,164,1246],[217,1638,420,510,651,687,705,712,713,714,715,720,723,726,735,741],[750,752,757,759,62,770,772,773,774,781,785,787,790,797,799,811],[813,820,832,835,843,83,850,851,854,860,865]]
def rd4:=mD WD WP 60 105 [0xfd13c60d135fd2ec60345b0c30f8b35fd2ed60345d8f150bc3560fa4d19f156b71f065b0f8c609f15f4c6b715fbff156b735f8cb3]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 394 24 [0xcdf8b34a5b5cd1f5b345b60cdb10cd1fa49d6cd13f078f0b0cdf8d386d6fd13dcd18f286d6b16fd13ecd13860fd2ee34a5b0fd1f060145b0f28bbf28f09bbf2,0x8601cf8f286b714a5b0f286b714560fd17d34ba5b060fd17d345fd2ef6019b0601fd13f86b7fd1f1138b060fd2f09c90f3fd23a5601fc04ba5fd1f2601fc045b,0x60f3f1fc05b0601fc045b0fd1f360f3f15fd17e013f0745b0fd2f10138f3460d13ba5fd13c60bd3456fd17f034ba5b06fd17f0345b6fd13c6b1f35f34bbfd1f,0x40d234a5f1501d2345c30f8b34a5c9b0c30d235b060fd1f51860f403c8ba560f8b348b060f8b345b0fd1f661960f40f473ba5fd1f7601345fd1f7601f4035b06,0xfd1801345b0601fd1f88fd1f901f064a5d8c2f4839d8c30d138b0d8c30bc3560fd2f234a5d860d13ba560fa4bd345b0d860ce35c260fa434560bcb1d8f356096,0xcaf5b9b660fa49fd2f36019]
def rd5_1:=mD WD WP 397 22 [0xb0fd2f401345f7803f074ba5b0f7803f0745f1501b1fd2f560138b0601f068b0601fc1b85b0f22fd1400145601fd1fa4b8560f473c0ba5b560f4738f156013c0,0x5b5f1560135f1560bc9c9f15609fbff1560345f8cb3f0bc30f8d9b060fd1fb135f0bf0960345b0f0b60bc35b0f0b60f54860f543cc4560fd181f8d38f0b603cc,0x8b0b4f0b6035f0bf3560345b060f481f065f1560f48135b0601f79f065f15fa560135fd1fc01f064a5f15601f0645b0f15601f065b0c36b79b0c36f0f9b0601f,0x6c0560d61f0645b0b5601f065f09601f0645b0601f06c85601cff0645b0b6601f0656b71f064a5b06b71f0645b06f0fb1fd1fcf4c014a5f15f4c60145b0f15f,0x4c6015b0c3f4c6b78b0c3f4c6f0f8b0fd1fd60135b0bec369f156b71345f156f0fb1b0f8c609c3f156b7135c3f156f0f9b0fbfc3608b0f8cbbf1560b718f156b,0x1f1560f36b1b0fbff15608]
def rd5_2:=mD WD WP 387 118 [0xb0f8cf156035fbfc3bbf8cb3c36b713da560d13b9ba56013fd1418fd142601345fd142601d135601fd1fe345f39f6b601356b71f8e345b060ce135b060ce3b95,0xb0c160ce35fd2f660134560fd143b16b7ce13a5b06b7ce135b060fd143960ceb1f7a6b7134560fd1ff34f49560fd200b160fd2f7134560d61fd13f860d6ce135,0x60fd20113456d6cab16b713fa68f146d613860fd2f8b1b660fd13e135f35603b945fd202601386013fd20386b71dab98f09be6138f356013b85b4f35601356b7,0x1f8f3456f0fbbf6c013cc8be61cf386013fd2f98f356b7138f356f0fb1bef6b6b1fd2fa013cc8fd1826b714a5b0fd182601456b713fd2048b0fd1826b718f4d0,0xd134a52b7ce3b98f4d0ce348c12b7ce382fd1831c5482b7ce138bfb521fd1445fd2fb2f0c13a5b52fd183b1f4d0f0a348fd2fc201345f4d0ca34a5]
def rd5_3:=mD WD WP 13 23 [0xfd2fd2013a5fd2050f6d348]
def rd5:=((rd5_0++rd5_1)++(rd5_2++rd5_3))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 431 21 [0xb5cd1d234a50fd145bb0cdd234c87c90cdd2347b00cd1d23450cd1f5b34a50cd1f5b345d8b5cd134a5d8fc20b1d80cdbc9d8b60cd9d80cd134ba5b0d80cd1345,0xb5cd13f074a5b00cd13f0745f22b5cd134a5b0f220cd1345f0b0cd134a5f0b0cd9b00cd13f1750cd1fd18434a5b06cd13c545b56cd134f495b56d6cd1345b3b5,0x6fd13dcd14a5f28b56b1b56cd134ba5b0b56cd1345c960fd18534a5fd1f06018601fd2fe39b0601fd185345601fd2ff34a5fd14660bc9fd14660134ba5b0fd14,0x6601345f286014a5b060fd13dcd145b06013fd2067b0f2860cd17b0f2860137f2860bc14a5f286014c87c9f2860147f28b6bbf2860c79f28c1609f28601c68f2,0x86014ba5b0f286014a5b0f286014560fd17d34a560fd145134ba5b060fd1451345fd3006034a5fd3016019601fd13f9b0fc2601345f0960cd9f5a6cd134a56f6,0x3bb60cd1cf345b060cd18]
def rd6_1:=mD WD WP 446 68 [0x6b7cd134a5b06b7cd1345b060fd1f19c960fd14734a5601fd3029601fd14734ba5b0601fd1473456013fd1864ba5b06013fd1864560bc13fd207a50f3f1d2347,0xf3f13f07860f3f1fc0860b1fd1f360f3f1960f3f134ba5fd1f260f3f134560f3fbc13a5c960f3f9b060f3f1345b060f3f135c9f370d234a5f3701d234ba5b0f,0x3701d2345f37013f074ba5b0f37013f0745f0bf37034a5b0f37013f175601fd30334a5f3701fc39fd3046019f37f6cbb60fd3051345b56fd148134a5fd30660b,0x160fd148134ba5b060fd148134560fd307134a5f7b60134ba5f7bfd17e601345b3f7b013f074a5f7b6013c07b5f7b60137b0f7b601345b0f7b60135fd187013f,0x74a5f34013f074ba5b0f34013f0745f3460d134a5f3460bd34ba5b0f3460bd345fd30860134a5fd18760134c05b5fd1876013456fd17f034a5f3460cab1b6f3,0x46034ba5b0b6f3460345fd13c60180fc41d234a5fd1490bbc9f230b1f2301d234ba5]
def rd6_2:=mD WD WP 441 29 [0xb0f2301d23450f481d234a5c30d234c87c9c30d2347b0c301d2345fd30960134a560fd1f5b1f7c6134c07f7c6034c87c9f7c60347f7c60c79f7c60134ba5b0f7,0xc601345601fd30a34a560d61d234560f403b94a5f4b60d238b060d23b94560f4034c8a560d234c8ba5b060d234c8560f8bd234a560f8b9c960d234ba5c9b060d,0x234560d234f7da560c7f40347fd1f66196013fd30b9b06013fd20845b0fd20960137fd20a601d28601fd30c34a560f40f479601f4034fd30d5fd20a601f40345,0x601f4034ba5601f4037b0601f40345f0b6034a5601f40b1fd1886013ba560fd180134a56bb601fd1f89b0fd20b601345be61d234a5601fd30e9601fd30f9601d,0x23cc45b0601d2376b71d234a5601fd20c9b06b71d2345b06f0fb1b0601fd20c8b56fd14a134a5fd31060b160fd14a134ba5b060fd14a1345c3013fd1104a560b,0xcb16013fd1104ba5b06013fd11045]
def rd6_3:=mD WD WP 465 56 [0x601fd31134a5601fc534ba5fd20d601fc5345fd20d6018b0601fc59b0601fc535c3fd1f90134a5c301f5b9d80f4819d8c301f068d8c3f4c018d8c30134ba5d8c,0x30bd34a5d8c2c309d8c30bc9d8b6c309b0d8c30134560f5bbd34a560f5bbd345d860d134a5d860bd34ba5b0d860bd345d860ce34a5d8c26034ba5b0d8c260345,0x601fd31234a5601f5b34c05d8fc60134a5b5601f5b345d860f0a34a5d860bc34ba5b0d860bc345b660f5b34a5b660f5b345d860ca34a5d8b66034ba5b0d8b660,0x345601fa4860fd313134a560fd189134ba5b060fd189134560fd314134a56fd18a0134ba5b06fd18a01345b0f11013f077f22f11014b8a5b0f22f1101345f116,0xd69f4bf116034a5b0f11603b945f116034c8ba5b0f116034c85f116034f32a5bef1161347f116013cc45b0f1160137f116b7134a5b0fd315601345b0f116b79,0xb0f116f0f9f7803f074a5fd14901bbf23013f074ba5b0f23013f0745]
def rd6_4:=mD WD WP 452 62 [0xf4813f074a5fc7c30138b0c3013f0745fd14bb56134a5fd14b60134ba5b0fd14b60134560d613f077601fd31634a5fc760bc9fc760134ba5b0fc7601345f096,0x13f0776013fd18b4ba5b06013fd18b45fd3176134a5fd31860b1601f069b0fd20e601345b06013f0776b713f074a5b06b713f0745b06f0fb1b06013fd3197b5,0x6fd18c134a5b060fd18c1345fd31a60134a5c960fd18d9601fd31b9b0601fd18d345fd31c6034a56013fd31d9601fc14b87b06013fc145b06013fc15f220f481,0x34a5f22c3014b87f22c3018b0f22c301345f22fd140014a5f226014b8ba5b0f226014b856013fd1fa45b56fc4134a560fc4134ba5b060fc41345c260f4734a5f,0xd20f601960bcf479601f4734ba5b0601f47345fd20f60f4734a560f4734c07b560f4734760f4734ba5b060f47345f786034c0a5b5f7860347f786034ba5b0f78,0x603456013fd18e4ba5b06013fd18e45f0bf23034a56fd31e01b1f23fd14cbb]
def rd6_5:=mD WD WP 452 53 [0xc2fd149601345fd31f60134a5f236013c0ba5b5f2360137fd14960bc1345f2301fc334a5f2360bc13ba56fd1f40134a5f23f6cbbc9f236013ba5f15601345b0c,0x3b3b0c360135f0bc30134a5f0bc309601d13f178601fd320347b0601bd3f17560fd1fb134a5f0bc2609b0c26013f17560f543c54a5f0b60b1b06013c5f175601,0x3fd3214a5b06013b9f175f09601347f0b60bc34a5b060bc13f17560fd322134a5601cf34f175b0b660137fd210601347f0b60f5434a5b060f5413f175fd21060,0xf54347b060f5437b460f5434a5b060f54345601f8d34f175b0f0b6013760fd181134a5f0b60c79b0f0b601345f0b60f8d34f175b0f0b6037f0b60fd18134a5f0,0xb6034f5c5f0b60f8d34a5f0b60f8d345b4f0b6034a5b0f0b60345fd32360134a560fd324b16013cc4f175b0b4601376013cc7b0fd211601345c26fd0f4134a5f,0xd325b36fd0f4bcb16fd0f4134ba5fd32660134a5601fd18434ba5]
def rd6_6:=mD WD WP 451 20 [0x6013fd2124ba5fd32760134a5c260134fd3285f7e60bc13ba560f481f064a5f4c60f481860f48134ba5b0c360f48135c26f48134a5b5b3b060f481345601f79f,0x64a5601f7934ba5b0c3601f7935c260f7934a5fd329601960bcf799b0601f79345fa5601f064a5fa5f4c6018fa560134ba5b0c3fa560135601f064ba5f7ec30,0x1f064a5b0c3601f0645b0c3601f065b06013f0645601bdf064a5c26019601f064c07b5601f0647c4b360bcb1601f064c87c9601f0647b6b360c7b1c160b1601f,0x6c68b0601f068b0601f0645f7ec3f4c014a5b0c3f4c60145b0c3f4c6015fd32a60134a5c3601d137f39c36018b0c3601bd35fd1fd60134a5b0c2c360135b0c3,0x6013c55b0c36013c05c360d61345b0b5c360135fd32b60134a5b0c36013b95f09c3601345b0c360bc135b0c36013c85c9b0c360135c3601cf345b0b6c3601356,0x1fd32c34a5fd32d6019]
def rd6_7:=mD WD WP 428 104 [0xbec36134a5b0c36013b85c36013cc45b0b4c360135c36013cc5c36b7134a5b0f15601345c3b3b0c36b79b0c36f0f9b0c3f1560135b0bbc3b3b0c360b79b0c369,0xb0c36f0f9b0c3601f1a8b0c360f3617b0c36013da5c9fd18f6034a5b0fd18f60134560d13b94a560bd3f2d860bd3b94ba5b060bd3b945fd14d0bd34a560fd32e,0xbb60c7d19f1b60c79b060c7bd345c160d134a5b0c160bd3456013fd1414a56013f624ba5b06013f6245f3e60134ba5b0f3e601345fa7601bd8601d1bd3ba5601,0xd134fd2135fa7601d1345fa76018601d134ba5601d137b0601d1345601d134a5f39601bd3ba5f396018f1b601348b0f1b601345fd14e60134a5be61bd9601f8a,0x9601fd1369601bd3cc45b0601bd37f6bb36b71bd34a5601f8e9b06b71bd345b0601f558b0601f8e86fd32f0134a56fd14c034c87]
def rd6_8:=mD WD WP 453 125 [0xb06fd14c01345b06013fc8560ce134fd1905f9060ce1345f9060960ce3b94a5c160ce3860ce13c6760ce134ba5b060ce1345b060ce13a5b060ce135fd14f6013,0x4a5c2603f2d8c2603b94ba5b0c2603b945b0c1c2603760fa8134a5c2be6b1fd21460b1c260f169c26013cc45b0c260137c2f6bbbf7a60134a5c26b7b1b0f7a60,0x1345b0c26b79f096013c57f6c013c54a56cabb601cf3c5456f0c13c54a5be61386013fa945f2e60134ba5b0f2e6013456b713c54a5b06b713c545b06013f7f7b,0x5fc66134a5b0fc6601345b4b5613c0a56013fba47fd21560138f0960134c0560fd191134a5601cf34c05b66013c0ba5f0360c734a5f0360134ba5b0f03601345,0xf246013c0a5fd19260134760faab16013cc4c05b46013c0ba5b0b46013c05d560134ba5b0d5601345f6b60134c05b560fd1ff34a5b560fd2009b560f3f137]
def rd6_9:=mD WD WP 450 18 [0xfd21660134f495fd3306034a5b5601fd13f9fc260d61345b561f0a34a5b560ce137b560fd1931345f4a60134f495f4a60d61345b56ca134a5b5601d137b5601f,0xd194345f1b60134f495f1b60d61345b56f08134a5b56013fa945f2e60134f495f2e60d61345b3b4b56013f495b4b560d61356d6b7134560d61fd1509fd19560d,0x61860d613fa6760d613b9760d6bc137b660d69b4b3fd21760134a5f14b56b1f09b5601345b5601cf8b6b56013ba5fd19660134a5b561f419f24b560137fc9601,0x347b56f0cb1b56013cc45b4b56013ba5b0b4b56013560fd13e1345f14c46134a5c46cab1b0fd218601345f1460134ba5b0f1460134560f0a3b94a5fd33160b16,0xbc3f2d860bc3b94ba5b060bc3b94560ca3b94a5b6603f2d8b6603b94ba5b0b6603b945f9160196013fd2194a56013f2b4fd21a5f916013f2b45f91601376013,0xf2b4ba5b06013f2b45]
def rd6_10:=mD WD WP 444 10 [0xfd1516134a5fd21b013b996013f2b8fd21b0138f6460134ba5b0f646013456013fd1974a5fca60138b06013b945f6bb36b713b94a56013fd1168b06b713b945b,0x6f0fb1b060f1a9b060f369b0601da8b06013fd1987b06013fd1167fd33260134a560fc334c87b0601fc3345c160f0a34a5601f0a34ba5b0601f0a34560f9213,0x4a5f0960f921345f096013fd21c7f0960f1c137f0960134b85b4f09601345f3360bc34a560bc3f258b0c160bc345be6bc134a560bc13b8ba560bcf1634a560bc,0x13cc45b460bc13ba5b060bc1345f356096b7bc134a5b06b7bc1345b06f0fb1b0601f8f8b0b66018b0fd21dbb6013cc4c85b0b460137f3360134ba5b0f3360134,0x5f6b60134c85fd21e60134a5b06f6c01345fd21ef6c0134a5b4b3f6c0134ba5b0f6c01345fd14d0134ba5c96013cc45c9b46013ba5c9f6b601345b06fd21fb16,54244210117]
def rd6_11:=mD WD WP 435 106 [0x60ca1cf34560cac734a5c160ca960ca134ba5b060ca13456013f2c4ba5b06013f2c45b660c7cf37601f6534a5601cff65345601cf3fd1527f24601cf37601cf3,0x4b85b4601cf345b0b660c78b0b6c1608b6be6134a5b0b66013b85b66013cc45b0b4b660135b6601f8f345b66b7134a5b0f35601345b6b3b0b66b79b0b66f0f96,0x1fd22034a5b0601f4134560fd199134a5b0f24601345be6c7134a5f6e60b1d360c79601fd153960fcb19b060f0c1345b06013f257b46013f32a5601fd118347,0x60f1c13b87b460f1c137b060f1c134560fcc134a5c1be6b1fab60b1b0fd1406013456f10f1d134a5d36f10b1be6f1db1d3be6b1fcdb3f6fb3be6134ba5b0be61,0x34560fce134a5d360134ba5b0d3601345601cc4b85f6b601396f4e134a5b06fd2210134560f08134ba5b060f081345601f1634f565]
def rd6_12:=mD WD WP 390 100 [0x601f163cc45fd19a60134a5601f1634ba5b0601f1634560f53134f56560f5313cc4560b1b0b4601386013f804a56013ccf80456013ccfd1547fd2226013cc7b4,0x6013fd2237b3b46b7134a5b0b46b71345b0b46f0f9bf60b79bf6b16b71f1a34a56b7f36196b713da86b7fd19b1386b71f559f816b7196b713f7f86f0f1f1a386,0xf0ff3619fcf60b160b713da45b060fd19b1376b713da7b06b7fd19b138b06b71f558b0f816b718b06b713f7f7b0601fd33337b0fd3346018b0fcfbbb0fd155bb,0xb0601fd3358b0601fd19c8b06013fd2047b0fd11c60137b0facbb20d13b9aba5dc20d13b9a52b7bd3b947fad0bd38be2c7bb20fd153b12b7c7b1f4d0b120d13f,0x25920d13f327b420bdb1c1be2bd347c120f8a9fab20bd9c120bd3cc45c12b7bd34a5c120f8e92013fd141aba52b713f624a5]
def rd6_13:=mD WD WP 381 99 [0x2013fd2244ba5f3e2b7134a52f921d19be2bbfd3362019201d13f937fd142201347fd142201d1372b71d1347201fd1fe9f39201fd11d37f1bbe21347201fd337,0x9f1b2b719be21f709fd3382019201fd3399be21f8a9f6fbe219bf201f8a82f4e1bd382b71f5592b71f8e92b713fc87fd19d2ce134820cefd225b98c120ce34fd,0x1905f0020ce34a52ce1f659c1f9020ce345f9020134f20520ce3f2d4a520ce3b9c67b020ce3b9720cefd33a34720ce3f258c120ce3c67b0c120ce37be2ce1347,0xf82b3fd33b20b1f9420ce9f7120ce1372b7ce1347b02b7ce137b3b020fd143b1b42013fd19e7fd14f2013b87be2f831347fd33c20b120fd33db120fd2263b98c,0x22f4fb1f7a20b1c22b7b1c2203fd19f8c2f4d038b4c2203f328c120fa8347c1c2be29fabc2209c1c2203cc45c1f7a2034a5]
def rd6_14:=mD WD WP 361 93 [0xc1c22b734a5be2fa819f6fb3bf20fa818fd33e20138c22f4eb12013fd33f8c2213f808fd3402013820fd341b120fd342b1c2fd2272b1f7a2b7b1f7a21f55920f,0xd343192f9213c58be2bc13820bc13fd22872ca3c54c87fad013c5472ca1f2c9fd1562ca192cac739c12cab12ca1c54b87f662ca1347b6be2b1f6e201c58be2c7,0x138fd34420b12013fa94f5d52013fd3454a5fd1a02f0c1c582f0c1c54b87f2e2f0c134720f1c1c5b8720fd3461347c1be2b1fd34720b1be2fd229b1fd11ebe2b,0x1d5fd11e2018f2ef002038f2e2b7192f6d13c58f002f6db1f00203fd3488b5213fba8b52faa138d520bcb98d5b6209d520f319d5201f2d8fca2013c07fd34920,0x13472b713b98c1fd21520382b7bc1920fd34ab1f03f2f09b42f6313c08c120fd191347b6201f1ec07b62013fd34b7]
def rd6_15:=mD WD WP 398 29 [0xfd34c20134a5b62b7b1f72fd22a201345fd22b2034a5fd1a120f31b1be2f311920f31fd1399fd34d2019fd11f20f319fd15720f311820f31fd22c382b7f3119f,0x3fd22d09f03fd22b2bbf72201fd22e345f03be2134a5fd157f032018f3af0320137f032b71347201fd34e9f03201f1e8f6e2013c07201fd1539201fd34f347b,0x4fae213c072013fd35047b42013fd22f7b42013fd2307fd351201347f4d0134c07b42013fd1587fd2312014720faa13b88b420faa137fd352201347d5d32018b,0x4f5e213c07b420f679b4f00209b42b719b42b71347b420fd1a23c07b4fd11f209f722013fd15945d520fd1a234a5d5fd11f209d52b719d5201fd15a8d520f673,0x8d5f0020920fd35319fd1a30134c07fd2322bb201fd354347f0020fd3559fd356201345f812b7134a52b713f7f8b52f0a3b98c1b52f0a38b521f0a3b87b52f92,0x1347b52fd193134db52fd357034a5]
def rd6_16:=mD WD WP 436 52 [0x20fd201134a5faff4a20920d6ce137f4a2b71347c1b520ce372ca13f84472d6ca138b52ca3b98c1b52ca38b52ca13b87b521f65347b521fd19434db5f1bfd233,0x34a5c1b520d138fd3582013472f0c13f84820fd359138b52f081b87b5213f8048b5213fa94db5f2efaf2034a520fd35a1345f14f422134a520fd35b1345b52f,0x6d134a5fafb52f6d9b4fafb52037b4b52b718b5213fa64db5b4b52d6137fd11cb52134a52b71fd1509fd1952b7192b713fa68f142d6138b5213fd1a48f09b521,0x34db5fd234b52134a5b521cf34db5b521fd15b34a5bfb521b8db5b5213fd144a5b5213cc4db5b5213fd15c4a5b0b4b5213db5b4b5213cc7b4b5213fd15ca5b52,0x13da4db5b5213fd1974a5fd19db52138b620fd13e137b521f413b87f6eb520137b4fd235bbfc92013b87b52fcbf0c137fd15db52b1b52f0c13b87b4b52f0c137,0xb5f4d01347fd236b52b1b52f5f1b87b4f00b52038b4b5213f807]
def rd6_17:=mD WD WP 425 69 [0xb5fd1a30134a5f00b52f6d9f1220bcb98f12b6209b6203fd1a48b6203b9fd1207f3ab6203b97f12201f2b47f9120134db5fd35c20134a52013fd35d820bc3fd2,0x378fd1a5f1220bc8bff5a2134db5fad0b1f12f2f014a5bf2f63134db5f12b6201cf45f12201cf37f12201cf7bf201fd15b38fd1a5f12b6204a5b6fd35e20137f,0x3ab62b79b42013fd238720fd23913b8720fd35f1347f95be2b1fd36020b1f952013cc45201fd36134a5f12d32018bf2014fd1445fd19a2134adb5f12201f164a,0x5f12201cc45f12201fd3624a5f12201fd3638f122f4e18f12201fd36492b713da4db52b713fd23a452b71fd23b34a52b7fd23c192b713fd1a68201fd36538201,0xfd1a73cc45fd36620134a52ca13fd121820fd367138201cf3fd1214520bc3b9fd0bfa52013f2b8b0fd23d01345fd36821fd1a84a5f142f961392f960bc3b97f1,0x4c42134ba5b0f14c421345c42ca3b94a5c42fd23e138fd23fc4201345f35b3c4fadb1]
def rd6_18:=mD WD WP 373 111 [0xfd12220134f205c42ca134f5c5c42ca1cf345c42fb0ca18fd1a9c42b1c42cac734a5c1c42ca9c42ca134f205bfc42ca1345c42ca134ba5b0c42ca1345c4201fd,0x1aa8c42b713da7f14f5e2134a5f142f4fb1f142b7b1fd369209f35203b9920bcf1e92b7bc3920bcda920ca3f2d8b6203fd2408b620f1eb98b6203fd2418b62b7,0x3b98b620da920fd36a138fd20220b12b713f2b82013fd2038fd36b013b98f642b7138201fd242f2d820fd36c138fd36d213b982b7f1ab12b7f36b12b71da92b7,0x13fd19882b713fd11682b7f553b98f812b7b12b713fd36e8fd36f2b71382f0ff1a3b9820f36da9f3320f0a3820f0a3f258f9520f0a38fd370201f0a8201fd1ab,0xf0a37be21f0a34720f16b1f9420b1fd3712019f5e21f0a9f0020b1fd372201920f85f0a9201f0af1e82b71f0a38f09be219f0920134f305]
def rd6_19:=mD WD WP 365 115 [0xf0920f4f134520bc3fd19f4a5f4d0bc3f258f4d0bc38bf20bcf259b420bc3f327fd12320bc347c1be2b1fab20b1c120bc3cc45c12b7bc34a5fd373be219fd374,0xb3f352013b87f0020bc92f4ebc134720fd375b1b4f3520137b4f0020bc820fd3761347fd37720b1fd378b320fd243b120bc3fd15e820bcf1efd1ac82b71f8f38,0x2b71fd37992f0f1f8f9f5a2f5f19b42b713c872013fd37a47f332b7138b4fad0b1bef2fb1d3f2f0b1f00b3f2f01f1e9f2fb7139f2f0f1ab12f63f081b12f63f5,0xfb1fd37b2018c9b4f002038fd2442ca134720fb0134f5c52ca1f6534a520fb0134fd2455fd37c20ca14a5f3a20ca137fd1a9fd12220134520ca3f254a5be2ca1,0x38f82b320fd37db1fd37e20b1f5e2cab12f4fbb20fd37fb120ca1f1e82b7ca138bf201f2c4f5c5bf201cff2c452013fd3804a52013fd2464ba5]
def rd6_20:=mD WD WP 393 117 [0x2b713f2c4a5201f6534f205bf201f65345be21cf34a5bf201cf4b85f82201cf34520f5fb1201cf34f305201cf34f43520f4f1cf345201cf3f1e7201cf8b6be2c,0x734a5b62b7b1b6f4d09bfb620f259fd123b62038b6c1be29b6fab209b6c1203cc45b6c12b734a5fd381be219b62b713b87b62f4e1347b4b62b7137201fd38234,0x7bfb6203f2d45b620f1efd1ac4a5f352b7138f352f0fb12b7fd243b1f0320f419be21b1fd2472019201fd38392b71f419f24be219f242013f307f242b71347f2,0x420b7137f242b1f6e2f101348d32f10c79f6ebe219d3be2c79fd247be219f6fbe2c7920fd38419bff6e201820fcec7382b71f6592b7c7f559fd3852019fae2f0,0x8b1fae2013cc452fd386134a52013fd3879fd388213820fd389bbb42013fd2487fd38a0f0c1347f9020f0c134520fcb13fd158a5fd38b0f0c1347]
def rd6_21:=mD WD WP 361 2 [0xfd23120f0c14a5fd15dfc920137be2f0c134720fd183b1fd24920b120fd38cb120fd38db120f0c13cc452b7f0c134a520fd38eb1fd38f013f2582013fd3908fd,0x39121382b713f259f00fd1ad038b4fd1ad013f328b4fd24a20137b4f00203f327fd123f0020347201fd1183b87b4201fd11837be2f1c13472f10f1c13b87be2b,0xbbf20f1c1820f1c13f4372b7f1c134720f1c13da72f10fcc1347be2bb201fd3929bf20fcc18c12f10f1d38d3c12f109c1be2f1d9d3c1be29fd249be219c1fcdb,0xe29f6fc1bbc1201cc4b85fd39320134a52b7f92b1c12b7f559c1f812b79be2f1d19fd15f2f10b1bf2f10f1d18fd3942138d3beb3b4d32f10182f101fd16038bf,0xd32f1018bf2f1014f4452fd395134a52f101fd161b1be21fd24b9be2fce19fd15fbe2b1be21fd1609be21f1e8fd124be2139fd124be29be21fd1aeb1be21fd16,25]
def rd6_22:=mD WD WP 358 9 [0xbe2fd396134a5be21fd3979fd398be19be2fd399b1fd24cbe21b1fd24cbe29be21fd39ab1be21fd1af8be21fd39b39be2f679f00be21b1f00be29be21f85b1be,0x21f1a9f86fd15f201345fd1b02f1d134a5fd39c20b1fd12420f1d920f1dfd1ae92f4ef1d19f86201fd160345d3201f1e4a5d3fd1b02138d32f4eb1d3201da8d3,0x2b7138fd39d2013452f4e1fd39e34a5fd39f2f4e192f081fd24d9fd24e2f08192f0813f808f5e2f0813820f08f679f0020f0892b7f08192b71f169fd24f20134,0xf565fd25020f5334a520f533fd15482013cc4f30520f4f13cc452013ccfd3a07201fd3a134a5201fd3a29fd3a3201920f6d3fd15e8fd3a4f002038f00fd205b1,0xfcf2b71b12b71fd19c9fd11c2b719fd155b3f422b713da45fac2b7134a520b7ce137fd3a5b71347fd3a62b32b713fd3a78fd3a82b71382b71fd3a99fac2f0f19,67312350057]
def rd6:=((((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))++(((rd6_11++(rd6_12++rd6_13))++(rd6_14++(rd6_15++rd6_16)))++((rd6_17++(rd6_18++rd6_19))++(rd6_20++(rd6_21++rd6_22)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 398 72 [0xcd1d234a5d80cd190cd13f078f220cd1380cd134f177f7e0cd13476cd13c58b56cd138c4b3601fd1859fd146601960fd13dcd186013fd2068f2860cd18f2860,0x138f28601860fd14513960134fd3aa7fd3ab601347fc2b360cdbcb160cd134c8b2c960cd134b2b6b360cdc79c160cd960cd13c6760cd134ba5b060cd134a5b06,0xcd1345601fd14734a56013fd186860134fd207760f3f1347f3701d29f37013f078f370134f177f3760bc1347c9f37609f3760134ba5b0f3760134560fd14813,0x4a560134fd3ac7f7b601347f34013f078f3460bd38f3460134c07b5f3460134b2b6f34608f3460134ba5b0f34601345f2301d234a5c3b3f7c6b3f7c6018601d2,0x3c58601d234c0b2b5601d234b2c4b360d23b9760d234c87c960d234760c7b16013fd2088]
def rd7_1:=mD WD WP 418 100 [0xfd20960134a5601f40d29601f40860134fd3ad7fd188601d2347fd1886018fd20bb3601d234b87b4601d234b2601d23c67601d234ba5b0601d234a5b0601d234,0x560fd14a134a56013fd110860134fd3ae7601fc5347d8c3019d860bd9d8c2609d860134c07d8b560134b2d860bc8d8b6609d860134ba5b0d860134560fd18913,0x4a560134fd3af76fd18a01347f11013f078f22f110138f116013c58f1160134c0b2b5f1160134b2c4b3f11603b97f116034c87c1f1160347f1160134b87b4f11,0x60134b2f116013c67f1160134ba5b0f1160134a5b0f11601345f23013f074a5c3b3c26b3fd14b601376013f074c07b56013f074b2c4b3fc76013760bc13f078c,0x960b160c7b1bf60186013fd18b860134fd3b07fd3b1601347fd20eb36013f07c686013f074ba5b06013f074a5b06013f0745]
def rd7_2:=mD WD WP 400 76 [0x60fd18c134a5601fd18d960134fd3b276013fc147f22c30138f22c26bbf2260134c0b2f22b560134b2f2260bc9c9f22609f226014b8b2f2260134ba5b0f22601,0x34560fc4134a5601f47960b1f7860b16013fd18e9f230134f177c2f23601347f2360134c0b2b5f2360134b2f2360bc9c9f23609f2360134ba5b0f23601345c30,0x134f17a5601bdb1c260196013c58fd3b360134b26013b94f17760bc138b660b160f54b160f54960f54347f0b60134f178f0b60134b2f0b6034f177f0b6034760,0xc7134f178c160b16013f17b8b2b460134f177b460137fd2116013476013c6f177b060134f175b06013f17a5b06013f17560fd0f4134a56bb601fd184b16013fd,0x2128f7ec260138f7e60bc9f7e60134ba5c360f48134a5b3c3601f799b3c3fa56019c3601f067]
def rd7_3:=mD WD WP 421 50 [0x6013f064a56019c3f4c6019c360134ba5c3601bd34a5c2c36018c36013c57c360134c0b2b5c360134b2c4b3c36013b97c360bc137c360134c8b2c9c360134b2b,0x6b3c360c79c1c3609c360134b8b2c360137b4c3601347b4c36013b2c36013c647c36013c6b2b0c3601347b0c3601345b0c36013a5b0c360135fd18f60134a560,0xbd3b9860bd34c87c960bd34760c7b1c160b16013f628f3e60138601d1bd9601d1860134f977f39601bd347f396018f1bb3601f70bd9601f708601bd34b87b460,0x1bd34b2bfb3601bd3c67601bd34ba5b0601bd34a5b0601bd3456fd14c0134a560134fc8760ce134760f83b1c2603b98c26034c87c1c260347c260134b87b4c26,0x134b2bfb3c26013c67c260134ba5b0c260134a5b0c2601345]
def rd7_4:=mD WD WP 401 42 [0x60bc13c54a56013c54c8b2c96013c54b2b6b360c7b1c160b1601c54b8b260134f577f2e601347f66b36013c5c686013c54ba5b06013c54a5b06013c545fd3b46,0x134c0a5fc6b3fc660134b2b56134c076013b9960bc138b660b160f31b1f0360b1f0360134b260c7134c07c160b16013c0b8b2b460134c07b460137d5601348d,0x560134b2bf60134c0760134c0ba5b060134c0560134f50a5f51601347fd216b5b36fd3b5b1fc2b56bbf4ab3601fd0fe8f1bb560196013f847f2eb560138f42bb,0xb560134f495b560d6134560d6134a560d61345b56013b94a5b560bc137b6b5609b560c79c1b5609b56013b8b2b4b5601347b4b56013b2bfb5601347b560134ba,0x5b0b5601345c46013b94a5c460bc137b6c4609b4b3]
def rd7_5:=mD WD WP 407 40 [0xbfc4601345b0b3fd21860134a5f14b360bc3b98b660b16013f2b96013f2b760134f987f4b6013b947f4b60137f64b36013f2db986013f2d76013b9c686013b94,0xba5b06013b94a5b06013b945601fc334a5601f0a9f096019f0960134560bc34c8a5c160bc34760bc134b87b460bc134b2bfb360bc13c6760bc134ba5b060bc13,0x4a5b060bc1345fd21d60134a5f5ab3b66034c87b4601b1f3360134b2bf60134c8760134c8ba5b060134c8560134f73a56f6c01347b3fd14db360f63bb60134f9,0x97c9b4601347c9bfbbc960134ba5c9b06013456fd21f0134a5b660cab1b36013f2c8b660134f5c5b6601cf34a5b6601cf345601cf34a5601cf345b660c734a5b,0x6c1609b660134b87b4b660134b2bfb3b66013c67]
def rd7_6:=mD WD WP 413 42 [0xb660134ba5b0b660134a5b0b6601345601f4134a560134f7d7f2460134760c7134b87b460c7134b2b060c7134560f0c134a56013f25860134f32760f1c1347c1,0x60134b87b4c160134b2b0c1601345fd14060134a56f10134b87be601347be6134b87be6134760f1d134b88d360b1d360134b2b46014b87bfb360134b8ba5b060,0x134b8560134f44a5f456013476fd221bb60f08b1b4601f169b3b460f5319f9a609b460134f565b46013cc4a5b46013cc456013cc4a56013cc45b46013c64a5b4,0x60134ba5b0b460134a5b0b4601345b0bfbb60134f30a560134f9b760134f437b06013c645b06b7134a560bb6bbb06f0fbbb0601f1a9b3b060f3619b06013da7b,0x3b060b71345b06b1b06f0fb1b0601f1a9b060f3618]
def rd7_7:=mD WD WP 436 119 [0xb06013da4520d13b94a5f4b20bd3820bd3f2d820bd3b9c6820bd3b94aba5dc20bd3b94a5b0b320d134c8b2b420bdb1f3320bd34b2bf20bd34c8720bd34f73b2f,0x2f0bd34720bd34f998c9b420bd347c9bfbb20bd34f7db220c7d1347f1b20c7920c7bd34b87b420c7bd34b2bfb320c7bd3c67b020c7bd3720bd3f25720bd34f32,0x7c120d1347c120bd34b87b4c120bd34b2bfb3c120bd3c67b0c120bd372013fd1417fd3b6201382013f62c682013f624aba5dc2013f624a5b0b3f3ebf201bd720,0x134fd3b7b2fd3b82013472013fd3b98fd3ba201382013fd2248f3ebf2018f3e2013c68f3e20134aba5dcf3e20134a5b0b3fa7201bd8201d1bd3aba5dc201d1bd,0x3a52013fd3bb4b2201fd3bc38201d134afd2135fa7201d134a5fa72018201d134b87201d134af205bf201d134a5201d134aba5201d137dc201d13a5]
def rd7_8:=mD WD WP 445 36 [0xb0201d134a5b420134f97b2fd1a120134b2bf20134f977201bd34fd251b2f39201bd3aba5dcf39201bd3a52013fd3bd4b220134fd2517f39b4201347f39bfbbf,0x392013aba5dcf392013a52013fd25247f1b20134b87f1b20134af205bff1b20134a5f1b20134aba5b0f1b20134a5201bd34fd1b1b2fd14e201bd34b22013fd3b,0xe7201f7034fd1b172019fd14e201f70347fd14e2018201f7034b87b4201f7034b2201bd34fd3bfb2201bd3fd3c04b2be21bd34b8b2be21bd34b2201f8a34b872,0x1f8a34b2f6f20134b87b4201bd8bfb3201bd34f44b2f45201bd34b2b420f169b420f539b4201fd2538b4201fd1368b3f9a201bd9201bd3cc7201fd3c137201b,0xd3fd2548f71201bd37201bd34f93b2201bdfd11d34b2fd3c22018201bd34f437b0201bd3c645201bd3c64ba5201fd3c334a5f60201bd9201fd3c48201bd3f1e8,0x201bd8b02b71bd38b3b0201f559b0201f8e8]
def rd7_9:=mD WD WP 443 11 [0x201f8e34a5201bd3da8bf20134fc8b22013c67b02013820134fd3c5720ce34c8720ce13fd2254720fd3c613720ce134afd1905f9020ce134a5f9020920ce3b98,0xc120ce3820ce134b8720ce134af205bf20ce134a520ce13c6b220ce134aba5b020ce134a5b020ce13b220f8313fd3c74720f83134fd19eb220b1fd14f20f8313,0x47fd14f20920f83134b87b420f83134b2c22034f98b2f4bc220347c2203f2d8c2203b9c68c2203b94aba5dcc2203b94a5b0b320fd3c834c8b2f33c220347bfc2,0x2034c87c22034f73b2c2203f2547c22034f327c1c22034b87b4c1c22034b2bfb3c1c2203c67b0c1c2203720fa8134b8b220fa8134b2c2be2134b87c2be2134b2,0xbfc22014b87c220134f44b2f45c220134b2fd214bbc220f169c22013cc820fd3c9137c2f822b1f94c2209f71c22019c220134f93b220134fd3cab2c22034f9b7,0xc220134f437]
def rd7_10:=mD WD WP 406 114 [0x20fd226134a5f00c2209f60c22019fd3cbbbc22f4fb1c220f859c22013f1e8c22018b0f7a20138b3b0c22b7b1b3c22013da8f092013c5720bc3c54c8b2c120bc,0x3c54b220bc1c54b8b220bc134f57b2f6620bc134b2b6203c54c8b2fd3cc20134b2f6620134c872013c54f73b2f2f013c54b22013c54f997c9f6620134b2b62ca,0x13c57b3b6201f2c9b3b62013fd1b28b3201cf3c58b620c79b6c1209b6201c54b8b2b620134f57b2f66b620134b22013c54f7db2f242013c54b220c71c54b8b22,0xc7134f57b2f2e20134af5d5fd3cd20134a52013c5fd2558fd1622013c572013c54fd163b22013c5fd1644b22f0c13c572013fd25682013c54f32720f1c13c54,0xb2c1201c54b8b2c120134f57b2f2ec120134b2be21c54b8b220f1dbbd320b1f662018be2134f57720fd229bbfd11e20b1d5201820134fd3ce7]
def rd7_11:=mD WD WP 414 97 [0x2013fa94a5f2e20134aba5b0f2e20134a520134fd228b22013fd3cf472013c54f9b7201c54f43b220134fd3d07b02013c5c6452013c5c64ba520f673c54a5f00,0x201b1f00209fd3d120138201f853c58201f1e82013fd2578b02b713c58b3201f1ab1b02013f7f7b3b5213b94c07f03b52138c1b3b5213c0b8b2b4b5213c07d5b,0x521348bfb320bc3b98b620b120f31b1f0320b1d52019d5201b94b22013f2b4c07f64201382013fba82013fba4b2fd3d220138fd3d320134c072013f2d82013b9,0x4f50b2f512013b94b2f0920134c0b2c120bc920bc13c0b8b2b420bc13c0b2d520bc134b220bc134f50b2f5120bc134b2f5a2134c0b2b42013c0c87d5201347f3,0x320134c0b2f2fbb2f63bbc9f0320347c9b42013c07c9d520134b22013f2c4c0b2b620fd191134b2201cf34c0b2b620c79]
def rd7_12:=mD WD WP 475 91 [0xb6c12034c0a5b62013c0b8b2b4b62013c0b2d5b620134b2b62013c0aba5dcb62013c0a5b620134f50b2f51b620134b2fd22a20134c0b220f3134f97b2c120f31,0x34c0720f3113c0b8b2b420f3113c0b220f31134f57b2d520f31134b220f31134f50b220f31134afb15f7220f31134a5f51b3b42013c0f97b2d5201347fd1a120,0x134c0b2fd22dbbfd165f0320347fd165b42013c07fd165d520134b22013fd2584c0b2201fd22e38f0320c79f03c1209f032013c0b8b2b4f032013c0b2f032013,0x4f57b2d5f0320134b2f0320134f50b2f0320134afb15f72f0320134a5f51b32013fd2587f0320c738f0320134b87b4f0320134b2f0320134af205bff0320134a,0x5f032013c67f0320134aba5dcf0320134a5b0b32013c0f7db2f2420134c07f242013720134fd2597fd19220134c07fd19220134b220c713c0b87b420c713c0b2,0xd520c7134b2fae2134c0b2b42013c0af5d5d5201347fd16620134c0a520134fd3d4b2fd3d520134720134fd22f7]
def rd7_13:=mD WD WP 419 113 [0x20134fd230a5f68b42013c07f68d520134b22013f254c0b220f1c13820134fd158b220faa134c0720faa134b2c12013c0b87b4c12013c0b2d5c120134b2be213,0x4c0b2d320bbb4201c0b8b2d520148be213c0820f1dbbd320b1d52018bfb3201f1634c07f9a20192013cc8b42013c67b42013c0aba5dcb42013c0a5b0b3b42013,0x4f50b2f51b420134b2b4201f163c0b2b420f5318b42013c0af565b42013ccc0a5b42013f507b42013c0afb15f72b42013c0a5f51b3fd11e201347201fd1399fd,0x25a20192013fd1598d5bf2018d520134f50b2d520134afb15f72d520134a5f51b3d5201fd1398d520fd3d618fd25a209d520134afd3d75d52013fd1594a5b3d5,0xbf2018d52013c68d520134aba5dcd520134a5b0b3f9420134c0b220134fd3d8b2fd3d9201347201fd15a34c07201fd11d9201fd3da9f5e219]
def rd7_14:=mD WD WP 412 13 [0x20f6734c0a5f00201b1f00209f60201b120134f50ba5201f8534c0a52013f1e820192b7139201f1ab12013da820134f50fb1520134fd3dba520fd1a234c07fd1,0x1f201b1fd11f209fd157201b1fd1572018201fd22c392013fd3dc8f72f51201345201fd25b34c0a52013fd1b382b7134b22013fd1b39b521f0a38b520fd19319,0xf4a20fd0fe8f4a2013f848f4a20134af495f4a20d6134a5f4ab52134adb5f4ab5203b94a5c1f4ab52037f4ab52013b8b220bcfd0fe34b2fd3dd2019bf201fd0f,0xe9b52ca18b52013fd2528b5201fd19437f1b2fd25c08f1b2013f848f1b20134af495f1b20d6134a5f1bb52134adb5f1bb5203b94a5f1bc1b52037f1bb52013b8,0xb2fd233b50134b2fd25db52bbb4b5201f84b220fd3de13f8447fd25d20b120bcb1b620b120c7b1c120b1bf20182013fd3df8fd3e020138b52f08b1b52013fa98,0xf2e20134af495]
def rd7_15:=mD WD WP 430 122 [0xf2e20d6134a5f2eb52134adb5f2eb5201b8a5b52134f307f4220134f495f4220d61345f422134f30a52013fd3e147f422013b98f4220134ba5b0f42201345b52,0xfd3e234a5fafb52019fafb5208b4b52013af495fd3e3b520134a5b52f4f9b52013fd1af8b52018fd25e20d61345b52b7134a5b52d6134db5b5201fd15034a5b,0x52013fa67b4b520d613b22d6b7134b220d61fd1509fd19520d61820d613fa6720b120d613b9820d6bc137b620d69b4b320d613c645dc20d6137b5213b94adb5b,0x52bc138b6b52b1b5213b87b4b521348b4b52137bfb521347b0b3f3ab52134a5fd21720b12fd3e4bbf14b5213b98f14b52137b520bc3b98b6b5209b52013f2d7f,0x9b520137c1b520bc8b520bc13b8b2b5f2f0134b2b52013f2c8b5201cf37b6c1b5208b6b52013b8b2b6b52013aba5201fd3e534a5fd1962019b521f419]
def rd7_16:=mD WD WP 425 127 [0xb52013f7da5f24b520137b520c713b87fd3e620134b220fd3e7b1b4b52013af5d5fd166b520134a5fd3e8bbfd3e9b3fd235b3fc9b3b52f0cb1b52013f258c1b5,0x2013b8b2b4c1b52013b2d3b520134b2b4b5201b8b2b520f1d138d3b5209bfb52017b52013cc47b4b52013aba5b0b4b52013a5b4b52f088b4b52013af565b4b52,0x13cca5fd3ea20134b220fd3ebb1b5f822b1f94b520b1b52f5f9b5201fd15a9b520f678f00b52019f00b5208f60b52019b52013f1e7b52018b5201f1a38b5201,0x3da720bc3b94adb5b620b1f12201b94a52013f2b4adb5f64201382013fd1a44a5b02013b94db52013b9fd1204a5f3a2013b97f0920134db5fd23420134a5f952,0xbc9bf20bc134db5f1220bc134a5f1220bc17b020bc134db5f3a20bc134a5f5a2134adb5f3320bbbf20134c8b2f1220134c8a5f1220182013fd1208f3a20138]
def rd7_17:=mD WD WP 414 127 [0x20134fd3eca5f2f0134adb52f63bb20134fd3eda5c9bf20134db5c9f1220134a5c9f1220172013f2c4adb5b6201cf34b2b3b6201fd15b34a5b3bfb620134db5f,0x12b620134a5f12b62017b0b620134db5b62013fd120a5f3ab6201347f3ab62013b22013fd2374720134fd238720fd2391347f9520134b87b4f9520134b2be213,0x4adb5d320bbbf2014b8b2f122014b8a5f4520134db520134fd144a5fd25f201347201f1634adb5b42013cc4b2b3b42013fd15c4a5b3b4f122018b0b420134db5,0xf3ab420134a5fd1a5f122017fd3eeb3fd25fb3b02b7134db5b0201f1a9b020f3618b02013da7b3b02013fd23a4520134fd3efa5f3a2b71347f3a201fd23b9f3a,0x20fd23c18f3a2013fd1a67b3c421f4138c420fd3f019fd3f1209201fd3f29fd3f32019b4201fd1a79c42f0c18c42013fd3f48c42013fd3f5b2c4201fd1ab347]
def rd7_18:=mD WD WP 427 122 [0xc4201fd1ab3a520bc13fd12147b620b12013fd3f67fd3f720138c42134f3072013b94fd0bf720bc13820bc137c920b1b6201348b4b3fd3f820134b2c42b7b1c4,0x201fd25b9c42013fd1b37fd23d01372013fd1a8920192f96013b992f960bc13b2c92f9609b02f9601345fd3f920134a5f14c4213b98f14c42137c420bc3b98b6,0xc4209c42013f2b7f64c420137c42013b94ba5b0c42013b945fd26020134a5f09c4201345c1c420bc34a5c420bc134f205bfc420bc1345c420bc134ba5b0c420b,0xc1345fd3fa20134a5f33c4b3bfc420134c85fd3fb20134a5c4f2fbbc9bfc4201345b6fd3fc20134a5b6fd122bbb3b6c42cab1b3c42013f2c8b6c420134f5c5b6,0xc4201cf345b3b6c420c734a5b6c1c4208b6c420134f205bfb6c4201345b6c420134ba5b0b6c4201345f24c420134a5c42013f257c420f1c137fd261209]
def rd7_19:=mD WD WP 425 127 [0xbec42134a5d3c420b1bfc42014b85f45c4201345b4fd3fd20134a5b4fd1b4bbb3c4201f169b4c420134f565b4c42013cc45b3b4c420134ba5b0b4c4201345f71,0xbbc420134f935f60c4201345c4201f1a34a5c42013da7b0c42b71345b0c4201f1a8b0c420f3617b0c42013dab2b320134fd3fea520fd3ff134720fd400b1f142,0x13c68f1420134aba5dcf1420134a5b0b320f0a3b9720bc34f987f4b20bc34720bc3f2d820bc3b9c6820bc3b94aba5dc20bc3b94a5b0b320ca9f4bb62038b620,0x3f2d8b6203b9c68b6203b94aba5dcb6203b94a5b0b3f9120192013fd21972013fd40182013f2b4afd21a5f912013f2b4a5f91201372013f2b4aba5b02013f2b4,0xa5fd15120137fd1512b1fd262013b992013b94fd2637f4bfd2620134b220fd402b120134fd263720fd23e1347f6420134aba5b0f6420134a52013b94fd1b5b2]
def rd7_20:=mD WD WP 423 126 [0xfca2013b94a52013fd19772013f2d4fd1b5720138fca2013f2d47fca201372013b94fd40372013b9fd4044b22013b94f30b2fd40520134b2b02013b9c6452013,0xb9c64ba5f5e2013b94a52013fd240720f4f13b98201f1e82013fd2418b02b713b9820bb2bbb02f0fbbb020f1a9b020f369b0201da8b3b02013fd1988b02013fd,0x1167b320f0a34c87c120f0a347f1b201b1201fd4068201f0a34afd4075fd260201f0a34a5201f0a34b8b2b4201f0a34b2201f0a34af205bf201f0a34a5201f0a,0x3c67201f0a34aba5dc201f0a34a5b0b3f0920f9218b3f092013fd21c8f0920f1c137f0920134b8b2b4f0920134b2f092013c645dcf0920137f3320bc34a5bf20,0xbc34c8720bc34f73b220bc3f254720bc34f327c120bc34b87b4c120bc34b2bfb3b0b32f10bc134b8b2be20bc134b2be2bc134b8b2be2bc134b2bf20bc14b87]
def rd7_21:=mD WD WP 414 102 [0x20bc13b8aba5dc20bc13b8a520bc134f44b2f4520bc134b220f08b120bcf16820bc13cc8b420bc13aba5f8220bc134a5fd23f209f9420bc9f7120bc1920f5fb1,0xfd1b6bf20bc820bc134f93b220bc134f30b220bc34f9bb220bc134f437f5e20bc134b2f35209f0020bc9f6020bc1920f4fb120bcf85820bc13f1e820bc18b02b,0x7bc13820bb2bbb02f0fbbb0201f8f820bc13da7b0b6201372013fd408720fd409138bff5a20b120ca34c8b2bfb620b1b62034f73b2be2134c87f332014b8720f,0x8134c872013cc8b0b42013720fd40a134b2fd40b20b12013fd19f8f3320134aba5b0f3320134a520134fd40cb220f5f134c87fd40d20134b2f6020134c87201,0x34f73ba52013f1e4c8a520192b71392013da920134fd40eb220134fd40f72013fd4104c87fad0134b2f2f0134b88b4f2f01347]
def rd7_22:=mD WD WP 416 105 [0xf2f0134af205bff2f0134a5f2f013c68f2f0134aba5dcf2f0134a5b0b320fd411b1b420f63b1bfb3fd14d0134f99b220134fd4127b420134f99720134f99ba5c,0x9be2134a5c9d3209c920f0819c92013cc7c9b42013aba520134fd413a5c920f5f1347c9f00208c9f602019c92013f1e7c92018c92b7138c920f1a9c92013da82,0xca13f2c720ca134af5c520ca1cf34a5fd156b62018b620fb09b620cac7820ca13fd1b27fd15620ca137fd15620920fb0cab120fb0920ca134afd2455fd1a920,0xca134a5fd122b320cac78c120ca920ca134b87b420ca134b220ca134af205bf20ca134a520ca13c6720ca134aba5dc20ca134a5b0b32013f2c4af5c5201cf3f2,0xc4a5b620c79bfb62018fd264b620137fd19dbbbf201f2c82013fd2468fd264201382013f2cc682013f2c4aba5dc2013f2c4a5b0b3]
def rd7_23:=mD WD WP 417 113 [0xb6fd24420134a5bfb620134f5c5fd414b620134a5b6201f658b620c7cf8b62013fd1527b6201cf34f205bfb6201cf345201cff6534a52019201cf3fd15282019,0xf24201cf38201cf34b8b2b4201cf34b2201cf34f205bf201cf345201cf3c67dc201cf37b62034fd415a5b620c734b87bfb620c734b2b0b3b6203f257b62034f3,0x27b6c12034b87b4b6c12034b2bfb3b6c1203c67b0b6c12037b62f10134b8b2b6be20134b2b6be2134b8b2b6be2134b2bfb62014b87b62013c67b0b620137b620,0x134f44b2f45b620134b2b620f089b62013cc7b0b4b62013b2b6201fd1aa34b2b3b6f822019f71b6bbb6fd416bbb620f5f9fd1b6bfb6208b620134f93b2b62013,0x4f30b2b620134f43b2b6201f8f34b2b6f5e2018f60b6bbb620f4f9b62013f1e7b62018b0f3520138b6b3b0b62b79b620b1b62b1b0b62f0fb1]
def rd7_24:=mD WD WP 426 25 [0xb62013da4a5201fd22037201f4134fd2597fd41720134b2fd196201f419201f4134b8b2b4201f4134b2bfb3201f413c67b0201f4137fd4182018bf20134f7d72,0x13c67f2420fd1991347b3f242013fd2428f2420134b8b2bff2420134b2f242013c6b2b0f24201347b0f242013b22f10c7134b87be20c7134b2be2c7134b8b2b,0xe2c7134b2f6e20134b87f6e20134b2d320c734b87d320c734b2bf20c714b8720f08c7134b2201fd153820c7134f30720c7134f43b220b7c7134b22bb20c713da,0x8b4fae20137be2134af5d5fd1662014b8a520134fd4197fd41a20134720f08134af5d5b42013cc4b2b3b42013fd2654a5b3fd162b42013820134fd41bb220134,0xfd41c720fd41d1347fd1622013fd2668b3b420fd267138fd41e2092013fd163b87b42013fd163720134fd24872013fd164b87b42013fd164720134fd41f7f68b,0xe21347fd42020b1f6820f08b1]
def rd7_25:=mD WD WP 410 121 [0x20f0c13fd2564a5fd1a020f0c137fd1a020920fcbf0cb120fcb920f0c134fd1587fd15d20f0c134b2fd15d209fc920f0cb120f0c134b8b2b420f0c134b2bfb32,0xf0c13c67b020f0c137f4d013f257f4d0138fd2362b3bf201f2582013fd421820134fd4227fd4232013472013f25c68b02013f257fd1ad0134f32b2fd24a2013,0x47f002034f3272013f32b87b420134f327b420137fd123201348fd12320134b2bf20134f3272013c6720f1c1fd11834720b120f1c13fd268820b120f1c134b87,0x20f1c137b420f1c137bf20f1c134720f1c13c6b2b020f1c1347b020f1c13b220fcc134b8720fcc134b2c12f10134b87c1be20134b2c1be2134b8b2c1be2134b2,0xc120f1d34b87d3c1209b4c12018bfb3b4fab20134b2b3c120f08b1b4c120134f565b4c12013cc45b3c120134f30a5c120134f43b2c120b7134b2c12b1]
def rd7_26:=mD WD WP 386 103 [0xc12013da4a52f10f1d134b8b22f10f1d134b22f10134f987d32f10134b87d32f10134b2b42f1014b87bfb32f10134f447f452f10134720f1d134f577d320b1fd,0x11e20134b8b2be20f1d134b2d3be209fcdb3f6fb320fd2699fcdbe2134b87f6fb3f2ebe218be2f1d139be2f1d134b2be2134f987d3be2134b87d3be2134b2b4b,0xe214b87bfb3be2134f447be2134afd1255f86be2134a5f45b3fcdb3be21fd4249f6fbe219be2fd425b1fd261be2b1be2134afd4265fd427be2134a5be2fd269b,0x1be213c68be2134aba5dcbe2134a5b0b3201fd24b34b87fd15f2019bf20f1d1820f1d134f44b220f1d134afd1255f8620f1d134a5f45b3fd1512134b8b220fce,0xbb201fd1609b4d32018bfb3d320134f44b2d320134afd1255f86d320134a5f45b320fce9d32013c68d320134aba5dcd320134a5]
def rd7_27:=mD WD WP 424 12 [0xb0d320134a520f0814b8b2201cc920f5f19201fd11d9201f1e9bf2014f44b85f86bf2014720f6734b8a5f00201b1f00209f60201920134f44ba5201f8534b8a5,0x2b719201f1ab1201da820134f44fd125520134fd428a5fd1b02134b87fd12420bbfd124209201fd1aeb1f86f452013452f4e134b8a5201fd161b120f4e134b22,0xbb20f081f16b120f08f531820f08134af56520f0813cc4a520f081fd25337fd42920f081820fd42a920f08134afd42b5fd1b420f08134a520f0813c6720f0813,0x4aba5dc20f08134a5b0b3201f1634af565201f163cc4a5fd19a20137201f1634aba5b0201f1634a520f53134af56520f5313cc4a5b4201fd24d37b4fd24f2018,0x20fd26a9b4fd24e20b1b4fd250bbb42013f807b42013fd15472013ccf807201382013ccfd1548fd2222013cc72013ccc645dc2013cc7b420134f30a5b4f5e201,57942130882168]
def rd7_28:=mD WD WP 387 26 [0xb4f0020134a5b4f00208b420f4f19b0b42b79b420b1b42b1b0b42f0fb1b4201f1a820fd42c1820134fd42d720fd42e134720134fd42f720fd4301347f71201fd,0x4319f7120fd4321820fd4339fd43420b1fd1a3bbfd2322b3201fd4359fd4362019bf20134fd4377bf2013fd4384b2bf201fd43937bf2014f43b2fd43a201347f,0xd43b209bf2f4e1b1bf201fd1619bf201da72013fd43c8bf20134f307bf20134f9bb2bf20b7134b2bf2b1bf201f1a920fd167134f30b2fd1b720b1fd26b2013c6,0x4b2f9a20134f30b2fd1b82013c64b2b020134f30520fd43d134f30a5fd26b20b1fd1b8b3fd1b820134b220134f30ba5201fd43e3c64a520fd16734f9bb220fd1,0x67134f437fd43f20134b2fd440b3fd441013c6820fd442bb2013fd4438fd1b720134f43b2fd26c2013c64b2fd2272013720fd444134f437fd26c20b120fd26a1,0x3c64b22b7b1201f1ab12013da8]
def rd7_29:=mD WD WP 240 27 [0x20f6d134a52013fd15e8f0020f6d38f00203fd15e8fd44520138fd446b3201f1efd2578201f1efd1ac820b71f1a3820b7f361820b713da72b71f1a372b7f3619,0x2b713da8b02b71f5538b0f812b718b02b713f7f7b0f422b7134520b71f5534a5f8120b71820b713f7f7fd26d201372fd447b7b12b71f559fd4482b719f81b32b,0x713f7f8fd26d2b7138f42b32f0f1f1a92f0ff36192f0f13da8201f1ab1b0fcf20137b0fd155bbfcfbbfd155b320f3613da8b0201fd19c37b0fd11c2018b0facb,0xbfd11cbb20fd44913da8fac20b1]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++((rd7_3++rd7_4)++(rd7_5++rd7_6)))++(((rd7_7++rd7_8)++(rd7_9++rd7_10))++((rd7_11++rd7_12)++(rd7_13++rd7_14))))++(((rd7_15++(rd7_16++rd7_17))++((rd7_18++rd7_19)++(rd7_20++rd7_21)))++(((rd7_22++rd7_23)++(rd7_24++rd7_25))++((rd7_26++rd7_27)++(rd7_28++rd7_29)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 373 113 [0x60cd134a5f3760b1f34b3601d29d86019f11b36013f078f2260138f23b360134f177f7e601347c3b3601bd9c260196013c5860134c07b5601347c4b36013b986,0xbc13860134c87c9601347b6b360c7b1c160b160134b87b4601347bfb36013c6860134ba5b060134a5b060134520bd3b94a520bd34c87c920bd34720c7b1c120,0xb12013f628f3e201bd38f3e2018201d1bd9201d1820134f977f39201bd347f392018f1bb3201f70bd9201f708fd44a201bd9201bd34b8b2b4201bd34b2201bd3,0x4af205bf201bd34a5201bd3c67201bd34aba5dc201bd34a5b0b320134fc8b220ce134720f83b1c2203b98c22034c87c1c220347c220134b87]
def rd8_1:=mD WD WP 410 59 [0xb4c220134a5c220134af205bfc220134a5c22013c67c220134aba5dcc220134a5b0b320bc13c572013c54c8b2c92013c54b2b6b320c7b12013c54af5d5f68201,0x3c54a5c1b3201c54b8b220134f577f2e201347f66b32013c5c682013c54aba5dc2013c54a5b0b3b52134c0b22013b9920bc13820134c0c8b2c920134c0b2b6b3,0x20f31b120134c0f97b2fd16520134c0b2f03b3f0320134b220c7134c0720134c0af5d5f6820134c0a5c1b320134c0b8b220138b420134c07b42013720134c0f5,0x77d520134c0b2d520134b220134c0af205bf20134c0a52013c6820134c0aba5dc20134c0a5b0b320134f50720134f50b220134c0afb15f7220134c0a5f51b3f5,0x120134b2f4ab5b3b5201fd0fe8b3f1bb52019b52fd25cb1b52013f847b3]
def rd8_2:=mD WD WP 422 71 [0xf2eb520134a5f42b3f42bbb520134af495fd25eb520134a5b520d69b3b52134adb5b52013b94a5b520bc137b520134c8b2c9b520134b2b6b3b520c79b520134a,0xf5d5f68b520134a5c1b3b520134b8b2b520137b4b5201347b4b52013b2b520134af205bfb520134a5b52013c67b520134aba5dcb520134a5b0b32013b94adb52,0xbc13820134c87c9201347b6b3f9520134a520134b8adb5b4201347bf20134b2f1220134a5f122018b020134db52013fd1204a5f3a20138fd44bc4b3201fd1a7,0x8fd44cc420192013fd1217f66c420138f42b320134fd0bfb2f51c42013472f96b1c42013b98c420bc137c420134c8b2c9c420134b2b6b3c420c79c1c4209c420,0x134b8b2b4c420134b2c420134f205bfc420134a5bfc4201345c42013c64a5c420134ba5]
def rd8_3:=mD WD WP 434 74 [0xb0c420134a5b0c4201345f142013b94a5f142013720bc3b98b620b12013f2b92013f2b720134f987f4b2013b947f4b20137f64b32013f2db982013f2d7fd44d2,0x13b982013b9c672013b94aba5dc2013b94a5b0b3201f0a37f09201920bc34c87c120bc34720bc134b87b420bc134b220bc134af205bf20bc134a520bc13c672,0xbc134aba5dc20bc134a5b0b3f5a20134c8b2f5a20134b2b62034c8720134c8b87b420134c8b2f33b3f3320134b220134c8af205bf20134c8a52013c6820134c,0x8aba5dc20134c8a5b0b320134f73720134f73b2fd44e20134c87f2f0134b220f63bb20134f997c920134b87c9b420134b2c920134af205c9bf20134a5c92013c,0x67c920134aba5dcc920134a5c9b0bbb620ca9b3b62013f2c8b3b620134af5c5b6201cf34a5]
def rd8_4:=mD WD WP 422 72 [0x201cf34a5b620c79b6c1209b620134b87b4b620134b2b620134af205bfb620134a5b62013c67b620134aba5dcb620134a5b0b3201f41820134f7d7f242013472,0xc7134b87b420c7134b2bfb320c713c67b020c7137fae20920134b8af5d5b4201347fd16620134a52013fd2558fd1622013820fd267b120134fd16372013fd16,0x447f6820134b87f68b420134b220f0c92013f25820134f32720f1c1347c120134b87b4c120134b2bfb3c12013c67b0c1201372f10134b8b220134b8f577be201,0x34b8b2be20134b2be2134b87be2134720f1d134b8820134b8f98b2d320134b8b2d320134b2b42014b87bfb32013c6920134b8aba5dc20134b8a5b0b320134f44,0x720134f44b220134b8afd1255f8620134b8a5f45b3f4520134b2b420f08b1b3b4201f169]
def rd8_5:=mD WD WP 308 68 [0x201f1634a5b420f5319f9a209b420134af565b42013cc4a5b3b42013c68b420134aba5dcb420134a5b0b3f82bbf94b32013fd2548f712013820f5fb1f66bf20b,0x1201fd15a8fd1b6bf2019f9ab320134f93b2f45bf201347201fd11d8bf2013c68b0bf201372013c64f30b220138f422013c64720fd167b12013c64f9bb220138,0xfd44f2013c647fd1b7b32013c64f43b220138f9a2013c647b0b3b02013c6452013c64ba5f5e20134a520f679f00201b1f00209f60201b120f4fb1201f8592013,0xf1e82019b020b7139b02b120bb2bbb02f0fbbb0201f1a9b3b020f3619b02013da7b3]
def rd8:=((rd8_0++(rd8_1++rd8_2))++(rd8_3++(rd8_4++rd8_5)))
def rx8:=t16 rd8
def rd9:=mD WD WP 157 61 [0x60134a5201bdb1c220192013c5820134c07b520134720134adb5c420134a52013b9820bc13820134c87c9201347b6b320c7b120134af5d5f6820134a5c1b3201,0x34b87b420134720134af205bf20134a52013c6820134aba5dc20134a5b0b3]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [33633445]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 0 rB s7B s7L (zS 48 rB s4B s4L (zS 0 rB s11B s11L (zS 0 rB s14B s14L (zS 1 rB s15B s15L (zS 1 rB s0B s0L (zS 4 rB s3B s3L (zS 33 rB s3B s3L (zS 32 rB s16B s16L (zS 8 rB s4B s4L (zS 1 rB s17B s17L (zS 1 rB s21B s21L (zS 0 rB s26B s26L (zS 32 rB s28B s28L (zE 2 4 rB s32B s32L (zE 2 5 rB s33B s33L (zS 17 rB s4B s4L (zE 2 3 rB s39B s39L (zS 32 rB s1B s1L (zE 4 5 rB s40B s40L (zS 0 rB s17B s17L (zS 0 rB s4B s4L (zE 0 5 rB s21B s21L (zS 0 rB s4B s4L (zE 0 4 rB s41B s41L (zS 32 rB s3B s3L (zS 5 rB s15B s15L (zS 0 rB s17B s17L (zE 3 4 rB s42B s42L (zN)))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 699 4194303 42 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,1099511889920,70368760954884,4503600701112576,0x400001000004000,4398047559680,281475043819536,0x40000100000400,274877972480,17592190238721,0x4000010000040,72057611217801216,1099511889920,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,16777215]) [1024,2048,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728,1073741824,2147483648,4294967296,17179869184,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,2,4,8,16,32,64,128,256,512,4096,8192,1048576,2097152,268435456,536870912,8589934592,34359738368,562949953421312,4503599627370496,9007199254740992,0x1000000000000000] rC1 rK1
  have l4:=lSF2 rd4 0 [] (dH rP 0 0 []) c (LN0 true rT 3)
  have n4:11=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 11 rx4 (dH rP 28 79 [0xfd0000fd002fd0030b2f60f60990fd0005f61f61f625f61fd007f61fd2c0fd2c000f62f62fd0080]) c l4 n4
  have l5_1:=lSF2 rd5_1 11 rx4 (dH rP 17 45 [0x3fd0071f0ffabf78fab61f79f79fabf79f78f63f8cf63]) c l4 n4
  have l5_2:=lSF2 rd5_2 11 rx4 (dH rP 4 8 [4173381053]) c l4 n4
  have l5_3:=lSF2 rd5_3 11 rx4 (dH rP 0 0 []) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:194=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 194 rx5 (dH rP 183 92 [0xf34912f60fd0100c74fd0135b2b22e2c26622c2c200fd2bcfd01515f60fd016fd0170f611f62fd01800fd019f8d0024f3420f64c7c20fd2c00160e2660e8660e,0x660e16c704fd01b00f6500f8d4e0fabf781fab2f342f780bf0fd01e0700fd0201f63166f8c1046c7f8c05f63336f646f64f64c766f7a62626facf646e1f646f,0xad2663faef646e11f8efaff8f0fafc9fd2cd300f8f910e060e0336f7bfd2cdf7bc70f35f7a010fd0241fac0c7f64]) c l5 n5
  have l6_1:=lSF2 rd6_1 194 rx5 (dH rP 180 68 [0x4cefad0f9000cefaef900e0fb09b2b204401f1ef910323f92fb1fd2d422332e1f92fd2d52363fb20f926340403fb13b2b24b2f91cb00fd2d5c74e0cb440046f,0xd2d4fb2b2f910f1e3100110e010e46040e13063030e2404990950e099d64fd02904c94c9440655fd018fd029fd0190f12fd2d9fd2dafd2d900910091e05511f9,0x3fd2dcf0af939fd2ddc90fd2dc0036fd02c0066fd2dac9c9fd2dd94fb3b2c9fd2e00]) c l5 n5
  have l6_2:=lSF2 rd6_2 194 rx5 (dH rP 166 94 [0x591fb3dc1fd2e1fd0105f7cfd2e00c7f7cb2040102303fd2e3120fd2e356b2b26c7d5fd2e4fd2e4cbdc4b295f60b2b29fd000fd000b2fd2e1b25b55fb4fd2e6c,0xbfb4fd0304fd2e65f7cd5d54d5d56166fd2e704660fd2e769c79f664f94f6646064cbfd2e4fd030fd2e9fd007fd00766f94fd0306e1fd2ea6564010e110e0b20,0x460e360e0fd008fd008161e0d5616fd2eb166fd2ecfd2e9fd2eb0fd2ecc7b25b246f0bf1e6404051f07b2fd018f079]) c l5 n5
  have l6_3:=lSF2 rd6_3 194 rx5 (dH rP 168 127 [0xb2540450e0cb4e0cb06fd2edfd0340fd0135fb5fd2ed61f541fd018fd036fd01851f12fd2effb5fd0375fd2e1fd0175fb601f0acb0fd019fb621e05500f051fd,0x2f10fd039fd2effd2f20fd2f3fd2f20f120e15fd2f4fb7050fd2f45105100f0305fb4fd2f6fd007fb805bcfd2e60fb611f361055b2f36100f7dfd0080fd2f9bc,0xfb8f0a00f62cb6603fd002fd002fd2f3fb7fb96fd2f6fd2f90e12303c9969c7c7c4fd040c71b2f93fd2dc1b2491e1b2b21255fd2fcfd2fd1fd2fcf953fd2fd]) c l5 n5
  have l6_4:=lSF2 rd6_4 194 rx5 (dH rP 172 56 [0xf25f9500f8d3056f25c73fd2ff360e410e0336f10fd2fff963404fd044fd04403042f64b2e00466c7010e110e018f97cbf96f9764e0606e0218fd0466e033261,0x16622cb0c766336fba6fd30366fd04788f97f96fbaf64cb66303e063fd30330e040b2f664fd0306fbbf664fbccbf66fbbfbcf94fd030f66f664e4cb44fd0484c,0x9e0fd048fd2fccbcbfd04894554e0c999fd2fd4e01101001010e0b29]) c l5 n5
  have l6_5:=lSF2 rd6_5 194 rx5 (dH rP 225 11 [0xfbbfbd0fbcfd307bc496fd308fd0070fb3b2d59b766fd030fd30900f673fd30afd30b6040fd2e0cbf95cb6006fbdfd307fd308fd309cbf96c7046440066d40f9,0x8006610e060d4060e114bd004005fbe50fbe660040e09fd30e50fd30ef99f99004910e09009fd04c050fd04cf68f6800fd04c0e560f6800fbf650e090e160951,0xf6800c90d40f995f980e5f680e060e16f7e110e210e111f7e10055fd2c01e1f980e0fc06f9afd315006d40e4f990e160e1f9a0050096fbffc00e16f9a626e2,416079982819]) c l5 n5
  have l6_6:=lSF2 rd6_6 194 rx5 (dH rP 134 68 [0xbd5fc1fd3170fc11fb5004fd318fd318d5466160fd3196e1f966fd31af96fd31bc76fd31c6fc2fd31e66fc16fd3186e2fc36fd320f9b6fd322fd32362626fd,0x324fd325f96fd3262663fd327fd3286e1fc3f9bfd323fd32566fd329bbfd32af966fc46fd32cfc56e3b2bdfd2ef40fd32efd32e6fbdfc3cb0fd320f656fd3070,0xf9b0336c956fd322f35fd30846fb6fd3234fd309f7ccb9fd3241696fd3250040e04]) c l5 n5
  have l6_7:=lSF2 rd6_7 194 rx5 (dH rP 194 66 [0x2f34080fd32fc7f59fd32f2c7cbc7626c76e6fd326ce040400fd330fd33109fd33260e1fd31bfd32a66fd330fd327ce0fd331fd328bb0fd333fc60fd31cfc4fd,0x335fd3366e14fd337fd3384e0fd33906fd33afd33b6466fd31766fd31966fd33cfd33dfd337f594fd333fd3384f59fd33e400fc2fd32c4fc64f5900fd31efc5f,0x59f59fd339fd33e110f9c0f9c01150090e2bd0e1bd0e04fc7fc70e04bd0bdfd04f5544bd004e000fd341fd2d9fd2f2fd050bdbd0f9cfd051bdbdfd342bdfc8bd,0xe04bdbd00fd0520e0bdfc8fd341010e0fd050fd0520e14bdf9d0f9dbd00b20462]) c l5 n5
  have l6_8:=lSF2 rd6_8 194 rx5 (dH rP 104 41 [0x50060e2609909955440e0f9e0fd348009099c90e0fc909fd348f9ffcafd34dc900669fd2f409f9e909f9e0fd3480e02c70900900fc90f7f0e09f7f00f9f3e00e,0x22550e1bbf1700bb060bdbd00fd3504fd3514042]) c l5 n5
  have l6_9:=lSF2 rd6_9 194 rx5 (dH rP 105 69 [0xfd350fd351fcb010e110e06fccfcbfccf6500fca00f80bcfca0fcd0bd00bdbcfcdf800e4f6564050e44040e0fd3570e0fd3570f81bc0fcd0c9060040f810e2fc,0xa0100409040e4bf030e1fd0030e2bf006fd35bfd0550fd055fd35b0405500fcefd35d]) c l5 n5
  have l6_10:=lSF2 rd6_10 194 rx5 (dH rP 112 84 [0x10e14660e0600fd35dfce0e01cb64fd35e0fd35e003b2b2550600bd99fd0560fd04ffd35f6c7b2bc00fd35fbdfd3602c7bcc76fcf9660b900c9fb8bdbdfd35bc,0x900fd360fcf04fd362fd363bdfd362fd3630e1c96005060fd364660e360e3cbc9cb0e6fd364260660600]) c l5 n5
  have l6_11:=lSF2 rd6_11 194 rx5 (dH rP 75 14 [0x90010fd058fd36569c90b90e0fd365fd360fca2c7c99fcf90e04f69fd367fa00e3fd367f69fa0004c90e099431bd3b60f966fba0fd05b0e480e1fd32f0020e43,0xfd05b20e066060]) c l5 n5
  have l6_12:=lSF2 rd6_12 194 rx5 (dH rP 120 75 [0x655660e1602c70fd36a20033660e24f16daf16f170e0440e3440e14f694e10f164cefd36b40400fc9044044bd0030c7df44fd044bbcdfd33e0e1fd35ece0e33f,0x900cefd36ef9df7f0f9fbb05009500fd044f9c05e00050e21521fd36f1fd36f0e110e2fc710]) c l5 n5
  have l6_13:=lSF2 rd6_13 194 rx5 (dH rP 57 13 [0xc30100fd3411fd3420fc80e2f9d0e120c0befd370f9efd3710e0fd3720fd3480e6f9fc8fd064fc9fd0640e0c8fd370c8c8fd372bdfd34dbd0fd3700112fd037f,0xd065fd3719500]) c l5 n5
  have l6_14:=lSF2 rd6_14 194 rx5 (dH rP 30 55 [0xfd3720e0dd0e210e3c8f7fc80311fd067c012fd37371bd311f0f0e5]) c l5 n5
  have l6_15:=lSF2 rd6_15 194 rx5 (dH rP 18 30 [0xe2fd065130e021210c8c30fd06800]) c l5 n5
  have l6_16:=lSF2 rd6_16 194 rx5 (dH rP 53 116 [0xf800fcac8c8fcdc001010ef50fd357f810fd06930e4fd3750e5dafd06a0e320fd3750e230e1fcab00fd06cbdfd06dfd3773fd06510e220e1ce03]) c l5 n5
  have l6_17:=lSF2 rd6_17 194 rx5 (dH rP 50 80 [0xbef350b21fd016fd01620eefd024030bd06030e1fd375001100fd06e0e427123300b20040440e1]) c l5 n5
  have l6_18:=lSF2 rd6_18 194 rx5 (dH rP 28 61 [0x110fd06f0c00e2fd35b0e3fcefd35d00fd35e00fd37000fd3780010fd35f]) c l5 n5
  have l6_19:=lSF2 rd6_19 194 rx5 (dH rP 39 92 [0xb25fd378fd065fd065fd0171100fd360bdbd0fcf100b20fd36200fd3630ef91f0f00fd379fd379fd37a0e3c80110]) c l5 n5
  have l6_20:=lSF2 rd6_20 194 rx5 (dH rP 32 62 [0x3fd365b6fd070b60fd37a11b21e250e0ce00fd3670fa00c800440e412fd37b]) c l5 n5
  have l6_21:=lSF2 rd6_21 194 rx5 (dH rP 42 75 [0xfd37b00fd373fd3770e11320e051500be40e4f0f1bde010e3fd372bdfd0560e62030e5220e9]) c l5 n5
  have l6_22:=lSF2 rd6_22 194 rx5 (dH rP 14 32 [0xef40fd37c0fd37c11b21fd0710c80e6]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10)))) (LNa (LNa (LNa l6_11 (LNa l6_12 l6_13)) (LNa l6_14 (LNa l6_15 l6_16))) (LNa (LNa l6_17 (LNa l6_18 l6_19)) (LNa l6_20 (LNa l6_21 l6_22)))))
  have n6:1471=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 1471 rx6 (dH rP 1762 121 [0x110606e0f55f606e096966bf0961c461fd2bc66526e0f61f626e100636f8d00226622002c2c2b2b22e2f7824966921fd073212f7925f63f8cfd2c6f7a1166010,0x12fac6626636361bf0326636fd0746e100636fadb20b203362660033b2b26626f5a2fae662663c463266326e1faf0660e66e00e060bf0e3f8f0fd2cd06060e3f,0x7b0e5bf02f90020e3b220e2220e3336266b23b236233636363c4b236226826e0fb0b200b2b2002b82e14f91f924fb100f60f78facfae0088fd2d4f34fd077fd2,0xd5f342020e022fb2fd2d7b200b2b2006c2664726006466006e20606e041e26f551e3fd2d86113c41e0fd2d93fd2da00160056f93b210b202b20113113100fd2d,0xc10051e0fd07812fd2dd1fd2defb31313663362623366112fd2d46e1f5a6e321162626e0336fd2e13e111919166f5afd07400660056f7c6e3c4626e226266262,0xfd2d56626262626e3fd2e3b260b206b20911966200660036e1336226622662626e2fd2e46e1262626262626e22626262626266882f5a2f5a2f5a2f5a266f5afb,0x4fd2e6fd2e7f94fd2e966fd2eafd2eb6fd2ec6fd2edfb5b262bf0e0fd2bc2e060062f8e020b222921fd2ef129b5322366220bf024dffb6fd2f16060e290b5001,0xfd2f20630c40060fd2f30e660b20e0b80e110902030e4620e66f379119366fd2f4663c4625607066c26f796600336e0fb762f6396299fd2ddf6afb46fd2f6f6,0x1002fb81b51fd2e6200662fd2f820602f62fd2d89fd07bfd2e76216126fd2f9f8cb511f94626c2962969b3fd2e92316526161fd2ea0e024b3fd2eb2005bf6060,0xe06fd2c666006676e07fb266c96fd2de6e0b36e0fd2ec6fb60066006e0bf600fd2fb206020b744b3fd2ed400460603fd2fcbf0df0fd2fd664040e0f8df7afadf,0xaf60f7b0644fb0bfbffd2d79f93fb39fd2e1c7f13f7cfd2e3fd2e4fb5c7fd2f100fb7b2e01091f1e1f55010f55b2b21e0f95413113fd2ff0014003fd300f9711,0xb2e0103e02106019191b2b21210021003fbafd303b20b2006b70e4fbb090010230020e3cd0e070e03b8b80e0b2b8bf6fbcb8fbdb8b20b20330f3706f37f37911,0x93fd3072fd3082fd3093c4b2b23fd30a070fd30b48f98fbe224fd30afd30e4f9916991e2fbc1f1e00b2b21e0f6841e00043fbff7e16113e11fbd330011b2b212,0x13fc0f9a60e0b80b70e210fd31502020e3fc10e1b2fd317b29fbbf98f08fd318b2b2740fd3190b2fd31ab2f9590fbeb7f680066c9fd300cbc96fbacb6cb00f,0xd30acb7fd31b0660fbfcbfc0cb00cb7e0440448033404034e07004bf9f9749c7fd3034c7440cd04fd30ef990440f7e4f9a440fc104b2e06b20b52e055b2b2992,0xe0fd31c2491093223200fc22004fd31efc3b8b5b20b200650e690e090b500100230020e3cd0e070e0cdb206b20fd320fc2090193223b2b24f9b070fd3224d6b5,0xb5fd324b8b2b255fd325fd32699224f9bfd3274fd32821e03311fd0731fd3241fd3291211fd07f1b2b21255fd32afc411001e1001fd080fd0801e15599fd32c1,0xfc5fd32e0fd325b200fd32ffd08191b20fc2091fd02c4fd31c00fd326fd08211fd33211fd33319b21e3001fd083fd0831155fc6fd335c9cb0fd31ec906e0f82c,0x96c900f9bc9fd02cfd3366c9c96fd32acbcbfd02cfc5c9c9fc6c9fd02c94049d609cd9554e094c9940fc3909e0f469c7990cd09fd327fd32849e0fc44e0fd32e,0x99fd335fd33719119b51e261fa1b2b21e0fd33941e00041fd33afd33bfd33c696699066b51661c41156e0dcb86e0fd33dfd33e6e2060636e1f9c61906112b269,0x1191b203223fc700fd34140036622f1ef1e1e1fd342f556622fc8fd344f9df83fd346f9e6163123160fd342fd348001161b5fc70106fd349f60154050661e2b,0x21b21161612131311bcb23fd34a1e1fc9616f9ff611e3fd33db21b211dc1fc81fd34d1e1bcb21e0b51fd34ef7f41b2b5b5b2b8b5fd350fd351221144f62f6899,0xfd010fd010fd339fd33e55fd2d8fd344d5d5fcbfcc64b29b29e06646556f9d46e0fd354411f80610056461e561601bf1021fcd1e1fd35700160056f81]) c l6 n6
  have l7_1:=lSF2 rd7_1 1471 rx6 (dH rP 1529 11 [0xb211b591b2012091b29112001600361e4c41616121121616fd3591961b5b2106fa1116b2e060966f2bf2b0fd35b0fc791fcebc0d5b2fd34afd0891fd34dd51f8,0xf383223114fd35d070fd35e4dffd35f6fd3606fcf0e11010e210d430010e561b5b2f2b61016006b500b20e210902030e760b700100fd364001101fd365fd366,0x110bf11311fd367113c41f2b5107016c21e061e0d5616fa0c4616f55fd36912c42fd36a001611b5211fd36b6fd36c61561b54005fa16fbf6c96e3fd33a6e0060,0xfd346cb6e0fd34efcb6e4fd35ffd360060fd36466006fa1661fd36ef5541010fd36f64e00046fa16dc5fd33bfd370fd371440fa10fd37266f8df7e4949e0c7c7,0xfd33b66f9c0f930f9e44f9ffd08bf7ffccc7f81fd359c7fcf00fa0b2e06b202f1bb2b2112e0fd3732401193223200fd3742005fd375fd37621e2b21b21b21b51,0xb2311fd3771f07120201e09191fd3781b2b21210021005fd379fd37a00bcb8b20e0b20b50060b70e81090e010d40230020e3cd0e070e05b20b26b2b2b8f180fd,0x37b0fd374229101e03223b2b25fd37c070fd37d4fd08e224fd37cfd37f4fd380b8fd38166fd377b800b8fd382fd383f7969691fd384fd3851fd073b2b25fd386,0xfd08f4f07fd387fd388fd389fd38a224fd386fd38b411011001e0bf11001f05f0521e5fd3871f1221fd38e1fd38ffd3902b5990022005e0969611b5fd3912e2f,0xd38855fd392fd393b200fd394fd090b2fd396b51b200fd374fd3730f03b2f79b51fb94f78b2e0b5fd351fd378b200b255f63b2e19b2fd017b2fd389b25fd398b,0x511b5b5fd399fd39a11d401e30011f36f361e1fd39d11b211f8c1e1fd38a1f0afd39efd39fc9c90fd375cb06e0fd379cb6cb00fd37ccbfb9fd3a0fd2c6cbc966,0xc9fd018fd018cbfd386cbfb9fd38ffd392fd399fd39efb9fb944044fd08e0554e0f0754e3cb990fd376404fa1c7fd37a4c7440cd04fd37ffd380f7a494494fd0,0x194e0fd38bfd390fd393fd39afd39f1101b21e4559e210b23113fd3a10013001e1b5b51fd3a2fd3a301b200150e290900130010e5b2101e6550fd3a410b21011,0x9b53113991107014df11919b5b51fd3a5fd3a616113113c431e0c46131e5fd07f61e16556fd3a711c4b21b21e1616b2b23361311fd0401e0fd09161fd3a81616,0xfd3a9919390019010196fd3aa9010fd0921e06331161e0b21b2155991fd3ab616fd3ac1e0b5b51e0fd33211b2b2551199fd3adfd3ae41e1b25b211fd3af1991e,0x66190901155642c49001fd3a8fd093fd3b0199119196fd3b19001199660fd3a2606c96e200fd3a56006e1c96e3fd3adc966960109fd3b3fd0939190049460fd,0x3b40955fd3b5fd3b694669fa10fd3a3909e0f469c7900fd3a69949fd3a7fd3a966fd3ac9fd3ae921e2fd3b7331e061fd09411b2b2120012fd3b9fd3bafd3bb66,0xfd07f36633061c41136e0f256fd3bc6e310106366fd3bd61696912119fd074b213016911931b201002100311331e12fd3befd3bffd3c01610061610606fd3c1f,0xac0fd3be13105063203b211c431b20fd074101131b29100fd3c21005fd0741e5fd3bc1f251fd07411fd3c31fd3c4fd3c516fd07f96916fd3c69fd3c361210601,0xfd07f1369691b266b2b2061c2116226e026e0006200101064b21031e0f4a0fd074019191310b21e061107014dffd3c7fd3c80066006060e0bf0e1fd3c990b500,0x10fd3ca60ea1c400b20e210901030e511001010010e1660260911966f10115607066c2336f841361005f136fc0fd32a6e4fd3b96e0060fd3bfc966fd3c46e3fd,0x3c70066006f13661fd3ce2060164e00046fd0946f253fd3bafd3cffd3d00fd0940fd3d166fadf9afc4fd3a74c74c7e0fd3ba66fd3bd0f7c0fd3c09f819fd3c54,5485688262532]) c l6 n6
  have l7_2:=lSF2 rd7_2 1471 rx6 (dH rP 1699 4 [0xb2e06b2033b2b266262fd3d2669119606e0f5a320066003266fd3d361b21b21b21bc1b291e1616010fd3d4b2b21e0fd3d5619113fd3d600160036fd3d700b20e,0xb20c4006060e290b50010fd3d80630060e3cd0e070e03b20b26b2b2330fd3d9069191366f1006e0fd3da66b2b23607066866fd3db6fd3dc6e0b866b20b2033f,0xd3dd66fd0913663c4b2b236e086fd0466fd3defd3df6e3fd3e06b26b29923b26212b20063b26212b2006fd3d203b262164faef5a2b26b29b2b2f08b26b221640,0x60b26b2fd3d59fd096fd0912e266fd3da2662f102882e0fd3a8266fd3defd3df2662fd3e1282e1f5a2211fd3e2fd3e36e106cb0c96cb6e0cb006e0fd3e46cbcb,0x6e2cb6e1fd04766fd3e26e0460468033446834e266c7c70fd3d3409fd3d7494f13460cd06fd3dbfd3dcfaf44fd3a9c744c7466fd3e0f64f64fd3e3f13b2e0600,0xfd3372e0002dbb2b22e0fd3e5249119322320062004fd3e6fd3e7b21b21b21091f6b211fd3e8010fd3e9b2b21e1fd3ea1d5141f6613113f2b0014001fd3ebfd3,0xecb22b22b21b21b21b21b2b8b2b84b8f6b211fd3ed12212fd3ee2fd3ef2f66241e1fce1d5141f661121212124f66fd3f0f664fd3f1b21b59b2b5919191919191,0x9191b22b22b21fd3b7b2b81b2b8b2b85e012212fd3f22fd3f32fd04824121212124fd048fd3f4fd0484fd3f5b2e01031e0f6c2102019191b2b2121210061002f,0xd3f6fd3f700b8b860b80fd09ab70e010fd3f8020e3cd0e1b2fd3f99b2fd3fab2fd3e89f852fd3eefd3f2f37b7fd3fdb2060e0f674fd3e50fd3effd3f3b7fd3fe,0xb2f2bb29fd3ea9f56fd400b2b2f674fd401fd402fd403b2d59b7fd339fd4040e0fd3e6cb0c9cbfd3ebfd3f0cbcbc9fd3f46fd3f6cb6e0cbf67fd405fd33acbfd,0x3b9cb6006cbf67fd3fdfd3fefd401fd404f67f674e1c20404e1cb0e0fd3e74094fd3ecfd3f1449fd3f5c7fd3f74c74fd09dfd09dfd33b4fd3ba440cd04006e00,0x60c20060d400fd4080fd40906060e3fd09e0e1b51fd40a0fd40b001fd40c75900fd40d9fd40efd40f756fd410fd41103002fd41273b2060e090103020e570e03,0x60b70060e2200b51fd413001fd414b3510fd4159fd416fd417c95fd4180fd419d51fd41ab6510fd41b00fa2fd41dc9500b20e06060e2fa20d40fd41e0660060e,0x3fd41f0e0fd09f0e0506b20b26b29b26b26b20065e00b5090fd410060e59b596900d590b50b5b5600fd420600600fd09f00fd42190fd422fd408fa200fd423d4,0xd4b211b20fd42410e03113100911070155f8f1e3fd4081d4010fd40e1e1fd416001fd425001d4fd426fa20b50fd4270010e060fd40960e3610060e3fd4280e0d,0x40e0d41e10fd429101e200fd41610fd42a0fd42bfd42c06fd2cd1fd31501e2fd3f8006fd4096d4d40fd411010e5100fd42d100600d400fd42e900fd42f9fd425,0x475100fd430b51475006e00b20e060e630e060e2c40e310fd4316fd420fd42d06fd432b33b2b200116626fd433626e22663366b266b206209119002003660706,0x33626626e00e36fd43400b20e06060e160e1cd0e26d40e670050040cd060fd09efd09d0e6fd41700fd41a90fd42100fd4260fd42e600fd432c700fd4340e2b20,0x60e2c20e16060e4400460060e070e16cd04cd00cd00cd0cd0cd0cd0600700bf06f7b4fc104646e3fd09dfd09e0fd40c0fd40f0fd412060e16fd414fd0a06fd4,0x1dfd41f00fd423fd428600602b2006b2020e110fd43502010e610902030e82b20b21b21b21b21b200b84f0bf0b010fd43602010e51e1fd437001400110021002,0xfd43800cdf901b2e01b291fd09a1f39010fd43900110041311390014001fd43acd21b2e01b231e0fd09a1bb0201e091910e11230021002fd43bcd0fd43c09f,0xd435bf00fd0a2fd437f3ffd41800fa304fd43e0cb0e0fd4380e070fd43a0c90fd43b060e1c20e160cb0fd09d00fd43e0e3660fd43ffd440fd441fd0a5fd44266,0xb26fd33cfd383fd3bbfd3dd003366f37fd443f37fd44491193223b800b2300422fd441fd445619fd4461fd447fd0a660b8fd44811b20b211fd0a61fd449010,0xfd44a11fd44b13113bc00b25001fd447fd44c196fd44dfd44ec956b86fd4506e0fd43f626fd4466fd44d66c4626e0fd4516e0f106fd3846e2fd4526e3fd4536f,54356]) c l6 n6
  have l7_3:=lSF2 rd7_3 1471 rx6 (dH rP 1452 35 [0x6e1b20b263362260206622691916e02626e200b230066fd45526262626e226266f54f542fd4562fd45762262fd4582fd459266fd45a6226fd45bfd45cfd45dfd,0x45efd45f66fd46062626e1fd4616fd4516fd462fd46366f10663fd44063611fd44e11366b36e086e4fd385161fd4643366fd4656fd4660e0fd441606fd4476c9,0x6e0fd4516e0b36cb66c26fd3866e00606e3fd09d6fd09d1b5611fd467fd45617f05fd387fd468fd469fd46a9fd46b966b8fd443bffd4499fd457875fd388fd46,0xc233263732fd46dfd45882080fd46e60b20e06fd46ffd4440fd45980f030fd4705040fd45a80446121611fd471b3866b8fd4729bc1b2fd44b9fd45bf6ac956b8,0xfd3896fd473fd474b51fd45c1fd4020dcfd33d00fd47516b89d5fd45dfd07b05fd33efd4761b5b296b86fd4771b5fd45e1b6d6fd38afd4789fd4796996fd45fb,0x3756b8645fd47a16b8361fd460174642c4108fd3de0e1f37fd47b26fd47c00263663c4116e026e1fd3dfb20b20332622626e2c4b236b86fd47d2c4b386226fd4,0x7e26c4b23b262b226e026fd47f662636636e026633fd461b350b2040e1fd09d64006e00c20b260066466b20b206e146fd09df6700fd480f37fd462b3400400f9,0x6466fd481fd482fd4050603fd483fd484660e0fd445fb709fd44cfa09c7fd453fd455fd463f84fd465c7f1344f9cfd38bfd3bdfd3e0460fd09e40f59fd46ef59,0xfd470fd474fd475fd476fd4786fd47c6fd47e460b20b2446646006e107606646e1466446646e1fd485fd486fd48746644fd488fd4894f59fd48a4fd48b4fd48c,0x6fd48d466fd09ecd6fd4426f596fd4486fd45066fd45466fd46646464646e2f59fd46af59fd46c6fd46df5966fd472fd0a76110190911bf01b23113600150016,0x1e561e0fd48e616fd48f1e133210101131311bf03fd4901e000fd4911fd492fd4931e0010010e110e010bf0e010e61fd4940e0f3f20e2fd2d8fd48e50090e111,0x6655009900220011fd496fd497007fd498110110e011bf1100171e0771fd499110107fd49ab21b2133213311fd49b0014001fd49cfd49db211b2019091091120,0x12001e03321e12fd49efd49f10107fd4a011fd4a1fd32cfd38eb26b26fd40afd468f12f120b509f3ff3f91f3fbf0e0fd490fd0a81001fd496fd4993223114fd,0x4a2070fd4a34fd4a4fd4a5bdfd4a6bdfd4a7b200110e01030010e7f3f001fd4a9060b20e210902030e4fd469b70e1100fd4aa00b211b21f400031131f3f11070,0x14bc1e0f2c1100fd4971fd4abfd4ac701011b26b25440709749100113223400fd4ad1174bffd4ae00fd4af0011b5211fd4b07fd4b121211662004001bffc5fd3,0x8fcb6cb6fd0ab7070c97c900fd492fd0ac00776fd49cfd49e6fd4a1fd4a5fd4a60fd4a90fd4aafd4ab7007bf7fd4b4bf0e010fd4b5fd498fd49a40047f055fd4,0xb6bf0e0fd4b70fd4b877fd32efd3904f934fd48ffd40cfd46a0909e000fd493fd0ad00c7fd49dfd49fc7fd4a700fd4ac996f55696966fd3fa65501f55069bf16,0xb203663fd4b9006600566fd4bab56e0fd4bbb200650e490900130020e3fd4bc0e1b26b26b5fd391550f4001f40f400e01b59bf3223994fd4bd070fd4be4fd4bf,0xfd4c0b59090b5fd4c1fd4c2fd4c3fd4c4fd4c5fd4c6b26b25e007017400193223400fd4c79e17466113e1b5fd4c02255009900fd4c82fd4c9fd4cafd4bab510e,0xb502050e120e529002200996611b5fd4c100557fd4cb900fd4ccbffd4cd009fd4ce29fd4cf97fd4d02c49629922690040fd4c2009c966cbc97006f82c96c900,0xfd4c37007c9fd392fd0ae70c907fd4c9c90077970fd4d309fd4d4bf0e0fd4c590049fd4cb70fd4d50955fd4d6bf00779fd4bb949bf009f469c7990fd4bc09fd4,0xc4fd4c69fd393fd40ffd46c0909fd4ca900]) c l6 n6
  have l7_4:=lSF2 rd7_4 1471 rx6 (dH rP 1017 5 [0x2392937fd4d73002fd4d820203fd4d932332137fd4da239293fd4db3321320220230020e330e030bf0e5b200630e0fd077900120e6b266b22291190033220702,0x4fd4dd2233f34f3400fa4fd4dfb265b266911900200f243366330e174003002bf66cb6cb6370606e0c9fd49cc9f17770e1f1700fa47007bf7fd4e03020340047,0x33fd4e1bf0fd4e20bb77fb0bf4f7c4bbfd412fd46d0c70c7e09fd49d9bb0e1bb00fd4df6b700b200fd4e30e0f376091193663600b250066f376fd396660033f3,0x7fd4e36e0fd4e40e1c20e0fd4e3800fd4e5f340e4b5112fd4e6001f400fd4e8f3f0fd4eafd4eb100900b211b20f4010e03113100910041e0f1f1f401100fd4ec,0x1fd4edfd4ee0fd4ef900fd4f09fd4ec100fd4f1b51220630e630e020e2bf0030fd4f2fd4e50fd4f3fd4f40e1332266332fd4e5332030e0b266b2022091190020,0x3200422332e080082fd4f5fd4f6200606264fd3fd0cb006fd0b10e7fd4ebc900fd4ed0e0fd4f3600fd4f50e580e7fd46e400fd4e40e3900fd4ee0fd4f4c700f,0xd4f600b200540e4900130020e660b200d0010902030e140e14006fd3e5fd4f8fd4f9f37b700fd4fb460e260e39b5001fd4fc03060e570e050600b2fd444fd4fd,0x820f03006fd4fe1fd4fff400fd50100fd502fd50311b200110e410e03010e89fd504f3f0fd50600fd507fd5082022b200630e1f340e3fd077900120ec3fd5093,0xfd50a00fd50bfd50c0b2050e090103020e2bf4040e2fd4fb060e0fd5020fd507060fd50b0e2bff910fd0b300fd01b0e6fd50e0040fd4fe0e27fd5030fd5080f,0x650fd50c0e0f920f030e1f650e4fd50f4006b2040e1d00e5bf0010902030e3400440040e2bffb140bf04c24054fd3494fd3aa4fd3c14f65400fd46f00fd5100b,0xf00bf0bf0bf0f650e2fd5110fd5120fd5130f650070bf0f65fd514fd0b4f65fd51500fd516f6500fd517b51fd518010b3fd5140fd5199010e0b9fd515fd4ff00,0xfd51a1009fd50400fd51b00b6fd516fd51c90fd51d09fd49774fd51e00fd51f100fd520fd5210b5174060e030e3202230e1f34fd07700bf0e120e02003fd5090,0xfd52200b3fd517fd4e50fd523fd52420bf030220e02266fd4e523003fd50efd50f2233f34f34f1622006da0e0640da0cb060e0c90fd4ab060fa40e2bffb20fd,0x3fe0fd0b500fd01e0e4fd51c0e0fd5230e17f030e240fb70e090fd4ac0c70fd4df0e0fd2d700fd4700fd0200e2fd52440100fd5269040bdbd041004fd5270042,1028]) c l6 n6
  have l7_5:=lSF2 rd7_5 1471 rx6 (dH rP 1607 55 [0x60bf03230660e2636630037466220e4bf0e040e220e04040e09040c7040e170e04004110160913b2319b260015001e366fd528b266b21191303290fd51800240,0x21133112e0fd5192fd526fd529fd52a66b2b255fd52bb533b5fd07b11b5b59900fd52df38fd52efd52f11fd530131133011c41b51e2f571e0010fd5311fd532,0xfd533b5310b3fd53411b26b26f08f080fd5350fd518910311320922114fd536070fd5374fd538fd539fd53a11b200110e2bf0e1fd53b001010e6fd53c11b5f6a,0x101006fd53e00b2b80e31c400902030e3fc9fd3abb70e2100200b211b202101e2f6a1107014bc1f4ffd53ffd54001166b26b2544fd491fd4c80fd541049103fd,0x52dfd53111320922400fd54211b344001f1366cb6cb6fd0b8b3fd492fd4c90fd49c0fd529c96c96e0fd52efd532b3b3c9c9fd53900fd53fb300b3f13b3fd5452,0x1b521010fd5464004b385fd547fd548fd549fd54afd54bf130fd54c0fd54db3b3f9ffd3ac4f814fd528fd414fd472fd493fd4ca0fd49d0fd52a9c79c7e0fd52f,0xfd53399fd53a00fd5406fd318b29b29e066fd400655060fd54e96b510b2b266fd54fb5663663f2b001660705e06fd550b5fd398b26b26559e1f3ffd4ff9100fd,0x52bb500b5fd5513223f3f0014004fd552fd553b265b20fd55440e0193223100bc99554b9fd04f49b5944b9f3544b9b94e0c25594fd5554fd04f9b5494fd5564f,0x354b974bffd5574fd2f64fd04f9b5494fd3c64f354fd4154fd4739b5b59f35fd4d7fd04ff35fd04ffd4e8fd04ffd51a9b59f359b59b5f35fd558f35fd559fd54,0xfb5b2050e010d50d50b50fd55a0e3b2b200fd55bf3800996655fd551b511b5070b5b9fd55cf3ffd55d10fd55800fd55e9c419fd55f9b9fd5602c4b3fd559fd56,0x196299f382664900104009b9c96cb6c9fd399fd401fd43efd0b9b90fd5520c9bdbd006f82c96c9b6c9b9fd563fd52ec9c900c9c9b9fd55efd5619b9fd564f3fb,0xc0090049fd55cb955fd565fd566fd5679bc00b9c99fd550499fd39afd417fd4740fd55309009f469c79f30fd52f990090e0160911b23113600b25001e200166f,0xd569b2060e090103020e6fb80b7010010e311001010c2011010010e3fd07b0fd56afd56bb211b2012091190020032001e1f861211fd55a100fd56cfd56d2006f,0xd34efd3adcb006fd0bc0e6c90e0b60e0600fd56c0e5dc0e8f7ffd3ae0fd475400fd5690e590e0f3000fd56bc700fd56d0044b200540e690010130020e86fd31a,0x96b596e1fd4030065506fd56f091b293663b200660056fd57006fd571096b596e1fd4030066c200550b5090fd4d8060e59b596900d5900b5600fd572600600f,0xd57300fd57402b20b21b8b29b5b21b21b200b85e001fd49409b502010e591919b5001d590011002100200fd57500cdfd2f8006b2050e190fd0240e210902030e,0x744b20b50050550e690019030020e51fd57220fd576fd577060262006fd57300cbfd5750e2c90f82060e3fcbc9fd4040fd0bd0e4c90e1fd5770e5fd570fd5740,0x4cd0e290f460c70050e4fcc90fd4760e1901161e561606101b2011d4931131009110701551e0d5616fd5791100fd57afd57b11b26b26fd333fd39df0af0a1e1,0xfd4d9f40f40fd504f40fd52700193223b50094004fd530fd0be00fd57cfd57dfd57efd57f11b21b211f50210201e09091e121210091002fd580fd5811e10fd57,0xa10e01e2c91b6d61e0b61e0010b61b6f3001b61b50fd5821e3fd57b1fd0581e0b671e1991e05fd5821e0919d5b6f30b26b25440fd583044b6fd0584910091913,0x223900b51e0b6144b6b641fd2f91fd058911914c21451e2fd4191fd47791194fd584fd05841fd4dafd0581fd058fd4eafd058fd51b9191919191911fd585419b,0x674bffd5861fd5871fd58866fd57cfd4970099b6070fd5821155f4cb50011b6fd5891170011fd57d11b51001e30011b51f0ab6fd58af6a0fd587f40fd58b00fd,0x58c1b5931b5b6fd58d2c4b3fd588fd58e1621b51266410090400f30]) c l6 n6
  have l7_6:=lSF2 rd7_6 1471 rx6 (dH rP 1817 73 [0xcb66cb0fd57efd4ab0e06fd580fd53f6c9c9fd58fb6bcfc6fd39efd0c1b6fd4ebfd51cfd532fd0c2c90c90b6b6f30b6b9fd590f40004004fd589fd58ab6fd591,0xfd592fd563d65fd593fd59400b6b64fd579fa040fd57ffd4ac0e0c7fd581fd540c799fd335fd39ffd41afd478fcafcafd533fd0c39090fd58cfd58eb26b23559,0xe17fd51e4491003223fd59500fd51d40017fd596fd354b5b200650e690e090700100b530020e3cd0e070e0b266b20fd597fd51d0e0193223991b6070fd5864d6,0x55fd4effd51f994b6fd59847fd599900fd59a9fd59b9fd59c29742c45544049d609949e047944949440fd59609fd4989009f469c7990cd09fd5989fd58911b26,0xb23f1b71e1fd4db77fd5214400193223fd59d00fd52040097fd59e1e1b21b51b23131f07120201e09091fd55b1e1210021009b3fd59fbcfd3af10b20b50060f1,0xb70e81090e0107c900fd5a030020e3cd0e070e0b26b2611f18b90fd5a10fd520bdbd91003223119b9070fd5574b511fd5a2fd5a34b9fd5a440fd5a2100fd5a5,0x7fd5a6b511fd5a72174fd5a0fd5a3044b509445449449474e090fd59e40e0c7fd59f4c7440cd04fd5a44e1fd49afd4cbfd55cfd58a0e02609119366f1066b260,0xb25006626e1fd3e100336e0fd5a8002202200230e6fd07700fd5a900fd5aa30e020e8b2060e090103020e7220300fd4ae0fd4cd020f340edbf2202200220fd5,0xab00fd5acf340e020e82020fd5ad0fd5ae0f34020e62fd3692fd3b0f3422f34200fd47b8e0f3422f34fd55d00fd58bfd59900fd5a6f34002f3400200fd5af00f,0xd5b0fd5a9fd5ab1009fd5aafd5ac00b211b20fd5b110e03119100910041e0f261100fd59b1fd5b2fd5b322002020c20020fd5b40220e6220e160e06072006062,0xe270e9b3fd3e206cb006fd0c50e470e1fd5affd55e0c900fd5b20060e0b30e880e8f13fd3e30fd47c400fd5a80e3bf0e1fd5b00fd58c900fd5b3c70e0f130e1,0x6b200540e290013002020e660b20e0fd5b60e0bf0109020e2620e020e06e02626626e006209119b20632003660706556fd5b7b26b26332e2fd50991190023200,0x3200400fd5b8fd5b9219fd5bafd5bb11b21b211f411fd4cf010fd5bc1e1fd55f19013c40034001fd5bdfd5be192fd5bffd5c0b265b202209119006624f136624,0xb34266202202fd5ba2fd5bf00662b3f13662b3226060b3f13002b32e7fd5bb2fd5c022fd5b42b372c7232e4f13b3f13b26b2566440fd5c3042b32491914b3b,0x34320e1c72c72300c4224b3b342e2fd36c2fd3b12e24c22452fd431fd4332fd47dfd47f2fd4b12fd4d02e2fd5c4242fd4f22fd522c722c74fd5c5fd5c64fd560,0xfd56afd576fd58dc72c72c72fd5b4c7f132c7b374bff1320030400f13cb66cb0fd5b8fa40c9fd5bdfd53fc90066f13b3f1366fd0c7b3fd4f3fd523fd561fd577,0xb3b36060f13b36fd5c924004b3e183fd5cafd5cbb3b34fd5b7f8440fd5b9fd4df09fd5befd540900c7c7fd432fd47efd4f4fd524fd56bfd58ec70c70046c4034,0x634fd5ccfd5cd443443664e0c70b3409b34900460cd06b344660e1b2003db0e4900130020e711b200510e610e030010e72206b200320e490010020ea40e2c200,0x4004040e19004c70040e040400bf0fd5ce0fd5cf0fd5d00ce0e2440e2400440040e0cd0e0fd2fb4006b20f0b0e1fd4b40fd4d40fd4e00ce0e6bf0010902030e3,0xbf0e2fd5cc0e0fd5d1404fd36e4fd3b34fd3ce4ce400fd4804f0bf0b0fd5d20fd5d30fd5d40ce0e2fd51000bf0cefd545fd0c8cefd56400fd5904004ce00fd5c,0x940d004fd5cd00d000cd040200d00fd5d50fd5d602030e4440e4400440040e0700fd5cefd5d50094e0004b611b21b251b6010fd5d700110094913113900114d6,0x901b6cdfd5cffd5d6100900494b9fd5d020034e0004cd22b26b23662bb0202e1b391910e12422300224f130202b3cdf0c0e3bf00fd5d80e1fd2fc400df400fd,0x4880e0fd4b60fd4d60fd4e10ce0e2fd4b7090fd4e20c70e24f0c0f0b40bfbf0cd0cd0cdfd5da0cdce0cdd00fd5db404fd3704fd3b54fd3cf4ce40cd0fd483fd4,0x890fd5dc0fd5dd0fd5de0ce0e1cefd547fd0c8cefd56500fd593ce00fd5ca0480340cdbf0cd0cd0cd0bb0770bfbf4bf04fd3714fd3b64fd3d04bb40cd0fd484f,0xd48a0bfbf0bfbf0bf0bf0e1bbfd548fd0cabbfd56600fd594bb00fd5cbf39cde00909e0b6b64e0fa14fd0cbcdfd48b0fd4b70fd5e100fd549fd0cc00c7fd54cf,0xd5e2c7900f3055cde090909b9c99fa14994cdfd48c0fd5e409009f469c7900f30fd54a900]) c l6 n6
  have l7_7:=lSF2 rd7_7 1471 rx6 (dH rP 908 9 [0xf87bbcdfd5d8fd5dacdcd0c70c7e0cdb34e0fd0944bbcdfd48d0fd4e20fd5e6fd54bf139fd54c9fd5e70e1c700f13b0f08fd490f08b05b0e133b0e111b0b000b,0xfd0cefd5e8fd5e90e01fd0cf0e2c320e5b00e0211fd491fd0d0b0b000b0b070b0b1252200110e0fd492130fd5e8b01b0131231b00fd5e9fd5ea31b02300fd49,0x30b70e410d50d50a0e1b031100330e1211b121a10020310e1b10e170020e45101515151510051fd494005fd5eb5e002010e51e1b0f1c001d5b0001100210020e,0x110fd4940e250e1b00b00020e31202210e150e1b00e07070e020e3fd039fd039fd496fd03959b0b07b0700b0e000b0b0f12b0b1b000b0bdbdb1f7d00b0fd0390,0x11fd497b1fd0d4a00117fd5ec00b0b1fd5ed52516620e2fd5ee700b1b0fd49801e1fd5ef1e0b1210033fd5f01e1200151010fd0cf0e2b10e1b10fd5f100c30e,0x1fd5f2020e3f12f12fd0cefd0ce00fd0ceb9fd5f0fd0cefd0ce0fd5f10fd0ceb0fd039fd499f12b45f3af3a1100bdbd0e17fd5f3fd5f41fd5f517fd5f63fd5f2,0x1516320e5fd5f771fd5f800fd49ab25b25fd49bf080b00b0e09303113202e0114004fd5f9a050b20e230902030e8102004001fd49c13b01fd5f90b0001312301,0xb0a0fd5fa3010b0fd49d131e2b20050e590500100130010e650b20e050e030309020e3220e5b25b251fd0d70f270190913101e121004b255b2059093092e000,0xa112422b25b25140fa50190913101e100a12fd5fb4167010e11001e0221133282e00010fd5fb2001fd49e13b0132010231230102fd5fc304fd49ff1d301001b0,0x1fd4a0b04b0fd4a1101e3022b25b252f0822023202e1b02930322b02b02b00014002b25b2544050993430e032234a44bdbdfd4a2fd0dbf120b0b0b1b004bdbd1,0xfd5fdc30fd0ce0bdb1fd4a3c3b04b0ab255b204c34403001932231bd004bcbc4e1fd4a444c344b04fd0564bdabdc3fd5fe0e01fd0dbf120b0b1b000fd5ffb0fd,0xce2626fd600a323fd4a5fd0dbf1200b0b1fd601bdfd0dce0bdfd4a6bde60fd5e8fd0ddbde011bdb1bdbdfd602bde511bdbdb1bc1bde2fd050fd050bde00fd5e,41538165437]) c l6 n6
  have l7_8:=lSF2 rd7_8 1471 rx6 (dH rP 767 127 [0xfd603c300fd604bdfd4a70b0b255b2012091190030032001e1b121e00012200632004001401bd1fd4a9101e00bdb25b252fd0960e0202e093930e130034002b2,0x50e3900130020e0bc0e6106020e0fd6050e5bcb70fd4aa0e710b10e510e611b25b251b1210201e09091e121210021002b0c0f280e0fd0df100fd6071f2ca11,0x621a12364bdfd604fd4ab1f2cd51fd601f5bc000fd4ac51b007001050017b0b022b25b252fd0e00202e093032242b000240017b140ab20050e5905001030020e,0x644b255b20c5a0e0193223441004fd4adfd0e2447fd609400fd60a2fd60b243a00b00b0001004001b000300fd60c00f289009f4290f280552e0323fd4ae80022,0xfd5ecfd5f33223fd5fe00f28fd60900f290b0fd60c0e0122b25b25b0f08fd4aff08b0b00b03509b0e293b030e02200b0fd5f43223f120014004b0fd60eb0dd,0xf2800577fd60e0e04001fd60f30e010b05213122b01b25b25fd4b0fd0960509b0b093902232033003400415211b0fd4b151fd5f641b01b34b25b25b0fd0e57e0,0xb00509779300223223b000a40017700b00010e010b01551fd6000b00011561b01afd6057050b20e230902030edb00015fd0e6b0fd0e7b25b25770e0509779753,0xe0b0b000773223f12001400151211662b25b257e0b0050993003223400a40012215322361212e032377070a7a002200776226a00a700730e0f6d0fd611fd4b6,0xfd0e9fd0e9be4be4fd4b4fd0e90909055f6d0c8900fd5eafd0ea00fd5eefd5f7cefd5fafd5fccefd60300f5b4004f6df2000b0fd4b7fd611b0001bdfd4b800]) c l6 n6
  have l7_9:=lSF2 rd7_9 1471 rx6 (dH rP 965 76 [0xb0fd0ecb25b25fd4b5fd0ecb0b00b03509b0e093b030e0b0b000b0fd5f83223f120014004bdbd251b012120060e390e6fd6120e090e1500b70fd4bc0e5b20050,0xe3900130020e5b70e4505050a0e3c0fd6132a23fd61405b25b25440bc010e0149532234a44fd4bdfd0ed50a04fd6155fd616a5cffd617c00509cffd4bec04afd,0x618ab255b204c044039100322390054e1fd4bf44c04cf4fd61944afd0effd0effd4c0fd0efb11f5cf5c3fd614fd0f1330d1335e1b00b00fd61afd0f3fd61bfd6,0x1cfd0f3fd0f47fd61d700fd61efd0f3fd0f300fd0f355fd4c1fd0f4f0a1f5df5d55fd61500fd618fd61ffd620c0fd6210b000fd0ed5c0fd62200fd619a00fd62,0x35fd624afd62526265fd0f332364afd0f6fd4c2fd0f6fd0f7a0a50509a00afd61ba9090afd61facffd4c3fd0ed50cf5fd616cffd626c0d800fd4c40e0afd627f,0x3bfd628f3bf3bfd629d80909aacffd0fafd0fafd4c5fd4c6fd0fafd0faf3bf3b0cf00fd61ccfcffd620be5423be540a57b70b20b8005050e8d890e01070fd62a,0x30020e644b255b20f31a091003223449005bebefd4c7fd0fcbdbdaafd62ba447fd62c0fd62b400fd62d2fd62e2474fd62aa10e0dd020e230020e3330e22fd0fd,0x50e2b00e0b00e12b0b033b0fd61ab0b022fd4c8fd0fe0b00b059220022fd61b005fd62ffd4c925b0252fd6303232b0fd6315fd63232300fd61cfd4cab70e65,0xa0e1a2e00e32fd633112ae02fd0ff0020b10e1a0a20e320e3112f0907f09fd61e2e1fd6342e0fd101010122fd10220059b10e0d80e0707b7020fd0fd0e6fd6,0x35020e65fd6367fd637fd638f837fd639fd635296520e2fd61f00fd63a5fd63b70fd620fd4cb0ddfd63c0900ab25b2522fd0f1d1fd4ccd10dd3dd01fd63dccdd,0xe20e01dd955229500940042200ccfd636aafd0f1fd63e0f4200fd63c300f42b10b101f282332003223f4200fd621d200fd62c011022fd4cd82200d2fd63770fd,0x63e790040e0fd63f09fd640300b255b201b109110902530034004fd4cefd105fd106a22112e1aa22fd4cfb10e0200af83fd107bb9fd64194b34fd4d0fd64239f,0x83fd639b25b25fd108fd1097707017700195229a00a5009227e007010022fd10afd6220e01102277220077002210102200591122f09fd62400770fd643090e0f,0xd625900fd644fd0fd59b1b20050e390010030020e54410e0a0e020e320e1900fd6453fd64600]) c l6 n6
  have l7_10:=lSF2 rd7_10 1471 rx6 (dH rP 769 60 [0xb25b25d8fd10b77070100770e07179322350095009fd62fd8007e10022002200591f0ff0f1e1f3cd81d800fd6167007e096299226b255b2017091003223a0049,0x57e10170700aa00afd10d770101fd630a007e0a1100aa0022770101220095322392962e092332a7006226a00a700722770a072200779fd647f200e2cffd4d5,0xb255b20fd6481b1f2003f209510e0322390054004cffd10efd4d3fd10ecff20e0fd631cf00cffd63a0fd6470c830e1fd627fd4d6be44be01f6dc8c80bc00cef4,0xbc8cec8c80fd6120c8fd626fd6284004c8fd110fd4d4fd1100101fd632c800c8fd63b2bb929fd64929b1fd64a33223fd4d74fd056fd111d1c3d2d19f2429fd64,0xca23fd64d3b255b211911900300320042fd1121100200f24003002b25b252fd64e220101e09191b0fd1110e1b0002be0022330020f2402320a3fd64dfd64fd11,0xe0d1d111fd4d9d1d13fd6503b13313d1fd06711fd64dfd111fd651fd652c0c0fd653d1aad1fd654fd64f231e22d10101e33310e0a2d123b25b252d1119091225,0x94002fd4da3223b64fd651fd113f0ffd652fd6530b0c0b0f3d1f2421fd6543237470030022332230fd6567d2900fd6589b10fd659200fd65a23b255b211911,0x900200f2430032701010e1300202030b0030020e03002b0011fd4dbfd115f583fd65b3bc33131177fd65cf58f2dfd65d44b22b85b25252f2d11909122a002500,0x923f0f0fd11803002233223fd65eafd119fd65c00fd65e7100fd65ff29511fd6612174fd65d3030e3220030e03080e3b0dddd2e00e020e020730ea5200300d20,0xfd66320e4d21009fd66300f6e30520e3f6e0e1b20050e590013002020e5]) c l6 n6
  have l7_11:=lSF2 rd7_11 1471 rx6 (dH rP 647 69 [0xb25b2524fd4dd240bb04bb49191fd6594320e1223003224abbfa423afd665f17fa63fd4dfb20050e5fd64c090010230020e5b25b25f2430303e09191aa33f247,0xe03003223003443002e00e020e33030e3b20050e1900120e63fd11bb05fd11c5770606e0b0b09b09b00e1b000a7007fd66733213f0f1d81fd668f0f1fd6691f,0xf1f0f1f0f7f0f0101e00e1f0f00fd665f0f007b255b26691190030033003270606003123e22303063e0223e120e230023002b25b2523003691910e130023003,0x30f110bbfd4e10bb4bb4fd4e0bb0303033f110ce3bbfd5fac8bb0e1bb00fa640043123f1123fd4e2b25b252bb2e191910e13003400258fd66a010fd66b50e388,0x30e080e280e5330033fd4e5833f16f16803300da308f5cb0fd66c0b01fd66d1b0fd66e0e051f6e0e03fd66ef6e009229902552e082e133fd66cfd66d00fd66,0xf22b0fd66a1b25b25fd4e6f08b0b00b00b0b0fd66a9303350922b00014004005500b2b80e13300900550030e82b0b0b1b0fd66f0fd670400fd6714001f4b1523,0x10b0400b9fd4e84b9f5dc332932923fd66c900404c8fd675bd0e550e1100a10e23a3300b00033003a10b20050e99050010fd6760210020eb50090e1fd677fd0,0x240e3b10e01fd67600f6e0e832fd67730103322321201002009fd4eac5400b64b6b00]) c l6 n6
  have l7_12:=lSF2 rd7_12 1471 rx6 (dH rP 501 45 [0xf3a132132323fd66dbdfd4ebc5c0c5fd679fd0f7bd100404c0fd67bf6f100f314fd67db70e2c50fd67e0fd67f0e31c3d21009319fd681923fd66e90010400fd,0x11f5fd6829fd683b0fd6845fd11f0f3109fd68590fd67dc8bc00bdb0ab000303003fd67f10e0b20050e59050010fd6870210020e4fd688fd67e0e01fd6870e0f,0x6ef6e0e5f1932fd67723132231210090c5900c54fd68990e15001b0fd68a0013931c523f6e10090400bc1f1fc511fd68bf3b0c501f1f11c50fd689fd682fd68d,0xb25b251b1120201e09091e050091002f7db100590011fd4ecb1f88c5f6ec500110100b0c0fd68a0013931c530fd0df100fd68e1f1fc511621c516410090010,0xbcfd4ed1f1fc510c501f1f11c5fd68f10b901fd68dc000fd4ee0e790e320050e1b0a0022b0b0fd4effd122aa9944b20050e3905001030020e3c509ab255b20c,0x5a0e019322350091004fd4f0fd123fd124c5aa0fd6907fd6912239fd69229230e570e010e0fd69310e2233fd693200fd69423322001012b20050e39001003002,0xe650b20e010902030e5b20050e390010fd69530020e3]) c l6 n6
  have l7_13:=lSF2 rd7_13 1471 rx6 (dH rP 530 53 [0xb20050e590010e0fd69630020e532fd695fd6960fd697023223fd6983f0911002afd125bdb20b8005050e590e01070fd6993030020fd69a0e3fd66b1bdb25b25,0xfd4f1fd1260f310af51f51bdf51bdfd66b91003223bc0019005fd69bfd69c0fd69b1fd699fd69c1fd69d21320e75200300d200fd68a023080020e5100c31fd69,0xe22003030e8220e130e03050020e7fd69e0e9220030e020e2800b01220030ea220e160e030ea70e2aa13300330fd4f20330034b300fd4f323fd69ffd6a0fd6a1,0x3e022fd6a23fd4f42003043f17f113a22302bb23f16fd69ffd6a4fd6a53232f16f17fd6a21009001f6e0afd681130300330e0330034fd6a60030020030400bb2,0x3fd6a7fd6a832030232230fd6a66fd6a900219203192232b255b2022091190020032424220020423232022302b25b25440bb049191320e12230032e0670e3200,0x2e2fd6aa20033282e000300300bbfd4f523fd6abfd6ac32030232230603fd6a9300fd4f6100fd6adf091fd128fd129b20050e790010230020e850b20e0109020,0x30e82fd6ae30fd6affd6b00011fd6aa020da20e650e0fd69f60e4]) c l6 n6
  have l7_14:=lSF2 rd7_14 1471 rx6 (dH rP 750 96 [0xb70050e6c5900c50fd6a0600fd6ab0e3100c3d8001100fd6b1100f0f0e6fd6a1100fd6ac0e333003062cb0eca1a001023002030022020030e6fd679a00fd68f0,0x260020e5b70040e550e1c800fd68d0fd6a2ce00fd6a90e4d00c30010330030e9fd6b222b20050e5900120e8b70050e5900c50fd6a4600fd6a70e31009fd68300,0x1100fd683100f0f0e6fd6a5100fd6a80e330300302600220200620060e5fd68400fd68b0e3fd6851f31001032300200fd6b20e1d00e190010e13300304f0b0f0,0xb4f0b4ce4f0b4f0b0044d0004f0b0f0c0c80f0c0ce0e5cef0cc8cec800f0c4004ce00f0c40040e122b25b252bb2202022bb91910e14230034002900990055c3c,0x3afd12afd4fffd12afd6b5a00afd6b633b00c30e0fd6b7a10a04afd501fd6b80fd6b9a0a0fd6baa0b70e1a0e11f4200fd6bbfd502fd12b59fd6bcbcf3bfd503c,0x800d30fd6b90fd6b8c8f421fd6b5f5c0e11fd6b6f5dfd6b7d1f42c3b20e2d50d5100a0e1b255b20120911900300320011b11211a10020061e000f0a50110fd6c,0xac0c0afd6c1afd12dfd504fd12d33a0c00e0fd6c2a00afd6c3fd6c4a121090f280f2820290a04afd506fd6c50fd6c6a0fd6baa0b00e010fd6c700fd0d40e2fd,0x6c0b0f2800bdbcfd5071f2ca1fd6c1fd6bbfd508f5b00f040fd6c60fd6c5f5bf285fd6c20b00e05fd6c3f3a00fd6c4b0f28c0b20050e295001fd6c701020e7fd,0x12f0e6210090c30e0320030e7f421009f2800d2900100fd6c00100b0f3d00d2900fd6c99b1fd6ca0100fd6cbf29512e00e26070030ecb20050e390013002020e,0x650b20e0f110e1109020e720035022033fd5098032030e020fd6cc020030304afd50afd6cd0fd6ce0bbfd50b23afd6cf]) c l6 n6
  have l7_15:=lSF2 rd7_15 1471 rx6 (dH rP 700 76 [0x6fd50cfa630fd6ce0fd6cdfa608302e00fd6cc3030ef0050e4a30e6b70e4fd6d00e340e250e750e522b20050e5900120ea40100fd6d1cb0e4fd6d20e530e140e,0x2b7050e090a060a0e6a00da0e4a0a1009fd6d30fd6bc010100fd6bcfd6d4010f0f0e010fd6cf0e7da0e4fd6d50fd50e23f16f163afd6d53003da0e1da0e25a0e,0x730e4a00302030200da0da02022030e0a0a06020e7da0e420e0b7fd1300e1fd6d00e5b7040e0c80f5b0ce0fa60e730e4fd6d60e5fd6d70e3fd6d80e39010e030,0x300fd6d9fd6d700fd50ffd6d63fd6d8044040fd5100e2fd6da0c80fd6dc0ce0e9fd511fd6da0091fd512c800fd513fd6dc00322b25b252bb0202e1bb91910e14,0x230034002fd514f4b0fd6dd1523010b0fd515c80bc0900fd6c100d810fd516f6f00c00630fd517f11340e650e8b7fd1300e1fd6d20e5f4b8fd6de0c80fd6df0f,0xd6e0fd1310fd6e10fd6e2f6ff3df690e5880e180e020fd6e330e4fd6e40e2fd6e50fd6e6f1108f16fd6e7f160e1f16fd6e8f16f16fd6e9f1600f16fd6d8f16fd,0x6d6f168f168223883f16330e33300334dada820fd6e3023883dae0007fd6ea0e9fd6e70e37030e7b255b2b0b093303590224004fd518f08220505b20b80e6330,0x905030ea2101e020b101302002001e12233fd6d1fd6ddfd5198225100fd6b515fd6c20e0b0b140a0fd6eb00a100afd6b804b9fd51afd6df0051fd6b60fd6b7f,0xd131c3b2050e195001d501020e9fd1320e62121090f3d0f282090a04b6fd51bfd6c50fd6e1a015fd6c30e0fd6c4f3dc00f3bfd51cf69ab20050e59050010e030,0x20e6b255b2ac500193223b0b01004fd51dfd1339e000557744fd51efd13433b00b00e0fd6eea]) c l6 n6
  have l7_16:=lSF2 rd7_16 1471 rx6 (dH rP 824 112 [0xe090e8fd1350e62505090aa022ac59944fd51ffd136fd06cfd06cf69f69fd6ee0fd13770fd6efb2050e090103020e7da0e45b20e5da0e210902030e6232001d,0xa0e2b2050e290103020edab2050e090103020eda0b2b800550e39001703020ef00fd6f0b255b2af3191003223aa9005fd520fd138bdbdfd6f1a1e000bcbc11fd,0x6cafd65d7744fd521fd13933fd6f20fd6f30e0fd6f4fd6f5f0911020fd6f630fd6f70fd6f1fd6f40fd13a71fd6f0afd6f5310090e2302e00fd6cc0030eafd131,0xb0f3ddd00602e00fd6f80e130e670e1fd6e30e330304b3fd522fd6cd0fd6e5030fd52323f16f16afd6f9fd6d630fd524fd6e783e022fd6cc83282833f1620223,0xf16f163bb02fd6fa3fd6e8b2050e090103020e9205b20b7b70e810902030e620e1700fd10a0020e130e72100af0912002f1102203344da800da32020e020fd6f,0x802a010fd6fb3b7050e090d5060a0e6a00da0e4a0a1009fd6d30d8010100d8fd6fc010f0f0e010fd6650e7da0e4fd6f93003da030e0da0302030200da0da0202,0x30e0a0a06020e420e1da0e4a020e19010e030300fd6d9fd6ea03fd13b5b0fd6fdb0b101f571fd6fefd6ff1fd700fd7019669290265523232822020233fd6fdf,0xd6fefd702002b3002fd13cf08b0fd7020fd703b000fd7040fd13d100fd7051f4f12b25b25b3b3b0b00b004b0fd6deb0b3b0b09303b0fd6ff3b03509b022b000a,0x400132fd13efd700b00013f4b15010b0fd701002200b0b9beb9fd13fb9b9c3fd6df4499f35b9f70f35b9ab9b255b20c340e0193223100b95009b9b9c3fd6e0f1,0xdf1db2b200fd706b10059b9b9f3af3a11006223b096299b13223fd6fdfd1412626fd141fd7072323fd142fd142b9b90fd1430fd14300f71b6b900b9f7100f71b,0x9b9c3b6fd145c8b600b60e7bc0e210fd70810fd1460e720011f86123fd708120063002200620030e5f710e0b60ea90b60e990e150e5b60e0]) c l6 n6
  have l7_17:=lSF2 rd7_17 1471 rx6 (dH rP 1046 114 [0xb20050e7900130020e9fd0160fd709b20b8005050e990010210fd1470020fd70a0ef20500900fd70bfd0240fd1480e5b20b8005050e7f1d0900130020e732fd7,0xb3b0060232020306020038002fd70a0e2b90e9f7101f5021202100201e1fd70ca1b6fd1491b600c0fd6e144112200fd14ab6e0fd70db6fd70eab60509b6b25b,0x25b6b60c004c0fd6e2b6b69100322390054001b6fd70f62236fd70f116215132236fd70dfd6fefd14b2626fd14bfd71023320fd14cfd14c0e0f71b9b6b6070fd,0x70cb6fd70efd14dfd14db6b6f710f710b6b6b9c0fd14eafd0f7a0050509b600aafd14fb6b6fd700a9090b6e0ab9f6f00f3b00b9fd711fd712f3b0909f3bf3b0e,0x1fd150fd150b6b6fd701fd151b6b6b21b85b25151b3120201e09091fd7061e10025009b20b8005050e91090e01070fd71330020e3b25b25b9b90f310abdbd910,0x322311900511fd714a0fd714100fd7157fd716f1d11fd717217fd718fd713a0e9f110020f7200308d200fd716023080020e7fd13d100fd7191f26cc11fd71a0,0x60630e4fd6e30e7fd71b00220e16020e06070020030e370e1f7100fd71a0e73020e9b3fd153b20050e5fd6e40030e39001003030020e020fd71b0e630e150b20,0xe0f110e030109020e3220e71f410fd71ca0011fd71d002e0fd6e822b3fd1542bb00bbfd6e544b3fd71820e0bb22b3fd71e0022ab300fd6e930b25b25b3bb0bb0,0x4bbe0fd6e691913bb320e22230034002e0670e0233202202fd71d2f713322002b3fd71e6006282263fd155fd6e76f11002e0332022066200fd71f200b3266b32,0xb322fd707fd71000233202202fd7202f7166220702b3fd71e60062b3220203020e0fd7210e070fd7220f710e3220e160e63fd7230e2fd724b70fd1560e7f20fd,0x157b0fd158fd72320fd1592e0bb002fd6ea2b32bb0e1bb200bb200fd7240e3b70e622b20050e530e190010020e940b70e0fd7250c80fd7270ce0eafd71200fd7,0x2500900b6c810e0b60fd727003b25b252bb0202e091910e130034002900990055474e20707474104044044b255b20120911900200130031712001100b20050e3,0x900101003020e550b20e210902030e81200fd7280fd7291e00075011074474e207074741210902021040e040101040eb40090404bd4bd04bd4]) c l6 n6
  have l7_18:=lSF2 rd7_18 1471 rx6 (dH rP 780 50 [0x1bd41bdbd411bd4bd4bd1bd41bde64bd4900fd72afd72b0100fd72c0fd72db20050e390013002020e450b20e210902030e3b7b70e220e750e240e3fd72e51fd7,0x2f0b0001fd67b0fd15afd15bbde100fd15abde0fd72efd15a11bdbd0e2bd0e1bc0e510bdfd675bbb255b2062091190030033003270022004040e4540404040e4,0x70e640041401042402020202b20b21b21b21b23b200b8b2bf0033010703030e53113a00170013002300200700fd7303e1b25b2523030303e00323e0223919100,0x30023002300230030330232323232003270037070707202fd7310070070e1f2422f24a00a7007f2400230020e15123010b030fd732fd733a0bdbdafd15cbde0b,0x1bc1bdbd11bde600bdbdabdfd733abdbd0e4bd0e310e8fd6d20e3b70fd7300e5b255b24b093303590400a22442210112070120021e122fd6d1fd73233fd52682,0x2fd734fd735fd72efd733fd73604040fd72fa041004fd7370040fd734320fd735b255b24c3001932231bd004bcbc4e150509044022004e0b9994f354bdbda00b,0xdbd00fd738c3b3223bdfd739c3f4db2050e090103020ea20010b2050e090103020e1bc0e8b2050e090101020e6b70fd73a0e62003204bd0b255b24c091003223,0x90054e1fd73b41100fd73cfd73d1e100b1711fd72bfd654aac0c0fd15efd15efd527fd15efd73e0fd73f0fd736fd15f00fd740fd741fd742fd743fd744fd7451,0x2102020210fd73c0411fd73dc001e04b61104310fd72d44a0404220e1fd7400fd1600e0fd74100fd73bfd74200fd746b32174fd743323fd7440f4dfd739c0fd7,0x450100404e01090be3209040bdbd04b2050e090103020e9200]) c l6 n6
  have l7_19:=lSF2 rd7_19 1471 rx6 (dH rP 777 1 [0xe070e42030d20f2903020e7200100404032002020e770e330e420e1400b255b24bb91193200300322440022401020422003224bbfd729422043204a040420e2,0xbbf1730e120e4b7b7020e82020e7660e34010440202bbb3240e0ca0e1fd7470e040e6f20b02fd7470b320022002bb0e3b20050e9b1900130020e3b25b252d102,0x122021129502e1332b02004b25b252402012201190223200a2440023fd6d1b0002fd52923fd7343fd748b0b1020b032fd749323020b0fd74a3fd52afd735b0f,0x8fd52bf0855b0e0fd6b5b03b03b0e015500b0fd162b20e410cc0fd74ba0e5b2fd1630b0350e6b000b0b2b2fd52dfd164b0e2b1b0b059b0e000b0b0f3800fd52,0xefd13b5fd74cb0b15fd13bfd74db0b1b0fd74eb0fd0dffd74fb000fd52f11b1b1fd530b111d1f5c11f5cfd6c2f5cfd7363e1b45fd067fd06700fd750b10b1fd7,0x4b0e01fd165d50e4b00e1fd166fd750b1e00b1b0b011fd531b1f4c5fd167fd16700110e1fd0dffd5321f57fd7511f571fd75211fd7530fd74cfd754f5cfd7551,0xe0fd5331523001b0fd5344b0b25b25fd535f08b0e2a93033202e0b00014004b25b25440b004930335094a44fd536fd13cf08b0b1b0040fd5374b0b255b20fd7,0x564001190223100bc4e1fd53844fd70344b04f354afd539fd13cf08b0b1fd757fd758b0fd759fd53ab2050e090103020e7210e110b102010e51020b10101020e,0x61e600b71fd53b00b7b11e1b1001b1001100210020e1b21b211fd75a1201021e3b01e0b0001be001154001400b750e31fd14700b0fd16302010e9100205b20e3,0xfd0240e230902030e62b20b8005050e7900130020e511b25b252b11e12e0a2fd73701190223200b02004fd759fd53f1f4fd51fd757fd75b2fd540b051b00b000,1]) c l6 n6
  have l7_20:=lSF2 rd7_20 1471 rx6 (dH rP 826 56 [0x23001b0e1b25b25fd541fd168b0b044b0fd6eb4493033b03202b022b000a4001b0bcb140ab20050e7b00e0905001030020e5fd75cb00b044b255b20fd75da001,0x190a22a33441004fd542fd169fd670ab0b0443fd75e5132b00b00014001b0032b0001005500b2b80e230905030eb5fd16a51b00100fd748b25b25b3b3b0b00b0,0xb0669b053036b0fd7513509b00014001fd6300fd749010b023232b3220202969633fd74dfd7526552029a002b3002b25b25b3b3b0b00b00b0e09303b0fd7533,0xb03509b0400a40013fd75ffd760fd761f110fd7620fd763fd547fd5eafd6320fd5fa0fd74a15010b0be4be4fd545fd16bfd764fd7650fd7660fd767c8cec8cee,0xfd74efd754c8c8fd75800fd75b4004f4bfd768b023020b0fd548fd75ffd7685f73100fd5490fd760b01fd769b000fd54afd7612f73fd769300fd54b02e0fd16,0xd2e19292bb2fd74ffd755255090042fd7622b0fd54cfd763b01fd54db25b25fd546fd16e0b00b093033509b00014004b70e150e6fd76a0e1fd162fd16ffd162f,0x3a0f3afd76bfd1620055fd551fd16f55f3afd6b6f12100c5001b25b25440509b0493003223400a44fd1705f215f3ab004b0fd76df1d0bdfd76e4b0fd6b7c3fd7,0x6f0e0c3001fd77052313a3fd17055fd771b000fd7725fd162262632004001fd552fd1705c3fd7735fd774bdc300fd7755fd170fd77650f310b0fd777b0bdfd77,0x8c30e0fd13d0c3fd553440fd5554b99c3beb25b25fd554fd17244f1dc3fd64ac3c3fd6b84400193223a00a5009423be5fd55645f35014fd5579b94f22100b9fd,0x558c3fd779f704b91624b94afd559505094004e0fd77a490904f354b9b9d8b9e0befd13ffd77bb999f35b9b9f35f704400b2b2ad50e1afd77cfd55afd174fd76,0xaae01100a0fd175b20e2b100d50a0a0e3fd176fd177b2fd77dfd77eb2fd177fd55bfd177fd76bf09e00f0911f38f38fd176fd77f0059b70b20fd1630e5b10b90,0x70fd7800fd7810e6f3afd7821fd783f38b9fd784fd780f38965fd77f00fd785f3abc0fd55cb9d2d1009010e1fd76f0f42c3f3d00f420f280e02323d2fd178fd5,0x5dfd178003223d2f3dd200fd779fd131d2d200d2d2fd782b9fd143de]) c l6 n6
  have l7_21:=lSF2 rd7_21 1471 rx6 (dH rP 893 74 [0xfd55ebdfd788fd789b0f22b0bd90010400b0fd78ac3fd78b00932923b2b2fd55fb1fd770ad5d522110a00af38fd560fd107bb9bc94b349f38fd784b06fd561fd,0x78cfd78d90fd77200fd10ab255b20fd78efd7720e0195229100b95009f70fd17ab9e0fd738f70f09f35b9f35b9b2b200f09f380059b9b9fd771f09221100b600,0x96299b1b9239fd77fb066fd1635f3c9b1900fd1250fd77a44b20e210d50e1a0e190010090fd7750bdfd7730b255b20fd791fd7750e1b9179322350095009d8fd,0x17bfd17bb9fd563b9b9bdbdb9fd739fd74cd800b9b9fd788fd78cab9b2b200fd792b11010591f0f1f0f11b9b90fd7740d8bdbd1f3cd81e0b900b9fd789fd78db,0x9b996299b1260a0f3109bd0fd77bb2b2b9b9fd776a001100b1a009532239291fd74dab192323afd17cb9b90fd7770a006226ab6b900b9fd793aa00ab9b9c3fd7,0x9400fd5650fd7780c80fd13d0900be4be4c8fd17dfd564fd17d0fd7950c80e1cef4bc8cec8f6f4004fd74ec8c800c8c8fd785c8fd79600bdfd566fd794fd7960,0x9afd567002bb929bbfd74f9b1b9f30c000f3022b20050e210e3b1900120eb5b20e3bc0e510902030e32006fd7970e1fd70801b70e11fd64d0e9fd17e0e1a030,0xb10050b110e1a0e9200300d20e0f3d030020e3220e110e01050eb10e03a300b0fd56a400b34b3fd798ab3fd56bb25b251f1921e02a911900133003200100b25,0x5b202209119002003112422aa00b25b25141fd6330fd799019191fd77c1310e1113003122001fd56c1f86a10102fd79a21afd56db20050e7900130020e53fd79,0x702006005500b2b80e210902030eea002006cb0e810b10e33002300220030e7a0e0b6060020e5b70040e7c80e0f6f00fd798ce00fd79a0e7b0002b20050e5900,0x130020e722b20050e990010020e862600205505e8005e0b505fd5eb0550fd64e0fd17f0e3fd70900fd73a5e3005fd1805005fd17f00fd79b40040e122b20050e,0x7fd1810e1fd79c009050010fd79d10e020e6b255b2022091190011200be2fd79b2e1aa1010]) c l6 n6
  have l7_22:=lSF2 rd7_22 1471 rx6 (dH rP 893 103 [0x2200b20b8005050e7900110e020e4b255b20220911900200a1124220022d7fd175001010b20050e590010010020e5cb0fd57500b20b8005050e79050010fd79e,0x10020e75500b2b80e2109002fd79f001fd1470ec50b20e0fd7a00e0fd181001fd7a1009502010e1b70cd0ea5b20e350e530902030e3fd7a200130fd6773fd7a3,0x6200fd70b00445055050e590019010020e5b20b8005050e590013030020fd1830e720010423f2ecb0fd5750e79050eb38002fd79c0d202030e9d200b1fd74b,0xe01fd79d20e832fd7a2301034be0b301b34fd576b06f2efd577fd7a5b20b8005050e7900150020e532fd7a33060200b900f0fd4001fd79e0e2f3c010ecfd7a5,0x102623202030203003f54002fd79f0e2b902060e9a0e04f0b00b7fd7a00e2c80f4b0ce0e9c80e11fd7a10b1f43f730e8bb22bb0201fd64f1e021203b10fd067,0xfd57afd186f0afd73cc0fd7a6fd7a70c0004b1f7db1fd57bfd7a8c0fd73d00b644b6f7d0b11c0032d11c000fd7a74c0ab1b101d123c013fd6502d1b255b20210,0x1192e000b020042e0d122d12c01fd73e0fd7a94b25b25440bc01fd125400193223400a44fd186f0afd7a6fd7a904c5b1d1fd7aac5f3bf0afd186b1c04b1c0fd,0x73f0fd7acfd7a804fd7acf7de1fd57cf7db1b1c5c5fd651f88aaf88fd7400c55900fd17efd06700b1f0ae01170fd7adb100b1f7d11fd57df0a11fd652f5df5df,0xd6c3f5dfd741b4500fd653fd6c4c0fd7ae0c000b000c0a2393b1c5a3fd186f0afd742c0fd7af0fd73bfd7b000fd7b1c5b1c0fd6542626fd067b1fd14cfd74332,0x64c0a4009a00fd57efd186f0afd744c0fd7b2c000f4df1cb1f0afd186fd7b3c00c50fd125b1c5fd7b5d1fd7b6c00fd7910c000fd57ffd745cf11f501fd7b7121,0x10021213021fd7b811fd187051e13fd7b7fd7b8650b255b21290193110100210021d11e12f2811221e006172a112fd1880022001010b25b25140fd7b9019091,0x3101e100a12fd7ba4b255b202209109229005112422121009fd5801f50f1c112fd7ba01002f501210201fd7bb2210201fd58140]) c l6 n6
  have l7_23:=lSF2 rd7_23 1471 rx6 (dH rP 666 56 [0x1004fd7a601e0fd7b76416235126fd7a8c0001b650b0b600fd582012f73301b65101e56fd7b8fd189fd5844e00b61b25b25fd583fd18ac0c844c0fd6c5449100,0x3223b000a4001fd7bcfd7bdfd5854234fd029122b25b252fd18b0202e091012242b0002400101b6fd586944fd587c0fd7be400b6fd7bf4b696244b6fd588fd02,0x9fd0291b6fd1491fd029fd7bcfd73bb6fd7c011331144ab611fd7c1411343134fd0294afd7bd4fd070fd0703443fd7bffd18911fd7c241001405014004fd7c34,0x4b61b6b61fd149fd7c4b611b6fd18cb6fd7c5fd7c6b6b6440055005050e010e1f4c0e1b0f88fd7c70066516fd18db9fd7c8f8800fd5890b6fd7ad1e1f091e3fd,0x7c91e0b11e0fd7ca001500b10b10f4310fd1650e2fd7cb0e4fd17600f5dfd7ccfd7cd1b6fd7ceb361156fd7ca0e4b900fd7cff5d00fd58ab0f3d00100b00fd7a,0xef280e0fd131c000f2800f422332003223d2d2f2900fd7be00fd18efd18efd58bfd18ef3df3dd20d20fd7c7fd7ccb6fd18d0fd7bffd14c00fd0f7fd788fd7d11,0xfd58cf3b10040400f3cfd7d2c000133223c6bb3d8144b3fd58d51fd7cefd78cfd7d3bbfd58e050b25b25fd189fd190b6b60fd7d40fd7b1b6fd7469100f73fd0c,0xc322390054001b6b6100fd7b1fd7af00fd7c0b9002511612236fd7c151b656fd7cafd16761fd78b1551100b00fd7c2b6100b00fd7c30e1fd58f509100f4dfd7b,0x2016235126fd7b300c5100fd7c4322312166fd7c5fd752a1523320fd7b5a0e06226ab9b6b6070ab6fd7c6afd191b6b6fd679afd7d6aa0a0b6e15fd7d7fd7d800,0xa00fd5910e019fd592fd7d7c000f69fd5930fd7b6f5b00fd79110f3bf3b00b6be44be0fd7d9f5b0e0cefd7bbfd75bcec8c84004f6ff6ffd590f6f00f3bfd712f,0xd754fd192c80c80fd7c8fd7cffd7d1fd7d3f69f69fd7d8f6f00fd594]) c l6 n6
  have l7_24:=lSF2 rd7_24 1471 rx6 (dH rP 859 106 [0x2bb321bbfd75551b25b25fd595fd1930509b0b093b030e0b0b03223b0a4b0030b04bdbda5f88b00a050b20e050e130902030eab000c50b0b0fd6ee7fd7dbb000,0xfd7dc2fd7dd2b0a2313432344004001fd7de70c00b0fd59640b2050e090103020e9fd1940e1200360e590e6aa0ac59b25b25fd597fd195ae1001932235009400,0x4a23b0fd124fd7df162323450509b6004e0fd7e04909044b9fd7e1fd1240fd59844d84fd7e2fd7e34499440044d2b000fd7e4b0fd7e590fd7dc09b10fd7db0d2,0xfd5ecd27d200fd7e6d2fd7e7d20fd7e80d2fd7e92323fd599fd196003223d200fd7dff29f29d2fd7c7d200f299fd7e4fd7e6ab255b20fd7eafd7dc0e01952295,0x91004fd197fd198fd59afd198fd656fd197fd690fd6efaafd197fd7eb9fd7e5fd7e700fd7ecb100590011fd59bb1220011770fd7eb9fd7dd2923b25b25fd59,0xcfd199fd5eda0fd7dd0afd691a9101ae19025300340010fd7e0900fd1250090010fd7de04fd5eec80c009b190fd7e24e30fd7ed04fd7eec8004f4b4ce440c104,0xfd7e1fd7e344c8fd7c8c8004d042bb9291200fd7effd7f000fd7f1fd6930e320f7200308d20e0f29030020e3220e110e01070e570e010e1b20050e3900100300,0x20e650b20e0fd7f20e030109020e5233fd7f0200fd7ef002e1b3fd1542b3b3fd7f199440022ab3ab300b25b25b3b30fd7f30fd7ef9191320e1300340021b2005,0xe390010030020e522b20050e330e1fd7f490010020e95b20e3c80da0e210902030e73b25b252b3020291910e1300340020fd7f520fd695ab2050e090103020e,0x150e6a00da0e4ab7b70e57009030e0b30e250e399006600b3b3fd695a33b20050e790010e0fd7f630020050e5b3fd19b0e570090e030e0b30e699003050300b3,0xb3fd7f6ab3b33030b20050e390010050020eb38002f720d202030e7f290b255b20fd7f5a09119002530032004b3e0a00320fd7f502]) c l6 n6
  have l7_25:=lSF2 rd7_25 1471 rx6 (dH rP 1017 114 [0xfd7f7f1b1f5823713fd65b2f58b255b2021001192e000a20042e0f2d22f582f582f58271fd6f20077fd7f8fd7f9ab25b25fd59dfd19c0bc01fd125a0e01a9532,0x23aa4a030a4fd7faf1bfd06dfd19dfd7f90af3a7f58fd7fbbc7afd6f30fd7fc050b20e0bc0e110902030e9f310f51afd7fcfd65cfd6f47fd7fd0fd6f1fd7fe00,0xfd7ff7fd65d2fd8002fd8017fd802fd6f532fd699a442393743234e000900fd80370c30fd125fd59e401e151fd805121221e4fd77d1e1212121212b22b22b21b,0x21b21b21b2b8b2b8b2b5beb2be521fd5ef1fd065fd63412212fd6982fd6f62fd0712be1e1fd065fd77e1fd0651fd7c9be1fd065112121212befd071fd071beb2,0x55b21290193110100210021f2d1e12fd6f711611610315112e04220022fd77ffd7ca001010b25b251fd19e0fd8060190913101e12100422b20b8005050e330e1,0xfd8070090e010720e750b20e31009501030e3110e4100be41009fd80821f090201be4fd59f410b7050e910fd1630fd1630010fd8090fd80a10020e5b2050e090,0x103020e1bc0e7fd19f0e4fd80b0010e0b901010fd80900f0f0d40e6fd80c100f3c0e5b7b70010e8fd06d0e31030e0f2e0e230e1123fd780b30110011001144fd,0x80afd1a0fd5a0fd1a0fd5f2fd635fd699fd80bfd780fd80c33f2e032fd1a1fd781f3c0e0b255b20220911900300320042fd1a12200fd781fd7cb0e1402003236,0xe010e710e040e3ae00bcbdb25b25fd5a1fd1a2ae1bdabda91003223f31bcbc0bd014004fd80efd80fa23af22122b25b252fd1a3220202a2910122a2fa72bc00,0x14002f51fd8101afa7fd1a511fd5a2fd1a5fd80efd6f1fd65efa7bdfd811f51bdfd812331e1aafa7fd8134411bdbd3bc31311af224aa4fd5a3fd1a6fd80fa3aa,0x396234423fd8131144bdbdbc0501b90041001fd8144e0fd815f51b6fd5a40411bd44bdf514fd18c11fd8164e200fd817fd818f2201b25b25fa7fd1a7fd5a5fd1,0xa70fd8190fd7ff91003223bc0019005fa7fd81a0fd811fd1a800fd817f29fd81bfd81c100fd7ff0fd7fdf29051fd5f3fd6370fd812f2900fd8187fd81dfd81ef,0x2900fd81f2332003223f2900fd810f29d2fd820fd821fd5a6fd1a9fd782fd7ccf290f290e1fd81bfd81d1050e0fd81cfd81e5fd8220a70fd8130fd81a71f2e3b,0x255b20fd800fd82309019302330035009fd5a7fd1aafd5f5fd638fd783fd7cd1fd80012e04a22fd82272a22fd80244b322545294e0afd5f6fd6399494fd784fd,0x7cefd822fd1ab100b00e0fd814100b00fd803400c310fd5f7fd63b154e10fd82440e04fd8084ce400fd8154e1fd825fd826fd785fd7cf40c80]) c l6 n6
  have l7_26:=lSF2 rd7_26 1471 rx6 (dH rP 927 56 [0x42121b0c1fd8164d2dd00b0b0232322b0f08fd5a9f080b00b0e6003223c300c0b000fd8282200b0fd81bb0fd829002e00030e7fd1ac0e1dd0e020e6b0f3d00fd,0x82c23320dddd0e03223c000c3fd1a800fd82ddddd22d1d1fd5aad1dde52200fd7e5fd81cd1fd82cd1fd82e2200303030e120e9fd82c0e1220e12020e020730e0,0x20030e7fd82900fd82e0e1fd82f0e3fd1adfd1ad20030ebb000fd1a8003030020e020fd82f0e630200fd8300fd8310b0020e3220ebd2ddb0f3dfd69e1009ddfd,0x663009010e1fd8320f4210090fd833f280e01fd832009fd8330e05b20e3f110e510902030e3fd63cb000fd60cdd00202e002080e7b0f3d00f420f280e0232322,0xfd5abfd1ae003223d200f3dd200fd8342200d2fd81d0e1fd1af20030e1f3d020e4d2dd00f2800f422332003223f3d00d2f2900fd8350022fd5acfd1b02200fd7,0xe7fd81e002e002080e9220020e020fd83620e270ed200300d200f293002020e9fd830220020f7200308d20fd1ac00fd8370fd8380020e838002f720fd8390d20,0x2fd8360030e5dafd1b10e120e2703020fd83a0d2020e5d2f282332003223f4200fd621d200fd83b0d2d2022fd5adfd1b22200d2fd8200d20e1200300f280e03,0x20e6d2f422332003223f2800fd5fef2900fd83cd200d222fd5aefd1b32200fd7e9fd8210e2d2030820fd83d0e1f4202030e92030d20f2903020eb20e920f720,0x308d20fd83e00fd83f0fd84030020e738002f720fd8410d2002fd84200380ec20e6320e1fd8430d202030e7200300d200f2930020ebb70fd5af0020f7200308,0xd20fd84400fd8450fd84630020eb38002f720fd8470d2002fd83600380ea70e0803020fd8480d202030e3b70fd5b00e3b0fd83200b00010f22100f22fd828fd8,0x34f704fd849afd82990010400fd1b45b0fd84af3c9f3c5fd1b40f2209fd1b59a0fd849fd84eb0bc0e580e1322100200d200110e020e6ddfd833dd00900fd82df,0xd835900cc4fd84f1fd82cfd850fd82e10090400bc1f26ddfd851f4c10cc01f2611ccfd8500fd84ff3cfd852dd00fd853b25b2522fd5b1b11e100195229500940,0x42200fd7ecb110090e0100bcfd5b21f26cc10cc01f2611ccfd85010]) c l6 n6
  have l7_27:=lSF2 rd7_27 1471 rx6 (dH rP 871 5 [0xb901fd854dd00fd8531fd5b3220e020e1fd6cc0e130e42e00fd5b40e8fd8220e120e4220e020e1fd6f80070e36020e4220e520b30c60e32e00030e570e1fd83,0x6a00fd85060e020e7203020e3fd82f0e420e46060e3b7e00050e570e1fd844900cc60e0b30e7100b07fd845fd7890d80010fd789100f3cb7b70f0f100f0f0e57,0xe1fd84610e0b30e8220e160e06050e570e7cb0e520e37fd847a1f22a001b7e00040e530e180fd7d1c800fd854ce0e0f110e8f20fd84800b00012e00e9fd8532,0xe02050ef0020e2fd855b20050e590013030020020ed80e132e000600fd84a00fd85160e020e610097fd837f3c001100f3c22100f0f0e570e1fd83810e020e67,0xfd839fd1b51f220f2200100fd8550e62002e00020e530e18fd84e00fd85220e020e6fd831fd83a009001022005b20e3fd60f0fd64002020e610902030e622024,0x242e20042fd5b6004fd1b60fd8560fd85702020e5ce22cefd78a00fd7d24004ce00240020e13a213109fd8583013992e033fd8592030042fd85a3003422a219f,0xd85812392b25b25240202e0911900232003240023fd85920432fd85a02e000300fd5b8233fd85b300bbfd85cfd85d32030223fd85e30603fd5b9fd5ba1f41a1a,0xa001fd5bb1a90b314b3b255b2119110902530034004fd5bcb11e1aafd71cfd10622fd5bd1f41a16a0a001fd85ffd1061a010b3fd5be40fd5bffd1b750fd8609,0xf3c9f3cfd5c09b301b34f739fd858b0013b02f3c01fd8604f2e3b25b252fd1b82e2a249119002320032004003004fd85901f3c911f3cf2eb0fd85abb0e03bb,0xfd6fa301f73901b3fd5c44e0bb00bb244b25b25fd5c3bbbbfd642cece44bbfd6cd4491913bb320e22230034002fd5c54149b324be1b34fd5c694422fd8634a42,0x2004050240044b32b3b32fd154fd864b3ab3b32c62b3b3fd865440e120030fd863a3300bbfd85b03fd69fa55fd1b90fd85ca09ad590066b300b3e0fd6a0aab,221280]) c l6 n6
  have l7_28:=lSF2 rd7_28 1471 rx6 (dH rP 933 26 [0x1d891d811d8f2efd78dfd7a51f3cd811f0ff0f10fd85dfd6650e011b300b3fd80cfd78df0ff0fb3b3fd6a1fd6f91010b3b303200fd864a3da3f16fd5ca0fd85e,0xfa600630fd6a2fd6d6003be44be0dafa60c8fd85ffd75bc800cece4004fd5c9fd1ba00f16fd6d6fd798fd7d3ce0ce0f16f16f17f11fd5cb1cf911b3b25b25771,0xe100195229a00a500922b20b8005050e71090e010750020e3b25b25b9b90fd8660a91009225119005b1a11b20050e390010230020e65b20e3ce0e210902030e6,0x2009100b25b252b30202e091190e022336322030240e050b20e0f110e110902030e9b26b26b21b21b21b21b26b26b2bc6b263211fd09112212fd6ae2fd6fb266,0xbe1e1fd0911fd0911bc16112121616be66beb255b21191109025a00f243003b3f1e1e1fd6aff1e6622b3b3b25b25b3b30fd8670a9101b3b311b3b39025114004,0x66050b20e210902050e61002020032360e090232e002212109220e160e030520eab2050e090103020e960e221e10b1101e200b1100b30f0f101e200f0f1b300f,0xfb30f0f010e5100b310060e12e102202da2da00200da2424002200202021211922b3200325600624240022002020b25b25b333a363a91913300300330023003,0x2003432320060da400320fd5cc00da40034e10da404da4da00400da4e1fd5cd4400da44da0040ce04da4121164fd7e0fd125fd77ab0fd7c21009003fd8632003,0xe5b70e4100900300b255b20220911900200320042e0fd1bb2e0fd1bc00fd1bc2cb0ee44004001440e14040fd1bd401b2050e090103020e810010e3b255b2012,0x911900200120011b11211a1004beb20050e590010010020e54e000900121009fd814b0fd7c3100900b2050e090103020e9fd64620e21009002420030040040e,0x540044004040e7900140030024]) c l6 n6
  have l7_29:=lSF2 rd7_29 1471 rx6 (dH rP 903 34 [0x11b25b25b1b177110101fd66777fd6d3770e07179322350095009b1fd1be007711b21b85b25151b3120201e29109117fd7921e1250095009b1b11010e0fd869b,0x100771e0f0f1f0f7711fd66877fd6fc771fd669fd86a1fd61600d87007fd8691e5fd7921e1fd86b1e1d41b30fd66901e1b3100d8100b3b255b21191003223a00,0xa90057711b215e01b2b80120910911200190051b31211a12323270606e0f2422f240e1f24002300223232b3220202b3626e0fd793fd7d622a002b30020f6d0fd,0x86c0e01090fd86d0c8010900fd5d80f110fd86efd723fd7470e02032bee04be4fd5cefd1bf0e0f6d0c800fd75ffd1c00044cefd762fd86fcec800f6f4004f69f,0x69be4be4bebefd5cffd1c10f6d0c80e1cef4bc8cec800f6f4004fd760c80044bee04be4fd1c2fd5d0fd5dafd06efd06e0e0f110cefd723fd870fd761f11c8fd7,0x62c8fd8710e144ce00f114004c1f16cdf16f2000fd611fd5dcfd647b00e0fd627fd5dd2bbfd5de00ca00fd8700e040e2fd86c009fd86d10f3b00fd86e003050b,0x20e0f110e1109020e5220e220e240f0bb70fd8730e3c80f4b0ce0e6c80e1f6df6dbe4be4fd5d2f6d0c80c8e000fd764fd1c300fd7eefd825cefd766fd874cefd,0x60300f5b4004040b70e0f6d0fd8750ce0eac800be44bec8f6d00cef4bc8cec8c80d00c8fd626fd6284004c8fd1c4fd5d3fd1c40c80c8fd765c800c8fd826be4b,0xe4fd5d4fd1c50ce0cee0c8fd766c8fd8760e1bb00fa64004040b70e0fd8770c80f110e5b7b70e2ce0e14040e040404040e070e6400f20f20bebe2323fd5d5fd1,0xc6f20f200f200f20e000fd768fd1c700443223c300c04004b0b02323bebefd5d6fd1c80b00b0e2003223c300c04004b0b00044bdbd2e23232bb2e10202e1bbb0,0x22fd8780e14230034002f73cf1bb2bb1930f2009fd86cf200e0cffd5e10109fd86f22104fd5e2b255b2119100322390054004b1b1fd5d7b111b1fd1c900f4df8,0x3b255b20120910911900520011b1112bb919bbfd7699fd879fd86db00e010b0fd5e40203fd86e2fd5e60bb03fd871fd8781fd87904fd5e7b255b222911932003,0x340022bb2e0fd6d9002bb1229bb09212]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa (LNa l7_3 l7_4) (LNa l7_5 l7_6))) (LNa (LNa (LNa l7_7 l7_8) (LNa l7_9 l7_10)) (LNa (LNa l7_11 l7_12) (LNa l7_13 l7_14)))) (LNa (LNa (LNa l7_15 (LNa l7_16 l7_17)) (LNa (LNa l7_18 l7_19) (LNa l7_20 l7_21))) (LNa (LNa (LNa l7_22 l7_23) (LNa l7_24 l7_25)) (LNa (LNa l7_26 l7_27) (LNa l7_28 l7_29)))))
  have n7:1900=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1900 rx7 (dH rP 6081 8 [0x2b8bf2b86bf6bfbf26f602fd2bc6e0f616f62626f8d2fd2c066c2c22b8b82f002f0062fab2f0062f00f002f00f782f00667f792b56f632f8c6b56fd2c6c4f326,0xf7a6facfadfae6c42faf6f8f2fd2cd6f7b6f00676bf6c26226f90fb0f91f92fb166fd2d462626e1fd2d56fb26fd2d7fd2d8b2bfbf2b8f00b2b51fd2d9b2bc1b5,0xb2c41fd2dab2b81c4b2b8b8f93b2b8b8fd2dc48e0b2bf2b82b8bfb21fd2ddb2b81b21fd2deb2b81b2b8fb3b2b8b8488211f0012212f002f0027241e1fd2e01fd,0x2e1141711212121247f7c74fd2e3b2b5bcb2bf2fd2e4b2b52bf9b5b5b2b51fd1ccb2b51c4b2b5b5fb4b2b5b5fd2e64b5f02f02b22b221b8b5b2b59b5b21fd2e7,0xb2b81b2b8b2b85e091f9419b512212fd2e92fd2ea2fd02c2491919b5191fd2eb9191121212124fd02cfd2ecfd02c4fd2ed16f601fd2dd61b8b51bc1b51b5b51c,0x41e0c41fb5616fd2ef6dcdcb511b5f55bf1f631bffb6fd2f11fd2f2f551f55fd2f3f55fd2f4f5566fb71bcbc11fd2f61fd1ce1b51fb8b5fd2f81b5fd2f9161bc,0x1c41fd2fa1fd2fb1c4fd2fcfd2fd1f95fd2fffd3001f976f0217671c21fba1fd3031616fbb6fbc6fbdfd307b2b5b5b2bf2fd308b2bc2bf1bcf5eb2bc1fd309b2,0xbc1c4b2bcbcfd30ab2bcbcfd30b4bcf74f74b22fd2bcb2b82b2b51bc1b8b5b2fd0731b21fd073b2b8b8b2b8f984f07f0721fbe1b5fd30e12212f992f682fb924,0x1e1b5fbf1b51f7e41b51121212124fb9fc0fb94f9a1b5f5e9bf1fd3159b51bf9b5b59b51fd1cc9b51c49b51fc19b51fd3179c217971f0216169b51b51b8b511f,0xd3181fd319116165e091191fd31afd0931fd093fd31bfd093fd31cfd09366fc291fd31e9b5191fc39b519b5191fd3201f9b1fd3221616fd3236fd3246fd325fd,0x32616f611fd2de61fd2e71e0fd3181b8c41b81c41c4c41fd327616fd3286f25f25211fd32912211bf6f7a6bf1fd32a2fc42fd32c266fc51e2b51fd2fa1b51fd3,0x2efd32f1fd3301fd3311611b8b812121f32616fd3321fd3336fc61fd3356fd3361f3267176c2fd3376fd3386fd339fd33ab2c4c4b2bf6fd33bb2b86bfb2b51fd,0x33cb2bc1b51b8f32b2b86fd33db2b86fd33e68e0b26f62b2b86b2b81b21fd319b2c41b81b8c4b2b86b26f9c688211fc71f5a22f5a12fd3412fd34226641e1fc8,0x1fd3441416112f9d1f32216fd1d11f32646fd34664f9eb2b8b8b2bf2fd348b2b82bfb2b51b8fd349fd34ab2bc1b8b5fc9b2c41f9fb2b81c4b8b8f474b8f33f33,0xb22b22b21fb5b2b81b21fd327b2b81b8b8fd34db2b8e04b8db211fd34e12212f7f2fd3502f67241e1fd3511fcb141f671121212124f67fccf674fd35406f8db8,0xfb30b86b86e2b8b8fd34d0b86f806f47f806d4d40fcd0fd3570f81060e2bf0f8f0bf0fd3590e16fd35afd1d46fd35b00fcefd35db5fd35efd35f0f950b5fd360,0xfcffd362fd363fd36400fd36560fd3660fd367fa06c40fc60c46fd36960060b8b80fd36a0f2f00fd36bfd36cfd36d0f020f2f7f2f070d4c2c2b2b8b80bf0b8fd,0x36efd36f0b80b8bff000b51fd3700bc1b50c41fd3710b81c40b8f2f0b8f3ef3e02fd2c0b2b80b21b21b21b21b2b80b8e0fd09a4dfdf010fd37202010e51e1fd3,0x7300140011002100200fd37400cd6f80f2f6bffd375fd3766f7bf37bf6b5fd377fd3786f97fd379b56c46fd37afd37bfd37c6fd3366fd37dc4f32b8e06c26fd3,0x7e7f2f676f47f02f02b86b86b86fd2efb8f986e0fd3286f9c6b8b86f80b8b8fd09a6f10f10f37fd37ff37fd3806fd381f376f37fd382f37fd383f3766fd3846f,0xd385fd1d76fd386fd387fd388fd389fd38a66fd38b6fd38cfd38d6fd38efd38f6e1fd390fd3916fd37e6fd392fd393fd394fd3951f001bf1f9411fbe11b81f63,0x1bc1fd3961e2fcd1fd37ff05e0bfbfb51bfb5e218bf1bff00bff00bf7bf71bfbf11fd3971fd1d81b51fd398b5fd3991b5fd39a171fd39b1c41fd39c1fd39d1c4,0xfd39efd39f1fd3a0fd3a1fd3a21fd3a3fd3a4fd3a517e01bc1fd3a61fd3a7171fd3a8fd3a97fd3aa7fd3abfd3ac9b5b5fd3ad9b5b5b8b5b5f009bfbf9b5b5fd1,0xcc9b5b5c49b5b5fd3ae9b5b5fd3af9b57797b5fd3b0bff00f00bf9b5e0fd30e98fd329fc78fd34efd357fd372fd3805e09bfb5b5bfbfb5bf8bf8bff00bff00bf,0x7bf79b5fd3b19b5b59b5fd3b29b5b59b579b5fd3b38fd3b48fd3b5877fd3b6fd3b77fd3b87fd3b9fd3ba32fab2382fd2f22fd31a3223382f7a2b8382f812fd38,0x13e18383bfc43bf3c43c4c43838373732233b52fd39c2b538fd3bbfd3bcfd3bdfd3befd3bf77fd3c03bfbf32fd3c13823232382fd3c2382fd3c33827372fd3c4,0xfd3c57fd3c67fd3c7fd3c80f00f000fd2e9fd2f3f99fd31b8fc4fd3418f7f00fd382fd3c9b80f8f0b8fd3cafd3cb8e00f000f0008080bff000bf0f840f00f840,0xe18fd3cdfd1d98fd3ce00fd3cffd3d0b50fd3a00b5fd3d1fd3d2fd3d300fd3d480fd3d50fd3d6fd3d78c40fd3c20c4fd3d8fd3d9800fd3da0bfbf00fd3db00fd,0x3dc0fd3dd07070fd3defd3dfb80fd3e0fd3e1f7b0b80f84f00fd3e2b50fd3e3fd3e4fd3a30b58c40fd3e5fd3e6fd3c30c40bfbf0fd3e70fd3e87ba070fd3e9fd,0x3eafd3eb0f00f78f000f00fd2eafd2f4f68fd31c8fd32cfd3428fd35000fd383f03e00f000f000fd077808fd0770bf0f840bff0000d00d008fd3ecfd1db8fd3e,0xd00fd3eefd3ef00fd3f080fd3f10fd3f2fd3f3800fd3f400fd3f500fd3f64b8074c20bf0774b5074bc074c4074fd3c4070fd3e7070fd3de070bfbf07f794074f,0xb74fc24fc548400fd384487070707070e2bf070bf78fd3f7fd1dc8fd3f800fd3f94004800fd3fa40704fd3fb00700fd3fc121211fd2f611fd31e1e2b81fd2fa1,0xbc1fd3fd1fd35a1fd3858e021fd3971b5fd3b112212bf1fd39c1bf2fd3fe2fd3cd2fd3ec2b32fd3f71b5c41b51c41c4c4b5fd3ff1b51fd400b51b511b5b51212,0x1212fd401fd4021fd403fd404fd4051fd406fd407fd40817b371bcfd409b3fd40ab3fd40bfd40cf3ff90fd2e0f3f9b5b5fd40db5b89b59b5e0fbf9f6afd32ffc,0x8f6afd351fd35bfd373fd3865e09bfb5fd40eb5bf9b59b5b59f6afd3bbf3ff6af3ffd3cef3ffd3edf3fb9b9fd3f89b5b59b5b5fd1cc9b5b5c4b5b5f529b5e07b,0xa97b5b5fd40ffd4109b5fd3ff9b5e1fd4119b5e09b5b59b5fd412f6afd413f6afd414f6ab9b9fd415fd416b9fd417b9fd418fd4190fb01011fb811fc31e200fd,0x3871b80f950bc1fd41adce001fd3980b5fd3b20fd3bc010e2bf0fd3a00bf0fd41b0e11e1b5b5fd4110b51fa21f52fa2b5001100fd41d1c40fd4030c41fd41e10,0xfd41f0b5b500fd42000fd4210fd42207070bc0b5e0fd423fd4240b5e0b8fd4250bf0fd4260b50bf9b5b50b5b5fd1cc0b5b5c40b5f530b507070fd4270f91fd2,0xe109b5fd2f8b59b5fd07bfd330fd344fd07bfcb00fd3885e00b5fd39909b50fd3bd0fd07b0e59b59b59b50b5d5e0900b5fd07b00fd428fd07b00fd42900fd42a,0xfd42b1bc1fd42c1f971b81bffd42dfd42e1fd3a3f40bf1fa2f531c41fd42f1fd4061c4b5e01bcb6fd4307ba17fd431fd432fd433fd4341f921f401fd2eb11f,0x7e1e3fce1fd389d6e0b511b51fd3bef401f40fd3cff40fd3eef40b6b6fd3f911fd4001f4c1b5b51fa2d5e0b5fd4351b51fd4361fd4371fd4381b61fd439fd43a,0xb6fd43bb6fd43cfd43d4fb1479b54f024bc9c29b5fd2f949b54fd3314b34fd3644fd38a5e09bfb5fd43e7bf9b59b5fd39a79b57fd3bf7b37fd3d37fd3ef47749,0x779b5b5fd1cc9b5b5c49b5b5fd43f9b5b5fd4404b5bc9b59b59b5b59b5fd4357b57974b5b3fd441b3fd442477447ba74fd4431bc1f021c21b51bfbcfd4441bc7,0xbf1771bc1fd4451bc1c41bcbcfd4461bcbcfd4474b5b51fd2d41711bc11fd3201e2fd3651fd38b4f07f0771fd39b1b5fd3b31fd3c0717fd3d47fd3f047741e1b,0x5fd4121b51fd4364b5177b571fd4481fd449171447ba74fd44a02202fba2f9b2f3222f9d220fd3660fd38cfd38d2b80fc60b82fd44b8e00fd3a60fd3b402fd3c,0x102f3200fd3d500fd3f10bffd44cf000fd3c20bf0fd44dfd44efd44f0e1c422c4fd41300fd437fd450b50fd4030b5fd451fd452fd44100fd448c4c4f320c42fd,0x4532f32fd453c4f32002fd4540c4c400fd45500fd4560fd45707070fd4582b82fd4592fd3362b82bf2fd45a2fd3c32bf2b5fd45bfd45c2fd406fd45db52fd453,0xf32c4e02fd45eb3fd45f7ba27fd460fd461fd462fd4632e2fd3032fd3222e2fd367fa02fd38efd38f8e02fd3a72fd3b52e2fd3d6fd3d72fd3f2fd3f32b32fd3f,0xac422c4fd414fd41dfd428fd438fd442b3b3fd449c4c42fd453c4c4f32c42c42fd464b3fd465b3fd466fd4676b86b36c26c42bf6b32fd3c46bf2b56b32bc6b56,0x772fd45e6b32fd4586b36c4c426262626e0fd33266b326266882fd3a82fd3b66722762fd3da2fd3f426b364fd3fb6226fd415fd41ffd429fd439466462fd4546,0xb326c4676c4746b364fd4680fd2d5404fbb4fd3234fd3374b34b80f020b84c240fd36a0fd390fd3914dbdb0fd3a90fd3b70fd3c50b30bf0fd4690bf0fd3e70e5,0xb3fd409fd1dfb34b50fd46a0b54bcfd41600fd43a40044c40fd46b0c44fd45eb300fd46440040770fd46cf33f330ba7070fd46c7fb2f7c7fd2ecfbcfc0fd324b,0x3fd338fd346b3fccf2ffd374fd37ebaf47ba7fd3aa7fd3b87fd3c67b37fd3db7fd3f57e1b3fd40af82b3fd417fd420fd42afd43bbaba77babab3fd455b3fd465,0xb377b3baf33ba0b84f020c24b80bf0fd46dfd46efd46f0fd3de0fd470bff000b5fd471fd4720bcfd473b50c4fd474fd4750fd458b3c40770fd46cf3e0fd2d740,0x4fbd4fd3254fd3394b340fd36c0fd392fd3944dfdf0fd3ab0fd3b90fd3c70b30e2bf0ba0bf0fd3fcb3fd40bf46b3fd41800fd43c4fd4430ba0ba4fd44ab300fd,0x4664f130ba0f134fd4680fd46c0ba7ba0cd7cdf33f02dfc2fd354bffd476fd477cdbffd478cdfd479cdfd47acdfd47bcdf13babaf2fbffd2d8fd2e3bffd2edfd,0x307f9afd326f13fd33af9ef13fd354fd36bfd36dcdfd393fd395bffd3acbffd3babffd3c8bff13bffd3dcbffd3f6f13fd40cf46f13fd419fd421fd42bfd43df1,0x3fd456f13fd4673e11313e218318313131fd3973138e0b13e381332b13838383838311b13318e013e1b0fd47c1b01b1b01b0118b132323232b01b1b0fd47d1b0,0xfd47e1b01b1fd47ffd480fd481fd4820b7101e600b71b100fd0cf11fd39800b7b1b1b4b10f19010e23b10030b10e11e1b1b1fd48300b11b118b180031b1b1001,0x100fd48410b101fd485100fd4860b4b10e2fd4870e0b10fd0cf5b405b4fd1e0fd488030e03b0b4f040b0f5f0fd0d4b00b1b10b40e0fd48905b70b05b15b05fd0,0x965b7005fd1e0fd399005fd1e05e00b00b00e5b0e2f1c00b1d5b000b1b000fd48ab000fd48b0e175f0555f0555f055f055f055f055f055f055f055f05fd39a57,0x5f0553b0735e17b07b07f2a7f2a7e45b0f5f5fd0d4b05b4fd48c5b4b4b1b1fd080b0e2fd48db1b0b1fd48eb07e1b1b0fd48fb0fd490b077fd491fd49277fd493,0x1fd0801e0fd08013b1b117b13131711b18811fd4941b111b1fd4951b1e1f051f12171e6f121f121fd39b71f12fd080b1b4b11f2d717f147f147e11e1b1fd4961,0xb11b1e0177b1711fd4971fd498171fd499fd49a77fd49b3e11313e21835183513131fd39c313831383e128b1383838383113e1b01b01b01b0118b132323232b0,0xfd49c1b1b0fd49d1b1b0f0617b071bcfd49efd49ffd4a0fd4a11551315315813e053e011b01b01b0171e13131e08313181813311b11e0b0b01311b1138b01b01,0xb01b011fd4a2183535183318253315183e051b182c61fd4a32fd4a41fd4a52fd4a617271fd4a73e1131338338313131fd39d313831383383383838383831b113,0x8b01b01b01b01323238232fd4a8fd4a9fd4aafd4abfd4acb0b11515b0f12b1f12fd39eb1c3b0c3b03b035b0e151b085b0b43c3c3b0b01b1b1b01b0b1b0b0f483,0xb0b0311b077fd4adb0e11b1b1b01b1b1b0b1b0b1fd4aefd4afc3f12f08f12b0fd1e6f12b1fd1e6f12b0b8f125fd1e6b8f125b0f12f08f12af12fd1e6f12fd1e6,0xfd39ff12fd0dbf12fd0dbc3b0c3b0c33b0b4c33b05c3b0c3b0c3f04f04c3af04c3f04c3f04b05b08f048b05f1cc33b0b0fd47cb0fd1e7b0b0b1b1fd483b0f1cb,0x1b1b0fd48db1b0b1fd496b03b0fd4b0b0c6b03b1b1f2cb0fd4b1fd4b27b07fd4b3fd4b4b0fd4b5b0ab0fd4b6b0fd4b7afd4b8fd4b9afd4bafd4bb0b7101e600b,0x71b8050b8151fd3a000b7b1010b10f19010e2f44b10e11e1b10011f1fb1b1001100fd4bc130b1031fd4bd100fd4be0f48b10e2f0607070bc15513b05305b4103,0x35b0b0f043b0b0311b077fd4bfb0b1b0b7b1b7fd3a1b10b00b0e200b0b010b101b0b1b0e210b11b1b1b000b1fd4c0fd4c10b8b7505b7b8030b4050305b0803b0,0x503b0fd4c20fd4a4b030b1b10c107070fd4c30b7b70b0b7b1b7b0b7fd096b7b700b7fd1e9fd3a200b7fd1e90b00b00b00b000f4800f480e1b0e20b10b1b1b000,0xb1b000fd4c4b000fd4c500fd4c60fd4c701b815151b8b1b1d31b1b1131fd4c81b113b1b1f041bcb1717b1f061f2c1c01f2c11f2c1e3f2c1f2c1fd3a3f2c1f2cf,0x2cc011b11d1c01c0d3c0ac0d3c0d311b11fd0d41b11b1d5d51b1fd48e1b11b11fd4c91a1fd4ca1fd4cbafd4ccafd4cdb0b11515be4be4fd3a4b17b07b03b035b,0xe15b0f051537377b0b0b1b0b011b1b17e03b0b03b0fd4ceb0fd4cf11b0e2b1b0b117b1714bc74be4be4be44b8454b845be4be4be4be44fd3a54e0fd1ea7b07b,0x43b0b473457b07b07f2a7f2a47f2a74f2a45b087543b0e2b1b0b147b174bc43b0fd4d04fd4a6b034fd4b1fd4d1fd4d24c1fd4d3fd4d44bcbcb0fd4d5b0fd4d6,0x47744774175f05571fd1eb37535718375f057b0f2a3b0737fd4d77fd4d811b0b1b06b1677070b07b07700b0b0007117b16b0b06b000b1710717b12e032388151,0x5fd3a68080cc8cc8e138e038fd4d9fd4da002200510b150fd0d41fd48ffd4973223fd4b500fd4c9b0fd4dbfd4dc10b1b00fd4a41fd4ddb1fd4d500f22383fa48,0xfa48fd4df33fd4e077fd4e1155138835fd4e21b11fd4e35b42b0c6fd4e41b121b1fd4e5b0fd4e6fa4833fd4e777fd4e82e0323fd3a78383a8a883322fd484fd4,0x8afd490fd4983223afd4bcfd4c4afd4d6b3b3f2e3fa4382e0323887717fd1eb5157f05070f097f097737370022007757b41517b13223fd4b600fd4ca7007b07f,0xd4e910770717b1373787fd4ea77fd4eb331551388325fd0d4121b152b0fd4a661b321bc6b0b377fd4e7fd4ecfd4e1fd4ed332e0323fd3a88383d78d777883322,0xfd486fd48bfd491fd4998382fd4a22fd4a83fd4b7fd4befd4c5fd4cb4664fd4df83737fd1ecfd1ecbe4be41515fd3a9fd1ec0a0afd0a2a3d93d900fd47ffd1ee,0x510b150b4100fd492fd49ab3fd49efd4a9b3b04fd4b110b1b00fd4ee14bca00a40043fd4ef3fd4e777fd4f0cafd4f177fd4f0fd1efe06fd1ef6fd1ef7fd3aa77,0x17fd1eb5157f05070d87d877373700fd480fd1f0007757b41517b16fd49ffd4aa6fd4aefd4b8fd4b90fd4c00fd4c6fd4cc7007b07fd4f210770717b1373fd4f3,0xfd4f17e0ca7e0175f05571fd1eb3773571b1175b407e01b10177b0fd4f437fd4f5fd4f677387fd1ec77fd0abe03fd0ab377070a7a00fd481fd1f100773fd4a0f,0xd4ab3fd4afafd4ba0fd4c10fd4c7a7007e0fd0e6715513fd4f7cafd4f8caca3805b4101b150b0c1fd4f91b101bcfd4fab0fd4fb3fd4fcfd4e1377fd4f0fd1ecf,0xd1f2fd1f2be4be4fd1f2fd3abfd3acfd1f2fd1f20cf0cff85cfcaca00fd482fd1f300fd493fd49bbbfd4a1fd4acbbfd4bb00fd4cd4004fd4f07fd0e6705b705e,0x1f195f195b7005b7b8050b855fd1f4fd3ae005fd1f40b4050f190f1900f4400f44030b1030f440e15b45b455005a550dc05ad6500b4a00aa30f4503af75f1900,0xfd4fd0550fd4fe0e0fd4ff0fd50007070c1c05d15ab855fd1f7b85e0b455fd1f75fd0f15d15a5fd1f75fd1f7fd3af5fd0ed5fd0edc03d3d3c03af2c5b4c05c0d,0x1c0fd0f1c0d3d3c0ad3c0d3c0d355afd501dcad65b458a3fd502f45ac6fd0f135e0afd503fd5047a7fd505fd5065b4fd5075b4b455afd50155b4a5b4b45b4fd5,0x8afd509fd0f1afd0f1fd50afd0f1fd50bafd50cfd50dafd50efd50f75be54b8554b85e3be5be5be5be54fd3b0545fd1f843f14f1b734bc5b4757f2d7fd1087f,0x147f1447f1474f1455774f075543fd510fd1f94f89fd10834fd503fd511fd5124c1fd513fd5145e1b45b45b45b4557554fd108fd515fd108fd516477447745e1,0x8b1853253e25b4b45b4fd5075b45b43535353528528525252fd3b152583e32332383838385e032323232b02fd517b0fd5182b0fd5192b02f4dfd51afd51bfd51,0xcfd51d5e1b1e05b45b45b400afd501ab4fd51e500b405b70f195f195b7005b7fd1fb00fd0fd5fd1fbfd3b2005fd1fb0f190f190e230030e2a00aa0fd5170afd5,0x1ff1900fd5200550e2fd5210e0f4d7e0f83f4d55b1fd1fc73f4df8373f83f4dfd522f83f4dfd102f83f4dfd523f83f4df4d5e4b1b1fd0805b45b45b4b45b4fd5,0x857757b475f2d5fd1025f2d5fd1fc5fd1fc5fd1fcfd3b3575fd1fc7f2d7fd1027f147f147e1fd102fd524fd102fd525fd10277fd526fd52777fd5282332cc80,0x3223cc00fd5099cc5cc0f45905ccfd529fd52acc00fd515228e0585fd3b480cc08e238e038fd52bfd52c22009b10fd517905b1ccfd524383a8a8fd52d33fd52,3883914543]) c l7 n7
  have l8_1:=lSF2 rd8_1 1900 rx7 (dH rP 4378 18 [0x295aafd5302ac6a95855838839ab1fd531b1a95a833a77fd5322332a83e0a2f752838ae2b3b3fd51622fd3b583a38e022ae0fd5253a382332f097003223f0900,0xfd50a7007975707905f097fd53322887787fd1fd575750f0907e03787377fd53422007797579b17fd535373787a77fd536332956d7b32d7f8969585583883295,0xb12b1f4d977afd537fd52fa332332d783e0d72f892838d7fd4fdd7fd50b466422fd3b683d738778822fd520d7d7fd526fd52d83737be44beafd1ec00b3fa8ab3,0x945a0fd538905a4fd503aa0fd4fe0aafd50c4004fd0a2e05fd0a25fd3b7fd0a20a0a3d93afd51aa9b10fd539905b100afd5273fd53a3a77af85a77ad866fd1ff,0xd87006fd200f826d800fd50d7007975707905d87fd53bd8fd1fffd1ff7fd3b877fd1fd7fd1fd575750d807e03737fd51bd8007797579b17fd53c373fd53da7e0,0xf857e00957afd53e07e095775e07fd0aefd1fd377fd53f773897b1fd540779537fd541fd54277387fd0a277fd0ae33fd0aea7003fd201a3a00a7007fd0aefd0a,0xe770a07fd51ca007e1a7095fd543cffd5440cfc1cf95f8555f853fd545cafd546caca38095b10b1f4d93fd547fd52f377afd0a2be44becfca00bbfd202f46bbc,0xfcf0fd4ff0cffd50efd50f4004f85e0fd3b9fd3baf85f850cf0cfcacafd51dcf00cffd528a7a72323b0f08b05f085fd3bbf083b03b0c3b0c3b0e23b02f5f2b03,0x3935b02f5f925b033b0d1b077fd548b0b09b09b0b0fd549b0e0fd54ac3c3fd54bb0b0fd54cb0ab0b9b9fd54d15152323fd3bcf19e00101e03f193f195151b0fd,0x549b0fd54ed1fd54e0e13232a00a3a320b13032afd54ff1900fd550b0b0fd55177fd2032b03e0b02fd5523b0b03b0b03223035b02f5f025b033b0f19b077fd55,0x3b05fd0965fd3bdfd096b0b00b00b0e09b09b0e1fd1110e1b000ab000fd55423323fd555d1fd556d1d133fd54ef193fd5572fd5582d133133fd5592fd55a12b1,0xd133b0b0fd20377fd55bd1d11515fd3bed1c01c01e0d1d15151b0fd54eb0fd111fd55cfd55dc0c0fd55ed1afd55fd1ad1b6b6fd5602323be5be5fd3bffd2043b,0x3b0e07b07b0e0773b02f5f2b033935b02f5f925b033b0fd561b0fd562b0f2d9b09b0b0fd55cb077b077fd563b0b0fd564b0a477415157727fd205323730101e,0x37375151b07e0f2d70e13232f1e00fd565700737320730327fd566fd56777fd56877273e072fd20537737b0322303572f5f0257337fd5697fd56a77b05fd206,0x5770606e09b09b077b070e1b000a700723323fd203f2dfd56bf2df2d33773223133fd2032fd56c12bcf2d33fd203fd56dfd203fd56eb0b01515fd3c0f2de0717,0x1e05151fd54afd55db07b07e0fd56ff2df2dfd570f2dfd571477403302323383383200320032fd3c1003808083880080080380030fd5720e13223fd54b00fd55,0xefd57300fd574fd56300fd56f3380032c633880032c638002fd5750330e63302323e22003280508352fd3c20038080803030e28fd576f150e13223fd54c00fd5,0x5ffd57750b105fd578b1fd56400fd570300228fd57930020330e2fd57a07070c1283535282c6825ab12b1a52c683e02c6c6727c6fd57b3e12323e223232fd3c3,0x32383838383e08383838383223ae2fd565afd57132c63823232afd57cafd57d283535282b3825f24b12bcf2452772c6f24fd57e2c1f24fd57f3e42323e223232,0xfd3c432383838373373383837343223fd54dfd550fd554fd560477432fd57538232324774be4be42323fd3c5fd2080b30b3e03d93d9afd49eafd209b0fd580b0,0xfd20300320fd58130320034320fd58230324c6a00a400473fd583bbfd58477fd583f176f176f177fd3c67727fd205323730606e0773737f17fd49ff82f17b07f,0xd58577fd5867fd5870e13232f1700fd57c700737320730327fd588fd5847e0bb7373e273fd2053e17fd5897b0373fd58a3e103373fd58b0373e07d9773e17303,0x3e1fd4a0a30e1300a3007e0fd11b723323fd58cbbfd58dbbbb33b0fd58efd203b03223033fd58f2fd59002c1bb3377fd583d9bb4bb4bbfd3c7fd3c8bbbb0bb0,0xbbe3fd4a1f46bb0e1bb00fd57d4004fd5837fd11b7b7080a0a080a00880f038c20e1a8fd20a8e2b7008b7008fd20af84008fd20a8fd591a8a00aa00fd592a00f,0xd59380fd5940afd59588008fd596800fd5970880e3d00d0083831515fd3cd8e00808383fd5918fd59183f273e0fd598fd5995fd59ab4151fd59bb18f27223882,0x32fd59cfd59dfd59e00fd59fb0fd5a0fd5a110b1b00fd5a21fd5a3b1fd5a400f3133fd5a5b3b3fd5a6c53fd20b3c5fd20bfd20b5fd1635fd3cefd20b0f040c5c,0x3ac3ae0003f27f273c5d3c5d3d3c500fd5a7fd598c5c500c59b19b1c5fd5a8fd5a9fd5aab0fd54cb0fd5abc3c3fd5acb9b9fd5ad1005b70030e980e1fd5aec50,0xe050b40010b1d300fd5af100fd5b0300fd5b10e5800b10030050e73800b7fd5b20e0fd5b30e080c50f27030e1500b10050080e1b70050e9c5090500b10fd5b40,0xfd5b5b000fd5b60e3fd20c33fd20c0d3d30e03fd5b7fd59f3c5c5fd5b8f04f04f3100fd5b9fd20cfd20c1515fd3cffd20cc0ac0ae0fd599fd20dc50c505151fd,0x5bafd5bbfd5bcfd5bd1fd55f1fd5bec0c0fd5bffd5c0fd5c1b6b6fd5c2c53fd20e3c5fd20efd20e5fd20e5fd3d0fd11f0f040c5f04c5c3ac3ae0003f27f273c5,0xd3c5f1ff1fc500fd5c3fd59ac500c50fd5c4905c5c5fd5c5fd5c6fd5c7b0fd5c8b0fd5c9c3c3fd5cafd5cbfd5ccfd5cd100b7b70030e7fd5aec50fd5c4010b,0x1f1f00fd5ce100fd5cf300fd5d00e1f480050e73800b7fd5d100fd5b30c500f27f27003800f4400b10e1b70050e59050c50fd5d20fd5d3b000fd5d40e3f1f33f,0x1f0d3d30e03fd5d5fd5a33d300c5e05f3100fd5d6f1ff1f1f1f1f1ffd3d1f1fd3d3c0d3c0fd592d3fd592fd59bf6e00c510b1c50fd5d2fd5d7fd5d8fd5d9fd5d,0xa1fd5db1fd5dcc0c0fd5ddfd5defd5dffd5e01b815151b813b1d31f2cc051b1b1131fd5e11b1131d6b1813b151bcb1717b1f061f1f1c01f1f11f1f1e3f1f1f1f,0x1fd3d2f1f1f1ff1fc01b11b1d31d1c01c0f1fc0d3c0d3c0d311b11f6e1b11b1b1fd5b41b1fd5e21b11b11fd5e31fd5e41fd5e51fd5e6fd5e7fd5e8fd5e9fd5ea,0xfd0903fd0903be5be5fd3d3fd0900f2a0c5f2ac57a7af03a003f27f273c5c50fd5eb0c5fd5ecfd5ed9c55c50fd5ee905c5fd5effd5f0c5fd081c5fd5ba9c55b1,0x9b1fd5d7fd5e2c500c5fd5f1fd5f2b0fd564b0fd5f3774774100500fd20f0f8a003080e580e1fd5f45001c50e0fd08100fd5f5100fd5f6300fd5f70e9fd5f800,0x700700fd5f90e13800f8af8a0e2fd0900f27030e3500fd5fa00500fd5fb00fd2110050e5900b100c500fd5fc600fd5fd0e3fd08133fd0810f14f310e03fd5fef,0x313f3100fd5ff1f31bcf310fd60010bcf31fd601fd602c5fd0901515fd3d4fd081f14f147f147fd593fd082fd593fd5a8fd5bb5fd5c5b4151fd5d8b1c50c50fd,0x603fd6041fd5701fd605774774882003200380030e6fd5940e180e1fd606fd5a900fd5bccc00fd5e3f2700fd607308020f5b3080020fd60980ea80080030030e,0x63302323383383200320032fd3d50038080803803808fd5940380030fd60a0e13223fd5c600fd5d9fd60b00fd60cfd5f100fd6033380032fd60d28f5b38002fd,0x60e08e0003030e583380880f27fd60ffd59ff27003e2fd61000fd61123232323fd3d683838afd5958afd5aafd5affd5b5fd5bdafd4bcafd5e4320f5b30323233,0xfd612fd613fd614fd615fd616b3b3fd61723323322332fd6182fd6192f5b83e02fd61a2fd61b3e12323e223232fd3d7323838383e188fd59538383223fd5c7fd,0x5cefd5d3fd5dafd5f2fd5f5fd5fcfd6043323323232fd61cfd61dfd61efd61f200380030e7fd606fd5c800fd5dbf2700fd62002308020fd57980e230030e5833,0x80880f27fd621fd5a3f27002880303e2fd62200fd623882323fd3d88e0383fd5968fd596fd59c8fd5c9fd5cffd5d4fd5dc20fd60d02320fd5793088fd62433fd,0x625fd626fd627fd628283535283328283325fd629b12b1fd62a52fd579828e03e12fd62bfd62c727fd62dfd62e3e1232338338323232fd3d9323838383383383,0x838383832fd59d238fd5abfd5b0fd5b6fd5befd5f3fd5f6fd5fdfd60532fd60938238232fd62ffd630fd631fd632fd6338820030080f8a003080e9f0900fd5e5,0xf2700fd63402300230e080eafd63500700700fd6360083380880f27fd637f31f2700fd61000fd6382fd622fd62b60b320c16fd639b3332323fd3da800383fd59,0x78fd59788d7fd4bed7fd5e620fd60e02388232fd624fd62f3030334664fd212003be0040e9c500f31a00fd5e7300fd6100fd612b300fd6300e170e9b70b7006b,0x70fd3db00b70f8a003080e780e1fd63a0fd5bfd800fd5e8c50fd63b00fd63c0fd63d0fd613600fd631300fd63e0e7fd63f0e070e0800700300ca0e13800fd0b1,0xf8a0e2fd6400c500fd641fd64200380e1d900fd0b10fd0b10030e6fd5c0a00fd5e90fd614300fd6320e830b70e0fd6430e080fd6440c50fd645030e1300700ca,0x800b7004b70fd3dc0e7cf00fd5ea0fd615bb00fd6330e5c10e0ba0fd213003be0040ebc500f31fd5ca00fd5dd0fd61c300fd622fd12800fd6250e770e1fd64,0x60e0c104be0be4be4be4be4be0044b8050b8454fd3dd004fd2130d90d90d90fd1280e230db030d900d900d9fd128fd5a5fd214fd128fd5ac00fd5c1450b1054b,0xc4004fd12800fd616430fd647034fd62b40040db08070300fd63f00c10c1cab700600b70f8a003080e3d000fd63afd5cb00fd5dec50fd64800fd6490fd64a0fd,0x61d600fd62630800fd64b0fd64c0e1ca00fd6460070e0ca0e13800f8af8a0e2fd64d0c50fd64e030e3d900fd2150030e5d000fd5cc00fd5df0fd61e300fd6270,0xe4700fd64f030b700fd6430fd6500c50fd6510300700700b70040e5fd5cd00fd5e00fd61fbb00fd6280e1c10e0fd64f0b845054b80c1f0cf0c05c1b10bcc1503,0xc1fd6530c1bb30770c1d904b70be4be4bb4bb4b70044fd3de004fd2160ca0ca0bb0bb0e5bbfd5a6fd217bbfd5ad00fd5c24004bb00fd61740040e1aaf2ca33fd,0x218af04fd654003fd219a3aad3a00fd655a55fd218ac50afd656a095b0fd657ab0c3c3afd658afd659afd218fd3e2fd12bf42f42c3ac3afd65af04fd65ba00af,0xd65cfd65da10b70e1afd65601b10e0510a0e4b70030e6fd21a0e3a0e030a0e7a0b7101e2b8050b8151e200b71fd3e300b7b101b10b1f44050b1030f440f19010,0xe51f2cb11e1b1fd65e001b1b1001130b11fd65f03080dc05030f0607070bc100a100fd6600e1aa5a33fd21bad3fd661003fd662a3aaf04a00fd6631f2cf2c1ad,0x3a01b10afd6641fd665a1c0c0afa6afd667afd21bfd3e4fd21bf28f28c0ac0afd668d3fd669a00afd66afd66bab7050e0b10e09500afd664b00a0e530f03b70f,0xd66c0e5a0fd219030e8fd21c0e6a2030e0fd6570fd665003802c60e030e38e00030e28f150080e1f150e3a00fd66d80e020fd66e0e280e030e23302323383383,0x2805083520032fd3e50038080808380388038080308f15f150e53223fd66f50b105fd670b1fd67100fd672fd67300fd67428c638002c638002fd675080803030,0xfd67607070fd6770e1]) c l7 n7
  have l8_2:=lSF2 rd8_2 1900 rx7 (dH rP 4825 92 [0x3e08338a8fd678ae1003e0a00fd6792332a8ae1302c603833afd67aafd67bfd3e68e03a38fd67c820fd67d02007a030e0fd67ea0a030a0e0700be040e0a0a0a0,0xa0e2fd67f0e0fd6800e0fd21d0e4a004b805450b80fd681db450b14bc05430fd6824c6030770fd680ca04be0be4be4be4be4be0044fd3e7004fd21e0d90a0d90,0xd90e3d00d00afd683afd209a00a4004a00a400400fd68400fd685b7060e0fd6580fa6060fd67a0e2fd67f0070e0cab70fd3e800b70f8b0030f030da0e3d00e2d,0x80a0fd68600fd6870fd6880fd689300fd68a0e7d9003f0300fd0b3f8b00fd68b0a0a00fd68cfd68d003800d900fd0b3030e0a0a030a0e3700fd68e0e0da0e,0x4a00b7040e27fd6590fd6670bb0fd67b0e2fd6800e0fd68e03b70b70fd3e90e2fd68f00800fd2200e3fd6900e0fd6910a0fd692030e4fd6930e04b700b8454b8,0x5be4be4bb4bb4b70044fd221fd3eafd3eb00fd1304fd130030f0cfd694f0c03d00ca0ca0ca0bb0bb0e3cad00d00ca05fd695b10bcfd696503fd697fd6980fd6,0x77bb303070df080fd680d9bbfd699fd222bbfd69a00fd69b4004bb00fd69c40040fd69d00fd69e0fd223080fd65a0fd668080fd67c00770d00d000fd690d00d0,0xd000fd68fd0f0cfd2238fd2238e2fd223008d0d0008d0e0008d08fd69ffd2248fd6a000fd6a1d000d0d000d080fd6a20fd6a3fd6a480d00dafd6a588d0f1500,0x8dad000d000fd6a60d00d000fd6a7d00881551fd5918fd65b5b41fd6691b153223ab0fd6a801b1a1b10b0fd6a933fd683b3b3fd6998383fd3ec8e208e008fd6a,0xafd6ab3fd59138fd69f883a3e0fd6acfd6ad8a22a00afd6ae00fd19da55fd225ac5a950a8ab1f2c09590b1fd65eb1095b0fd671ab0c3c3ab9b9fd69aa3fd2253,0xafd225fd3edfd2250f04afd6540a8af04fd131c3ac3afd6a0f04003fd219a3ae000fd6affd6acaa00aafd6b0fd6b1a1050e15b4001b1010a0e2f480e1b70030e,0x2fd2260e7a0e0a00a300a0e7f44003f0300b7fd6b20e2a0fd219030e3b7050e19500d5d50b00a0e9fd2270e5a00a1af2ca081035a5a33fd2280ad3fd661aa080,0x3fd6b3a3ae000fd6b41551ad3501b1105b41fd672a1c0c0ab6b6fd69bafd228fd3eefd228f3df3dc0ac0afd6a1d3fd6adaa0a0afd6b5fd6b6afd6b7af0355f0,0x3afd090a950afd6b8aafd6b9095a95b1ab1fd48e9b0fd673ab0774774f033f033fd3eff030f2aafd6ba0a8af2aafd137fd1377a7ad0d0003fd219a3aa0fd6bb0,0xaafd6bcafd082ae000afd6bda1050e0501010fd5650e6fd6be00700700fd6bf00f8b0f8b0030f030da0e7a0e0fd08200fd6c0300fd6c10e5500fd6c200500fd6,0xc3003f0300f8bf8b0e2f030fd219030e3a050e090b1060a0e7da0e5a00a1abcfd19d0fd6c410bcfd19dafd6c5fd08233fd0820fd19df14fd6c6fd19dfd19d080,0x3fd6c7fd19d3a00aaf031551fd593fd081fd65c5b41fd66a1b151fd674fd5711774774fd3f0fd082f14f14fd13afd13a7fd5937f14d0d0fd6b0fd6b5a0a0fd6,0xc8fd6c92030e0cc0fd4c90038002c60e230e188200380030e28f150e0fd5940e180e1f1500fd6b100fd6b6a00fd6ca308020fd6cb80ea20300fd5948fd65d0fd,0x66b038302fd67d030330e2330232338338320032fd3f10038080808380388f1503880030f1500fd6a20803223fd6cc00fd6cdfd6bd00fd6c828fd6cb38002fd6,0xce0e128e008303e183380a8fd6788808ae10033a00fd6cf2332a8ae1302c6203833ab3b3fd69c2323fd3f28e038afd59538fd6a38ae1320fd6cb30afd6d0afd6,0xd128e13e12332332fd6d223832a2a2fd6cb82fd6d32fd6d423328fd5958ae1332fd66e2383afd689afd6933e12323e22fd3f332383838383e0838fd6a4388322,0x3afd6c0afd6c932322030e0f090fd4ca03020e6fd6d500700700fd6d6880080f8b0030f03080e3d00e180e1fd6d7a00fd6d80230e080e42ac660b320fd6776ab,0x383380da8fd6d98808afd6dafd19da00a00a332332fd5978d7fd660fd4cbd7302fd6752038334664fd3f4808f15083fd597388dafd6a58820fd6ce023030be04,0xe0a0a0b30a0e0d90080070030e2ba0e0fd69da0030e0fd2290e0fd67e0080e4a00a300a0a0e5b7060e0d80fd4cc060fd57c0e2fd6840e070e0cab70b70fd3f5,0xb70f8b0030f030da0e3d00e2d000800fd6b7a0fd6db00fd6dc0fd6dd0fd6d0300fd6de0e7700800300d9003f0300fd0b5f8b0e0fd68b0e080a0a00fd6dffd6,0xe000380e1fd0b5030e0a0a030a0e370e0fd69efd0b50e1da0e4a0a0e37030b70e0fd68f0e080fd6e10a0fd6e2030e1b7040e0cf0fd4cd0bb0fd57d0e2fd6850e,0xcd0b70fd3f60e0fd22a0e3fd6a60e0fd6d10e18383b381b3fd22b5158e108088fd69f383b38b383fa53e0fd6e3fd6e451518fa522388232b3fd6e5fd6e600fd,0x6e7b300b3b0b3fd6e8107b0071b3b1b3fd6e9fd6eab3b3fd6eb33f1d3fd22c3f1dfd22cb9b9fd22cb9fd22d5b95b950f040f1df04fd6a0c3b9e0f04b9003fa5f,0xa53f1db6b9b9070f1db9fd6ec9b95b907905f1db9fd6edfd6e3f1df1d00f1db9b99b95b99b1b9fd6eeb9fd6efb0b9f1ab9b9fd6f0b9fd6f1b9fd6f2ab9b9fd6f,0x3b9b9fd22f0030010fd2300050dc0e370e1fd6f40e3f1d0e0b605001300fd6f50fd6f610f4e00fd6f70fd6f80e3fd6f90e1fd6fa0e3fd6fb00700700b10e13c2,0xfd232fd6fc0e0fd6fd0e070b90fa5030e5500700500fd6fe00fd2320fd233005050e9f1d0900b10fd6ffb00f4900fd7000fd7010e5fd23533fd2350d3d30e0,0x3fd702fd6e73f1db9b6b6070fd703b6fd7041b6b1b607107fd705b6fd706fd235fd235b6b61b6fd236515b6d6d3fd6a1c0b6e0d3b6fd6e4fd237f1d0f1d0b6b6,0x5b6b4151b6b1b6fd7071b6deb61fd708b6fd709b6fd70aab6fd70bb6b6fd70cb6fd70db6b61b815151b813b1f1b1bc75177131fd70e1b1131b1b1fd70f1b1b1f,0xd7101f077713b151fd078171e6fd0781fd0781ba71fd078fd07871b11b1f141f2d717f147f147e11e1b1fd6ee1b11b1b117e011fd7111fd712171b3ba77ba8e0,0x30020fd238003080e3fd6a20070e1fd7130e3fa500fd714cc00fd71130e080e020fd7153080020fd7160e870e0fd71700fd71800700700fd7190083380880f,0xa5fd71afd6e7fa50033b3b3070fd71bb3fd71c2b3c6b307207fd71db3fd71eb382b3fd2393238e2fd6a3fd6a4383b38b3ab3b3fd712303022388232b3fd71fb3,0xfd720ab3b3fd721336336336233262667726b32fd71763e42323e223236b33638383837337338838fd6a578b33223fd6effd6f6fd6fffd707b366b332fd71538,0x233886336b3b366b36835356833682833256b32b1656772c66b32fd7196b368673e523233838383823236b3363838383738373838383637382fd6e52fd18338f,0xd6f0fd6f7fd700fd708b366b3382fd716382fd71f3867376b3b366b3fd23a88b37b3fd23b7fd183b3fd722b3fd723b3fd724b3b37787887fd23a8fd23a8fd23a,0x8fd23a8baba778ba7fd23b7fd23b7fd23b7fd23b7e1fd6f1fd6f8fd701fd709ba77baba77ba0b70b7030fd72500ca380fd7260fd7270fd728fd7290fd717bb07,0x70fd72aba0b7b70dfb7dfb7bbb7bbb7b700b7dfdfbafd23c00dfb7df0ca0ca0bb0bb0ca0e0fd6a60cababbfd6e9fd23dbbfd6f200fd70aba00babb00fd720bbb,0xa00b3ba0c100cd00f8ed90af8efd23ef8eb3f8efd209f8eab8050b8f8e5a00f8ebaba00f8eba0d90a0d90b3030db030d900d900d90e1b3fd6eaab3a50b105ab1,0xa0fd6f90afd70ba00bab330fd72b03ac6b300ab300b30770db0ba78030c1df00ba7070c10b8b7505b7b8030fd72cf0cf0c0ca0ca305fd72db10b1fd72e503fd7,0x2ffd7300fd719bb30770df07030db0b7b70fd23fb7fd23fb7bbb7bbb7b700b7baba00b7ba0ca0ca0bb0bb0ca0ca00cafd6a70e1bbfd6ebfd240bbfd6f30fd6fa,0xfd70cfd70dba00babb00fd721bb00b300707044bc433447fd731003fd24143400fd73244f144554470774095474747474e374747407101e2b80507151e200f1,0xe1700770170770507030707010e51bc71e1b100177001713071fd733030fd734070fd7350707070503100fd73610070e1445433447fd737003fd73843440fd73,0x904fd73afd73b44f2a1441474017077174147474e3747474033023233833832805073520032700370707037037030703070e532237507057b1fd73c00fd73d70,0x728730023700270fd73e070fd73f07070703030e13e0433447b34f244f2400400f243e0233247474730270374747334400343400227400ca4030e0fd7404040,0x3040e2ca4040e0d040404040e070e070e640e0770fd242b7fd242b7f17b7f17b7b700b77b805077577007707070707007007030703070e1f17fd741fd243f17f,0xd742fd74300fd744fd7457507057b17007f1700fd7467307037fd74770070ca7070e070707070300d9030400fd7480fd7490f210fd74a030e1d94040e0404040,0x40e170070e640e07357c27b87fd74b050330a3fd2443e2a00377003703070703057b107750377fd74cfd74d07373807d90307707077807070303007007007070,0x3fd74ea3afd74f00fd750a7007300a3007070700fd75171551b38511532234b0fd75201741bc0b07fd683fd741fd5a6fd74e338383fd3f78e0087808fd753fd7,0x543b33883f213e0fd755fd7568f2122fd75700fd7584004fd759fd75afd24555fd245b9b94950f2174f21fd75b0959b1b19b0fd73cfd54db0abdfd742fd743fd,0x5adbdafd74fc3c3be3be3f21fd245fd3f8fd2450f040f04c3b9c3b9003fd241f213f21d34f21070f214fd75cfd755f21f2100f21f21fd75dfd75efd75ffd760f,0xd7611050e0501010fd5500e4fd76200700bc00700be0030e9f210e0d30300fd7630fd7640e7500700500fd765003800befd7660e2f040fd241030e3fd246050e,0x90b10b00fd5540e1fd7440e0fd7500e9f2100fd7670014bcfd76807107fd7694fd76abe33be0fd76bd3fd76cd3d307003fd76dfd7583f21f044fd76e070fd76,0xf4fd7701551b6b651151fd73dfd5601afd745fd5c2ac0c0fd247fd247fd3f9fd247c0b6c0b6fd756fd248f210f210fd771fd772fd773fd774fd775fd77645544,0xc249504744bc09590774095474747474e03434e1fd249074fd7310474774474003fd24143400fd77744f21fd7717004747414bc4071035454334047fd7374407,0x3fd77843400fd7794415514750171057174147474e1774474fd75dfd772407074742030e0cc0f220038002fd5750e4fd77a00700c1007008e00030e570e1fd,0x77b0e1f2100fd77c30e080e020fd77d0e470e0fd77e24c6fd77f07207fd7804fd78183380880f21fd782fd758f2100334fd783070fd7844fd7852332b38afd73,0x6f2ea3223afd746fd617a33fd3fa8e03b338303022fd786fd787203007e00703302030e233033023233833832003270037070703030e2300303223fd75e00fd7,0x737007300228700700fd788248607303e14334067b346074b34b300400b33323326647473027203747473324fd3fb3234800376b336477400320730477424878,0x3e12332332b323832b32b32772b3fd7892fd77eb323327b3847473327237347473e12323e22323383837337338383223fd75ffd764fd767fd77432fd77d38240,0x40e040404040e0d900700ca0030e070e070040030e2fd7400070e240043004040e1ca0e17fd24a070707e007070700fd6840e070770770fd24ab7fd24ab7f17b,0x7f17b7b700b7770077070707070e230030f17fd759fd24bf17fd76000fd775770077f1700fd78670707fd78a0ca7]) c l7 n7
  have l8_3:=lSF2 rd8_3 1900 rx7 (dH rP 4829 116 [0xca00700300d903040e0fd7480e070fd78b0f210fd78c030e14040e040404040e170e070040fd3fc0040fd24c0e0ba00400440040e070e1ca78030fd6850404,0x30fd78d00ca30fd78e0fd78f0fd790fd7910fd77ebb0774fd24c040fd24c0badf404040400fd68507007fd75104b70be4be4bb4bb4b70040ca0ca0bb0bb0e1b,0xbfd75afd24dbbfd76100fd776bb00fd7871551e025813e053253e1b02b02b02b021123232821b112e0321b13182fd6aa2fd7538323e0b0b122b02b02b02b0228,0x3535282b1885283e0533282533b0fd6a82fd792b0fd5a22fd793b0fd75227b072fd7943833832323e223232fd3fe323838b138833838338838fd6ab38838fd75,0x43223b0b1b0b1b0b1b0b132323232fd795fd796fd797fd798b05f085e2b05f085b0fd24e5b1fd24e5fd24e5fd24e5fd24efd3ff5fd13b5fd13b5b0fd799b05b4,0xb0e6fd598b0fd6acb0fd6e3b0fd75553b05b03b0b4f49b1b1f575b45b45e0b0f1ab0f1ab0f1ab0f1ab0b1fd79ab0fd79bb1b0fd79cb1b0b1f43fd79dfd79efd7,0x9ffd7a01e2b1fd7a11b1b1131b111b13131b111b188b1b1b41b11b11f571f571e2f5711f5711f571f571fd400f571f57f571d1f5c1b111b1f5cfd599f5cfd6ad,0xf5cfd6e4f5cfd7561f4cf4c1de1de1de1deb1b11b1e0fd7a21b1fd7a31b11b1fd7a4fd7a5fd7a6fd7a71515b0f08b1b0fd401b1b0b03b03b0e65b0b4153b03b0,0xe011b1b13235b0b022b0b0f4911b0b3b0fd7a81b1b1b01b1b1b0b1b0b1b0f08f08b0b0f08b1b0b0f08f08b0b0b8f085fd24fb8b05af08fd24ff08fd24ffd402f,0x8fd13cf08fd13cb0e63b0fd7a9b03b0fd6a8b0fd59eb0ab0fd6e6b0fd757b0e25b08b05b03b0b1b1b0b1b1b0b1b0b1b03b0b4b03b05b0f1af1ab0ac6b0f1ab0,0xf1ab1b1f4fb0fd7aafd7ab7b07fd7acfd7adafd7aeafd7af02101e600b71b8050b8151fd40300b7b101b10b1fd51702010e23b180b1030fd7b0b1fd7b10e11e1,0xb1fd79a001b11f26b1b100110021f86b110020f49b10e2f0607070bc1b0585b01fd7b23b0b035b0183b05b43253b0b0f1a11b0b3b0fd7b3b0b7b1b7fd404b1b0,0xb00b00b0e511b1b1b0b022b010b11b1b1b000b10b8b7fd2505c205b7fd7b4b8fd251030fd7b50fd5a20305b0f498803b0fd79b503b0b405b030b1b10c107070f,0xd7b60b7b70b0b7b1b7b0b7fd096b7b700b7fd250fd40500b7fd2500b0fd47d0b0fd5180b00b00e5b0e2fd79b0b10b1b1fd7a2b000b1b00f490f49f49b000f490,0xe11b815151b8132fd7b71b1231b1f411b1f50b1b1f1a1bcb1717b1f0612121e6f4f1f4f1fd406f4f1f4ff4f211b112212fd59f2a2fd6e72fd7581e1b11d51b11,0xb1112121212afd7b8afd7b91515be4be4fd407b1b0b03b03b0e65153b0e0b1113235b0b022b0b07b0fd7bab0fd7bb11b0b1b0b11b3b1b014bcbe4be4be4be4be,0x4be44b8454b845be4be44fd4084e0fd252b0b0fd47eb0b0fd519b0e143b0fd7bcb034fd752b0fd5a4b0fd6ae4b3b04b0e145b08bc543b0fd79cb1b0b1fd7a34b,0x3b1bc4bc43b0b4b0345b0f76b0f764b3f76b04f764fd7aafd7bdfd7be4c1fd7bffd7c04bcbc4b3b341b0585b01fd22b3b0b0351353253b0b0f06b0fd7c1b0fd7,0xc211b06b16b3b3b0b00b00b0b06b06e0b0b111b0b022b000b1b01071b3b1be4be41515fd409fd254fd47ffd51a0fd49e0fd7953fd7c33fd683ab3ab3e05151fd,0x79dfd7a4aa3232b04fd7aa10b1b00fd7c414bca00a4004b3b3fd7c5fd202fd7c6b3b3fd7c5fd2556fd2556fd255b3fd40ab3b31b3fd22b515b38fd480fd51b0f,0xd49f0fd796b3fd7593b33fd7c7b36f826e0fd79efd7a55b3b4151b3b1b3f823232fd7ae00fd7b8b300b3b0b3fd7c8107b0071b3b1fd7c6b3e0fd202b3e01b358,0x5b31fd22b3fd7c9b3351153b32fd7ca2b3380b07b31b1017b3b0fd7cbb3fa8b3b3fd0b83fd0b83b3b3fd481fd51c0fd4a00fd797b33a3e0fd79ffd7a6b3aa00a,0xb300b3e0fd16ab315513fd7ccfd7cdfd7cefd5a6fd7cf385fd7d01b11fd7d15b43fd7d22fd7d32f0d380b0c1fd7d41b101bcfd7d5b0fd7d6b3b3fd7c5fa8be4b,0xe4fd257fd40bfd40cfd13efd13efd482fd51d0fd4a10fd798fd6e9fd75acfbbf46bbe0fd7a0fd7a7f46f46fd7af00fd7b94004fd7c5b3fd16ab3c35f0855b455,0xfd2585b0b855fd258b855b05f085fd2585fd2585fd258fd40e5fd1705fd17055b0c35e2c3b0c3b0c3f04f04c3f04fd654c3f04c3f0455b0f0555c335b0fd7995,0xb4b05b4fd7d75b4b45b4b45b4fd7d8b03b0f5fb0fd259b03b0f04f048c33fd7d9f2cb0fd7dafd7db7b07fd7dcfd75bb0fd7ddb0fd7deb0fd7dfb0fd7e0fd7e1f,0xd7e2fd7e3fd7e44b85e14b843fd7e5fd7e64fd75bc3355b974f075543fd7e7fd1f94f89f7034bcb974dffd7e8f185e0c35be5e2be5be5be5be54fd08efd40ffd,0x41054fd08e5fd08e5b4c35c3fd548c3f70c3fd5a7c3fd6af4b9fd6ecb94fd75c5b45b45b45b455b9554f70fd7e9f70fd7ea4f70b9b9f7044fd7ebb9b9fd7ec40,0x5b705e1fd25a5fd25a5b7005b7fd25a00fd1635fd25afd411005fd25a0b4fd7d705b40fd5490fd25b0e95b45b4b1e0af1ce0500b4a00aa0fd79a0afd7edfd25b,0xfd7ee0550e2fd7ef0e0f43f38f4355b1fd25cf38f43f38f3ab4f43b4f38f43fd7f0f38f43fd176f38f43fd7f1f38f43f435e0f3a5fd25c5e2fd1765fd25c5f,0xd25c5fd25c5fd25cfd4125b95fd25c5b4fd7d8b45b4f3afd54af3afd176f3afd5a8f3afd6b0f3ab9b9fd75d5b45b4b1b1fd0835b9757b4fd176fd7f2fd176fd7,0xf3fd176b9b9fd7f4f43b9b9fd7f52323ccfd25df1afd25dfd25d5fd1635fd413fd25d0fd7dd0ccfd54bf1afd5a9fd6b1c3fd7f6f04fd54cc3fd7f7fd7f8fd7f9,0x3223ccdeccdedecc00fd7e9f1acccc00cc9b10fd79a905b1ccfd7f2b0ab0ae0f1afd7fab0b0fd7fbfd7fcfd7fdb9b9fd7fea55fd25ec3fd7ffac32958a82b1,0xf4f3959ab1fd800b1a95accb0b0ab9b9fd8012323afd25efd414fd25e3fd7de3afd5aaae03a2c62a38ae0b3b3fd7eaf1aae3fd7f3b0ab0afd802a2323f09fd25,0xff1afd25fb9b9fd22db9fd22d5b95b950fd7df0f09b9fd75ec3b9b9fd803003223f09b6b900b99b95b907905f09b9fd804f1af09f0900f09b9b99b95b99b1b9f,0xd805b0b9e0d7b9ab9b9fd806b9b9fd26055fd260c3fd807fd54dc32956d7b32d7f89695d795b1fd808b1f439b9b9afd809fd7feab0b02323d7fd260fd415fd26,0x3fd7e03d7fd143fd143fd6effd75fd7d73d72f892d738d7de4664f1ad7d7fd7eed7e0fd7f4fd7faf1ab0b9b0b9be4be4fa3e05fa35fd416fa30fd7e10ac3fd8,0xac3a00b3fa8ab3945a0f2b905b14bcaa4a0ba0a4fd7ebfd79da9b10fd80b905b1a00aaf43b0fd80cb0ab9b9af56ab9b9ad86fd2616d8fd261e1b9fd417b9b9f,0xd22db9fd22d5b95b950fd7e20d8bdbdb9fd760c3b9b9fd80d006fd200f826d8b6b900b9d8b9fd80efd79ed8d800d8b9b99b95b99b1b9fd80ffd7fbfd802b0b9b,0x9fd810ab9e0f56b9e25e0b9fd0b9fd22db9fd811b9c3095b9af180b97b9959b9b1fd812b9b995b9b9fd813fd814b9b9b0f1ab9fa3b9b9fd0b93fd0b93fd0b9e1,0xb9b90fd7e30abdbd003fd201a3ab6b9b9070ab9fd7ecfd79faa00ab9b9fd7fcab9b9ab9f5655f56c3fd815fd816fd817fd5adfd818c3f04fd819cff06095b10b,0x1f439b0fd81afd7feb0b9b9afa3be4be4f56e0fd418fd419f56f560fd7e40cffd6f2fd76100bbfd202f46bbcff304004fd7a0cfcf00cfcffd7f5ab9ab91050e1,0x5b4001b1010a0e430e1b700b70e01b10e010e2b100b100b10e0b10a00a0e3b7b805b750b80b1b1a50b1b1f2c05a30fd81cafd54f030f030b405030fd76207070,0xfd81d0b7b70b1b7b1b7f19b7f19b7b700b7fd262fd41b00b7fd2620b1b10b1a0fd146f190f19fd14600fd5ae0f440e0fd6f40f440ab1ab1a00b1a00b1a00af19,0xfd81e0e11e10b1fd81f1b101e1b1b1b41d6dcc2100b10b7101e200b71b100b111fa200b7b10fd54e010e9100a10b101f75100fd8200d5d50e2fd8210e0b1b7,0xb70b7200310050ebf440e1fd822cc0e0de050b40010b110e03080020fd823a0e8800b10050030e515510fd824a051150011aaf27a00fd825f19a2323fd41dfd2,0x63fd484afd5afa3fd4bc3ae410103232ae0fd826ab3b3f2e155101a0511500a001e03a001e3f861a211a1e0a1e1f7500110b110f4ca1a1a11b815151b8231fd8,0x272fd54f13151f411f4f151b1b1281b425132fd82817271fd82912121e6f861f861fd41ef861f86f8621fd4851afd51f12212fd5b12a2fd6f52fd76311b111f4,0xcafd7ed1a1f75a1a112fd8231f4e21212afd82aafd82bf4efd26420030010fd2300050dc0e9f090e0b605001300210e0f4e0eafd82c00700700b10015510fd82,0xdfd5500511500a00a2afd82860b320bc6ab3112323fd41ffd265fd486fd520003fd4be3fd81efd6f6fd764d7fd7eed7fd820defd8200032321010d7d74664100,0x5be0040eb5001a0e0a0100a0ab300a0e1fd82e0e9b7006b70fd4200010fd2300050dc0ebd80e0b6050b40010b1600fd82a100fd82f0e7fd8300e070e0b400700,0x500bc0e15dc001fd2300e210500fd831fd832001f4e0e1f0600fd0bc0030e7a0e0b60300a0e85010e0fd8330e0f44001b1005b40fd834010e1500700bc00b400,0xb7004b70fd4210e9cf0e0f3000fd826bb00fd82b0e5c10e0ba01005be0040e9b10e05001b10fd82101100aa00a0e770e1b10e0bc04be0be4be4be4be4be0044b,0x8050b8454fd422004fd2660b1fd4870afd5210fd5510fd2670e230fd835030fd7620e1ab1ab1afd7ef00b1fd821450f6b054bc40b104bca00a430fd836034fd8,0x2840040db0b4070500fd83000c10bcbc005dc001fd2300e21050fd837010e3f0600b10060e5b10e0b6001600a0e4700b1b85b85e2b85b85b85b85b8fd4255b85,0xfd8385b4fd488b45b4fd147fd552fd181fd147fd181fd5b2fd181fd6b2fd181fd6fcfd181fd7665b45b45b4b45f1cf1c5b45b4fd147fd839fd147fd83afd147f,0xd83bfd147fd83cfd83dfd83efd83ffd84005b700b855b7b805e2b05fd0965b7005fd268fd426005fd26805505b00550fd148b00b0fd14800fd5b30f480e0fd6f,0xd0f48005b0f05035503b0f5f0fd259b03030b10f480f030fd84107070fd7655b05b0500f1c500b4b000fd842b000fd8430e25be05e1be5be5be0054b8fd844fd,0x425050b855fd269c24fd427005fd2690b4fd48905b40fd5530fd26a0e230fd845030fd7650e15b45b45b400f1cf1c5507054f07550054fd26a00fd846430fd1f,0x9034f8940040db0f06070bc00fd84700c10550038002fd8390e2cc002f4500380e1500b10050080e1b7e00050e7f480e1fd84800cc090500b10fd849b00e0a0e,0x8aaf4e2a383a2fd83a3fd842a3aa3223ae0b3b3fd846a55fd26b0fd84aa09b1d5900b0b0a00fd84bfd428fd26bfd48aafd5b5ae2b00b00fd84ca003f25002fd8,0x3b0e2b9002fd1f900380e5500700500fd84df49fd26c00fd2330fd233005050e7f090900b1b00e0d70e525d76b3065d72f892d7383d72fd83c3fd843d73d7d73,0x223d7f4e4664fd26d55fd26d0fd84efd55409b1b1900a00ab0b0fd429fd26dfd48bd700fd6fffd767d7d7fd175fd17500b00b00e04db00befd83d0e2fa30fa80,0xb300f060e3a0050e5900d500a0b000a0e76d400b7fd83e0e2b90fd200060e270e0fd84700500700500f06b70b70fd42a00b70fd233005050e9d8090500b10fd8,0x4f0fd84cb000fd8500e7fd82e005500fd0bdfd2330e2b10900fd851fd85200b0f490e33f1000fd0bdfd83f0e2b90fd201030e3fd0bd0e6a00a0e3500ba00500b,0xc004df00b7fd8400e2f560fd2020bb0e2ba0e0c1050b70e0fd8530e0f4800b1fd85400950fd8550b00e1b70fd42b0e5cf0e2b1f0af0ab11c0b11b1b1c0e03b1b,0x1fd81fb1fd856b1d1b1c5b1fd857b1fd8581e0515b1b1fd42db11e1fd555d3aad3fd76b51151fd559fd8591ad3c05fd85ab6b6fd769b1fd17eb1b1d5d5fd85bb,0x1c0d3f0ad1fd26ef0afd26eb8f0a5fd26eb8f0a5b1fd26ef0ab1fd26ef0ad1f0ad1f0afd26ef0afd26ef0afd26efd42ef0afd186f0afd186b1f2cb1c0b1b1c0b,0x1c5c0d1fd556c0d3d1c0d3d3c0d3fd661c0d3d3c0d3fd76cc05b1e0f1fc55d13fd85cfd55afd85dfd85ed13d3b4d38c03c55fd85ffd860fd8617fd8627fd863f,0xd76ac5b1fd7a1c5fd17eb1c5b1fd81ff1cf1cb1c5fd864b1c5b1fd865d1fd866d1fd867d1fd868d1fd869fd86afd86bfd86cfd86d1e2fd856121e1b111b11e03,0x1cc1fd86e1fd86f1e25151f50fd55711fd559c01e0b111511b151f4c1e1d5fd8701e1a1fd8711de151b61fd87212121e2f5011f5011b8151b8151f501f501fd4,0x2ff501f50f50211cc12fd55821de132fd55a231fd8732fd5b72fd6b32fd7022fd76d11b111b1151b1151f26cc1f1c1cc1cc11f4fb11de212c61de212fd8741b4,0x2813251fd87527172fd876fd877fd878fd879fd87ab166b10fd857b10e06fd86eb16b1b91b6b1107b6d6b6d6b1b11b6fd4301b61b6fd236515b6d6b6fd76ec0b,0x6b6fd87bb1fd26fb10d50b611b6b15b6f36151b6b1b6fd87c1b61fd87dab6ab65f3011d644d6c0fd858b1c0b1b1b6b67b1fd86fb1fd189b1cf14bcb61b6b1d6d,0x615151fd431fd4321d6c0fd87ec0fd769fd703fd76f5fd87ff36151b1e0fd107b1b1d5d5fd87f11b1b11fd880fd87215b6f30a11fd881fd882aa]) c l7 n7
  have l8_4:=lSF2 rd8_4 1900 rx7 (dH rP 5324 89 [0xd64d64d64d644d6454d645d64d64d64d644d6fd433fd43444d64d6c0b1c0cf43fd883fd884c034fd76ac0fd55bc0fd189c0fd5b9c0fd6b44b6fd704b64fd7704,0x5b1f39bc54bccfb1cfb1cfb1f1cd64b6b1bc4bc43fd885fd8864fd876fd189345b674dffd887b44bcbcfd189fd888fd189fd8894b6fd88ab64fd88b4fd88cb6b,0x6fd88d4f3655f36b1fd85bfd864b1fd48ef88afd88eb4b1fd870b1fd1675e0b1b67b67fd87ff365f3655f3655f365f365f365f365f365f36fd4355f365f365b4,0xb45f88fd55cf88fd167afd5baf88af88b6b6fd7715b4f755f4cb45af1c5d5ab1b1fd083afd88ffd167afd167b6b6fd890ab6b6fd89111b1b1d4171b11e2b1fd8,0x651b1b11e1b1b1b41b6b1717b1b11fd0831e0fd0831b11b111fd8921b111b1b1fd8931b1e2f361f0a1f0a1e2f0a1f0a1fd436f0a1f0afd0831fd55df5d1f5dfd,0x5bbf5dfd6b5f5db6b6fd7721fd8941fd8951b61fd896fd897b6b6fd89823320fd866fd4c90e03223ccccf75f45f27f2200fd888fd270fd270defd270d1d11515,0xfd437fd270fd55edefd5bcfd6b6c0fd899d3fd55fc0fd89afd89bfd89cdedecc0cc0510b150d51fd88ffd8941a1ae0defd89d11fd89efd89ffd8a0b6b6fd8a12,0x1f4f8a82553131551c0fd8a2ac05a1b11a5b4ade11ab6b6fd8a323323fd867a3aa3a2c62a38ae0b3b3fd889afd271d1afd438fd271fd5bdadef4cae2fd8951a1,0xaafd8a423320fd868fd4ca0e03223f09b9b6b6070fd881b6fd88a1b6b1b607107fd8a5b6fd8a6fd272fd272defd272b6b61b6fd236515b6d6b6fd773c0b6b6fd,0x8a7dedef090f090b6b65b6b4151b6b11b61b6deb6ab6b6fd8a81121bc6fd8a9b32fd872fd87661b31551c0fd8aafd560c0fd18d5f4c1fd8ab1b15b6b6afd8acf,0xd8a1a1123323fd869fd4cb3fd820f4e3fd8712fd8742de38d7d74fd87c6b36fd8824fd88bfd273fd273fd439fd273fd14cfd14cfd707fd774deded7fd820fd17,0x5fd175fd890fd896fd89dde1b61b6be44be0fd86aa0e0b3fd877ab314bca0b4107545afa34a0ba0a4fd88cafd2741515fd43afd274c0fd8adc0aafd0f7fd7a4a,0x510b150b41a0a0afd8971fd8ae1afd89eab6b6af30ab6b6afd27566fd2750fd86bfd4cc0e06fd878fd7b86d8b9b600b6fd8afb6f06fd275e0b6fd43bb6b61b6f,0xd236515b6d6fd5bffd6b7b6fd775c0b6b6fd8b0fd7a5fd276d80d80b6b65b6f1c151b6b11b61fd8b1ab6e0f30b6e0017b6ab4055b61bc1b65d65b61fd236b6fd,0x8b2b6c05b61b11b65b41b6fd8b3fd8b4b6b61deb6ab6b6fd0c133fd0c10fd86ca0e03fd879a3ab9b6b6070ab6fd88dfd0c1fd0c1b6b6fd5c0afd7a6aa0a0b6e1,0xab6fd8b5fd8b6fd80e1551c0fd8b7fd8b8fd8b9fd5c2fd8bac0d305d5101b151fd8bbfd8a11b6b6aabe44be0fd86dfd4cd0e0bbfd87afd7b9bbcff564004f30e,0xfd43cfd43df30f30f3bf3bfd70afd776fd7a7fd277cf0cf0fd891fd898fd89ffd8a4ab6ab675f2a5e2b0b855fd278b855b05fd2785fd2785fd2785fd278fd43,0xe575fd27855b075e27b07b07f2af2a7f2afd6ba7f2a7e0fd73155b0f0555735b05b05b45b4575b4b03b0f5fb0fd259b03b0fd8bcfd8bdfd5eeb0fd8befd8bffd,0x6b9b0f2a7c273fd13dbcb0fd8c0b0fd8c1b077fd8c2fd8c377fd8c405b705e1fd2795fd2795b7005b7b8050b855fd279fd43f005fd2790b4fd48c05b40fd5610,0xfd27a00fd5eb00fd6bb030fd5ee030fd8c50e15b45b455b4005af1c55b4fd09f0dc05ad6f1c500b4a00aa30f4503af75fd27a00fd8c60550fd8c70e0c10f0607,0x70bcab85e1fd27bb8a3fd8c8fd8c9afd6b9fd124355adcad655a3fd8caf45ac6fd19735e0abcb67b67fd887d6fd1245fd27b5e2fd1975fd27b5a5fd27b5fd27,0xbfd4405b65fd27b5b4b45fd124fd562fd124fd197afd5ecfd5edfd124afd6bcfd124b6b6fd7775b45b455a55a5b65b4afd8cbfd197afd197b6b6fd8ccafd8cdb,0x6b6fd8cefd8cf2323f76fd27cbe5be5fd441fd27c0fd8c00ccfd48fccfd563f76fd5f1fd6bd7fd8d0f2afd5647fd8d1fd8d2fd8d3003223cc00fd8cb9cc5cc0f,0x45905ccfd8d4fd8d5ccf22ccfd88f9cc5b19b1fd8d6fd8d7cc00ccb0ab0ae0f76fd8d8b0b04774be55be7fd8d9a7295aafd8da2ac6a959b1b19accb0b0477423,0x23fd442fd27d3fd8c13afd490afd5f2ab3b33a2f752a38ae2f2eae0b3b3ab0ab0a45544b34729564824bc39596b3b34695474b34b3442323443fd8c234fd491d,0x777b3466342f8924384fd8c64fd8cc44d7fd890b3664fd8d8b344b04b34e3545440fd8c304fd492a4fd8db74004fa84b394540f0690544bc440fd8c704afd8cd,0x449b10f069054ae00044fd8dcb044744a4e1554e0fd8ddfd8de447f2a09544d604bc49594b1f0644954fd8df4b0474e5fd443440fd8c404fd493cfba4004fd20,0x24bb440c104fd8cefd8cf44cffd891cf004ba4e0a47b805750707e05077bc0573077fd566030fd6be070fd5f907070705030770b1f1eb1f1ee2fd27e00f1e770,0x7707b107707707b300fd5f4070e07070f1eb1f21f1ef2100b1770077f1e00fd8e070070e1b3fd27f10050020fd238003080e370e1fd8e10e15001cc0e0f2201,0xe0b30e03080020fd8e20e9fd8e300700700fd8e40015510fd8e5fd565051150011b3b3070fd8e6b3fd8e72b3c6b307207fd8e8b3fd8e9b3b32b3fd239323b38,0xfd5f5fd6c03b33fd8e0ab3e0f2eb310103232ab3b3fd8eab3b31b815151b8231b32fd56613151b31bc151772c61b32fd8e41b36817651316161e66161b3616b3,0x211d71722712fd5f72fd6c1266711b111b3d71d71b316112fd8e21b32167176b366b30f2bf2b0f2be1b3f2bf2bb3f2bb8050b8f2b5f2b00f2bf2bba00f2bf2b0,0xb10a0fd5670b3030fd8eb030fd6be0e5b3b1ab3a50f6b05b1bca0b10b1b1aba00b1f43b330fd8ec03ac6b300ab300b30770db07050df0070700b8b7505b7b803,0xfd8ed0fd5f90305b1f390bccf503fd8eefd8ef0fd8e4b330770df07050db0b7b70b1b7b1b7b3b7fd280b7b700b7baba00b7ba0b10cf0fd5680b30e5b3b1cfb3,0xcf0b10b1b1cf00b1b300fd8eab300b3007070057007557b805e2b05fd2815fd28100577005705505705507070e37070057f050355037f5f0773070fd5fa070fd,0x6c3030707075b05b0500b4570077b000fd8f070070e25b705e1b35fd2825b7005b7b8050b855baba005ba0b4050fd5690b3070070030fd5fa030fd8f10e15b45,0xb355005a550dc05ad6500bcb30fd8f20afd8f3b330f4503af75b300b30550070700db07070df05fd28305e1b35fd2835ab8050b855a005baba005ba0b4050fd5,0x6a0b3030fd8f4030fd6c3070070e25b45b3550dc05ad655005a5b400bcbcb330f4503ac6b30fd8f50afd8f6b300b30550db07070df007070e038002fd2380e2c,0xc002f4500380e0fd8f20e0fd8f500500f4500500fd8f700b3fd284fd2840050e570e1fd8f8900b100f29060e0b30e725b3afd8f90b35b32c62b3383b32fd2393,0xfd8f0b33b3a3223b3b3afd8f3b3b3afd8f6b3b3a55fd2850fd8faa09b1b190066b300b3e0fd5fcab3b3ab360607f1be17f1bb8f1b5f1bb8f1b5f1beafd44477f,0x1bf1bbce07b1b17b1f1d7f2dfd56b7f14f587f14f147f14fd6c67f147e0fd7377577b1fd078f1d5f583fd8fbfd56cfd8fcfd8fdf583fd8fefd8fffd900fd600f,0xd901fd902fd903fd6c5f14b47c273f1d5f1db1f1db1f1db1f1db1f1d77bcf58fd904f58fd905f5877fd906fd90777fd90812121e2f0711f0711f07fd909fd90a,0x151f0715f07c21f071f071fd445f071f07f0721fd4941f09fd5221221132fd56c231fd90b2fd5fe2fd6c72b32fd77811b111b11517151f25f09fd7f01f091fd8,0x92f091bc11bcbc12121f77212fd90c1fd90d2fd90e1fd90f2c61b4271325fd910b3b3fd9110b7b70b1b7b1b7fd287b7fd287b7b7fd28700fd287b7b7b8fd912f,0xd251050b8b75fd287c2fd287fd44600b7fd2870b1fd4950d8fd5230fd56d0fd2880fd06d00fd06d0030fd600030fd9130e1d8b1d8b1d8fd7f10b10b1b1fd893d,0x85fd7f10705b1d4fd914d4d800bcfd2880fd9150fd916fd917fd28830fd90e03fd918fd919fd28800fd91a0bcbc0fd91b0e0c10b4070705f18e2b8f185f18b8f,0x185f18ecfd447b9b9f18f18a3fd91cfd91df513afd6c5ab1b1af51fd56ef51fa7af51fd5fff51f51af51b9b9fd779a5b1fd0a6b97a5a3fd91efd91fac6fa73bc,0xe0a5b97b97fd7e8fd08eab1ab1ab1b1ab1b1ab9bcbcafd920fd921fa7afd922fa7b9b9fd923afd924b9b9fd925fd92623320fd904f220e03223f22f220fd9150,0xf22fd920fd9211f22bcf220fd90e10bcf22fd927fd928ccccf77fd2891515fd448fd289fd497fd524fd56ff77fd603fd6c87fd929f14fd5707fd92afd92bfd92,0xcfd7f2fd8945fd92db4151fd92eb1cc0f2901f771fd92ff2efd92ff77fd93011477421bcfd931f2efd9322f2ec6f2e1bc15517fd933fd57175115fd92ff22114,0xfd9347ba7fd9354fd93623323fd905f2e3b3b33223af2efd916fd917f2ef2eafd922aafd449fd28afd498fd525fd604fd6c9fd7f3fd895ab3ab31fd92f1f7721,0xbc64825531315514b347561bc165b3474b34b31123323fd9064366342fd90c24384fd91a4fd9234e1fd499fd52677b34fd7f4fd89646b36fd930b31414e20fd9,0x740e04fd9104b314bc40b410bc545440fd91b04afd92444151544fd49afd5274fd93774510bc50b41f43fd89740f3801fd938144744ba4e001bc44fd08e0554,0x1bc155144fd939fd93a447f14541bc145b41fd93b41474e30fd90840e04fd9114bb440c104fd925fd9264e1fd44a44fd49bfd528ba4fd7f5fd89840cf04fd1ab,0x44ba403838023233833832003280308332fd44c003808808803803800800808f15f150080083223fd7f600fd899fd93cfd93d0fd93e0fd1affd93ffd940fd8d0,0xfd929338032fd94128fd94138002fd9420330e2fd94307070fd9442e000320030e580e0fd57600f15fd94500fd946cc00fd94730e02020fd6090e330030e52,0x30e0cc0fd4dd0038002c60e080e030e030e22202e00030e0fd4d90fd52b002fd572002f150e0fd60a0e0f1500800fd5760080e1fd94800fd94930e020e62805,0x35080fd5768fd94a50b1fd94bb105330828030f030803030fd77a07070fd94c083838082323e220032fd44d0038088fd4da088fd52c08380838080fd606080f1,0x5080fd713080fd77b3223fd7f700fd89afd8d100fd92a300230020e12020fd94d0fd94e02f1502fd94f00f15008008e00e128282f1522fa9220082fa9080fa92,0x82fd44e008f728228fd7f800fd89bfd950fd9510fd9520fd1acfd953fd954fd8d200fd92b88f15082fd9552f15fd9558f15002fd9560880e2fd9570fd9580fd9,0x590fd95afa988fa9fd95bfd95cfd95dfd95e8f15f158f15f1588fd95ffd960fd961fd962fa98fa98e2fa98fa98fa9fd44f8f728f728f15fd1ac8fd7f9fd822fd,0x848fd89cfd8d3fd8e1fd8f8fd92c8f158f158f158f15fd963fd964fd965fd966232322f1afd28cfd28c5fd28c5fd450fd1b40fd9670ccfd573f1afd60bfd6ccb,0xfd93cfd93dfd945b0fd948fd950fd951003223cc00deccf26f26cc00fd9682200cc0f45905ccccfd92db0ab0ae0f1afd969b0b0fd96afd96bfd96cfd96d2210,0x220030e7fd93e0e1fd9520080e1fd96e00cc0f45010b1f26010e02020fd8230e3f490050e523320fd96ffd4dd0e03223de00cce05f2200fd97022f26f261f26,0x1f26fd451f26fd574defd60cfd6cdddfd93ffd940fd946ddfd949fd953fd9542200cc10b1f4c0f4cfd8d6fd92e1de1fd971defd971defd97211fd973fd974fd9,0x75fd9761b815151b813b1fd9771b1dd31b1b1131f501f4f151d6b1813b151bcb1717b1f061f261dd1f2611f261e3f261f261fd452f261f26f26dd11b11d1dd1d,0xdfd607ddfd6caddfd714ddfd77c11b11f4c1b11b1b1fd8491b1fd8d71b11b11f261de1de1defd978fd979fd97afd97b2c62e0fd28d02fd97c2c602a2a8e0288c,0x22c600c6fd97d02202828200820022fd453008fd28d0fa40a00f5b00fd6cb0fd9410e0fd9550e1a00aa00fd971a00fd92f0880e52fd28e2e0fd28e02fd97e2fd,0x57502b32b32c60b30b3b3fd97f2c60702b3fd980f108e002202828200820022fd454008fd28e0fd4df0fd52d00fd60e00fd6ce07fd942fd23b0070fd95600fd7,0x1500fd77dfd7fa00fd89dfd96900fd972fd8d800fd9300880e2fd981070fd98270f23fd2902003be0040e9d90e1fd963cc00f220fd89ea00fd9783080020c6b3,0xe0a0e4b30e9b7b706b7006b70fd4550020fd238003080e370e1fd9640e3fd7fb0d800fd979cc0fd98300fd9840fd98560e0b30e03080020fd9860e7fd9870e0,0x70e0800700300c10e138002fd2380e2fd9880cc002fd98000380e1f2300b3fd0c503fd0c50030e570e1fd965fd7fc0a00fd97a30e0b30eb3020e0fd9890e080f,0xd98a0cc002fd98b00380e1300700c100800b7e0004b70fd4560e5ca0e1fd9660e0fd89fcf00fd97bbb0e0f0d0e8c10e0ba0f23fd2912003be0040e9fd9430e1f,0xd957cc00f22fd96a00fd973b30e03080020c6f230e020fd9810e770e1fd98c0e0c104be0be4be4be4be4be0044b8050b8454fd457004fd2910fd4e00fd52e0fd,0x2090b30e230fd98d030fd77a0e1b3f23f23b3fd7fd00fd8a0450b1054bc4004b300f23430f6c034c640f2304f230db08070300fd98700c10c1c12e00060020fd,0x238003080e370e1fd9580e180e1fd98efd96b00fd974cc0f4500fd98f0fd99060e020e020fd9860e1f0d00fd98c0070e0c10e138002fd2380e2fd9910cc002fd,0x98000380e3f2300b3fd292fd2920030e570e1fd959fd96c00fd97530e0b30e020fd9820e4700fd99203020e0fd9930e080fd9940cc02fd98b00b3007002e0002,0xe5fd9440e1fd95a00fd96d00fd97620e020e4c10e0fd9920b825052b8030c1fd995fd9960c10c13805c1b10bcc152c1f870b3b30c1f23022024242e20042fd4,0x58004fd2930fd4e10fd52f02020e3fd71700fd77ebb22bbfd7fe00fd8a14004bb00240020e1233223822c63e12fd9972fd99822fd97c332fd9992fd99a232328,0x2e4afd6d22fd4e42a322322883e12b32fd78032383e1283528352323e223232fd45a323828c6383833838338838fd678383825fd99bb12b1fd99c53328283328,0xe03e12fd99dfd99e727fd99ffd7813223fd7fffd824fd84afd8a2fd8d9fd8e5fd8fafd93332fd97c3823232fd9a0fd9a1fd9a2fd9a31f41f411afd997afd1062,0xafd18721b1ae05af4511afd9a4afd9a52323fd45bf41fd4e2a3fd4e43afd618a2e1aa32238aa3ab3b3f2e1a1a]) c l7 n7
  have l8_5:=lSF2 rd8_5 1900 rx7 (dH rP 4596 53 [0x1f411f411e2b8151b8151e2f411f411fd45cf411f41f41b11b11b1fd531b131b113b1fd9a61f19fd1061afd60ffd106afd106fd71afd106fd7821f4fb111b11f,0xd1871b1fd8001b11b1b11b11151b11f8613b181dcb1513b1f0617b171bc1f451f411f4e1f4eafd9a7afd9a8a55fd294b0fd998ab0f41af41295a2ac6accb0b0a,0xfd9a9afd9aa2323fd45dfd1b73fd9ab3afd4e3afd619a2232233aa8ab3b3fd9ac22aab0ab0a2b825252b8232fd9ad2c62325ab12bca52c6f6cb3e04c6f0d2e24,0x242e24242fd45e424fd2952fd4e72a2e2fd6102a2b324b322b3ae14b3b34b32c6b3c6242b324b3b34c666fd2960fd999c60c6fd9a4c6fd9a900662b3c6207b3c,0x6b3f0d2b3fd45f2b32b3fd239323b38fd61afd6d3b3fd7833b33fd9aeb3fd934ab3b3fd9af6060223232ab38b33f0d22be44bebbfd99ac6bbfd107fd9a5c6fd9,0xaac6f0dfd97db3b37bbbb24c6b32b3c623232fd460fd4612fd1543fd9b03fd780fd61bfd6d4fd71bfd784afd9b1af2efd8e6fd9353232bbc6bbc6223b3f0d822,0xaabb4bb4be4be4bb4bb44b8454b845be4be44fd297fd462fd46344fd1544fd154bbfd4e8bbfd532bbe143fd9b2fd9b3bb34fd781bbfd611bbfd6cf4b3fd71cbb,0x4fd785bbf0dfd107bb45fd9b4b1fd9b554bcfd801fd825fd84bfd8a34b3fd8e7b34fd93643f0df87bb34c1bbf0dfd97dbbc6c64b3f0dbb4f0d43b374dff0d84c,0x6c64fd9b6b3b3fd9b74be44be0fd9a0a0ae10024c6808207343b3b34a0ba0a4fd9b62323fd464fd2983fd9b83afd612ae4320c63082b30b30b3b3af0dab3b3af,0xd29966fd2990fd9a1fd57c0f82fd9a7fd7b8d80066b300b3f0db3f0d66fd299b3fd465b3b32b3fd239323b38fd613fd6d0b3fd7863b33fd9b9fd802fd84cab3f,0xd9bab3b3fd9bbb3fd9bc60603232ab3e0f0db3e0027b388033b32c62b3383b32fd2393fd9bdb33b3ab3a3b32c62b338b3ab3b3fd0c733fd0c70fd9a2a0ae1003,0x3b3b3070ab3fd9b733b3b3fd614ae03030b3b3ab3e123323fd9befd9bffd9c0fd617fd9c138afd9c2f2ea3223b3b3aabe44be0fd9a3fd57d0f46fd9a8fd7b9cf,0xbbbb4004fd29afd466fd467fd155fd155fd615fd6d1fd720fd787fd826fd8a4bb0bb0ab3ab32805350707e05077b105330728030fd6d5070fd636070707030,0x303302323e2200327003707707fd534038073070e0fd6d70070703223fd80300fd8a77007300230020e11f2515151f2513b1fd9c31b173177131f071bc151b1b,0x1fd9c41b1b1fd9c51f077713b151f25171e6f251f251ba71f25f2571b11b1fd5351f2d717fd6347fd6d87e111b11fd18d1b1fd8051b11b1b117e011f771f7717,0x1b3ba77ba0f4af4a0f4ae1b3f4af4ab3f4ab8050b8f4a5f4a00f4af4aba00f4af4a0fd4ea0a0fd2090b3030fd9c6030fd6d50e5b3f23ab3a50b105ab1a00aa00,0xbab330f6c03ac6b30f230ac6b300b30770db07030df0070700b8b7505b7b8030fd9c70fd6360305fd9c8b10b1fd9c9503f0df870c1bb30770df07030db0b7b70,0xfd29bb7fd29bb7bbf0db7bbfd29bb7b700b7baba00b7ba0fd4eb0fd5360bb0bb0e3ba00fd788bbf0df0dbbfd80600fd8a8ba00babb0f0d0f0df0dbbba00b3ba0,0x70703e1683568352323e223236b3363828b338383738378338838fd6d938637b3256b32b165373676b38ba332fd9ca6b32fd9cb6b3686c23e2223fd807fd82d,0xfd84efd8aab366b332fd97e3823636b366b33e02332662f242f242272f242f243e02332362b36382b32b32e0b32b333242e28323416161e2b8b3fd9cc151b815,0xb3c21e26161b3616b3f1e11b1f1e31b313b3fd9cd1f1ef1e1f1efd637f1efd6daf1e66b31bcbc11b31b31b11b11b3b3161bc15171b313b3fd9ce1b3b3fd9cf1b,0x3681765131b31b31616b366b3225233232236622fd90c2fd9d02fd9d124f7612212e261bc6b3b32e0b32b311242e3fd808fd8ab2b3121422c1233232232fd9d2,0x2d722fd9d36624f0d2e6b32b3226b3b326b3b324242e2b32e0406b70fd29c6fd29c6e2b70066b8b3fd251050b865b3c26b3006b30fd4ec0fd5370f17060e230b,0x3030fd9d400b300fd7896b3b36fd80900fd8acb35b3b40b305b3b1b3fd9d5b300b360b30b3b36307036b360060c1b30b30e0b30807070322c62332322fd9d622,0x382fd9d72d722fd9d86624f232e102202b32b300260b36b3b3242400220020203e1a3fd29d36b8356b8353e1a3fd29d36b3363b33fd4ed3a33b3fd9d9336b33e,0x2fd6383a363b365b3b1b356b33b3b33ae1b366b3336b3f10f10673b33b3b3c6336767683b3b3fd97f3b3e03636b3b366b3b34e10b3404b34b30024c660820c13,0x43460b306b3b344232344003fd9da34b344fd9dbd74320fd9d330820040b306644b366402c146803342c6233234fd9dcfd9dd44384fd9de4d7342fd9d8243866,0x4e30b3404b34b300460b306b3b34e1fd4684400b344b30040bb046b36db00dbbe0040e1d90e0fd6810e3fd9df00fd9e0a00fd9e1fd1bc00fd9e2b300fd9e30e1,0x300fd9e40eadbdb0dbe600dbdbb8050b8db5dbfd46900dbdb0d90d90d90fd1bc0d90e0fd67e0d9fd6810d90e0fd740fd1bcfd7c3fd29efd1bcfd80a00fd8adfd,0x9e550b105fd9e6b1fd8db00fd937fd1bc00fd9b8fd1bc30fd58203fd9e7fd9e8fd1bc00fd9da0ba08070300fd9e900fd9e40d90c2030ca4040e040404040e030,0x700fd69d40040e2fd68100d900400440040e1fd6850e14e2545440fd9ea044fd9dfb04004fa84b344bc4afd8cd44fd7eba0fd9eb90544fd9ecb044b944a4e21,0xf6bbe0040e9a0fd9eb010bc0040e0100ab300a0e150ecf6b1011f6b11f6b1e200f6b1b8050b8151fd46a00f6bf6b01b10b1fd5390fd580010e230b1030fd9e,0xd0e11e1b1fd80b001b11bcbcb1f06001bc100a130b1031fd9ee100fd9db0f2b0dc07050e2f0607050bc004db00befd9ef0e240fa80b300f6b0e544a0050e5905,0xa0fd1bd0e1b000a0e54e10fd9f040e04fd9f14b34454afd92444fd88c1414e1fd9e0fd1254410bca0fd1bd1fd9f2144b644a4e0bebe200f6cbe0040e9fd9ec0,0xfd9f2a00fd9f3b30f23020c60040e430ec2202f6c2f6c2f6c22f6c2200f6c2b8050b8252fd46b00f6cf6c0fd4ef0fd53a02fd58102f230e230fd582030fd9f4,0xe1b322b3fd80c00fd8aefd9f550b105fd9f6b1fd8dc00fd938b3f23002c62c6c6b3f23002fd9d30f4a0807030e2f2307030c14e10fd9f7404a4a004434b3b34,0x4fd9b62424e02fd9e2244aa4420c6b30f23004b344a4e004040e0fd9f80e0d90fd9f90a0fd9fa0b3007400440fd46c0040fd29f0e5400440044004400400700c,0x100cd040400c100c10c10a0c10c10dfdbc20c1ba04b70be4be4be4be44fd29f00fd23c4b70040fd4f00a0fd5830fd2a000fd9e400fd6850e1afd7c5afd2a0400,0x4a00a4004a00a0cdcd0b7b70ab7fd2a1b7b3b7fd2a1b7afd2a100fd2a1b7b700b7b7ba00b7ba0fd4f10a0fd5840b300fd9e900fd6840e5b3fd7c6ab3a00aa00a,0xaba00babab300ab300ab300b30770c1e00c1c17b805750707e05077b10573077fd588030f03070ca03070707030770fd2a2b7fd2a2b7f17b7f17b7b700b77700,0x77070707707b300fd63a070e07070f17fd7c7fd2a3f17fd80d00fd8b07007f1700fd9b970070e175fd09f5e2b35fd09f5fd09f5fd09f5fd09fba575fd09f5b47,0x57fd5857b37fd63b7fd6db7e15b45b35b45f1c575bcb3fd983b3fd9bab377b3ba77ba1d415151d413b1fd9fb1b173177131fd9fc1b1131d6b1f061bcb151f077,0x717b151d4171d41d41d41d41e2d41d41ba71d4d4771b117b1fd53c1fd586717fd63c7fd6dc7e11b31b11f3c1b3b1fd80f1b1b1fd84f1b1b1ba17e01b11fd9841,0xfd9bb171b3ba77bad4e17fd9fdb17b3fd9feb1b3b1fd914b1fd80fb177ba7d4d47d4e6ba77d4d47fd5877b37fd63d7fd6dd7e1b3fd985b3fd9bcb377b3ba77ba,0x6b865656b8236b32fd58863256b32b165677286b32c1636867676326262626e226266b36e0b32fd4f32fd53d6722762fd63e2fd6de26b367fd78a6226fd810fd,0x82ffd850fd8b1b366b362fd9866b32667676b366b3033007357b805fd0a53fd0a53e2fd0a500377003707707707fd53f0303070e0fd68b007070057b10775037,0xfd58b07330708030d9030707073fd7c9fd2a43fd81100fd8b27007300fd9bd300700700c11fd0a6171e2b8151b8151e2fd0a61fd0a61ba71fd0a6fd0a671b11b,0x1fd540731b113b1fd9ff1fd589717fd6407a7e11771e1b1fd8121b11b1b117e01131b11fda0013b1f181dcb151bcb1517e01f071fd9881a171b3a77c13e12323,0x3f103f543f103f546f10356f103523236b3363f103fd4f53fd541373fd58a373b3332fd58b336b33fd6413fd6df36373b32fd7ca2fd1b53b3652b1256b3fd813,0xfd831fd851fd8b3b366b36773b32fd9803b32c63b367376b36b328332c633676768b366b37f54f107f10f54f10f54f10f54f10f54f10f54f10f54f10ba77f54f,0x107fd4f67fd5427fda017b37fd6427fd6e07e1b3fda02fd1b5b3fd814fd832fd852fd8b4ba77bab3fd980b3c6b377b3ba77c10f0b0b700ca00c100ca0030fda0,0x30fda040fda050bb0e24b7004b70b70fd4760e2fd4f70fd5450fd58c0f110e4fd7250e0fd78d0fd4f90cf0fd58f0bb0e4df0e0fd6850e2f0c4f0b0f0b4f0c0ca,0xca80c1c1fda060c1c1fda070f11c1fda080c1f11f110d0d00c1fd9f804b70be4be4be4be4b70044f0cfd46dfd47700f0c4f0c0fda090fda0a0fda0b0f110e3fd,0x72500fda0cf11fd7ccf4bf4bfd81500fd8b74004f1100fd9be40040c10d00cdcd0f0cf0bf0bb7f0c0f0b0b8f0b5b7b805f0cf0bf0cf0bbbf0bbbf0bb700f0bf0,0xcfd46e00f0bf0c0cac10cacafd4f80cacafd5460f11bbfd58d0cabbf110ca0fd6430ca0fd68f0ca0d00d00fd74805fda0db10b1fda0e503fda0ffd5900fda10b,0xb303070ca0f030ca0c2030d9bbfd7cdf4bbbfd81600fd8b8fd8dd00fd939bb00fd9bfbb00fd9dc0e1f0cf0bf0cf0bf0cf0bf0cf0bf0cf0bf0cf0bf0cf0bf0cf0,0xbf0cfd46ff0bd0f0bf0cfda11fda12fda13fda14f11fda15fda16f11cad0fd72cfd68ffd694d0d0fda17f11fd7cef4bf4bfd817fd833fd853fd8b9fd8ded0d0f,0xd93af11fd989f11fd9c0f11d0d0fd9ddfd9f8d0d0f0c0c143034fd2a50f0ccaf0c0c1c1fda180c1c1fda1903c1fda1a0c1bb30770c1d904cab7ca0be4be4bb4b,0xb4b70044fd2a5fd470fd47800fd2a54fd2a50caca0caca0bb0bb0e3ca00cabbfd7cffd2a6bbfd81800fd8ba4004bb00fd9c140040c1070cd71f39f391f20c1fd,0xa03fda06c1c1f20fda180cfc101bccfe051fda1bc11b6b6c1fd9f9bee04be4f39fd471fd479f39f390fd4f90fda1cfd726fd78e00fd7d0f730044bbfd7d4fda1,0xdbbf5600f304004c1b6cdb61f391f391f3911f3911b8151b8151e2f391f391fd472b61f39f39b111b1b131b113b1fda1e1fd58ef201f20fd644f20fd6e1f20b6,0xb6fd78b1bcbc11b11f731b11b1b1fd8541b1f061bc1bc131b11fda1f13b1517b1ba1d6b1d617bc51bc1fd98a1fd9c21b61fd9defd9f9b6b6f39c155fd2a7b0c1,0xfda04fda07c1c1b0fda19f39cff39095cf0cff43b0fda20c1b0b9b9aabe4be4bebefd2a7fd473fd47afd158fd1580fda210cffd727fd78f00bbfd202f46bbf56,0xf304004fd7d1cf0044ab9cdb92bbbb22c1fda05fda08c1c12fda1ac1fda1bc1fda200bbc102c1bbe03b3b3c1fd9fabee04be4f87fd474fd47bf87f870fd58f,0xfda22fd728fd790fd7d2f73cffd7d4f46fda230e144bb00f0d4004c1b3cdcd2e2bb2bb2f8722f8722b8252b8252bb2bb2fd475bb2bbf872fd4fc2fd5472e232,0xfd590232fda242fd6452fd6e22b3fd7292fd78cfd791bb2fd7d32bbf73fda2552b125fda26b1fd81afd834fd855fd8bbfd8dfb3b3fd93b2c1c1bb2fd98bbbf0d,0x2bbf0d2bb2fd9d8bb327f0dba28f0df0d27bb32c6fd9fab3b3f87]) c l7 n7
  have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa l8_3 (LNa l8_4 l8_5)))
  have n8:377=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 377 rx8 (dH rP 2573 101 [0xf00f60fd2bcf00f61f62f8dfd2c0f32fabf78f32f79f63f8cfd2c6f02e0f00f7af00facf00fadf00f32f00faef00faff00baf00f8ff32fd2cdfd1ccf32f7bf90,0xfb0f91f92babafb1f32fd2d4f32fd2d5f32baf32fb2fd2d7bafd2d8bafd2d9fd2da8f058f05b1fd2a8f05b1fd2a8f05b1fd2a8f05c2b1fd2a8f05c28f058f05f,0xd2a8f05fd2a8f05fd2a8f7af05fd1ebf05fd1eb88b488b4e28e2f018f018f018f018e1b1f93b4f5f8b4b1fd2dcb4fd2ddb1b4fd2deb1b4b1fb388b1fd2e0fd2e,0x1f7c88fd2e3fd2e4b1fb4fd2e6fd2e7b1f94fd2e9fd2eab1bafd2ebbab1f068fd2ec8fd2ed8fb58fd2effb6fd2f1fd2f2fd2f35b45c25c25fd2aab4b4fd2a858,0x858b4fd2ab5b4885b4b4fd2f45b4b4fb75b4b4ba5b4b4fd2f685855b455fd2aa58585fd2aa5fd2aa5fd2aafac5fd1fd5fd1fd58b4b488b48e2f018f018f018f0,0x15b4fb85b485b4fd2f85b4b45b4b45b4fd2f98fd2fa8fd2fb8fd2fc8fd2fdf95fd2fffd300f973e18383e383c2383c283838fad3838383838838383883838383,0x83883388fd2e08b438fbafd303fbbfbcfbdfd307fd308fd30938838fd30a3883838388fd30b388f98388ba388fbefd30ef99f68fbf8e1fd2ac8fd2ac8e2fd2ac,0x8fd2ac8fd2acfd2ac8c2fd2acfd2518c2fd2acfae8f8a8f8a8f018f018e3f0188f01f7ef01f01f7e8f018f018fc0f278f9afd315fc1fd317fd318b4fd319fb4f,0xd31ab4fd31bfd31cfc2fd31efc3fd3208f9bfd3228fd323fd32488fd325fd30b88fd326fd3278fd3288fd3298e0fd32afc4fd32cfc5fd32efd32ffd330bafd33,0x1bafd332fd333fd2adfd2adf03c2f03c2fd2adfd2adf01f7ef01fc6b4fd335fd336fd337f94fd338b488fd339fd33afd33bf988e2fd33cfd33dfd33ebaf9cbaf,0xc7fd3418f038f03fd2adf03fd2adf038f038f03fd2adf03fd2adf03fd2adfaff03f8bf03f8b8f018f018f158e0f1588f01f7e88f018f01fd3428f01f018fc8fd,0x2198fd344f9dfd346f9efd348fd349fd34afc98f9ffd34d8fd34ef7f8fd3508fd351fcbfccfd354f807c28c2fd2aec2fd2aec28c28c2fd2aec2fd2aec2babac2,0x7c2babafd2aebafaac2c27bac2c2baf027f017f0178787f01f017f01fd34278ba787ba7f01ba8fcdfa58fd357f81fd359fd35aba77babab47ba7b4bafd35b8fc,0xe8fd35d87ba7b3fd35e88baf0e7ba78b3fd35fbafd360ba7ba7bafcfbafd3627ba7babafd363788fd2b1fd2b17c28c27fd2b17babafd364b47fd365fd366f067,0xb4887fd367fa0fbe78fd369fd33d7fd36afd36bfd3337fd36c7887887fd2b18fd2b18e2fd2b18fd2b18fd2b1f8f778fd2b17f017f0178787f017f01787ba78ba,0x8fd36dfd2418fd36efd36ffd370fd371fd37277fd3738fd3748fd37587fd3767fd377fd378fd3797fd37a7fd37bfd37c8e1b18b18e2b1fd2b28c2b1fd2b28c2f,0xd2b28fd2b28fd2b2fd2cd8fd22b8fd22b8b1f938b4fb88e3b1fd2e088fd37dfd37e8fc08fc88fcd8fd36d8b48b4b48e2b4fd37fb1b4b1fd380b4b1b4b1b4e08f,0xe8f0e8f0e8f0efd381fd382b1fd383fd384fd385b1fd386fd387fd388b1bafd389bab1f06fd38afd38bfd38cfd38df045fd2b355b45c25fd2b35c25b455fd2b,0x35f1a5fd2b35fd2b35fd2b35fd2b3f7b5fd22d5fd22d58b4fd38eb485b45b4b45f04fbaf04f1af04f9af04fd344f04fd357f04fd36e5b4b458b4fd2ab5b4b48b,0x4b4f525b4b4ba5b4b4fd38f5b4fd37f5b4e1fd3905b4e05b4b45b4fd391f1afd392f1afd393f1afd394f1afd395fd396fd397fd398fd399f53dcf53dcb1dcb1d,0xcf53dcf53dcf53dcf53dcb1f53dcc2b1f53dcc2f53f90dcf53dcf53b4b1fd2dcb1b4fd2f8f44fd303f44f4ef44fd315f44f9df448b1fb4b18fd39afd39bf44f8,0x1f44fd36fb4b1b4b1b4b4fd390b4b4b1fd39cb1f52fd39cb4b1b4b1f4efd39df4efd39ef4e8b1fd383b18fd39ffd3a0f4efd3a1f4efd3a2b4e0fd3a3fd3a4fd3,0xa5fd3a6fd3a7fd3a8b1bafd3a9bab1f065b45b4c2f025c25b4fd2b4fd3aa58b4fd3ab5b4b485b4b458b4fd2ab5b4b48b4b4f535b4b4ba5b4b4fd3acf485fd2b4,0x5e2f495fd2b45fd2b45fd2b45fd2b4fb05fd2335fd2335b4fd2ddb45b4f48fbbf48f49f48fc1f48fd346f48fd359f48fd3705b45b45b4e0f1ce05b45b4f49fd3,0xadf49fd3aef49fd3aff49fd3b0fd3b1fd3b2fd3b3fd3b4b1f52d6c2d6c2b1f52b18fd3b5fd3b6b1f94d38b1fd39cf53b18fd3b7fd3b8b1fd386de8b4e0b1f06f,0xd3b9bab1bafd3bafd3bbd3d6f52d6b1f52d6b1f52d6ded6f52d6f52d6f52d6f52f91d6f52d6f52b4b1b1b4d3fbcd3ded3fd317d3f9ed3fd35ad3fd371b4b1fd3,0x80b4f75b1b4b4b1fd39cf1ce0b4fd3bcb1b4b1fd3bddefd3bedefd3bfdefd3c0defd3c1fd3c2fd3c3fd3c4fd3c5f745f7455b45c25f745c25e1f745f745f745f,0x745f74f925f745f7458b4fd3c6b485b45b4fd2deb45b4f2afbdf2af76f2afc2f2afd348f2ababafd3725b4b458b4fd2ab5b4b485b4b4fd3c75b4b4fd3c8b4b4f,0x25b45b45b4b45b4fd3bcb4b4ba5b4e0f76fd3c9f76fd3caf76babafd3cbf84babafd3cd7dcf5e7b1dcb1dcb3dcf5edcf5edcf5edcf5eba77dcf5eb1f5ebafaa,0x7c27f5edcc2f5ef027b17b47fd3077b37fd31e7fd3497e287ba787fd3ceb3b1b4b3b4b1b4b1b4b4ba7b4b1bab1f02bab3fd3cfb3fd3d0b377b3b387ba78b3fd3,0xd1ba77babafd3d27ba7babafd3d37b4b45b45b4c2f025c25b4faafaa587fd3d45b4785b4b458b3fd2ab5b4b385b4b4fd3d55b4b4fd3d67b4f5e75fd2b55e2b35,0xfd2b55fd2b55fd2b55baba575ba5b4757fd3087b37fc37fd34a7e15b45b35b45b45b47b4bce0b3fd3d7b3fd3d8b377b3ba77babcf02f07c2f07c2b1f02bc8f06,0xfd3d9bcf06f148b1baf5ebc8f06fd3dabcf06f068bcf06f06fd3dbbcf06f06fd3dcb4e0f02f07f02f07b1f07b1f07f02f07f02f07f02f07f02f07f02fb1f07f0,0x2f07f02b4b1fb3b1b4fd2f9f14fd309f14f77f14fd320f14fc9f14babafd373b4b1b4b1b4fd391b1b4b1fd3bdb4b4b1babce0f77fd3ddf77fd3def77babafd3d,0xffd3e0babafd3e18e1fd2b68fd2b688f0e88fd2b68fd2b68fd2b68fd2b6fd2b68c2fd2b6fd2518c2fd2b6fd2d48fd2388fd2388fd2ec8fd2fa88fd30a88f0e8f,0x9bfd3228f9ffd34d88fd3e2f01fd3e3fd30b88fd3e4fd3e5fd3e6fd3e78fce8fd3748f0ef458fd392fd39dfd3adfd3befd3e8b4fd3e9fd383f45b4fd3eafd3eb,0xfd3c9fd3cffd3d7fd3dd88f0e88f0efd3ecf0ef0efd3ec8f0ef0e8f0efd3ed8e0fd3eefd3effd3f0fd3f1fd3f2fd3f3fd3f4bafd3f5bafd3f6fd3f7c6fd2b78c,0x28c2fd2b7fd2b788fd3f8fd3f9c6f9888c6b4fd3fafd3fbc6fd386fd3fcb4f0efd3ecf0e8e0c6fd3fdfd3febac6bafd3fffd4008e1fd2b78fd2b78e2fd2b78fd,0x2b78fd2b7fd2d58fd2398fd2398fd2ed8fd2fb8e2fd323fd3248fd34ef7f8fd35d8fd3758f0ef758fd393fd39efd3aefd3bffd3cafd3d0fd3d8fd3de88f0efd3,0xec88c68f0e8f0efd401fd402fd403fd4047f2587fd2b8f25fd2b8f258f0ef258fd2b8f25fd2b8f25fd2b8f25baba77f25babafaabafaa7c27baf25c2baf027fb,0x57fd2fc78787fd3287fd35077ba77fd376787ba787fd4058f0efd1f98fd394fd3a1fd3affd3c0ba77babab47ba7b4bafd4068f0e8f0e88ba78b3bab3f0ebaba7,0x7babafd4077ba7babafd408788fd2b9fd2b98c28c2b3fd2b988b3fd409fd40afbe88f89b4b3fd40bfd40cf06b3b4b3babafd40dfd3fdb3fd40efd40ffd3f7b3f,0xd4108e4fd2b98fd2b98e2fd2b98fd2b98fd2b9fb28b38fd2b98fd2ef8fd2fd8fd23b88fd23b88fd3298fd3518b3fd35e8fd377fd3788f0ef898fd395fd3a2fd3,0xb0fd3c1fd3cbb3b3fd3df8f0efd3ed8f0ef0e88b3ba88bafd411b3b3fd412f3edbf3edbf3edbf3edbf3edbf3edbf3ef3edbc2f3ef3edbc2f3edbf3edbf3efd2d,0x7dbf3edbf3ed9fb6d9f95d9fd30ed9f23d98fd413fd414d98fd415fd33dd9fd32ad9fcbd9babafd379f23fd38afa8fa8fd416b4fd417fd418fd419b4fd41af06,0xfd396fd3a3fd3b1fd3c2f84babafd3e0f238fd41bfa2f238fd41dfd3fdf23fd3eef23fd401f23babafd411babaf47fd41efd41ff33bafd420bae0fd41efd41f7,0xd4f2f7f2fd4f2fd4b3d4f2fd4f2fd4f2fd4f2ff2fbafd2d877f2fd4f2fe0bafaa7c27f2fd4c2f2ff027fd2f17fd2ff7f997b37fc47fcc77ba77fd37a787ba787,0xfd421b3fd38bfd200b3fd397fd3a4fd3b2fd3c3ba77babab4bafd4227ba7b4bafd423bafd424b3fd3efb3fd402b377b3b387ba78b3fd425bafd420ba7bae1f33,0xba7f47ba7f47f10f47c2f027c2f47baf47faa787fd4267ba787b4bafd4277babab478b3bafd428fd4297bab3ba8f0ebabaf3e7baf2f7f10f477f47f10f47f10b,0x3f10f47f10f47f10f47f10f47ba77f10f477fd2f27fd3007f687b37fd32c7fd3547e1b3fd38cfd201b3fd398fd3a5fd3b3fd3c4ba77bab3fd3f0b3fd403b377b,0x3baba7bac1e1f33dfc2dfc2f33f33ca8fd42afd42bfd42cfd42dc1fd333cafd42e8f01c1b4fd42ffd430c1f06fd431b4c18fd432fd433c1fd3f7f0d8babaf2ff,0xd41efd41ff3ecadff33dff33dff33dff33dff33dff33dff33dff33f33fd2d9fd2dadff33f33dff33cafd2f3caf97cafbfcaf0dcafc5caf80cabafcfcafd37bfd,0x37cf0dfd38dfd202fd202fd399fd3a6fd3b4fd3c5fd3cdbabafd3e1f0dfd3f1f0dfd404f0dbabafd412fd41efd41fbabac1e0]) c l8 n8
  have n9:25=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 25 rx9 (dH rP 62 84 [0xf01f02fd2baf02fd2baf02fd2baf02f0ef02fd2baf02fd2baf02fd2baf02fd2baf60f02faaf02faaf01fd2bcf01f61f01f62f01f0ef01f8df01fd2c0f01fabf0,0x1f78f0ef79fd2abfd2abf63f8cfd2c6f7afacfadfaefaff0ef8ff0efd2cdf0ef7bf0ef90fb0f91f92fb1]) c l9 n9
  exact lSr2 rB l10

def T_raw:=17279748776509033472
def wit:Circuit:=⟨[⟨.and,[2,4]⟩,⟨.not,[6]⟩,⟨.or,[4,5]⟩,⟨.and,[7,8]⟩,⟨.or,[3,4]⟩,⟨.and,[1,10]⟩,⟨.and,[0,5]⟩,⟨.not,[12]⟩,⟨.or,[13,2]⟩,⟨.and,[14,9]⟩,⟨.or,[15,11]⟩,⟨.and,[12,3]⟩,⟨.or,[17,16]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=32) (p1:=33) (p2:=37) (p3:=53) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_127207__k13
theorem PEqualNP.Outside.V_meta_127207__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17279748776509033472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17279748776509033472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127207__k13.upper, PEqualNP.Outside.V_meta_127207__k13.lower⟩
