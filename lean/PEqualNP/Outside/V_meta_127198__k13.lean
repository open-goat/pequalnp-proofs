import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127198__k13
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


def WD:=[[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0xffffffff00000000,0xf0f0f0f00000000,0xcc00cc00cc00cc00,0x22aa22aa22aa22aa,0xffffff00ffffff00,0xfffff0f0fffff0f0,0xffff00000000,0xf000f000f000f0,0xcc00cc00cc00cc,0xffff0f0fffff0000,0xc0c0c0c0c0c0c0c],[0xfff0fff0fff0fff0,0xf000f000f000f000,0x4444444444444444,0xfcfcfcfcfcfcfcfc,0xf0f00000000,0xfc00fc00fc00fc,0x3333330033333300,0xf0fcf0fcf0fcf0fc,0xffffcc00ffffcc00,0x3333000033330000,0xf000f000f000f00,0xcc0ccc0ccc0ccc0c,0xff000000ff0000,0xff33ff00ff33ff00,0xff00f000ff00f0,0x33ff000033ff0000],[0xf0f00000f0f0000,0x5500550055005500,0xffffccccffffcccc,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0xf0f00000f0f0,0xfafafafafafafafa,0xffffaaaaffffaaaa,0x404040404040404,0xff0fff0fff00ff00,0xf0f0f000f0f0f00,0xccfcccfcccfcccfc,0xf030f030f030f030,0x3300330033003300,0x30f030f030f030f0,0x33ff33ff00000000],[0xff00f000ff00f000,0xff000000ff00,0xfc00fc00fc00fc00,0xcccccc00cccccc00,0xf0f0fffff0f0f0f0,0xf4f4f4f4f4f4f4f4,0x3333303033333030,0xfffff000fffff000,0xf0f0f000f0f0f000,0x3030303030303030,0x5555000055550000,0xf3f3f0f0f3f3f0f0,0xfcf0fcf0fcf0fcf0,0xcf0fcf0fcc00cc00,0xff000000ff000000,0x8888888888888888],[0xffff00f0ffff00f0,0xaaaa0000aaaa,38113539793578,0x5555505055555050,0xf0f00000f0f00000,0xff0fff0f00000000,0xff0fff00ff0fff00,0xffccffccffccffcc,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0xaa00aa00aa00aa00,0xffff0f0f00000000,0xffaa0000ffaa,0xaaaaffaaaaaaffaa,0x30fc30fc30fc30fc,0xfafa0000fafa],[0xf0f0ffff00000000,0xf000f000ff00ff00,0xfff0f0f0fff0f0f0,57170309677056,0x22aa000022aa0000,0xa0a0a0a0a0a0a0a,0xccc0ccc0ccc0ccc0,0xaeaeaeaeaeaeaeae,0xccc0ccc0ccc0ccc,0x33ff30f033ff30f0,0xf030f000f030f00,0x33ff030f33ff0000,0xcfcfcccccfcfcccc,0xaa00aa00aa00aa,0xffaaf0a0ffaaf0a0,0xfffffafafffffafa],[0xcccc0000cccc0000,0x3f003f003f003f00,0xccccc0c0ccccc0c0,0xcfcfcfcfcccccccc,0xf030f000f030f000,0xaaaaa0a0aaaaa0a0,0xccccffff00000000,0xf0fff0f0f0fff0f0,0xffffff0fffff0000,0x2222222222222222,0xf0f0f3fff0f0f0f0,0xf0f0c0c0f0f0c0c,0xc0ccc0ccc0ccc0cc,0xcc00ff00cc00ff00,0xcc00cf0fcc00cc00,0xff00ffff00000000],[0xf3f3f3f0f3f3f3f0,0xcc00fc00cc00fc,0xff00cc00ff00cc,0xfffffc00fffffc00,0xfff0f0f00ff0000,0xff330000ff330000,0xeeeeeeeeeeeeeeee,0xf5f5f0f0f5f5f0f0,0xfff0ff00fff0ff00,0xcccc0000cccc,0xcf00cf00cf00cf00,0xf3f3f300f3f3f300,0xcc00ffffcc00cc00,0xff33f030ff33f030,0xff000f00ff0000,0xc0c0c0f0c0c0c0f0],[0xfff0fff00000000,0xf0f0fafaf0f0fafa,0xffaaff00ffaaff00,0xcc00ffff00000000,0xffff00ccffff00cc,0xff30ff30ff30ff30,0xfff00000fff0000,0xff00fff0ff00fff0,0xffaa0000ffaa0000,0x8c8c8c8c8c8c8c8c,0xc0ccccc0c0ccccc,0xff33cc00ff33cc00,0xfcfc0000fcfc,0xcc0ccc0ccc00cc00,0xcc0ccc00cc0ccc00,0x3f3f3f3f00000000],[0xf300f300f300f300,0xfcfcf0f0fcfcf0f0,0xcccccc00cccccc,0xff0cff0cff0cff0c,0xfff00000fff0,0xcccc0c0ccccc0c0c,0xf0fcf000f0fcf000,0xfcfcfc00fcfcfc00,0x33f300f033f300f0,0xff33ff03ff33ff00,0xccffccccccffcccc,0xf0fff000f0fff000,0x3303330033033300,0xf0ff0f00f0ff0f0,0xc000c000c000c,0xf3fff0f0f3fff0f0],[0xfff00000000,0xffff0f00ffff0f00,0xccccfcfcccccfcfc,0xf3f0f3f0f3f0f3f0,0xaafaaafaaafaaafa,0xf0f0fff0f0f0fff0,0xaaffa0f0aaffa0f0,0xffaafaaaffaafaaa,0xaaaafafaaaaafafa,0xcccceeeecccceeee,0xf333f000f333f000,0xcfc0cfc0cfc0cfc,0x3f3f0f0f33330000,0xfc00f000fc00f0,0xccf0ccf0ccf0ccf0,0xfff0f000fff0f00],[0xffffcc0cffffcc0c,0xffff0c0cffff0c0c,0xcfcfcfcf00000000,0x3330333033303330,0xffff4444ffff4444,0xfffaf0f0fffaf0f0,0xf5f0f5f0f5f0f5f0,0xff0f0000ff0f0000,0xaaaa0000aaaa0000,0xc0f0c0f0c0f0c0f0,0xffffcf0fffffcc00,0x30f033ff30f030f0,0x30f030f00000000,0xff0fcc0cff0fcc0c,0xfffffff0fffffff0,0xf0f00000ffff0000],[0xccf0fc00ccf0fc,0xc0c0c0c0cccccccc,0xb0b0b0b0b0b0b0b0,0x44004400440044,0xaaffaafaaaffaafa,0xffaaaaaaffaaaaaa,0x5f005f005f005f00,0x50f050f050f050f0,0xffc0ffc0ffc0ffc0,0xf300f000f300f0,0xff0ff000ff0ff000,0x3303330333003300,0xc0c0f0f00000000,0xf0f00f0ff0f00000,0x3333030333330000,0x3f3f3f003f3f3f00],[0xf0fffff00000000,0xff00cc00ff00cc00,0xff000f00ff000f00,0xfffcfffcfffcfffc,0xf0c0f0c0f0c0f0c,0xf400f400f400f400,0x5550555055505550,0xc4c4c4c4c4c4c4c4,0xa0a00000a0a,0xffff5050ffff5050,0xfafaf0f0fafaf0f0,0xf00fff00f000f0,38113539784704,0x22aa22aa00000000,0xff0f00000000,0xcf0fcf0f00000000],[0xccfc0000ccfc,0xf0f000f0f0f000f0,0xffff3300ffff3300,0xff33ff30ff33ff30,0xfcfcccccfcfccccc,0xd0d0d0d0d0d0d0d0,0xfff000f0fff000f0,0xc0c0c000c0c0c,0x40c0c00040c0c,0xa0f0a0f0a0f0a0f0,0xffff0404ffff0404,0xffff0a0affff0a0a,0xf00ff000f00ff00,0xfafa0000fafa0000,0xbb00bb00bb00bb00,0xc000c000c000c00],[0x22aa000022aa22aa,0xff0fff0ff000f000,0xffff030fffff0000,0xffffcf0fffff0000,0x33f330f033f330f0,0x33ff00f033ff00f0,0x3fff0f0f33ff0000,0xc000f0f0c000c00,0xdd55ffff00000000,0xfff00f00fff00f0,0xf0ffff00f000f0,0xfcf0fcf00cc00cc,0xcccc0c0ccccc0000,0xfffffcf0fffffcf0,0xfffff000ffffff00,0xf0fc0000f0fc],[0xcfcf0f0fcccc0000,0xff000f00ff000000,0x3333333033333330,0xcc00cc0ccc00cc0c,0x4c4c4c4c4c4c4c4c,0xf4f40000f4f4,0xf4f0f4f0f4f0f4f0,0xfbfbf0f0fbfbf0f0,0x4404440444044404,0xffffa0f0ffffa0f0,0x5555005055550050,0xff00fa00ff00fa00,0xc0c04040c0c0404,0xcccc4444cccc4444,0xfaaafaaafaaafaaa,0xafafaaaaafafaaaa],[0xaaa0aaa0aaa0aaa0,0xcccc00cccccc00cc,0xdd00dd00dd00dd00,0xf0f0f2faf0f0f0f0,0xf000ff0ff000f000,0xf333f000ff33ff00,0xa2aaa2aaa2aaa2aa,0xcf0f0000cc00,0xf0ffff00000000,0xff00ff0f00000000,0x3030f0f00000000,0x33ff00cc33ff00cc,0xfcf0fff00000000,0xcf0fcc00cf0fcc00,0xcc00fc00cc00ff00,0x33f3000033f30000],[0x33f333f033f333f0,0xff0ffff0ff0ffff0,0xfffffcfcfffffcfc,0x3ff03ff00000000,0xf000f0f0f000f0f0,0xff0fff0cff0fff0c,0xfff3fff0fff3fff0,0xcc00fc00cc00fc00,0xcf00cf00cc00cc,0xffffc0c0ffffc0c0,0xffffff00000000,0xe0e0e0e0e0e0e0e0,0x5454545454545454,0xecececececececec,0xeaeaeaeaeaeaeaea,0xcfcccfcccfcccfcc],[0xf400f400f400f4,0xffff0044ffff0044,0x4444040444440404,0x500ff000500ff00,0x44cccc0044cccc,0xccccc4c4ccccc4c4,0x4040404040404040,75058848482372,0xf0f0f000f0f0f0,0x505000005050000,0xf500f500f500f500,0x4040c0c04040c0c,0x5500ff005500ff00,0xf0f0a0a0f0f0a0a,0xff0aff0aff0aff0a,0x7070707070707070],[0xf0f05050f0f05050,0xaaaaaa00aaaaaa00,0x3300ff003300ff00,0xc000c000c000c000,0xfcccfcccfcccfccc,0x22aa020a22aa0000,0xcf03cc00cf03cc00,35871566865066,0x3f3f0c0c3f3f0c0c,0xf3f3c0c0f3f3c0c0,3362959392768,0xf2faf0f0f2faf0f0,0x22aa20a022aa20a0,0x20a020a022aa22aa,0xcccc0f0fcccc0000,0xffff0f0ff0f00000],[0xfcf00cc0fcf00cc,0xfff0ccc0fff0ccc,0xfff3ff00fff3ff00,0xf030f030f030f00,0xff00fc00ff00fc,0xff0fff0ffc00fc00,0x3333300033333000,0xf0f0c000f0f0c00,0xf3f30000f3f30000,0xcff0c0c0cff0c0c,0xffffcfcfffff0000,0xffff30f0ffff30f0,0xf300f000f300f000,0xaaaaaa0aaaaaaa0a,0xfcf0fcf00000000,0xfff3f0f0fff3f0f0],[0xccffff00000000,0xffffccfcffffccfc,0xc000f000c000f0,0xf000fffff000f000,0xfff0ff00fff0ff0,0xcf00cc00cf00cc,0xf000f0f00000000,0xcc00cf00cc00cf00,0xcc0ccc00cc0ccc,0xccc0cc00ccc0cc,0xcf00cf00cc00cc00,0xffff3030ffff3030,0xf0000000f0,0x3333ffff00000000,0xf0f0c0c0f0f0c0c0,0xf0fff0fcf0fff0fc],[0xf0f0fcfcf0f0fcfc,0xf000ff00f000ff00,0xf0ff0000f0ff0000,0xfff000000ff0000,0xdcdcdcdcdcdcdcdc,0x3232323232323232,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0xf4f4f400f4f4f4,0x400ff000400ff00,0xff040404ff040404,0xfaaa0000faaa,0x44044400440444,0x4400ff004400ff00,0xfbfb0000fbfb0000,0x404f4f40404f4f4],[0xaaaa00a0aaaa00a0,0x5500500055005000,0x55005000550050,0xfafafa00fafafa,0xf0aafa00f0aafa,0xf500f000f500f0,0xaaaaf0f0aaaaf0f0,0xffff0808ffff0808,0xaaaeaeaeaaaeaeae,0xa0a0f0a0a0a0f0a,0x44444c4c44444c4c,0x4400440044004400,0x4444000044440000,0xbbbb0000bbbb0000,0x444044404440444,0xfa00fa00fa00fa00],[0x500050005000500,0xff00fa00ff00fa,0xcccc0404cccc0404,0xfffafafafffafafa,0xc0c00000c0c,0xffffaafaffffaafa,0xff005500ff005500,0x808080808080808,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0,0x44cc44cc44cc44cc,0xfaf0faf0faf0faf0,0xffff00aaffff00aa,0xfafaaaaafafaaaaa,0xaaffaaaaaaffaaaa,0xa000a000a000a000],[0xf050f050f050f050,0xaaa0aaa0aaa0aaa,0xaa0aaa0aaa0aaa0a,0xa0aaa0aaa0aaa0aa,0xaaaa0a0aaaaa0a0a,0x3030f0f03030f0f0,0x1f001f001f001f00,0x10f010f010f010f0,0x1010101010101010,0xee00ee00ee00ee00,0x1100110011001100,0x3000300030003000,0xd050f0f00000000,0xcc0cee0ecc0cee0e,0x22aa20a022aa22aa,0xc0c0f0f0c0c0c00],[0x3ff030f03ff0000,0xccccffffcccccccc,0xc000f0f00000000,0xff00ff0aff00ff0a,0xfa00f000fa00f0,0x22fa00f022fa00f0,0x2faf0f0f22aa0000,0xccc0fff00000000,0x33ff330f33ff0000,0x22aa2aaa22aa2aaa,0xcc00cf0f00000000,0xff3f0f0fff330000,0xf000f0fcf000f0fc,0xfcf0fcc0fcf0fcc,0xf0fcf0ccf0fcf0cc,0xff3fff0fff33ff00],[0xf030f000ff33ff00,0xcc0cff0fcc00ff00,0xcc00ccc0cc00cccc,0xf00f0000f00f0,0xf0f00f0f00000000,0xff0f0f00ff0000,0xccccffffcccccc00,0xf0f0fffff0f0f000,0x2aaa2aaa2aaa2aaa,0xc0fcc0fcc0fcc0fc,0x3f333f003f333f00,0x3f303f303f303f30,0xc0ffc0c0c0ffc0c0,0xfcfc00fcfcfc00fc,0x3ff000003ff0000,4393751543808],[0xfc000000fc,0xccffc0f0ccffc0f0,0xf333f300f333f300,0x20a020a020a020a0,2241972929034,0x20a020a020a020a,0xccfc00f0ccfc00f0,0x33f033f033f033f0,0xcc00c000cc00c000,0xcc00fcf0cc00fcf0,0xc0f0f000c0f0f0,0xf0fc0000f0fc0000,0xfffff030fffff030,0xf0fc00ccf0fc00cc,0xcc00c000cc00c0,0xcc000c00cc000c],[0xff330f03ff330000,0xcf000f00cc0000,0xf0ffc0ccf0ffc0cc,0xf000fc00f000fc,0xf0ccfc00f0ccfc,0x3f330f003f330f00,0xf0ff000ff0ff0000,0xfc00cc00fc00cc,0x33f333ff00000000,0xccc0ccc00cc00cc,0xcfcfcf0fcccccc00,0xc0c0c0ccc0c0c0cc,0xc0ccc0c0c0ccc0c0,0xc000c000c000c0,0x3f3f00003f3f0000,0x300030003000300],[0xf0c0f0c0f0c0f0c0,0xc0c0f0f0c0c0f0f0,0xffccff00ffccff00,0xfff0ffc0fff0ffc0,0xfff0fcf0fff0fcf0,0xf000f030f000f030,0xff00ffccff00ffcc,0xff003300ff003300,0xfcf0fff0fcf0fff0,0xf000ffff00000000,0xfff00000fff00000,0xf0000000f0000,0xc0c0ccccc0c0cccc,0xff0f0f0fff000000,0xffccccccffcccccc,0xccccffccccccffcc],[0xcc00cccccc00cccc,0xfcfcfcf0fcfcfcf0,0xf2f2f2f2f2f2f2f2,0xc8c8c8c8c8c8c8c8,0xfca8fca8fca8fca8,0xfc54fc54fc54fc54,0xf404f404f404f404,0x5151505051515050,0xf0404040f040404,0xf0f4f4f4f0f4f4f4,0xfff4f4f4fff4f4f4,0x4040400040404,0x505fafa0505fafa,0xaaff0050aaff0050,0x440c4c00440c4c,0xaaff00f0aaff00f0],[0x55005d0c55005d0c,0xffaafa00ffaafa,0xaeaeae00aeaeae,0xfffaaafafffaaafa,0x55555a5a55555a5a,0xff0afa00ff0afa,0xffff4040ffff4040,0xf4f40000f4f40000,0xffffb0b0ffffb0b0,0xb0f0b0f0b0f0b0f0,0xff440000ff44,0xffbb0000ffbb0000,0xf4f4f0f0f4f4f0f0,0xf0f04040f0f0404,0xf0f0f4f4f0f0f4f4,0x4040f0f04040f0f0],[0xffbbff00ffbbff00,0xf444f444f444f444,0x44f444f444f444f4,0xf4f44444f4f44444,0x404444404044444,0x4444f4f44444f4f4,0xff444444ff444444,0x44444400444444,0x4cc04cc04cc04cc,0x404cccc0404cccc,0xfafafffafafafffa,0xfafa00fafafa00fa,0xa0aff0a0a0aff0a,0xff005000ff005000,0x40c040c040c040c,93458488382720],[0x4c0c4c0c4c0c4c0c,0x80c080c080c080c,0xcccc8c8ccccc8c8c,0xfcfcf4f4fcfcf4f4,0xf700f700f700f700,0xaeaaaeaaaeaaaeaa,0xaeaeaaaaaeaeaaaa,0xaaaaaeaeaaaaaeae,0xff00f300ff00f300,0xffff5550ffff5550,0xaaaafffaaaaafffa,0xaafa0000aafa,0xaa0a0000aa0a,0xff44ff44ff44ff44,0x5f5f00005f5f0000,0xcc44cc44cc44cc44],[0x4444cccc4444cccc,0x5050f0f05050f0f0,88304527626320,0xffffffaaffffffaa,0xff00ffaaff00ffaa,0xc0c00000c0c0000,0x4ccc4ccc4ccc4ccc,0x3322332233223322,0xf0affaa0f0affaa,0xffaa0f0affaa0f0a,0xf0fa00aaf0fa00aa,0xaaf0fa00aaf0fa,0xfff0aaa0fff0aaa0,0xfff05550fff05550,0xf0f0aaaaf0f0aaaa,0xa0aaaaa0a0aaaaa],[0xa0a0aaaaa0a0aaaa,0x5555550055555500,0xaa00aaaaaa00aaaa,0xcc000000cc00,0x7f007f007f007f00,0x70f070f070f070f0,0xdc00dc00dc00dc00,0xd0c0d0c0d0c0d0c0,0xba00ba00ba00ba00,0xb0a0b0a0b0a0b0a0,0x3222322232223222,0x5444544454445444,0x8080808080808080,0x8800880088008800,0x7700770077007700,0x5000500050005000],[0xaf00af00af00af00,0xeecceecceecceecc,0xddccddccddccddcc,0x88cc88cc88cc88cc,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0xeeaaeeaaeeaaeeaa,0xbbaabbaabbaabbaa,0x88aa88aa88aa88aa,0xfc00ff0ffc00fc00,0xf3ff030ff3ff0000,0xffffdf5fffff0000,0xffff020affff0000,0xcccccececccccece,2241972928512,0xcccceeeecccccccc],[0xffff20a0ffff22aa,0xf2faf0f0f2faf2fa,0x20a022aa20a020a0,0xffffcf0f33ff0000,0xf033ff00f000f0,0xfff3ccf0fff3ccf0,0xf303f000f303f000,0xcc00cf0fcc00c000,0xc000cf0fc000cc00,0x22aaa2aa22aaaaaa,0xffff0f0ff0fc0000,0xcc0fcf00cc00c0,0xf0fcf0fcf0fcf0f0,0xfc30ff00fc30ff0,0x333f030f333f0000,0xf00ff000f00ff000],[0xcc0cccc0cc0cccc0,0x22aa222a22aa2222,0x3f0f3f003f0f3f00,0x3f3f3f303f3f3f30,0x30303f3f30303030,0x33fc33fc33fc33fc,0xfff0cfc0fff0cfc,0xff0ffc0cff0ffc0c,0xffc0ffc0ffc0ffc,0x3ff00f003ff00f0,0xff03f000ff03f000,0xfcf0fc00fcf0fc,0xcfc0cfc00fc00fc,0xfff0fff00fc00fc,0xf000f000fc00fc,0xcf0fc000cf0fc],[0xffff0f0ff3f30000,0xcff0cfc0cff0cfc,0xf303f300f303f300,0xf303f303f300f300,0x30ff30f030ff30f0,0xffff20a0ffff20a0,0xdf5fdf5f00000000,0x20a020a00000000,0xfff3fcf0fff3fcf0,0xf0f030f0f0f0000,0x33ff33f033ff33f0,0xff33fc30ff33fc30,0xcf0f0000cc000000,0x2aaa2aaa22aa22aa,0xcc000c00cc000000,0xffff0fcfffff0000],[0xf333f030f333f030,0xf0fff030f0fff030,0xcc0fcf00000000,0xcc000c00cc0000,0xf033f030f033f030,0xffcfff0fcccc0000,0xf0fff0ccf0fff0cc,0xff0fcf0fff00cc00,0xff3fff0f00000000,0xcf0fff0f00000000,0xcf0fff0fcc00ff00,0xff3fff0f33330000,0xf00fff00000000,0xf000fff00000000,0x333c333c333c333c,0xfff00f00fff00000],[0xccc0ccf0ccc0ccf0,0xffff0000ffff0,0xcc0cffff00000000,0xffff0f0ff0ff0000,0x3f333f303f333f30,0xc0cfc0cfc0ccc0cc,0xc0c00c0cc0c00c0c,0xfff0fff00ff00f0,0xff00ff0fff00f000,0xff0fff00ff00f0,0xf000ff0ff000ff00,0xff0ff000ff0fff00,0x33f3000033ff0000,0xc0c0c0c0c0c0000,0xf3f3f3f3f3f3f0f0,0xccc0cc00cccccc],[0xfff0fff0fff0f0f0,0xf000f000f000000,0xf0fff0fff0fff0f0,0xf000f000f0000,0xccc0c0c00cc0000,0x3f3f3f0f00000000,69539815489536,0xff00c000ff00c0,0xc0c0ffff00000000,0xffff3f3fffff0000,0xc0c0ffffc0c0c0c0,0xfc30fc30fc30fc30,0xffff00fcffff00fc,0xff00fc00ff00fc00,0xff000c00ff000c,0xc0cffff00000000],[0xffff3000ffff3000,0xff00ff30ff00ff30,0xcfcfcf00cfcfcf00,0x3030ff303030ff30,0xf0f0c000f0f0c000,0xf3fff3fff0f0f0f0,0xffff33ffffff0000,0xfcf0cc00fcf0cc00,0xc000c000cc00cc00,0xffcfffcfffccffcc,0xf0c0f0c0ffccffcc,0xf0f0f0c0f0f0f0c,0xfffff0fcfffff0fc,0xf0300000f030,0xf0f000c0f0f000c,0xc000c000cc00cc],[0x3f0f3f0f00000000,0xf0f0f3f0f0f0f3f0,0x3300f3f03300f3f0,0x3f0f3f0f33003300,0x3000300033003300,0xfffcfff0fffcfff0,0xff30fff0ff30fff0,0xf3f0fff0f3f0fff0,0x3330fff03330fff0,0xfff0ccc0fff0ccc0,0xf000c000f000c,0xf000f300f000f300,0xf030f000f030f0,0xfff0ff30fff0ff30,0xfff0f3f0fff0f3f0,0xffc0fff0ffc0fff0],[0x30f000f030f000f0,0xccc0fff0ccc0fff0,0xffff0fffffff0000,0xffffccc0ffffccc0,0x333f333f00000000,0xffff3330ffff3330,0xf00fff00f00fff0,0xfff00f00fff00f00,0xf0fff000f0fff0,0xfffcccccfffccccc,0xfffff00000000,0xccccccc0ccccccc0,0xcccfcccccccfcccc,0xfff0ffff00000000,0xccccccfcccccccfc,0xffcfccccffcfcccc],[0xf00ffff00000000,0xff00f0f0ff00f0f0,0xccffccfcccffccfc,0xf0f0ff00f0f0ff00,0xffc0ffc0ffccffcc,0x3f003f0033003300,0xff0f0000ff000000,0xfcccfcccffccffcc,0xf0f0f00000000,0x303030f0303030f0,0x333333ff00000000,0xcfcfcfcccfcfcfcc,0xfcfcf0fcfcfcf0fc,0xc0f0c0c0c0f0c0c,0x30003000300030,52982716575792],[0xffffffccffffffcc,0xffcc0000ffcc,56075093029632,0xf0f03030f0f03030,0xf0000000f000,0xf0000000f00]]
def WP:=[[17,16,18,0,20,19,21,22,23,6,5,7,24,27,28,25],[4,26,29,31,2,33,30,32,8,3,34,36,35,37,38,41],[42,44,39,43,46,47,48,49,51,53,50,40,56,52,45,54],[58,62,57,60,61,65,63,55,59,64,67,68,66,70,72,73],[74,76,79,78,81,82,69,75,84,77,88,89,83,85,90,71],[86,92,80,87,94,93,95,96,97,99,100,91,101,103,102,98],[104,105,106,107,108,109,112,116,110,117,113,115,118,114,119,121],[122,120,123,125,127,124,129,130,111,128,133,136,137,126,139,140],[132,142,143,135,138,131,147,144,150,152,153,154,155,156,157,148],[141,158,149,161,162,164,146,166,167,168,170,171,172,173,159,174],[175,176,151,134,180,182,183,163,184,145,185,187,189,191,192,160],[178,179,195,198,181,199,165,200,202,203,186,188,204,207,209,211],[196,212,213,214,215,201,217,218,190,219,205,220,222,223,194,206],[224,225,177,210,227,228,197,229,230,231,232,216,235,236,237,238],[239,169,240,221,208,243,244,246,247,248,249,250,251,233,252,253],[255,256,257,258,259,260,261,262,263,264,265,266,268,193,269,241],[271,273,274,275,226,245,276,277,280,281,282]]
def s0T:=0x2c2c2c2c2c2c2c2c
def s0R:=[0,1,2]
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:=[[0,1,2,3]]
def s0d1:=mD WD WP 6 14 [0x2fd13b3fd18413]
def s0x1:=t16 s0d1
def s0d2:=mD WD WP 11 22 [0x2f6813f342bef0fb9f10b9]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 4:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s0C1 s0K1
  have l1:=lSF2 s0d1 0 [] (dH s0P 0 0 []) c (LN0 true s0T 0)
  have n1:2=s0d1.length:=by decide +kernel
  have l2:=lSF2 s0d2 2 s0x1 (dH s0P 2 2 [1]) c l1 n1
  have n2:4=s0d2.length:=by decide +kernel
  have l3:=lSF2 s0d3 4 s0x2 (dH s0P 4 4 [291]) c l2 n2
  exact lSr2 s0B l3

def s1T:=0x9898989898989898
def s1R:=[0,1,2]
def s1E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 14 [0xfd18503fd13c23]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 16 22 [0x2d43f1002302c13f04023]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s1C1 s1K1
  have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
  have n1:2=s1d1.length:=by decide +kernel
  have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1 n1
  have n2:4=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2 n2
  exact lSr2 s1B l3

def s2T:=0xacacacacacacacac
def s2R:=[0,1,2]
def s2E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:List (List Nat):=[]
def s2d2:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 3:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s2C1 s2K1
  have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
  exact lSr2 s2B l2

def s3T:=0x1818181818181818
def s3R:=[0,1,2]
def s3E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s3d2:=mD WD WP 52 109 [0xf07f681302fd212302fca302f0b30f98230fd13d13fcb0be0fd213befd1850bef21f10232fd13e13fd1862befd187b9fd13cb9b8f0403]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 44 70 [0xf07021302f68b5f3402b5bfb9f0fb9021d43f210213f10b90cdbe021c13b80213f04b9]
def s3x3:=t16 s3d3
def s3d4:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 5:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s3C1 s3K1
  have l2:=lSF2 s3d2 0 [] (dH s3P 0 0 []) c (LN0 true s3T 1)
  have n2:15=s3d2.length:=by decide +kernel
  have l3:=lSF2 s3d3 15 s3x2 (dH s3P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s3d3.length:=by decide +kernel
  have l4:=lSF2 s3d4 12 s3x3 (dH s3P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s3B l4

def s4T:=0xaef4aef4aef4aef4
def s4R:=[0,1,2,3]
def s4E:=[(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:=[(52428,5,[2,3,0],true)]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[2,4,5,6,7,9,10,11,13,15],[0,1,3,8,12,14])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:=[[0]]
def s4d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 6:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zS 2 s4B s3B s3L (zN)
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,16,32,64,128,512,1024,2048,8192,32768] [1,2,8,256,4096,16384] s4C1 s4K1
  have l5:=lSF2 s4d5 0 [] (dH s4P 2 5 [61344]) c (LN0 true s4T 4)
  exact lSr2 s4B l5

def s5T:=0x1a1a1a1a1a1a1a1a
def s5R:=[0,1,2]
def s5E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 12 [0xf983fd13e13]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 13 22 [0xf6813bf0be0cdbef040be]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 4:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s5C1 s5K1
  have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
  have n1:2=s5d1.length:=by decide +kernel
  have l2:=lSF2 s5d2 2 s5x1 (dH s5P 2 2 [1]) c l1 n1
  have n2:4=s5d2.length:=by decide +kernel
  have l3:=lSF2 s5d3 4 s5x2 (dH s5P 4 4 [291]) c l2 n2
  exact lSr2 s5B l3

def s6T:=0x3d803d803d803d8
def s6R:=[0,1,2,3]
def s6E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:=[(43690,4,[1,2,3],false),(21845,4,[2,1,3],false),(3855,4,[0,3,1],false),(13107,4,[3,0,2],false),(255,3,[1,2,0],false)]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,1,0)]),(2,[(1,0,1)]),(4,[]),(3,[(2,1,0)]),(2,[(2,0,1)]),(1,[(1,1,0)]),(0,[(1,0,1)]),(1,[(3,1,2)]),(0,[(3,1,2)])]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,1,2,3,6,13,14,4,5,15,7,16,17,18,23,8],[19,21,22,9,10,20,24,25,26,11,27,28,12]]
def s6d3:=mD WD WP 9 18 [0x21fd2144321fd215b5]
def s6x3:=t16 s6d3
def s6d4:=mD WD WP 84 3 [0x21c14d23214d2f183214d2bc3f2a21c143f2a214f183f2a214bc3fd18721c143fd13cb901c14f18302c14bc30214f993c202143f9ab9021f76af77021a02fd13,4021]
def s6x4:=t16 s6d4
def s6d5:=mD WD WP 39 49 [0x214d23f2a2143021c1b50214f183d9021430214bc3c502143]
def s6x5:=t16 s6d5
def s6d6:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 7:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zS 1 s6B s5B s5L (zS 0 s6B s5B s5L (zS 0 s6B s0B s0L (zS 0 s6B s5B s5L (zS 0 s6B s2B s2L (zN)))))
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,64,128,256,512] [1,2,4,32,1024,2048,4096,8192,16384,32768] s6C1 s6K1
  have l3:=lSF2 s6d3 0 [] (dH s6P 0 0 []) c (LN0 true s6T 2)
  have n3:2=s6d3.length:=by decide +kernel
  have l4:=lSF2 s6d4 2 s6x3 (dH s6P 12 12 [88055438577680]) c l3 n3
  have n4:16=s6d4.length:=by decide +kernel
  have l5:=lSF2 s6d5 16 s6x4 (dH s6P 144 53 [0x757876740e389840e2101e70e0ab0ab44b1a44b2b443b8b921b51010ba05b02232e0b6323b724b3bb46b11010b63e14342b32bc33140e0411432bd423e0be443,0x4339b21010b723b33bf2e042422140e04113c04342e0c12442422]) c l4 n4
  have n5:7=s6d5.length:=by decide +kernel
  have l6:=lSF2 s6d6 7 s6x5 (dH s6P 26 30 [0x1010101010516029323b03b12b22b5]) c l5 n5
  exact lSr2 s6B l6

def s7T:=0x2ca02ca02ca02ca
def s7R:=[0,1,2,3]
def s7E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:=[(43605,5,[1,2,0],false)]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0]]
def s7d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 5:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zE 0 3 s7B s3B s3L (zN)
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,64,128,512] [1,4,16,32,256,1024,2048,4096,8192,16384,32768] s7C1 s7K1
  have l4:=lSF2 s7d4 0 [] (dH s7P 2 3 [225]) c (LN0 true s7T 3)
  exact lSr2 s7B l4

def s8T:=0xabc8abc8abc8abc8
def s8R:=[0,1,2,3]
def s8E:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:=[(21845,5,[1,2,3],false)]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,6,7,8,9,11,13,15],[0,1,2,4,5,10,12,14])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0]]
def s8d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 6:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zS 0 s8B s3B s3L (zN)
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,256,512,2048,8192,32768] [1,2,4,16,32,1024,4096,16384] s8C1 s8K1
  have l5:=lSF2 s8d5 0 [] (dH s8P 2 5 [61312]) c (LN0 true s8T 4)
  exact lSr2 s8B l5

def s9T:=0xaad8aad8aad8aad8
def s9R:=[0,1,2,3]
def s9E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:=[(61680,4,[3,1,0],true)]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0]]
def s9d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 5:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zS 4 s9B s5B s5L (zN)
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,64,128,512,2048,8192,32768] [1,2,4,32,256,1024,4096,16384] s9C1 s9K1
  have l4:=lSF2 s9d4 0 [] (dH s9P 2 3 [229]) c (LN0 true s9T 3)
  exact lSr2 s9B l4

def s10T:=0xaaaef4a4aaaef4a4
def s10R:=[0,1,2,3,4]
def s10E:=[(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(202116108,4,[3,0,4],true),(251662080,4,[0,4,1],false),(855651072,3,[0,2,4],false),(21845,3,[3,1,2],false),(1145324612,3,[4,2,3],true),(4027576335,6,[0,1,2,4],false),(52428,4,[0,3,2],true),(3422604288,4,[4,2,0],true),(255,4,[0,2,1],false),(983055,3,[4,1,0],false),(3435973836,7,[3,4,2,0],true),(1431655765,5,[1,3,2,4],false),(13369548,4,[2,4,0],true),(3435934515,6,[0,2,3,1],false),(2857740885,5,[0,4,1,2],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0)]),(0,[(1,1,0),(0,3,2)]),(1,[(3,0,2)]),(2,[]),(3,[]),(4,[]),(5,[(3,0,1),(1,4,2)]),(0,[(0,2,0)]),(1,[(2,2,1)]),(5,[(2,1,2)]),(6,[(1,0,1)]),(7,[(1,1,0)]),(1,[]),(1,[(1,1,2)]),(8,[(2,2,1)]),(9,[]),(6,[(2,2,1)]),(8,[(1,0,2)]),(10,[(1,3,2),(3,3,0)]),(10,[(1,3,2),(1,2,1)]),(8,[(3,0,2)]),(10,[(3,3,2),(3,3,0)]),(0,[]),(11,[(2,0,2)]),(0,[(3,1,0)]),(12,[]),(6,[(3,0,1)]),(10,[(1,3,0)]),(10,[(1,2,1),(3,3,4)]),(11,[(2,1,3)]),(13,[(3,0,2)]),(5,[(1,0,2)]),(8,[]),(1,[(1,2,0)]),(10,[(1,3,0),(1,2,1),(0,4,5)]),(10,[(3,3,0),(1,2,1),(3,4,5)]),(10,[(1,3,1),(1,2,1)]),(10,[(1,3,2),(1,4,1)]),(0,[(3,0,2)]),(14,[]),(10,[(1,2,1),(3,0,4),(1,5,3)]),(10,[(1,3,2)]),(10,[(2,3,2)]),(10,[(1,3,1)]),(10,[(3,3,1)]),(11,[]),(10,[(1,2,1)]),(10,[(1,3,2),(1,3,0)]),(10,[(1,3,2),(2,4,1)]),(13,[]),(10,[(2,3,2),(1,4,1)]),(10,[(2,0,3)]),(10,[(1,3,0),(0,4,1)]),(10,[(1,3,0),(2,4,1)]),(10,[(1,3,0),(1,3,1)]),(10,[(1,3,0),(1,2,1)]),(10,[(3,3,0),(1,3,1)]),(10,[(3,3,0),(1,2,1)]),(6,[]),(10,[(1,3,1),(3,2,4)]),(10,[(2,3,1),(1,4,2)]),(10,[(2,3,1),(2,0,1)]),(10,[(1,2,0)]),(10,[(1,2,0),(3,3,4)]),(10,[(1,2,0),(2,4,1)]),(10,[(1,2,1),(2,0,1)]),(10,[(1,2,1),(0,0,4)]),(10,[(1,2,1),(3,0,4)]),(10,[(2,3,0)]),(10,[(2,3,1)]),(10,[(1,0,1)]),(10,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[2,5,7,10,12,13,14,15,17,18,19,21,23,25,27,29,31],[0,1,3,4,6,8,9,11,16,20,22,24,26,28,30])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[12,2,4,0,3,14,5,32,25,45,22,11,18,15,7,10],[20,23,9,27,19,29,58,41,24,36,37,46,16,76,1,6],[8,28,43,72,42,78,150,74,75,83,84,87,89,92,112,113],[48,73,77,80,114,115,119,149,218,51,71,79,85,86,88,90],[91,94,96,101,103,104,105,110,111,118,133,144,33,224,225,81],[82,93,102,106,107,120,126,145,148,160,169,175,184,186,193,203],[213,219,221,223,232,244,44,108,116,117,127,130,137,138,139,142],[143,151,153,159,161,164,165,171,174,181,183,196,200,205,210,211],[217,220,222,226,245,53,17,95,97,21,98,99,109,121,125,128],[129,131,134,147,152,155,162,167,170,173,176,177,178,182,187,189],[190,191,194,195,198,209,212,215,216,228,231,233,234,236,237,243],[246,247,251,252,253,254,261,264,66,100,122,132,135,140,141,146],[154,156,157,158,163,166,168,172,179,180,185,188,192,197,201,202],[204,206,208,229,230,235,238,239,241,242,248,249,250,255,260,39],[308,57,69,123,136,30,199,207,214,227,240,256,257,259,265,266],[324,124,34,38,258,262,268,270,274,277,283,284,294,297,298,300],[302,303,304,307,52,310,311,314,315,318,334]]
def s10d2:=mD WD WP 4 9 [56355058387]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 107 96 [0xf1af0bbc530f0bfacb5b3fd1880b5fd189d10b63d1f05d2b5d10f2d53d1f2edeb504fd18ab63d1f1a4b5f84f1a1f853bff051f2d3bff1abcb63f052d4f2d3f16,0xfad0f243b80f2ddc3b8f050f2d30f22f2d53fae0bef16fae0f9b3fae0f4ef2d3ccf22dcb63f86f225b5fd18bfd18c013]
def s10x3:=t16 s10d3
def s10d4_0:=mD WD WP 330 92 [0xd101f9c53fccd104a0fd116f0bb5f10f05bef051f0bd2a0f0bf784acc0f0bbcab3cc0f0bacc0f0bf78accfaf0f0baf9d0f0b4a0f9cf0bbcada0be0f69f0b4a0f,0xd216beb30f0bf08af111f0b4a01f0bdea0f9cfd116f0bafccfd14001a0f0b4f24afd188014af1a1f0bb50f79bed10fd117b5d1fd18d01ad104fb0b63d10fd18e,0x4afd189d10153d1f051d2ad10d25b63d1cc0b5ced1cc053d104dcb63d10f48453d1f0504b63d1f111453d101dead1f2e45b63d1f11bed10f084adad10b5d10de,0x5ac9d10b5d1fd18f0453014fd18aad104f24ad1f1a14abfcc01fd1413daf8401f853f84bff1a153bff1a14f853bffd217fd117453bff10f054b63bff1a1d253f,0x16bff1a143bff051d2b63f16bff051d23bff111d253bf01f2daf16bff1a1d23fcdcc0153bfcc01f173bfcc01fce3]
def s10d4_1:=mD WD WP 343 99 [0xbf0f6a153bfccf11b5fd142cc0b5dabf0bcb63bff1a1bc53bf01facafcd045b63bffcf1453bf01f08f173bffd19014abffcfbebff2e1de53c9bff2e1abff111d,0xeac9bff111abffd191befd192bfbebff1a14b63bf01f6b53bf0f861afd218014a01fd219b504f24fd21aafd21b04f24af052d4d2b6302d4f2d53cc02d4fce30f,0x6a2d453f1bb804b63f1bd1befd18f0d4453d1fd14301ad101fd11baf1b021de3f2e2d4de53fd14302d4b63fd193024af1a2d4b5fd21c02143f1b021fd11b3f1b,0xf590143f1b024f243f11f9e14530f9e1deaf1af9e14ab804fb1b63f21b80de53ccf4f05b63f4f04dcaf4f0f48453f05f4f04b63f4f0de5a0fd21d2153f100f6a,0x2af16f59013fad0d2f2453f1602f243b80d2dcb63021f2ddc3b80f48d253b8f050d2b63f05021f2d30f22d25b63b80f2db5]
def s10d4_2:=mD WD WP 325 85 [0xb80f2d53fd21e01be02f2df9baf16fd144013fae0d2f9b53f1602f9b3fae0f4ed2b502f4ef2da0fd21f21f1730f6a21fce3ccf2215dc3b8cc0dcb630f6a21dc3,0xcc0f225b63b8fd2200153b80f6ab5b80f6a5b630f224dcab8f2ebeb8f11beb80deb5c9b80b50c84b5c9f2e21dc3fd11c045b63cefd11c0453f11fd11d1b5f090,0x21fac3fd194021f083fd221021530f22f484afd195b80f48af050f224b63b80fd196b5c9b8f050ab804fd197a0f22f084ada0f22b50f22de5ac90f22b5fd2220,0x14530f224f24ab804fb0b63b801f6b53b8f2e0deaf9fb8beb804f87b63b80f1a4ab80f6b5ab80f86b50fd1981453fd199b80b50f1a2bcb63021fd22353f6921f,0x87af590f691a021f87f173f5901afd19a01de53fd224214af2e21f6baf2ef8621afd2250bef11fd14514a]
def s10d4_3:=mD WD WP 37 73 [0xfd1451de53f1121f6baf11f8621afd18c01f6bafd18b021f6b30fd1984f2453fad0f6cb5]
def s10d4:=((s10d4_0++s10d4_1)++(s10d4_2++s10d4_3))
def s10x4:=t16 s10d4
def s10d5_0:=mD WD WP 354 73 [0xbf0145fd2263fd146bfcc0153fd146bf045b63d101f0b453d10b5fd19b01befd19cb9fd147b9bf01f9c9fd140bf01afccbf014a01f0bd4a0bef100f0bb501f0b,0xd2acc01f0b4acc01f0b901f0b45dc3f0501f0b4530f0b4bc9b30f0b4a01f0b45b63cb01f0b45301f9cb501f9cf0b9fd14001b501fd227f0b4afcc01b501f0bf0,0x8ada01f0babf0145fb03d10145f853d10fd19d1453d1bfcc019d1bf045b63ced1bf0453d10145fb03d101fd18e453d101d29d1cc014ad1cc019d10145dc3d1f0,0x501453d10145b63d10b5ced10453d1cb01b5d101f08adad101abf0145fd2283bf01fd116453bf0b5bf0fd229b5fd22abf01b5bf0145fd1413bf0149bf014fd22,0xb3f840145f853f84bfcc0153daf84bfb5bf01fd22c49fd22dbf01abf01f084f853dabf01a]
def s10d5_1:=mD WD WP 380 94 [0xbf01fd22e453fd147bfcc019bf01fd11749bf0b5fd22fbf0b5bf01fd230afd18dbf01abf0d445b63cebf0d4453bf0145f3d3f1bbf01453bf0145fb23bff10f05,0x1453bff10045b63bfcc1d253dabf0bebf014f4e3f16bf01453f16bf0143bff051d253bf01d25b63bf01f4ed23f16bf01d253f16bf01d23bf01f78453bfcc01bc,0x9b3bfcc019bfcc01f789bfccfaf019bfcc015b63cebfcc0153bf014dcb63bf01f48453bff05014b6301fd231453fd19e01b5bf01fd11eb5bff9d01abf04bc5b6,0x3dabf01bc53f5abf0149fd232befcdb9bf0f69bebf0145f173bf0149bf014f7a3b3bf045b63b3bf01f085301fd23349fd23401b5bf01f40afb3bf01abff2e145,0xb63bff1101453bff11145b63bff111453bf01f084b63dabf01abf01de59bf01de53c9bf015b63c9bf0153fd235014a]
def s10d5_2:=mD WD WP 367 67 [0xfd14201453bf0f6dbe014fd2369fd237014abf014f24abf0b5fd148bf04abf0f1a1b5bfbebf01f79b5f0521d4d29d10be02d4d25b63021d25f3d3f1b021d2530,0x2f78d449cc02f78d49ccfaf02acc0f69219b8cc01d49d1b9cc02d45b63cecc02d453cc0215f3d3f1bcc0215302d44dcb63f1b0214dc302145f3d302f48d4453f,0x502d44b63f1bf0502143b80d445b63b80145f3d3f1bb801453d10f0bd4ad10d445b63ced10d4453d101fd19fad1fd1a001ad101fb4ad10145f3d3f1bd101453,0xd1fd149bef1121d4af1b0214b63021d4de53f2e2d445b63f11b902fb4d449f1b02b502d4f08ada02d4a02d4de59c902d4afd11f21d4453f1bcb02143fd23801d,0x4453fd239b9f1b021afd143021d49021fb44f3d3f1b021a021d4fd11b53f1102149]
def s10d5_3:=mD WD WP 401 127 [0xf112145f3d3021fd11bafd1a1021a0fd1a21d4453f1bfd14902143f1b0fd1a21453f1b021f0843f1bda0219f5901d445302d44f2490214fd1a39fd19302149f1,0xa21d4a021fd23aa021fd23ba0f9e145b63da0f9e1453b801fd14a9b80145fb130214fb1b63f21b80459f21f1121453f21021de9fd23c02149f21f1abeccf4f01,0x9f4f0145dc3f05f4f01453f4f045b63cc0215fb230214fb2dc3f050214fb23021fd23d59f10cc025b63f10024dc9f1002f48453f10f05024b63f1002de59fd23,0xe01453f16cc0213f160214dc3f5901d25302d2f24af16021f0830f1a21d253f160f1a2143b801d25dc3021d2dcb63f16021d2dc3021f48d253b8f0501af05021,0xd2b63f16f05021d230f221d253b80d25b63f11021d253021f2d5b63021f2d53fd14401d2a02d2f9baf16021f4e3fd14401f4ed2302f4ed2f9b3f160f1a21d23]
def s10d5_4:=mD WD WP 362 73 [0xfd23ff16021d23cc0f221453cc0c819cc021f173fd240cc0153cc021fce3b8cc015dc3cc021dcb63fd241b8cc0153cc0f22ad1b8cc0b5fd1a4b9b8cc015b63b8,0xcc0aceb8cc0530f6a215b630f6a2153ccf110becc0f6db5cc0f7bafd14b014ab801fd0eab5b80b5fd14b01befd14b0b5b8fd14c01a0f22145dc3b8014dcb63b8,0x45ab804aceb8045dc3b8cb0149b8fd14d01453024bcdcb630c8145dc30214f17902145fd1a53b3024dcb63f112145dc3c9021af2e214dcb63f11b9021deac90,0x21af6d2145dc30f7bbefd1a1021a0fd24214a01fd243453fd11c01b50fd11d145b63ce0fd11d1453b801f6eafd11cb902f6e45b63ce02f6e453021f6ef0843da,0x21f6e9b801fd1a653f09b8045b63f09ceb80453f09b801f0843f09dab8019f09da021bc3]
def s10d5_5:=mD WD WP 366 100 [0xf09f5a02143fd194021453f090c8b5f090214f173f09b3021f083f09f1121453f09c90219f09f6d2149f090f7bb5b801f48ab80b5fd195021f48af050f22149b,0x8f05014b63b8f050a0fd19621b5c9f050219b801fd24453b80145fd1973fd1a7b8045b630f22b50f221f08453da0f221ab80145fb03d1b8045b63b80fd245145,0x3b80fd246b5b80fd247b5b801fd2489b8f11014ab801de5b63b801de53b8f2e045b63b8045b6f3d3f9fb8045b63b8f11beb80f0849dab80b5b80de5ac9b80b5b,0x80fd11f1453fad0b5b8014f87ab804f249b80f1a14afd19e01fd11ea02145fd2493f9d0245b63da02bc90f1a21bc53021fac90fd24a214afcd0f69b5fd24b02b,0x50f69245b630f6921f08530c845b63fcf021453021f08f173fd1900214a0214f17fd1a53fd24c0214f173fcfb9b3021f8753]
def s10d5_6:=mD WD WP 148 107 [0xf59b30153fd19a0145b63f2e2145f3d3f2e021de53c9f2e0219021de5f3d3c9021a0fd145145b63f9ff1121453f9f021de9f9fc90219f11021de9c9f110219fd,0x191b9fd192b90214f87b630f1a2149021f6b59021f6b530f86215b630f862153fd1420f6d14a024f24fd1a39fad04f249fd1990214a]
def s10d5:=((s10d5_0++(s10d5_1++s10d5_2))++((s10d5_3++s10d5_4)++(s10d5_5++s10d5_6)))
def s10x5:=t16 s10d5
def s10d6_0:=mD WD WP 336 5 [0xfd146bf01453bf01f0bab9d1bf01b5d1bebf0f98befd19bbf0b5bf014fd24d9f84bf0149bf0fd0feb5fd19cbf0b5bf0145f853fd147bf01453bf0fd19db5bf01,0xd4abff1001abf014d29bf01abfcc014abfcc019bf0145dc3bff0501453bf0bab5bf014bc9b3bf0149c5b9bf0f0db5bf0145b63cebf01453cbb9bf01f08abf014,0x5b43dabf01453c6b9fcbbe021fd1a8af88021a02145fd1a9302149fd24e02143021d4d253cc021d449cc021d4b0021d445dc3f05021d4453b80b5d1b9021d445,0xb6302b5ce02d4453cb021b5021fd19fafd1a0021a021fb4a021d445f3d3021af1b021d4453f1b0219fd149021d4a021d4f089da021d490f9e19021fd14ea021f,857258]
def s10d6_1:=mD WD WP 395 57 [0x2145fb13f21b801453f2102145b63daf21021453f4f0a02145fb23f10cc02153f1002145dc3f10f05021453f100245b63fd1aa01453021fd1abb5b8f1301acc,0x21d29ccbe0214d25dc3021f08d253da021a0214f4e3f16021453f1602143021d25dc3f05021d253b80b5021d25b63cb021d253021f4ea021f4ed23f16021d25,0x3f16021d230fd24f145302145fd1ac3021f78453b8cc01acc021bc9b3cc0219cc021f789ccfaf0219cc0215dc3b8cc0153cc0215b63cecc02153fd2500149021,0xfd0eab502b5fd25102b5021f5bafd14c021ab8f7c014ab80145dc30214bcab30214902145dcb6302149ce02145dc3cb0214b002145dcf3d3fd25202145dc3fd1,0x4d02145302145dcfd25330fd11d1453021f6eb5021fd2549021fd1a6a]
def s10d6_2:=mD WD WP 334 111 [0xf09b801453f090214bc9f09b30214b0f0902145b63f09ce021453f09021f0843f09da0219021f48453b8f0501af050214b63fd1a7b8014530f22b5d1b80befb5,0xb9fd255b9fd1a4b9b80145b63b80b5ceb80453b8cb01b5b801f08adab801a021fd11eaf2501af9d02be024bc5b63da021bc53f5a021490f69be0c8b502145f17,0x3021490214f7a3b30245b63b3021f0853021fd1ad49f5001a021f40afb3021af2e02145b6302145b6f3d3f9f02145b63f11b9f11021453021f084b63da021a02,0x1de59021de53c90215b63c9021530f6d214a0f7bb50fd11f2be0214f879f5901490214f24a02b5fd148024a0f1a21b5021f79a0fd1ae21a]
def s10d6:=(s10d6_0++(s10d6_1++s10d6_2))
def s10x6:=t16 s10d6
def s10d7:=mD WD WP 131 51 [0xbf01453f0f02be021d4af21021af10b9f13b90214d29021af2a0214accb9cc0219f7c0214a02145dc3f09021453f05b9b80b502babe0214bc9b302149c5b902f,0xdb502145b63ce021453cbb9021f08a02145b43da021453c6b9]
def s10x7:=t16 s10d7
def s10d8:=mD WD WP 6 6 [136275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 9:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 2 s10B s0B s0L (zS 8 s10B s1B s1L (zS 8 s10B s2B s2L (zS 0 s10B s2B s2L (zS 2 s10B s2B s2L (zE 2 3 s10B s4B s4L (zS 2 s10B s5B s5L (zS 10 s10B s5B s5L (zS 0 s10B s1B s1L (zS 0 s10B s2B s2L (zS 2 s10B s6B s6L (zS 0 s10B s7B s7L (zS 2 s10B s5B s5L (zE 1 4 s10B s8B s8L (zE 0 3 s10B s9B s9L (zN)))))))))))))))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 72 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,32,128,1024,4096,8192,16384,32768,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,8,16,64,256,512,2048,65536,1048576,4194304,16777216,67108864,268435456,1073741824] s10C1 s10K1
  have l2:=lSF2 s10d2 0 [] (dH s10P 0 0 []) c (LN0 true s10T 1)
  have n2:1=s10d2.length:=by decide +kernel
  have l3:=lSF2 s10d3 1 s10x2 (dH s10P 4 7 [63496899]) c l2 n2
  have n3:23=s10d3.length:=by decide +kernel
  have l4_0:=lSF2 s10d4_0 23 s10x3 (dH s10P 37 69 [0x11c8d611d6cc41ccc8cd3cdc2c2d7c2caf00d8ca3f00d8f142f14f1462c2f15d7f152]) c l3 n3
  have l4_1:=lSF2 s10d4_1 23 s10x3 (dH s10P 37 73 [0xcec8ced64c4cad8cec2cfcfd7ca3d8b324c54b7f0122b4f01f02f02b7c2d0f15cfd0f03c3]) c l3 n3
  have l4_2:=lSF2 s10d4_2 23 s10x3 (dH s10P 57 107 [0xf03d7b0d1c3c3f02d00c3d1d1c324c54d1f0422c3b022b4f04fd00df04f05f05c3c3d2e1b353f16ca0b3b335d8550f16ceb24c14b34]) c l3 n3
  have l4_3:=lSF2 s10d4_3 23 s10x3 (dH s10P 3 9 [65698557702]) c l3 n3
  have l4:=(LNa (LNa l4_0 l4_1) (LNa l4_2 l4_3))
  have n4:199=s10d4.length:=by decide +kernel
  have l5_0:=lSF2 s10d5_0 199 s10x4 (dH s10P 317 116 [0xb1b1b9b93c81461e146646d6cc1146e0c86166b541161e03311641d61e03116116614661e06161e066cd616131616c2141161e0d711caf0011d8f14616e1b16c,0xdb4c21ca1f15ce1cc1e1cff0111f021e2f00c41d016f03b9d11cc1cec416e3f04c4c861161e16116131146f05d6f05d21d06f16f066f4c1cf16f0711f4df4e6a,0x2663f4f61f071f501f7e3341b11b6f0811f171e1bdf4e6611f09f0af0bf181f08f19b6f2c1f511aaf4ff506f07f17f09f0bf19f0cf0dd3d4d9da1e0f2d1b9331,0xf0ab9f2e4f0e1d3dbb6d42b4cc41464f4bcc1e04b5b544b5331e0b5b424b01e0f1a421124121121122f52b1f1a2b0f7f82f5241b51164fa81f52]) c l4 n4
  have l5_1:=lSF2 s10d5_1 199 s10x4 (dH s10P 364 65 [0x41fd01a6f07123626f072e0fb62e2b51133124211241211b52b822626f4db9261c6b5161c6b51b4cdc6f53b9f532131e04212211f1b2242112412112112b51b5,0x2f2fb5124b011411ba1163c2f08622f1b22f5422f55f17f542f30f5614211242e0121e021f1b2baf552f80ba214b01141ba1e0d72ca6f0ff572f00d86f0ff14f,0x812f09b5fa92f316f32f0af0b21f18c6b51f19f53f54231161e161331e0b531b51f1521f332f82f83cff3331e041163341e1f0ff34131f01122f35f101133114,0x11f57f1cf8411f101331e0221f342c4f83f10d04c4311211331e0221331e022112331e1f0cc6f58f1db51f30f31f0d2dccb63f03f2cf36f59d3211f371d4baf3,0x3d9f58dc1b3b3d1f51b5b5f85b5b5c4b5daf1dcbf5a1e04b01131e06161611611]) c l4 n4
  have l5_2:=lSF2 s10d5_2 199 s10x4 (dH s10P 200 101 [0x331e0f3231122326f8642f874e12b5442d2f0e64b5c4b5b42f88f3822b5c4221e13312f1bb5b51136f06dbb5f7ffa8b5f1b2b5f2ff82b5f37b522f4c3f08f1e3,0x63f1ef172f39813348382f5bbd36f0fbd6b1bd66f892f092f0a506faa2f0b223b71f183f1ef192ab9f3a5b71343f3aa1af3bb6f8a3b0faab611f5cf2cf8b1b41,0xf3bf183f2c3f3af1fb3f515f1ff0cf5df0df3cf3bd3f8c2f5ed4b05f5dd95dac133131343b4f5cf3cf3d53f208f8b5f2051c6]) c l4 n4
  have l5_3:=lSF2 s10d5_3 199 s10x4 (dH s10P 341 76 [0x31f20b7631f3d3f5ff601b44542f5fb4f0eb7b02f6034b71343f8c3dbf5e513422f61b9f8d1f8e2b6b6663050f3e3f3e3b9b905f3e55f62f61b3f8dfd01fb7f6,0x231f8e513f4eb160f3f0f21f8f3f22ab9330f3ff21f2200f630335f9031f3ff64f213f8ff22f53f6331411551ba275114400baba003224c5424b34e12f652e0b,0xb4f66b7c422b02f91112e1b404242f6502f9122f1b512f2f712f232f23f67332f68b71f08f683f40f54f1ef40f922f5513e0f4ef113e0f11f693f11f11f69f1,0x73e150f23f400e0fabf41003351f30fab1c3fb7f56f39085f67f9200fb70f41fb7f93f94b0c3c30c324c54e024c54e12f242e0b022b4f95f94b022b02f422122,0xc3c3112e1b404242f2402f422e04c54422422c5424f242e2b022b4f962b0f4211facb02f8072]) c l4 n4
  have l5_4:=lSF2 s10d5_4 199 s10x4 (dH s10P 258 55 [0x22f1113bdf0f60501344b7c4b2f97bdf5700bdf0fbd600135013b2bd00b2f6abdf81f5b0e0f43f44f6bf44288f113b1bdbdb6f43b66b1f25bd6bdfad5fd01a5f,0x6c0f25f09bd565005e0f6df4450e0bd05bdf0a135f6d01fd023fa9f89f64f6b7f6ab2fd023f6c51f3136f3213bdf3260314645e0634b6b63653b65b65035563b,0x6b666b65b65e2b6b6663055f43f45335f45f0b33f23f4455ddf2655f46f2703bebeb2f47b2131f4723ddf28f26f46b3f28f27136631664e16631464b6f12f132,0xf48f12b5464f133463f123f13b6b6663055af1205be3f13151e0fae]) c l4 n4
  have l5_5:=lSF2 s10d5_5 199 s10x4 (dH s10P 394 45 [0x13423f6e3415341b23f6efaef48f981b0413415b71f99f1833f6855f6f03b7f6ff993b6f293e0f29f195be5e0f70f4055f71f707f71b64463055f9abf3b905f9,0xa5bf5b9af69f25f45f2933f72f73f9bf9c3e0faff9d3f72f734f9e63f9e565ae0b143534354315b344b34e055b3f2c551b31b3f51b3e0b7b3f62f745b7b35b3a,0x5f0c0505ddf2a50f3ab9f1205f3ef49f0d5053f26f72d335a53b3b3f7550550115033f7655030f73d4500550f9bd955b3e1f9f5f465f2af495b300b3b3fa00e1,0x5f9cdafb8fb8b0fb8f27f7111fa144c54e05b345c545345f7531f9df0eb3b33b4b7305b7b30503db53f7731f7633b5121b0b2f78b2b2b03b0b0f33b0b2b0b0b2,0x2f82b2b21f78b3f83f79b2c1faeb3e0b2b2b3b3c1b3e01133f011f0f342b0f342f7af79fa2b7b0f34b05f475b0b05b03313f35b3f10fb0b2b3b34b34b2fb1b3b,0x2b7b3c41134731b2f1cb21341b2b21f84f7af79fb04c3]) c l4 n4
  have l5_6:=lSF2 s10d5_6 199 s10x4 (dH s10P 133 23 [0x44c14b34fa244b34c1fb144c1b35fb94fb2b3fb9505b3f58f5dfa3f2a71f7bb04c11f1df28fbaf1ffa42fd107f12f7c4fb2fd107b3f7cfa4f49fbab0451dcfb3,0x15fb4cb1fb3f365fb4f59b22f7531f37f5eb2f76f787fa3fb3f9f018f855e18f748fd10b7fbbf7bfb475fa011fd028f5a00331b4f38b7b02f60fd10df38fbcb7,0xb4b4f665b7b75e0c53b7f77]) c l4 n4
  have l5:=(LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa (LNa l5_3 l5_4) (LNa l5_5 l5_6)))
  have n5:409=s10d5.length:=by decide +kernel
  have l6_0:=lSF2 s10d6_0 409 s10x5 (dH s10P 1792 41 [0x14bc1bcbc1e4c8123341e1d6cc166414cdc21e0d7116ca6f006e01626e04e16b5d8161f14626f1521cecf61f0116b166b861f021d0f036d16f04cdbcc211f051,0xd211f161f06f4cf0711f4d6f4f6f506f7e1f081e04aa4641144f17424b114cdc24141144f094f0a4f0bf18f19ae0cdc2c941144f2c4f511bcb61b61f0c1f0dd3,0xb6d4b6d91e2daf2d1f2ef0edb1f1a13361c91141162161161e4f52121e14b8b814f7ffa8441fb64e0b5424f4bd7441144b5b544b5461141e041641621161e321,0xf531141881e5f1bf2f112f544b01e141f5541f301e0f5646116441412416461461442464e12c71f804141144242ca4424e026e0f096f554242e06e12626161f0,0xff57f81b51614e2f2bf2b1fa9414114464bef004e324f3162626f0a4242e612f32f33221f82221f8312b5f34442b5b1b16cecfbc616b1b14bcbc62121e09922f,0x35f10b511b52f1cf842161b841bc13361f011e0bc1e4f58121121199f1ddc14b0114114411421191cbb51b5b51e721f36112f5911f37f8516b8b816f024f0c14,0x1144642192199cb292e0f5a1e2f86122f871f88f3814616b1f4bd0f0db56f3061e0f1eb512e0b5b52291cb21b5f39f5bb52b5b52b56f3066b1b1d66f03f0bd36,0x26f3129cbb8b5f89b5f3a2b5b5229292e2f3bf8a2be2d1d4624642e6f5c21f1c1221b51224642b42f04d962e01f8b21211b52e0f1d2b5f5a2e3f1f233161f5d4,0x1f3c1e0b511f8c211b51e2b5121e1b514b041f051141141f39211f5e1e3f3d1e1f2021f5f1e04f60114f611f8d121e3f8ef3e112f623341d211411f5b1e1f3f1,0xf211416121b51e221b51af4b1e0b51e2b533161f8f41f221e1221121e2f631e0f90121211b9b9ccf16f18daf2d4646f35dcf86f3bf5cf1f2f649f1c2f65f66f9,0x1f3df3f1212e0f23f67b5f68f401b51f92f691e16fab114f411f93121e4c03311f191f2ef1011f8a1e2246242e2c0211b511b42f06f0e2e112122b5b42f7edb4,0x62f9442f242f572e61f952f4212f962b5f21f2322b51e02214b0114141141b5211b51e421e1b5146642b5facf97b5b5291f6ab5122118f4bf08f1ab5f56f81b5,0xf36b5b5baf20b5f67b52112141412121e42421e021e2243b14b83e003034313434330232101092e131313032210143a349302321010b12e13303034313434331,0x31303221012100b1103313113210123a36930232e133030323a33032ec0023a3434330323032210121013323a3693092302101092e1330303031323a33131303,0x221012e233b43023211023a369302321010733030303133131992323e0b109f430043fd02fb84f44f0c32200f6b001302f25fad200f6c031b700b1f0d500500f,0x6df45005ddb192020e0b1f26b16b1e0f46d3622f27f472f28f122bed4f132e0f482bf32f6e03bf20f43b4d9f982f993aabc3b1043b1b14bcbc303b63e00f260b,0x6f6f0011b75f29f705ae0f71cecfb1e0b61b61e0f44f46b6b6f9af72f7311f9bf9cfaff9df9e09f74b9f6fb9da007f2a7bf22f490b9f3500f6bf27f13f982f75,0x2f76b9e0f9af2db0b0f9f2fa0297722fa1f77f78f79002200220b9af10330f47ae0f72f2e1122f7a9b92bf29b4f0e2fa2b1fb08f7310b71f6c18f9bb70b1fb1b,0x4f9c90f9fd50fb2fa32f74bffaf2fa3f7b2fba0bff1cf25f28c6f7cbff294343225fb381b71fb40d5f7bb1fd10b022d5f9dfa0f7bfbb20324d53b13fd10d4fd0,0x3139235115f7bbfd5f84fadf12f48f99d5f70d5d5f2afa2fbcfd10ff7af6ebfb4f9e2fbbb4dbb1fd110fd1110fa12fbdfd1132502fbcfd11495fbeb7fd1168f1,0xaf77055fd10f16b124b819212191992e116c94bc1411446421e2fd1171221fd1181439349302321030b12e133030343134343313130322010012682692920200,0x25b12e1068bdfd1196568626820b2b7b727022552]) c l5 n5
  have l6_1:=lSF2 s10d6_1 409 s10x5 (dH s10P 2042 119 [0x2e732fd032fd11a4343fbf23bf322151224a3a3b64bc33b60b70101b60fd1195fd11ab653aab63663b6030b600fc00b9fd117b907fbf72bf272fd11dfc0fd11e,0x2fd11f52fd12028fd118055ba43a4bc3e0030343134343300301010fd121b6fd122b6fd123313130fd12430e0101af580fd125fc1fd1272bf2c6004343e1032,0xe0fd128810100330b2050b1006b160f4efd1212e0fd1250213b20f4e92020e0fc20befd122fc123bf32fc3323c632b4fd123fd1272fd12b3f1dfc40b90e0afd,0x124b0b03232e0adc0fc2fc3fc42200fd12d03316b14b821684fc514114464219212191582e11e27122151892e00130b20043b2b14b2fc53220b770013b727b22,0x435a45fc53b6b6661130b7350de5e101155043343003278248b08b094cb100157750086060e227007fc624b0b0410010b105e11b0040141144b04b01e2010e01,0x1721812fc721512e4022b40432b842fd1313302fd1323202b3b30220112202fc82fa5824334300322118f3650baba0080e327024b4fc924f5910212101072e,0x11b4040141144b47472101101107102210071285243343003001012211f4af3707bafc7ba700704b04b000101002fc81012bafd1357ba4b0b04100101010fc84,0xb0f4ab04f85100101010fc61b004014f4a11041101102e072e3fd036fca4343fcb23f25322fd13821812e143343fd13923211fa52e2b4f5af432252e1b4fccfc,0xd22fd13c43fd13d4f0c33b804313434330030de0b6fcab6fcc30131030fce30e11001fd037f86f6b070fcbfcd2f252fd13f00fd0370fce4343b0b03232e00e0f,0xd140fd14110100332e14334202110332e0022b403232202e402e1b40432b842fd14234b442302fd1433202001012201e0202fb514b4fc924f8710212e10701b4,0x4014b4fc94fd1452411410fd1461021011010fb502fa582433430032211f4af8870bafd138bafd13c00f4a04b04b000101002fb5112bafd147fd148ba4b0b04,0x10010fb504b0f4ab04f3810010fc601b004014f4a110411011046b124b8102121010fa42e1160401411446421e201221012e7004343023032112101e08f1ef6c,0x31200b2808004343b7b700b7b770b2081b73227b220b24343fd149f0db1050051130b73505e2010010e15050501133b207b28f39202b200b2606007020b220b,0x22dd02006b160bdfd14a00207fd14b00271344b7c4b2c1bdf5b0070e05050e07b28f89f6db2202b28b28b2e0686557b227b22b2013b2bd0050b272dd02006b16,0xbdfd14c00207fd14d0027bdf3af450bd08007072722052e6fd038fcf26faa2fd14f22f2802e05bdfd1505b6bdfd151fd152d3b6b1e05bdfd15350e1b2505e10,0xf26b605fcfb650fd154fd1550fd15650077b2b2578757fd157fd158fa6f3bf27fc2fd14f72f282fd159fa6e0fd154fd155fa66faa60202e00e0b2052fd15a020,0x6b160bdfd15b220713b20bdf8af470e0bd0fd156200246b14b8246bb4fd15c64e264229292494572e154452772245499292920239797bb6bbe0fd15dfd15e64,0x3bbb14fd15ffd15c32257752772511b72032772692692929279257229227bb6bbbbfd1606567626b425775277227557230323303303131303223a3692101072e,0x1031323b432101469249102121010b12e1160401411446421e20122010012805b1256685b25b22552268269292b22e1b2688fd161626b4227b22435a45fd15c3,0xb6b6665b635fd15dfd15e55305510155fd16155b65b65e4fd162d4bebe4343fcafcfb65b65e0fd163fd164fd165fd166fd1673f293fd1685151b6b6fd1691b22,0x1b21befd16afd16b23fd16c32fd16db2172fd16efd1642e17fd16f2bf23bef5cf13fc3fcbfd14f772fd1702fd171bee0fd163fd165fd169fd16d3232e0b2b2fd,0x172fd17320023fd1742befd175be3bf32fd16632e1be2e5bbfd1673325fd16e227fd176f483fd174befd177fc1bf32e1343342bf21152e032e3fd03bfd168225,0x21fc7546b124b829292494b592e146fd1784fd17964e2642b544b52fd17afd17b224b54992e00239e1fd03cfd17c43fd03cb14fd17dfd179322fd17efd17f511,0xb73bfd52fd180fd181469249102121010b12e1160401411446421e2012201001268269292b228025b12e1b2688fd1826568626825b2b2527b222552]) c l5 n5
  have l6_2:=lSF2 s10d6_2 409 s10x5 (dH s10P 2123 8 [0x4b63a3b64fd179553fd17cb635b6101b65fd182b6c7b6b666b6b65b6b65fd183fd184fd185fd186b041b2211b2fd1872fd1883fd18923341b26fd18afd18b2fd,0x18cb9fd17afd17e007be3bf202fd18dfd1837fd18e3d5233fd17bfd17f31b2fd18f26fd190fd1842e1fd1802e11012e4bbfd1852e17fd18c2baba001ba55baba,0xfd181baba11ba7bae022bae1fd03dfd1867fd03dfd1877bbf8bf6efd12b3bf2c6fd1397bbe0fd191fd19243432277227581fd19310b720324343fd194d9b4b45,0xc735fd191fd19255305115e0fcc5e0b65fd1955fd196557be2323b2b27fd197bbf1ff98fc4fcd722bbe0fd195fd19677227fd19844bc334abc4410144fd1994f,0xd19a453a43464b6fd19baabca3ae13b6f11fd13db6fd149fd151b6fd162b6fd19433b13a3a3a3a3a33a3a3afd19c3aafd19df11fd19ef1144334ac941144fd19,0xf4543aa3a4b141144a4a4fd152fd1a0a114fd1a14b640fd03e334545a4403113453350454e0fd1a24b64ac0411433a44b4354345e04e0fd1a34b64abb4410144,0xfd1a433a44b94e03354fd153c0aadab903343430f6ffc000fd154fd163fd195b6f29b6fd1a50e1303005050e0fd1a6fd1a71b710033fd19bafd19cfd1a0f2da5,0x55aac05a5b9b1c0aa50fce05fd1555fd164fd165fd1835fd196fd1a8fd1a9fd1aafd1ab5fd1ac05fd1ad05fd1ae050fd1af0e030a3030313100c0a3aaf2e30,0x31353a301010fd1565fd166fd184501014343af0eb4b4335fd1b05b650c0b71103305fd16753530e0fd19ddbb4b4435a45fd1b13b3b35fd1b2b65055fd185305,0xfd1b3300b7b3b305fd1ac00501e005143345fd1b45b630b735011fd19ef1a8050055fd1860e05fd1ad005110af8c3e100808550043ab14fd1b5f3c3a030320e1,0x1018b727728043a4f3c3e003034313434330030101085775313130300101e0433430b73b20b110322fd1b6b22fd03ff5e0e0101b20e1fd1b700b2b0f3db07b0f,0xd1b7fd1697b0e47fd1b8b07b7b0b02b02b078b7211fd1b9b20353b20fd1ba118f200b27fd18700b20e17fd1b80021122fd1bbb22433430b73013211fd040f5f0,0xb27fd1880e11133af8d330101dd4a3b13fd1bc4f6130232011dd0b12fd16cfd1bd200a00b7fd1be0fd1bf043a34f61300301010fd14a5fd16afd18a533030343,0x134343313130fd1c030e0101af8e077fd16bfd18b72fd16c2fd1c100a0434343430b7303030320c1fd1c2101002c1101003343a34f3e300301010fd14bfd1c3f,0xd1c4fd1c5fd1c63303034a3103434331031b730300fd1c2101043a34f6230232101072e13303034313434331313073022101fd1beb0e2fd1c0b0b02b0b027b05,0xb0f3fb07fd16d7b0e0c1b0b0b77b7c4b033fd1bfb3e3b2fd1bab3c1fd1c2b3e0f21fd1c7b2c1fd18cb3b34b34b2fd1c8b3b2b7b3c4b3c1b3b311223e12e10043,0x2b142f223303202e21012082e143a4f223e003034313434330232101072e13131307302210143a34f6330232101072e133030343134343313130730221012100,0x8103313113210123a3af9030232e133030323b43300320b9fd1c9700707c6f64f75fd170fd1ca2fd1a8fd1cbfd1ccfd1caf7cfd1a92fd1cdfd1ce70f2a2b9fd1,0xcffd17e07fbfbf2fd1d0fd1aafd1d1fd1d20270732f66f76fd171f7cfd1d0fd1abfd1d3fd1d4f7cbf43343723fd1d5581fd1d61052032c6c6f65c6f91f74fd11,0xdfd13ffd159fd16efd18dc6fd1a5bbf23fa10fd1d7b20b22200bb0fd1acb2b23b2300b3b0b3b022b2011b21100fd1d8b23b203b20310e0fd041f67f7700b2bab,0xa00fd0410fd1adb200b0fd1b8b0005b2110f7df68f78fd12dfd1d97fd1727fd1cbfd1cdfd1d1fd1d3f7de0fd1a6fd1ae77f7db3f7db377b35b35e0b2b30e0b3b,0x38b38b38f40b3f49fd11eb358fd1da8585775b3b38b3fd1a7b35b38e0b35b38b3b3b28b3b7b7b37b35e0b30fd1db0b0b00e078fd043f92f790fd173fd198fd1c,0xcfd1cefd1d2fd1d400fd0430fd1af4b04b0101c10c11e00fd1dc10014141e2001004b0fd043b04f691001c1fd16ffd18ec11b004014b04b0101033af93330101,0xfd15afd174fd18f4a3b13fd1dd4f41302301102bfd520e143a34f41300301010fd15b5fd175fd1905330303431343433131303001012e1f7a2e243343bf23211,0x52e03bbfd1b02e4582e38fd1b2432b142f2438fd1c73fbd32fd1d7221205212e102e014b484f2424b484fd1b1c54e2b4422fd1102c524fd1314582e1c5844fd1,0xc8c527c522475848f952fd111200b22fbd2b20b40880fd1b3b443b2b14b2fd1b13b308b0b3b7e02e07020b281b73b30b220312b4828f422b0fd1322582fd1de2,0xb22e1b0b4b0b4b2b488fd1dfb42b4b4258b0b7e02b0758227023032330330313130032023a3af962101082e1031323b4321015588fac8f97fd114fd1205fa585,0x8ba7ba743343fbefd1e035fa510122ba21fd1350028fd1b488fd1b98fd1d87228f6a2fbe2b20b2004343b7b70b77001323102112e01012e043343023221120b1,772858146]) c l5 n5
  have l6:=(LNa l6_0 (LNa l6_1 l6_2))
  have n6:189=s10d6.length:=by decide +kernel
  have l7:=lSF2 s10d7 189 s10x6 (dH s10P 2180 78 [0xb8e0c8d6cccdc2d7caf00d8f14f15cecff019f029d09f03d19f04f059d29f16f06f4cf07f4df4ff50f7ef08f17f09f0af0b20c93030b1b83030af1830030100f,0x1930100f2c3020f51f0c30207f0d23a36909020302101092e1330303031323a3313130322101bcb1bcb1bcf02090990e290d30d4d99da9f2d0b1bcaf2e0bcbcb,0x1b1bcb8bcbcf0ec2b1b1bc00b1bcb1bcb19c990e2dbf1a0f52f7ffa880e1fb68f537f1bf2ff54f55f307f560f8002002c96c9b1b82b169c9f0f99bc28090f572,0x998f81272fa9292726c926920990902092992e106c9af316c960626c920e12f320220f33200bc3030b1b83030af8230030103010300f833007a3a3ad030e190,0x1010f349f359f103303030313a3a3313130f1c30e01012002868b1b82b1688f8420b2f582800588de28272827268269292009020582e10688f1d6560626820e,0x1270220524b0b8b04f031001090100dc0cb0807f36971b004014b810104b84b810104b14b04b01010101010101010101010e0f59100f3710e07f8510e0f5af86,0x10b8e2d10d390dcdecb9f879f880b8e0f380b800b8e20e2f1e0f39f5bf890f3af3b02081040b1b81040fd044f8a10101010100b8102f5c102746924910212010,0xfa402e1160401411446421e201221010e058b1b15b18800b2f8b5800588585758578b18b18f040d490580dc0cb0fa4057750b188f1f0580b1085b15b185080f,0x5d0f3c08070558075807dccbb88b1b188f8c8f5e87879b1deb1def059d99f347f3d97deb1dedef20b17b1deb17f5ff6072792767b1b82b167bbf612077f8df8e,0x27e00f3e28570f6220578f3f27726926929292792572972727bb6bbbbf216567626b42577527722755722bec72c7d22da2f352f36f8727f3d2972927277c7bec,0x7c7f8fbe7bec772bec722c7beb1c7c72b17f22f6372f90f64f652f6620f91f2ff2302f67277228f68078202992772969b1b82b169fa7f40209f92299028990f6,0x920798fab29c726926929292992792729297fa76fa7fa7f41676fa7626bb27f93f9472f24f9522f4277f96227c727b4b12b1b4f2b207fac2770285020582772b,0x4f2b2f2bf162f2d2f1027f882572727297f2bb4f2bf2bf97b45b47b42b4b42577527f6a7272552f43af44f6bc2aab8b8f2500afadaf6ca0f2ef310f1d0f380f1,0xff20f21f8ff41f970e2f6df450ddf26f460f270a3a3af06300f47093030030101085775303b10b83a0f28303303030a310353a33001003007300710030103030,0x810104b0fd03eb04f4c100101010f5d0910100f127f22f9371b0040141144fd03e10104b14b04b0100101010010f1310010e0100f48107100fae10300f6e300,0x93030b1b83030af9830010030e0f99f6f30e07f2943a34f07300301010f3c7f63f9473303034a3103434330101b7b730f7030e0f711010b7810b7810b7810b7b,0x110100100b7810b78108a8a8f4d1001010108577510e1101105a8510101b7b7101001008123a3af4f302f9a293030232101072e1303b10b83a0f723033030303,0x1323b4330030100f7330100f9b207313100730202101c0b9c0b9c0f500dbf1af320f1c70f1e07f5f7f90f64f247f6af9c9faff2ff9d9f9ef740c0b9c0ac0f6df,0x450700b97b9c0b9c0c0b9b1c0c0b9b100f130f700e07007e3f2a07f49078f75f76007800f9ffa00e0300fa130093030b1b83030af7730030103010e0c0a3a3af,0x7e30f5203001010f607f65f95730303a0dd30313a3a331030130e270101272f78272927b4b12b1b4bb77c0280020582002b4bb2bbf082f7f2020f3925722f662,0x270b4bbaf26b45b40b42b4b420e120770072705722b4828f172f5620282f79292820f592582722f4220b488f46b428b4b18b8b488f7a2b15b40b42b4b4220b2f,0xa28fb0008fb1280800f71027f2a02758820e1758204b0fd046b04f0910010101075775071010071b004014711044b04b04710104b1110110101010101010e070,0x1010e080588fb95889588b15b18800b2fb258005880e08e2f0a0f80f33050f3705857e0f96508e0f270580085588500f4800807f49057580e17102fa3102910,0x4b1104bb101010101002084b4bb24f0b10212101072e11b4040141144b44210110110122010e07]) c l6 n6
  have n7:28=s10d7.length:=by decide +kernel
  have l8:=lSF2 s10d8 28 s10x7 (dH s10P 46 107 [0xdfb8dfb8dfc8d6cccdc2d7caf00d8f14f15cecff01f02dfb8dfdfd0b8dfb8dfb8dfb8dfb8f03d1f04f05d2f16f06f4cf07f4df4ff50]) c l7 n7
  exact lSr2 s10B l8

def s11T:=0x98b098b098b098b0
def s11R:=[0,1,2,3]
def s11E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(65280,4,[0,1,2],false),(61680,4,[3,1,0],true),(43690,3,[1,2,3],false)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,2,0)]),(2,[]),(1,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,1,2,4,3,5,6]]
def s11d3:=mD WD WP 10 18 [0xf07f13213f89f13023]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 13 20 [0xf0702143f34b9f130213]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 6:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 8 s11B s1B s1L (zS 4 s11B s0B s0L (zS 1 s11B s2B s2L (zN)))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [16,32,128,2048,4096,32768] [1,2,4,8,64,256,512,1024,8192,16384] s11C1 s11K1
  have l3:=lSF2 s11d3 0 [] (dH s11P 0 0 []) c (LN0 true s11T 2)
  have n3:2=s11d3.length:=by decide +kernel
  have l4:=lSF2 s11d4 2 s11x3 (dH s11P 9 9 [12886290961]) c l3 n3
  have n4:3=s11d4.length:=by decide +kernel
  have l5:=lSF2 s11d5 3 s11x4 (dH s11P 18 20 [0x32524112060e141140e5]) c l4 n4
  exact lSr2 s11B l5

def s12T:=0x8282828282828282
def s12R:=[0,1,2]
def s12E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 14 [0xf21f073f34f0f3]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 12 22 [0xf07013f34b9f0f023f21b9]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 4:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s12C1 s12K1
  have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
  have n1:2=s12d1.length:=by decide +kernel
  have l2:=lSF2 s12d2 2 s12x1 (dH s12P 4 4 [272]) c l1 n1
  have n2:4=s12d2.length:=by decide +kernel
  have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2 n2
  exact lSr2 s12B l3

def s13T:=0xe8e8e8e8e8e8e8e8
def s13R:=[0,1,2]
def s13E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:List SD:=[]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:List (List Nat):=[]
def s13d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 4:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zN
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s13C1 s13K1
  have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
  exact lSr2 s13B l3

def s14T:=0xacc4acc4acc4acc4
def s14R:=[0,1,2,3]
def s14E:=[(0,2,3),(1,0,2),(2,3,7),(3,3,11)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(52428,5,[2,3,0],true),(43690,4,[1,2,3],false),(65280,3,[0,1,2],false),(61680,3,[0,1,3],false),(61455,4,[0,2,1],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(3,0,1),(3,3,2)]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1),(1,0,1)]),(4,[]),(0,[(2,0,1),(3,3,2)]),(0,[(0,2,0)]),(0,[(2,2,0)]),(0,[(0,2,1)]),(0,[(2,2,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[2,6,7,10,11,13,15],[0,1,3,4,5,8,9,12,14])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[3,2,0,4,12,16,17,19,18,20,22,23,8,10,1,21],[24,5,9,25,26,11,28,32,14,15,6,7,27,29,30,31],[33,13,34,35,36,37]]
def s14d2:=mD WD WP 8 20 [0xf2af25f0f3f21f25f133]
def s14x2:=t16 s14d2
def s14d3:=mD WD WP 43 83 [0xfd2560143f2af0f2ba3f25f0f043f21f132ba3f21f25043f25f13013f2af25bef250babc3fd12002ba3]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 97 50 [0xfd1af02143f88b9f2af0fbef0f02baac5f0f02a021fd14aaf21f1321af2102baaf89021af1302ba13b3f1302a02fd1b0143f2a02ba13fd1b102143f250bab5f2,0x50b502babc3fd12002143fd1b2b9fd1b2befd1b30b9fd1b3be]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 30 47 [0xf0f02143f21b9f13b9f2ab902bab50214bc3b302143c5b9]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 5 5 [8515]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 7:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 2 s14B s3B s3L (zS 1 s14B s13B s13L (zS 8 s14B s2B s2L (zS 4 s14B s2B s2L (zE 2 3 s14B s1B s1L (zN)))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 16 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,64,128,1024,2048,8192,32768] [1,2,8,16,32,256,512,4096,16384] s14C1 s14K1
  have l2:=lSF2 s14d2 0 [] (dH s14P 0 0 []) c (LN0 true s14T 1)
  have n2:2=s14d2.length:=by decide +kernel
  have l3:=lSF2 s14d3 2 s14x2 (dH s14P 5 6 [5598725]) c l2 n2
  have n3:9=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 9 s14x3 (dH s14P 46 61 [0x25b3b3610681070790137b4106a2b089b4ab50b6b0b60bf0b5c00e0b3b333]) c l3 n3
  have n4:22=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 22 s14x4 (dH s14P 174 95 [0x31b122b1115006b11e03118b1b17931322b711300b431e0a1b73b0301b222b2533b511b211a1101b2b2b8b901022ba030c1118101e0ba0bb051c217b0b8bb424,0x24c3c424e1003e00bc03c5101c620230bc0030e21e00c7c8022bd0400b90bd0e030331e03c9ca322be003493be33030]) c l4 n4
  have n5:8=s14d5.length:=by decide +kernel
  have l6:=lSF2 s14d6 8 s14x5 (dH s14P 16 20 [0x2e1516181712e59b4ab0]) c l5 n5
  exact lSr2 s14B l6

def s15T:=0xaac8cc40aac8cc40
def s15R:=[0,1,2,3,4]
def s15E:=[(0,6,7),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(4042322160,7,[0,1,3,4],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[6,10,11,14,15,19,22,23,25,27,29,31],[0,1,2,3,4,5,7,8,9,12,13,16,17,18,20,21,24,26,28,30])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0]]
def s15d7:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 8:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 4 s15B s14B s14L (zN)
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 1 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [64,1024,2048,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,16,32,128,256,512,4096,8192,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s15C1 s15K1
  have l7:=lSF2 s15d7 0 [] (dH s15P 2 5 [61377]) c (LN0 true s15T 6)
  exact lSr2 s15B l7

def s16T:=0xa8c8a8c8a8c8a8c8
def s16R:=[0,1,2,3]
def s16E:=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(61680,3,[0,1,3],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0]]
def s16d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 5:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 4 s16B s2B s2L (zN)
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,2048,8192,32768] [1,2,4,16,32,256,512,1024,4096,16384] s16C1 s16K1
  have l4:=lSF2 s16d4 0 [] (dH s16P 2 2 [0]) c (LN0 true s16T 3)
  exact lSr2 s16B l4

def s17T:=0x2828282828282828
def s17R:=[0,1,2]
def s17E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:List SD:=[]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0,1,2,3]]
def s17d1:=mD WD WP 6 14 [0xf07f0f3f21f343]
def s17x1:=t16 s17d1
def s17d2:=mD WD WP 12 22 [0xf07013f34b9f0f023f21b9]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 4:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zN
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s17C1 s17K1
  have l1:=lSF2 s17d1 0 [] (dH s17P 0 0 []) c (LN0 true s17T 0)
  have n1:2=s17d1.length:=by decide +kernel
  have l2:=lSF2 s17d2 2 s17x1 (dH s17P 4 4 [257]) c l1 n1
  have n2:4=s17d2.length:=by decide +kernel
  have l3:=lSF2 s17d3 4 s17x2 (dH s17P 4 4 [291]) c l2 n2
  exact lSr2 s17B l3

def s18T:=0xbcbcbcbcbcbcbcbc
def s18R:=[0,1,2]
def s18E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 12 [0xfd14f23fcb13]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 10 20 [0xf07213bfb9f0fb9f10b9]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s18C1 s18K1
  have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
  have n1:2=s18d1.length:=by decide +kernel
  have l2:=lSF2 s18d2 2 s18x1 (dH s18P 2 2 [1]) c l1 n1
  have n2:4=s18d2.length:=by decide +kernel
  have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2 n2
  exact lSr2 s18B l3

def s19T:=0xacc0acc0acc0acc0
def s19R:=[0,1,2,3]
def s19E:=[(0,12,13),(1,4,6),(2,2,6),(3,2,10)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(52428,4,[0,2,3],false),(61680,3,[0,1,3],false),(65280,3,[0,1,2],false)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[6,7,10,11,13,15],[0,1,2,3,4,5,8,9,12,14])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[0,2,1,3,5,4]]
def s19d3:=mD WD WP 5 7 [254083395]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 6 7 [2859331]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 6:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zS 0 s19B s17B s17L (zS 1 s19B s13B s13L (zS 2 s19B s18B s18L (zS 4 s19B s2B s2L (zS 8 s19B s2B s2L (zN)))))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [64,128,1024,2048,8192,32768] [1,2,4,8,16,32,256,512,4096,16384] s19C1 s19K1
  have l3:=lSF2 s19d3 0 [] (dH s19P 0 0 []) c (LN0 true s19T 2)
  have n3:1=s19d3.length:=by decide +kernel
  have l4:=lSF2 s19d4 1 s19x3 (dH s19P 5 5 [8515]) c l3 n3
  have n4:1=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 1 s19x4 (dH s19P 12 15 [0xe620e221e54353]) c l4 n4
  exact lSr2 s19B l5

def s20T:=0xa8acc800a8acc800
def s20R:=[0,1,2,3,4]
def s20E:=[(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,2,18)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(202116108,3,[0,4,3],false),(4026593280,3,[0,1,4],false),(16711680,3,[0,1,2],false),(1145324612,5,[2,3,4],false),(4278255360,5,[0,1,2,4],false),(4027576335,6,[0,1,2,4],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(0,0,2)]),(4,[]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[]),(5,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[11,14,15,18,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,10,12,13,16,17,20,22,24,25,26,28,30])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0,1,2,3,10,4,7,12,13,5,14,8,9,6,11,15],[16,17,18]]
def s20d5:=mD WD WP 16 22 [0xf5001453fb3021af6d214a]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 37 48 [0x2ba145302f0db502145b63ce021453cbb9021f08ada021a]
def s20x6:=t16 s20d6
def s20d7:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 8:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 2 s20B s2B s2L (zS 12 s20B s2B s2L (zS 16 s20B s2B s2L (zS 2 s20B s3B s3L (zS 8 s20B s16B s16L (zE 2 3 s20B s19B s19L (zN))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 12 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [2048,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,4,8,16,32,64,128,256,512,1024,4096,8192,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s20C1 s20K1
  have l5:=lSF2 s20d5 0 [] (dH s20P 7 9 [3776056834]) c (LN0 true s20T 4)
  have n5:3=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 3 s20x5 (dH s20P 148 37 [0x110e710101010e01033030e130070e8150028010202001131192190100201e40e1b2a00330e4102010e421e061310061e300166161e001022b03220b0025010,0x1221e02212b123200b1011022115225522112]) c l5 n5
  have n6:7=s20d6.length:=by decide +kernel
  have l7:=lSF2 s20d7 7 s20x6 (dH s20P 39 45 [0x3e24343534343443434435434343755b38ab4b5b65b75]) c l6 n6
  exact lSr2 s20B l7

def s21T:=0xeac8eac8eac8eac8
def s21R:=[0,1,2,3]
def s21E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:List SD:=[]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:List (List Nat):=[]
def s21d3:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 4:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zN
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s21C1 s21K1
  have l3:=lSF2 s21d3 0 [] (dH s21P 0 0 []) c (LN0 true s21T 2)
  exact lSr2 s21B l3

def s22T:=0xa8d8a8d8a8d8a8d8
def s22R:=[0,1,2,3]
def s22E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(255,3,[1,2,0],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,2,1)]),(1,[]),(2,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0,1,2,4,5,3,6]]
def s22d3:=mD WD WP 9 18 [0xfd257014302fd1b0b5]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 17 22 [0xf3401430214d23f2a02143]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 6:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 0 s22B s12B s12L (zS 4 s22B s5B s5L (zS 0 s22B s2B s2L (zN)))
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,64,128,2048,8192,32768] [1,2,4,32,256,512,1024,4096,16384] s22C1 s22K1
  have l3:=lSF2 s22d3 0 [] (dH s22P 0 0 []) c (LN0 true s22T 2)
  have n3:2=s22d3.length:=by decide +kernel
  have l4:=lSF2 s22d4 2 s22x3 (dH s22P 8 8 [1114900]) c l3 n3
  have n4:3=s22d4.length:=by decide +kernel
  have l5:=lSF2 s22d5 3 s22x4 (dH s22P 20 22 [0xe130211254650e5221221]) c l4 n4
  exact lSr2 s22B l5

def s23T:=0xa8a8d888a8a8d888
def s23R:=[0,1,2,3,4]
def s23E:=[(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,5,21)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(4278255360,6,[0,1,2,4],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[3,7,11,12,14,15,19,21,23,27,29,31],[0,1,2,4,5,6,8,9,10,13,16,17,18,20,22,24,25,26,28,30])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[0]]
def s23d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 7:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 8 s23B s22B s22L (zN)
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 1 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,128,2048,4096,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,4,16,32,64,256,512,1024,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s23C1 s23K1
  have l6:=lSF2 s23d6 0 [] (dH s23P 2 5 [61186]) c (LN0 true s23T 5)
  exact lSr2 s23B l6

def s24T:=0xe8eae8eae8eae8ea
def s24R:=[0,1,2,3]
def s24E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(65280,4,[0,1,2],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0]]
def s24d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 5:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 8 s24B s13B s13L (zN)
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,2048,8192,16384,32768] [1,4,16,256,512,1024,4096] s24C1 s24K1
  have l4:=lSF2 s24d4 0 [] (dH s24P 2 3 [227]) c (LN0 true s24T 3)
  exact lSr2 s24B l4

def s25T:=0xa8acc844a8acc844
def s25R:=[0,1,2,3,4]
def s25E:=[(0,2,3),(1,0,2),(2,10,14),(3,2,10),(4,3,19)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(3855,4,[1,0,3],false),(16711680,3,[0,1,2],false),(3435973836,7,[2,4,3,0],true),(15728880,4,[0,4,1],false),(4278255360,5,[0,1,2,4],false),(52428,4,[0,2,3],true),(4027576335,7,[0,1,2,4],false),(2779096485,6,[0,4,1,3],false),(1145324612,3,[4,3,2],true),(2863311530,4,[1,4,2,3],false),(16711935,6,[4,0,1,2],false),(2863289685,5,[1,0,2,3],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,3,0),(0,0,1),(2,4,1)]),(3,[(2,2,1)]),(4,[(0,2,3)]),(5,[]),(6,[(0,2,3),(1,2,3),(0,0,5)]),(3,[]),(7,[]),(2,[(0,3,0),(1,3,0)]),(8,[]),(2,[(1,3,0),(0,0,1)]),(2,[(1,3,0),(2,4,1)]),(9,[]),(2,[(2,3,0),(1,4,1)]),(10,[(0,1,0)]),(2,[(1,3,2)]),(4,[(2,2,3)]),(2,[(1,3,2),(2,4,1)]),(4,[]),(2,[(2,3,2),(1,4,1)]),(10,[(3,1,0)]),(6,[(2,0,2),(0,2,3)]),(11,[]),(2,[(2,3,1),(1,4,0)]),(2,[(2,3,1),(3,4,0)]),(2,[(2,3,1),(2,0,1)]),(2,[(1,0,2),(3,3,4)]),(2,[(1,0,2),(2,4,1)]),(6,[(0,2,3),(1,2,3)]),(2,[(2,0,1),(1,4,3)]),(2,[(2,0,1),(1,2,1)]),(2,[(1,2,1),(3,3,4)]),(2,[(1,2,1),(3,0,4)]),(2,[(0,3,0)]),(2,[(1,3,0)]),(2,[(2,3,0)]),(2,[(3,3,0)]),(6,[]),(10,[]),(2,[(2,3,2)]),(2,[(3,1,3)]),(2,[(1,3,1)]),(2,[(1,0,2)]),(6,[(0,2,3)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(1,2,1)]),(2,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[2,6,11,14,15,18,19,21,23,27,29,31],[0,1,3,4,5,7,8,9,10,12,13,16,17,20,22,24,25,26,28,30])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0,1,7,5,3,4,10,19,13,2,16,39,9,37,41,42],[48,49,50,34,46,12,51,52,58,60,61,63,65,27,38,15],[54,55,57,59,62,25,67,68,30,33,35,36,40,71,43,8],[11,53,56,17,18,21,23,64,66,26,69,45,47,14,32,70],[72,79,80,81,88,91,6,20,22,24,28,29,31,73,74,75],[76,77,78,82,83,84,85,86,87,44,89,90,92,93,94,95],[96,97,98]]
def s25d4:=mD WD WP 11 21 [0xf16f500143f09f500f6ea]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 122 91 [0xf0902f0dd443f1b02f0d902fd1504d253f5001b5fd25802149f1602f0d143fd1b4214d2530214fd2599021fd25a49f2af5001afd25b02b5f2af6dbefd1202145,0xdc30214fd25c53f0902f0df6e430214fd25d53f09f9d2149f0902fd25e143f09f500afd15102f0db5cefd15102a]
def s25x5:=t16 s25d5
def s25d6:=mD WD WP 262 40 [0xf0f02d4453f0f0214d29f09021d44b002f0da021fb443f1b021453f1b0214302145fb13f2102145dc3f2af10021453f7c0214d2b0f09b902f0db5ce02b5f1602,0x14b002145fd1ac3f2a02145dc3f2af05021453f2a02f0dacef2a02a021f5bb0f7c0214dc3f09b90214bc59fd14d02149f09021f6e453f0902ab9f0902fd150b5,0xb9f090214bcaf0902f0d143f09ce02afd120021453f9db9f5ab9021fd1adafd25f021af500b502f0d14b430f6d21453fd1b40bece0214b430fd11f21453fd260,0xbefd151b9fd261b9d502a0fd1ae21b5fd2620be]
def s25x6:=t16 s25d6
def s25d7:=mD WD WP 91 120 [0xf0f021453021d4af21021af10b90214d29f2a02149f7cb902145dc3f09021453f05b90214bc902f0d14902145b63ce021453cbb902145b43c6021453]
def s25x7:=t16 s25d7
def s25d8:=mD WD WP 6 6 [136275]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 9:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 0 s25B s12B s12L (zS 16 s25B s2B s2L (zS 2 s25B s6B s6L (zS 4 s25B s1B s1L (zS 8 s25B s16B s16L (zS 2 s25B s5B s5L (zE 2 3 s25B s14B s14L (zE 0 2 s25B s22B s22L (zS 2 s25B s2B s2L (zS 1 s25B s21B s21L (zS 0 s25B s11B s11L (zE 0 4 s25B s24B s24L (zN))))))))))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 49 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [4,64,2048,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,8,16,32,128,256,512,1024,4096,8192,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s25C1 s25K1
  have l4:=lSF2 s25d4 0 [] (dH s25P 0 0 []) c (LN0 true s25T 3)
  have n4:2=s25d4.length:=by decide +kernel
  have l5:=lSF2 s25d5 2 s25x4 (dH s25P 34 43 [0x1910e0190e040b605b65001b700450e0b70330f0b0]) c l4 n4
  have n5:21=s25d5.length:=by decide +kernel
  have l6:=lSF2 s25d6 21 s25x5 (dH s25P 937 109 [0x49002d400b1b100b122b1024400b601060e0b690b100d522d50d5020e1110020b7203e10e542240e543e140ef00191ba01020e01e2001101ba0110e0b70e211,0x1800191ba04210b71e1ba99ba0440122109401292ba10401010e11f0201f021190e3101e101045225212bb25c4abc52050d60250c58c6050d7d8010210191d9,0x41001101e081d9d91c51e07161201017f0c119710104110101e0da180c75020056bd52f0d0c805be652013e10e1655c40e53355330ef1010e08db33003e10e1,0x110e2166100bf845c91140100100c01010016160e01e301601661c016e1240012210110244212e0f0e1011014410211200110e016161021e20010016010e16e1,0xe11bb610e51ca6caca10e1ca0ec4045141dc6c1010033dd0c002005580b60e030cb03e00e211020e11de10e011080e0de001de446996041010010110664455b,0xf62644899c20410180e0210110c2844258578c127721816191f0f0e5100117010010e4803939330e115510e180e13993060e215510e260e23e003e20e143e140,0xe54bcbd40e1cb0ea2052cc50e0335350e212040e01f100e0520e1cd8008be0080cd9980e115510e08020cdcd0e169960e115510e16600c660066060e210e012d,0x81df11d8f1110e210e13300440039930e115510e13300399302020e015510e13320e0440e03e0001169960440160e06101106e055611667c4ccdf11899f03044,0x10010110f0385511da742424242140e012102cee11551011012557101100110e2110031910e11e10e1130e119130e11e10e311001300]) c l5 n5
  have n6:50=s25d6.length:=by decide +kernel
  have l7:=lSF2 s25d7 50 s25x6 (dH s25P 962 15 [0x20e030e0b80e370e020e56b8b1b16b80b60e22b7620e5b802b8b1b8b820edcfb1b180b60420e2422408bb004240b12cf43422342e0cf40b1cf042204040bc0,0xe0242424242020d642e0c5c60e0240e14223432d042242424242002d742006e100420d4042240c7600d0442042e0d0406d0004040e2240e020e030e0b20e47c3,0xe12b00e5b2b28b28b20e2d4028bd20e3b20e02b2e120ef00a8a8b72282b02572e2c88be8a22a2a55a2aa535aa3ae1255270525022bf2c925772572b0570577c,0x502e05763536d15022527057a507dc57706e222bd22572b026c16ddd12262b05572d16d1625752b0cb2cc2252500b30e030e030e97df0e12b00e03e30e16c86,0xc40f040e63e30e130ecb433808c7018c110f0401d20e33b401b43b4b410110b4b4131b4330f05010e31200f1220110121712171b3d20e01b333136b300f13f14,0x2f15120f160f17121717121d2b463360bb601be61001d20db003b301b33b3b310b311b300f06010f0700f0800110e0b40e030e030e870e020e03e30e1da8dd80,0xe2db0e23e30edd3c2c2d304404255742f1842422f190f05f06004404255742d34342230c2d30e0200424220e557420e0422f1a003e10e0f1b0f1c0e1bc0e02bf,0xcb20e1f070e130a030f1d0e3303e30e130e57c30e12b00e5f1e0e6f090e0f0033f000e112210e42020e31232f0010e43020ef502020e5f1f0e0f200e030e0b90,0xe370e020e0b933b90e11c9cc10e1f080e21b93b9b910e1b90ebf0a0e3f210e0f220e030e030e320e020e03e10020e042240e53043e140e620e8f0133f0102201,0x5751b001107f2317177f2403201b0557101107f0113173305701b00f0900f0a0e07c31200227f25020120e21220e0f260e0f270e030e030e770e03e10e115510,0xe51355310ef1020]) c l6 n6
  have n7:17=s25d7.length:=by decide +kernel
  have l8:=lSF2 s25d8 17 s25x7 (dH s25P 42 76 [0xb5aab5b6b7bbbcb0d6c5b0c6d7c7bdb5ab5ab0b5ab5b5ab5ab5ab0c8c3c3bebfc9c0b0dcb0c1]) c l7 n7
  exact lSr2 s25B l8

def s26T:=0xa8c0a8c0a8c0a8c0
def s26R:=[0,1,2,3]
def s26E:=[(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(61680,3,[0,1,3],false),(43605,4,[0,1,2],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0,1,4,5,2,6,7,8,3,9]]
def s26d2:=mD WD WP 8 15 [0xd6f1323f25f1313]
def s26x2:=t16 s26d2
def s26d3:=mD WD WP 25 43 [0xf138213b7f13bef132bab5b3f132b5d60243f2501b5]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 22 33 [0xf1321430cdb908beb70be02bab5b302b5]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 6:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 1 s26B s13B s13L (zS 2 s26B s2B s2L (zS 4 s26B s2B s2L (zE 0 3 s26B s13B s13L (zN))))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 4 2047 5 11 2048 17600780175361 0x7fffffffffffff [64,128,2048,8192,32768] [1,2,4,8,16,32,256,512,1024,4096,16384] s26C1 s26K1
  have l2:=lSF2 s26d2 0 [] (dH s26P 0 0 []) c (LN0 true s26T 1)
  have n2:2=s26d2.length:=by decide +kernel
  have l3:=lSF2 s26d3 2 s26x2 (dH s26P 4 4 [8995]) c l2 n2
  have n3:6=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 6 s26x3 (dH s26P 19 19 [0x23561247083519086]) c l3 n3
  have n4:6=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 6 s26x4 (dH s26P 17 19 [0xe620e1314151617494]) c l4 n4
  exact lSr2 s26B l5

def s27T:=0xe8a8e8a8e8a8e8a8
def s27R:=[0,1,2,3]
def s27E:=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(65280,4,[0,1,2],false)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0]]
def s27d4:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 5:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 8 s27B s13B s13L (zN)
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,32,128,2048,8192,16384,32768] [1,2,4,16,64,256,512,1024,4096] s27C1 s27K1
  have l4:=lSF2 s27d4 0 [] (dH s27P 2 3 [227]) c (LN0 true s27T 3)
  exact lSr2 s27B l4

def s28T:=0xa8a8c800a8a8c800
def s28R:=[0,1,2,3,4]
def s28E:=[(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(3233857728,3,[0,3,4],false),(4026593280,3,[0,1,4],false),(4027576335,6,[0,1,2,4],false),(2863311530,4,[1,4,2,3],false),(2863289685,5,[0,1,2,3],false),(4278255360,5,[0,1,2,4],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(2,2,3)]),(3,[]),(4,[]),(4,[(2,3,0)]),(5,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[11,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,10,12,13,16,17,18,20,22,24,25,26,28,30])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0,1,3,6,12,8,10,13,7,9,11,14,15,4,16,2],[17,5]]
def s28d4:=mD WD WP 57 93 [0xfd14f02453f07081afd14c02b5daf7c02130215d03fd2630215308f2bb5fd1b5024afd152021af50014a0fd12121a]
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 38 57 [0xf07021453f0fb9f7cb9082190f2b214af410be02f0db5ce02b5da0219]
def s28x5:=t16 s28d5
def s28d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 7:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zS 6 s28B s2B s2L (zS 12 s28B s2B s2L (zE 2 3 s28B s26B s26L (zS 1 s28B s21B s21L (zE 0 4 s28B s27B s27L (zS 8 s28B s16B s16L (zN))))))
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 7 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [2048,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,4,8,16,32,64,128,256,512,1024,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s28C1 s28K1
  have l4:=lSF2 s28d4 0 [] (dH s28P 4 4 [272]) c (LN0 true s28T 3)
  have n4:11=s28d4.length:=by decide +kernel
  have l5:=lSF2 s28d5 11 s28x4 (dH s28P 37 44 [0x851965010a400700b01b17410b31b412b214b5116b6]) c l4 n4
  have n5:9=s28d5.length:=by decide +kernel
  have l6:=lSF2 s28d6 9 s28x5 (dH s28P 42 46 [0x80025002311292b220e1360130a040101070b003133b11]) c l5 n5
  exact lSr2 s28B l6

def s29T:=0x1e1e1e1e1e1e1e1e
def s29R:=[0,1,2]
def s29E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:List SD:=[]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,2,3,4]]
def s29d1:=mD WD WP 3 5 [1009683]
def s29x1:=t16 s29d1
def s29d2:=mD WD WP 13 22 [0xf68132b9b9f342b9bf0be]
def s29x2:=t16 s29d2
def s29d3:=mD WD WP 4 4 [531]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 4:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zN
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s29C1 s29K1
  have l1:=lSF2 s29d1 0 [] (dH s29P 0 0 []) c (LN0 true s29T 0)
  have n1:1=s29d1.length:=by decide +kernel
  have l2:=lSF2 s29d2 1 s29x1 (dH s29P 2 2 [0]) c l1 n1
  have n2:5=s29d2.length:=by decide +kernel
  have l3:=lSF2 s29d3 5 s29x2 (dH s29P 5 5 [4660]) c l2 n2
  exact lSr2 s29B l3

def s30T:=0xa898a898a898a898
def s30R:=[0,1,2,3]
def s30E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(13107,4,[2,0,3],false),(61680,4,[1,3,0],true),(255,4,[0,1,2],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[3,4,7,11,13,15],[0,1,2,5,6,8,9,10,12,14])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,1,2]]
def s30d5:=mD WD WP 5 5 [8515]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 6:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 0 s30B s12B s12L (zS 4 s30B s29B s29L (zS 0 s30B s1B s1L (zN)))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,128,2048,8192,32768] [1,2,4,32,64,256,512,1024,4096,16384] s30C1 s30K1
  have l5:=lSF2 s30d5 0 [] (dH s30P 10 15 [0xe11e12e10e91e3]) c (LN0 true s30T 4)
  exact lSr2 s30B l5

def s31T:=0xa898a888a898a888
def s31R:=[0,1,2,3,4]
def s31E:=[(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,4,20)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(808464432,4,[0,3,4],false),(15728880,4,[0,1,4],false),(858980352,4,[2,0,3],false),(4294901760,6,[0,1,2,3],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[3,7,11,13,15,19,20,23,27,29,31],[0,1,2,4,5,6,8,9,10,12,14,16,17,18,21,22,24,25,26,28,30])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0,1,2,3]]
def s31d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 7:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 4 s31B s1B s1L (zS 4 s31B s1B s1L (zS 16 s31B s12B s12L (zS 16 s31B s30B s30L (zN))))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 4 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [8,128,2048,8192,32768,524288,1048576,8388608,134217728,536870912,2147483648] [1,2,4,16,32,64,256,512,1024,4096,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,1073741824] s31C1 s31K1
  have l6:=lSF2 s31d6 0 [] (dH s31P 11 18 [0xe51e12e230efc01e3]) c (LN0 true s31T 5)
  exact lSr2 s31B l6

def s32T:=0xe8e8eac8e8e8eac8
def s32R:=[0,1,2,3,4]
def s32E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(16711680,4,[0,1,2],false),(572662306,3,[2,3,4],false),(4278255360,5,[0,1,2,4],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,0,3)]),(2,[(3,1,3)]),(2,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[3,6,7,9,11,13,14,15,19,21,22,23,27,29,30,31],[0,1,2,4,5,8,10,12,16,17,18,20,24,25,26,28])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[0,1,4,2,3,5,6,7,8,9,10]]
def s32d5:=mD WD WP 33 44 [0xf0f021453f21b9f7c02143021c1453f04021ac402143]
def s32x5:=t16 s32d5
def s32d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 7:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 16 s32B s13B s13L (zS 1 s32B s2B s2L (zS 8 s32B s24B s24L (zN)))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 5 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [8,64,128,512,2048,8192,16384,32768,524288,2097152,4194304,8388608,134217728,536870912,1073741824,2147483648] [1,2,4,16,32,256,1024,4096,65536,131072,262144,1048576,16777216,33554432,67108864,268435456] s32C1 s32K1
  have l5:=lSF2 s32d5 0 [] (dH s32P 20 20 [0x113001101100400110]) c (LN0 true s32T 4)
  have n5:6=s32d5.length:=by decide +kernel
  have l6:=lSF2 s32d6 6 s32x5 (dH s32P 26 31 [0x1e151610e120070e118190020e5a0eb]) c l5 n5
  exact lSr2 s32B l6

def s33T:=0xaac8c8c8aac8c8c8
def s33R:=[0,1,2,3,4]
def s33E:=[(0,2,3),(1,1,3),(2,2,6),(3,17,25),(4,9,25)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(4027576335,5,[0,1,2,4],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[3,6,7,11,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,9,10,12,13,16,17,18,20,21,24,26,28,30])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0]]
def s33d4:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 5:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zE 2 3 s33B s16B s16L (zN)
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,64,128,2048,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,256,512,1024,4096,8192,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s33C1 s33K1
  have l4:=lSF2 s33d4 0 [] (dH s33P 1 1 [0]) c (LN0 true s33T 3)
  exact lSr2 s33B l4

def s34T:=0x9880988098809880
def s34R:=[0,1,2,3]
def s34E:=[(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(39321,4,[0,2,3],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(1,[]),(2,[]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(3,1,2)]),(0,[(3,1,2)]),(0,[(1,0,2)]),(0,[(1,1,2)])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[7,11,12,15],[0,1,2,3,4,5,6,8,9,10,13,14])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,3,4,5,7,6,8,11,16,13,14,18,19,21,22,12],[15,17,20,23,27,29,39,24,30,31,36,37,38,42,50,73],[82,103,25,28,32,33,34,35,44,45,46,51,62,83,93,26],[40,41,43,47,56,57,58,59,64,65,66,74,75,79,88,89],[90,95,96,104,1,2,9,10,48,49,52,53,54,55,60,61],[63,67,68,69,70,71,72,76,77,78,80,81,84,85,86,87],[91,92,94,97,98,99,100,101,102,105,106,107,108,109,110,111]]
def s34d2:=mD WD WP 8 20 [0xfd1b6f0713fd1b7f0743]
def s34x2:=t16 s34d2
def s34d3:=mD WD WP 151 54 [0xfd2640213fd2650243f07fd13b1b5fd1b8f07bef07fd1b9befd1baf07bef88f07213f04f07f0f43f10f07cdb5f89f072b5d9f07f1313ccf078b5f2ff070b5d6f,0x7043fd1b60213fd1b7024308fcab5d90be0cdfd12213f040bef34f2f0b5f34d6043f13f982b5ccb9f0ffd0fe213f10b9bff88bebff89243f0ff132ba302fd26,0x61302fd267430cd8ba30fd2682130fd269243fd26a01b5fd26b2be]
def s34x3:=t16 s34d3
def s34d4_0:=mD WD WP 262 128 [0xfd26c02143fd14fb9fd26db9fd26eb9f070f68b5f072bef07bef07f0f2bef10f07bef07f13beccf07bef070cdb5f04f070b5f0708b5d9f070b502fd13bb5fd1b,0x802b502fd1b9b5fd1ba02b5f07b902f68b502fcab502fcaa02fd1221b502fd12213f340cd143f34f040b5f3408b5f34d90b50f982b50f982a0fd0fe21b50fd0f,0xe213bff0f2143bff10bebff13bebfccbe02fd13db5fcb02b5f10f0f02afd1af021af0f021fd1a83f88f0f0213f8802143f880213f0ff132143ccf0fbef04f0f0,0x2af0f02baa02fd1841af4f02b5fd26fb90fd270bef10f13bef10ccbef100cd2a02fd2711afd1aa02b5f1302fd1abaf89f1302af89021af8902accf130213d9b9]
def s34d4_1:=mD WD WP 174 30 [0xf1302ba1302fd272143fd27302b5fafb9cc0821302fd13e143fd18602b5f040cd2a0fd15321a0cd21fa03f2f0cd213f2f02143f2f02130cd8143d90cdb50cd2b,0xaa0fd27421afd2750befd1bbb902f49b5f0408b5f04d90b502fd276b5b102b5082f06ad6082ad6021ad602ad908213082baa0fd2772143fd2780be0f8abe021f,0xd11eafd1b1021a021fd154af25021a]
def s34d4:=(s34d4_0++s34d4_1)
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 40 71 [0xf070214302f68b5f3402b5bfb9f0fb9f10b9f13b9ccb90cdbef040be08bed90be02bab5]
def s34x5:=t16 s34d5
def s34d6:=mD WD WP 5 5 [8515]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 7:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 4 s34B s1B s1L (zS 8 s34B s1B s1L (zE 0 1 s34B s13B s13L (zN)))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 11 4095 4 12 4096 68736258049 0xffffffffffff [128,2048,4096,32768] [1,2,4,8,16,32,64,256,512,1024,8192,16384] s34C1 s34K1
  have l2:=lSF2 s34d2 0 [] (dH s34P 0 0 []) c (LN0 true s34T 1)
  have n2:2=s34d2.length:=by decide +kernel
  have l3:=lSF2 s34d3 2 s34x2 (dH s34P 8 14 [0x7b47b400f09f0a]) c l2 n2
  have n3:36=s34d3.length:=by decide +kernel
  have l4_0:=lSF2 s34d4_0 36 s34x3 (dH s34P 126 47 [0x170b42e19ab5802b6b0ab112b7b28b302b1b8ab012b3bc8b291c7ab50d482e1b9c822babd0babe0bdb91c91c822cacb22ccbf0ccc00bfca1c11cb2020335351b,0x6c00bb1524b011bb02d513303032b13212350b7c10526b2]) c l3 n3
  have l4_1:=lSF2 s34d4_1 36 s34x3 (dH s34P 68 86 [0xbb1d60252b352020446461b8be0c21611c202d71440404212460bcc90600c21cd0262ce1f0b02cf1f0c0]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:101=s34d4.length:=by decide +kernel
  have l5:=lSF2 s34d5 101 s34x4 (dH s34P 298 24 [0x2e1700b4911ab58b622b0b1b7b2b3b8bcc7b58b62e3d400b9c811ba2bd2be220e02c9ca221e02cbcc2e1bfc0c1bb2be2bd220e02d5d6221e02c2d72e1cdcecfd,0x8007f0d2f0ec30d0f0f1e0f10f11f12b0cd0e0c3d9da0dbdc0e02f13b9f14c30d111f15b1cec30e0dddedf003119f162f17d0f180e0f19f1af1bc41b7cfd9dd1,0xe0c41f00f011e02f1cbaf1dd100f1ec41b2d8dadec41e0f021157f1ff202b3bf0df00c50d2f211e0f22f23f240e0c5f03f04f0502f25b9f2600c50d311f27b8c,0xdb0c50e0f06f07049f28f292bcc11f0211d2f2a0e0f2bf2cf2dc61f03f061e0c6f0812f2ebaf2f11d300f30c61c7bbf001f04f07c61e16d0f31f32d1dc0f011,0xd2f33f34d3f050f08110e310]) c l4 n4
  have n5:13=s34d5.length:=by decide +kernel
  have l6:=lSF2 s34d6 13 s34x5 (dH s34P 24 33 [0x7b49ab5008b611b0b100b7b211b3b8010]) c l5 n5
  exact lSr2 s34B l6

def s35T:=0x9888908098889080
def s35R:=[0,1,2,3,4]
def s35E:=[(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(4278190335,7,[0,1,2,3],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[7,12,15,19,23,27,28,31],[0,1,2,3,4,5,6,8,9,10,11,13,14,16,17,18,20,21,22,24,25,26,29,30])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0]]
def s35d6:=mD WD WP 6 6 [136275]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 7:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zE 3 4 s35B s34B s34L (zN)
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 1 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [128,4096,32768,524288,8388608,134217728,268435456,2147483648] [1,2,4,8,16,32,64,256,512,1024,2048,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,536870912,1073741824] s35C1 s35K1
  have l6:=lSF2 s35d6 0 [] (dH s35P 2 5 [61218]) c (LN0 true s35T 5)
  exact lSr2 s35B l6

def rT:=0xe0a8e20ae0a8e000
def rR:=[0,1,2,3,4,5]
def rE:=[(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19),(5,1,33)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0xaaaaaaaaaaaaaaaa,9,[2,5,4,1,3],false),(0xffff00000000,6,[3,2,0,1],false),(0xcccc000000000000,3,[2,0,3],false),(0xcccc00000000,4,[2,3,0],false),(3435921408,3,[2,0,3],false),(0x33003300000000,4,[0,2,4],false),(0xcccc3333cccc3333,8,[2,0,5,1,3],false),(0xa000a000a000a,3,[1,5,4],false),(37529424241186,3,[3,5,2],false),(0xaa00aa00aa00aa,5,[4,1,5,2],false),(0xff00ff0000ff00ff,8,[2,0,1,4,3],false),(0xff0000000000,3,[2,0,1],false),(4042322160,4,[0,3,1,4],false),(0xa0a0a0a00000000,3,[3,4,1],true),(0xa0a0a0a0a0a0a0a,5,[5,1,4,3],false),(4294901760,5,[2,0,1,3],false),(0xc3c3c3c3c3c3c3c3,7,[1,3,0,5,4],false),(0x2222222222222222,5,[2,3,5,4],false),(0xffffffff00000000,9,[2,0,1,4,3],false),(0xf0f0f0f00f0f0f0f,7,[2,0,1,4,3],false),(0xffff00000000ffff,7,[2,0,1,4,3],false),(4294967295,7,[2,0,1,4,3],false),(0x2222222200000000,4,[4,3,2],true),(0xcc33cc33cc33cc33,7,[2,1,0,4,5],false),(0xf00ff00ff00ff00f,7,[0,2,1,5,4],false),(0xf0f00f0ff0f00f0f,5,[2,0,5,1,3],false),(0xff0000ffff0000ff,7,[2,3,0,5,1],false),(0xffff000000000000,5,[2,0,1,3],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,3,4),(3,3,2),(3,0,1),(1,7,2)]),(0,[(0,3,4),(3,3,2),(3,0,1),(1,7,2),(3,5,8)]),(1,[(0,3,0),(0,1,0)]),(2,[]),(3,[]),(0,[(1,3,0),(0,3,4),(3,6,5),(0,5,4),(1,8,2)]),(4,[]),(0,[(1,3,0),(0,3,4),(1,6,2),(2,5,4),(3,2,1)]),(0,[(1,3,0),(0,3,4),(1,6,2),(2,5,4),(3,7,1)]),(0,[(1,3,0),(1,4,2),(0,5,6),(3,2,1)]),(0,[(1,3,0),(0,3,4),(1,4,2),(0,5,7),(3,2,1)]),(5,[]),(6,[(0,3,4),(2,1,5),(3,0,2),(1,7,3)]),(7,[]),(6,[(0,3,4),(2,1,5),(2,0,4)]),(3,[(2,2,1)]),(0,[(0,3,4),(1,0,2),(1,4,2)]),(0,[(0,3,4),(3,0,1),(1,4,2)]),(0,[(0,3,4),(1,4,2),(3,2,1)]),(0,[(0,3,4),(1,0,2),(1,4,2),(3,6,1)]),(0,[(0,3,4),(1,5,2),(1,4,2),(3,6,1)]),(1,[(0,3,0),(2,2,4)]),(0,[(0,3,4),(3,3,2),(2,0,4)]),(8,[]),(9,[(3,0,2)]),(10,[(0,2,4),(2,1,5)]),(0,[(0,3,4),(1,5,0),(3,3,2),(1,7,4),(3,6,1)]),(0,[(0,3,4),(3,3,2),(1,6,5),(3,0,1),(1,8,2)]),(6,[(0,3,4),(3,0,2),(1,6,5)]),(0,[(0,3,4),(1,0,2),(1,4,2),(3,6,1),(1,8,5)]),(11,[]),(0,[(0,3,4),(1,4,2),(3,2,1),(1,7,5),(2,8,0)]),(1,[(0,1,0)]),(1,[(0,3,0)]),(12,[]),(13,[]),(14,[(3,2,0)]),(15,[]),(16,[]),(16,[(1,1,4),(3,4,3)]),(17,[(2,0,1)]),(0,[(1,3,0),(3,0,1),(2,5,4)]),(14,[(2,1,3)]),(0,[(1,3,0),(0,3,4),(1,6,2),(2,5,4)]),(0,[(1,3,0),(0,3,4),(1,6,2),(3,2,1)]),(0,[(1,3,0),(0,3,4),(1,6,2),(3,7,1)]),(0,[(1,3,0),(0,3,4),(3,6,1),(2,5,4)]),(18,[(1,2,0),(0,2,4),(2,0,4)]),(0,[(1,3,0),(0,3,4),(2,5,4),(3,2,1)]),(0,[(1,3,0),(0,3,4),(1,4,2),(0,5,7)]),(0,[(1,3,0),(0,3,4),(1,4,2),(3,2,1)]),(18,[(2,2,4),(1,5,0)]),(18,[(2,2,4),(1,5,0),(2,0,3)]),(0,[(1,3,0),(1,0,2),(0,5,4),(3,6,1)]),(0,[(1,3,0),(1,0,2),(2,5,4),(3,6,1)]),(0,[(1,3,0),(3,0,1),(1,6,2),(0,5,4)]),(0,[(1,3,0),(3,0,1),(1,6,2),(2,5,4)]),(16,[(3,0,3)]),(0,[(1,3,0),(3,0,1),(2,5,4),(1,7,0)]),(0,[(1,3,0),(0,5,4),(1,6,2),(2,5,4)]),(9,[(3,1,0)]),(0,[(1,3,0),(2,5,4),(1,4,2),(3,2,1)]),(0,[(1,3,0),(2,5,4),(2,6,2),(3,2,1)]),(0,[(3,3,0),(1,5,4),(1,4,2),(3,2,1)]),(1,[(3,1,0)]),(0,[(0,3,4),(2,0,4)]),(0,[(0,3,4),(1,0,2),(3,4,6)]),(19,[(0,2,4),(2,1,5)]),(18,[(0,2,4),(2,1,5),(2,0,4)]),(20,[(0,2,4),(2,1,5)]),(21,[(0,2,4),(2,1,5)]),(6,[(0,3,4),(2,1,5),(3,0,2)]),(18,[(0,2,4),(2,1,5),(1,0,3),(3,4,7)]),(0,[(0,3,4),(2,0,4),(3,2,1)]),(9,[]),(18,[(0,2,4),(2,1,5),(0,6,3),(2,0,4)]),(0,[(0,3,4),(3,3,2)]),(18,[(0,2,4),(2,1,5),(2,6,3),(2,0,4)]),(0,[(0,3,4),(3,3,2),(3,0,1)]),(18,[(0,2,4),(2,1,5),(2,6,3),(1,7,2)]),(17,[(3,0,2)]),(22,[(2,2,1)]),(18,[(0,2,4),(2,1,5),(2,0,4),(1,7,2)]),(18,[(0,2,4),(2,1,5),(2,0,3)]),(20,[(0,2,4),(3,5,3)]),(18,[(0,2,4),(2,0,3),(1,6,5)]),(21,[(0,2,4),(3,5,3)]),(0,[(0,3,4),(1,5,0),(3,3,2),(1,7,0)]),(0,[(0,3,4),(1,5,0),(3,3,2),(1,7,6)]),(0,[(0,3,4),(1,5,0),(3,3,2),(1,7,4)]),(6,[(0,3,4),(3,0,2),(1,6,3)]),(0,[(0,3,4),(1,5,0),(3,3,2),(3,6,1)]),(0,[(0,3,4),(1,5,0),(3,6,1),(1,7,2)]),(0,[(0,3,4),(1,5,0),(1,4,2),(3,2,1)]),(6,[(0,3,4),(3,5,0)]),(19,[(0,2,4)]),(0,[(0,3,4),(1,5,2),(1,0,2),(3,3,7)]),(0,[(0,3,4),(1,5,2),(1,0,2),(3,4,7)]),(0,[(0,3,4),(1,5,2),(1,0,2),(3,7,1)]),(0,[(0,3,4),(1,5,2),(3,0,1),(1,7,2)]),(0,[(0,3,4),(1,5,2),(3,2,1),(1,7,0)]),(0,[(0,3,4),(1,5,2),(3,6,1),(1,7,0)]),(0,[(0,3,4),(1,5,2),(1,0,6),(3,7,1)]),(0,[(0,3,4),(1,5,2),(3,0,1),(1,7,6)]),(0,[(0,3,4),(1,5,2),(3,6,1),(1,7,3)]),(20,[(2,0,4),(3,4,3)]),(19,[(3,4,3)]),(0,[(0,3,4),(3,5,2),(1,6,0),(1,4,2)]),(0,[(0,3,4),(3,5,2),(1,0,2),(3,7,1)]),(0,[(0,3,4),(3,5,2),(3,0,1),(1,7,2)]),(0,[(0,3,4),(3,5,2),(3,0,1),(1,4,2)]),(0,[(0,3,4),(3,5,2),(1,6,0),(3,7,1)]),(0,[(0,3,4),(3,5,2),(3,0,1),(1,7,6)]),(0,[(0,3,4),(3,5,1),(3,3,2),(1,7,0)]),(0,[(0,3,4),(3,5,1),(3,3,2),(1,7,4)]),(0,[(0,3,4),(3,5,1),(1,0,2),(3,3,7)]),(0,[(0,3,4),(3,5,1),(1,0,2),(3,4,7)]),(22,[]),(23,[(1,0,3),(3,5,4)]),(23,[(3,0,4),(1,5,3)]),(0,[(1,3,2),(3,0,1),(1,6,2)]),(0,[(3,3,2),(1,5,4),(3,0,1)]),(0,[(0,3,4),(3,3,2),(1,6,5),(2,0,4)]),(0,[(0,3,4),(3,3,2),(1,6,5),(3,0,1)]),(0,[(0,3,4),(3,3,2),(1,6,4),(3,0,1)]),(6,[(0,3,4),(3,0,2)]),(0,[(0,3,4),(3,3,2),(2,0,4),(1,7,6)]),(6,[(0,3,4),(2,0,4)]),(0,[(1,0,4),(1,4,2),(3,2,1)]),(18,[(0,2,4),(1,0,3),(3,5,6)]),(0,[(0,3,4),(1,0,2),(3,5,6),(1,4,2)]),(0,[(0,3,4),(1,0,2),(3,3,6),(1,7,5)]),(0,[(1,0,2),(3,4,2),(3,5,1)]),(0,[(0,3,4),(1,0,2),(3,6,1),(1,7,5)]),(0,[(3,0,2),(3,5,1),(1,4,2)]),(0,[(0,3,4),(3,0,1),(1,6,5),(2,7,2)]),(19,[(2,2,4)]),(0,[(0,3,4),(3,0,1),(1,6,2),(3,5,7)]),(0,[(3,0,1),(1,4,2),(3,3,6)]),(0,[(3,0,1),(1,4,2),(3,0,6)]),(0,[(0,3,4),(3,0,1),(1,4,2),(3,3,7)]),(0,[(1,4,2),(3,3,5),(3,2,1)]),(0,[(1,4,2),(3,3,5),(1,6,0)]),(0,[(1,4,2),(3,2,1),(1,6,0)]),(0,[(0,3,4),(1,4,2),(3,3,6),(3,2,1)]),(0,[(0,3,4),(1,4,2),(3,2,1),(1,7,5)]),(0,[(0,3,4),(1,4,2),(3,2,1),(1,7,0)]),(0,[(0,3,4),(3,2,1),(1,6,5),(2,7,0)]),(0,[(0,3,4),(3,2,1),(1,6,0),(3,5,7)]),(0,[(2,3,4),(1,5,0),(2,0,4),(3,7,1)]),(0,[(2,3,4),(1,5,0),(1,0,2),(3,7,1)]),(0,[(2,3,4),(1,5,0),(2,0,2),(3,7,1)]),(0,[(2,3,4),(1,5,0),(3,0,1),(1,7,4)]),(0,[(2,3,4),(1,5,0),(3,0,1),(3,7,4)]),(0,[(2,3,4),(1,5,0),(3,0,1),(1,7,2)]),(19,[(2,2,4),(3,5,0)]),(0,[(2,3,4),(0,0,4),(1,6,2),(3,2,1)]),(0,[(2,3,4),(0,0,4),(1,6,2),(3,7,1)]),(18,[(2,2,4),(1,0,3),(3,5,6)]),(0,[(2,3,4),(1,0,2),(1,4,2),(3,6,1)]),(0,[(2,3,4),(3,0,1),(3,6,4),(1,7,2)]),(0,[(2,3,4),(1,4,2),(3,2,1),(1,7,0)]),(0,[(3,3,4),(3,3,2),(3,0,1),(1,7,2)]),(18,[(1,2,3),(2,0,4),(3,0,5)]),(0,[(1,3,2),(3,0,5),(3,0,1),(1,7,2)]),(0,[(1,3,2),(3,0,1),(3,4,2),(1,7,6)]),(21,[(2,0,4),(3,5,2)]),(0,[(3,3,2),(1,5,0),(3,0,1),(1,7,2)]),(6,[(1,4,3),(0,0,5)]),(0,[(3,3,2),(1,5,4),(3,0,6),(3,0,1)]),(0,[(3,3,2),(1,5,4),(3,3,6),(3,0,1)]),(0,[(3,3,2),(1,5,4),(0,0,6),(3,7,1)]),(0,[(3,3,2),(1,5,4),(0,0,6),(3,0,1)]),(0,[(3,3,2),(2,0,4),(3,6,1),(1,7,2)]),(0,[(3,3,2),(3,0,1),(1,6,2),(3,5,7)]),(24,[(1,1,4),(3,1,4)]),(24,[(1,1,4),(3,5,3)]),(24,[(3,1,3),(1,5,4)]),(24,[(1,1,4),(3,2,5)]),(24,[(1,1,4),(3,4,3)]),(24,[(3,1,4),(3,4,3)]),(0,[(2,0,4),(1,5,3),(1,4,2),(3,2,1)]),(0,[(2,0,4),(3,5,3),(1,4,2),(3,2,1)]),(0,[(2,0,4),(1,4,2),(3,3,6),(1,5,7)]),(0,[(3,0,4),(1,5,2),(3,2,1),(1,7,0)]),(0,[(3,0,4),(3,0,2),(3,0,1),(1,7,2)]),(25,[]),(0,[(1,0,2),(3,3,5),(3,5,1),(1,7,2)]),(0,[(1,0,2),(3,4,2),(3,5,1),(1,7,6)]),(0,[(3,0,2),(1,5,3),(3,0,1),(1,7,2)]),(0,[(3,0,2),(1,5,4),(3,3,6),(3,0,1)]),(0,[(3,0,1),(1,5,2),(3,3,6),(1,7,4)]),(0,[(3,0,1),(1,5,2),(3,3,6),(3,7,4)]),(0,[(1,4,2),(0,3,5),(3,3,5),(3,2,1)]),(0,[(1,4,2),(0,3,5),(0,0,5),(3,2,1)]),(0,[(1,4,2),(0,3,5),(3,2,1),(1,7,6)]),(0,[(1,4,2),(0,3,5),(3,2,1),(1,7,0)]),(0,[(1,4,2),(3,3,5),(1,6,4),(3,2,1)]),(0,[(1,4,2),(3,3,5),(3,2,1),(1,7,0)]),(14,[]),(0,[(0,3,0),(1,5,4),(3,2,1)]),(0,[(2,0,4),(3,5,3)]),(18,[(2,0,4),(3,5,2)]),(20,[(3,4,3)]),(16,[(0,0,1)]),(16,[(2,0,1)]),(16,[(1,1,4)]),(16,[(3,4,3)]),(19,[(0,2,0)]),(10,[(0,2,0)]),(18,[(2,2,0),(2,0,3)]),(1,[]),(0,[(0,3,0),(1,4,2),(3,5,6)]),(0,[(0,3,0),(1,4,2),(3,3,6)]),(0,[(0,3,0),(1,4,2),(3,2,1)]),(0,[(1,3,0),(0,3,4),(3,6,5)]),(0,[(1,3,0),(0,3,4),(2,5,4)]),(0,[(1,3,0),(0,3,4),(1,6,2)]),(0,[(1,3,0),(0,3,4),(3,6,2)]),(0,[(1,3,0),(0,3,4),(3,6,1)]),(0,[(1,3,0),(0,5,4)]),(18,[(1,2,0),(0,2,4),(2,5,4)]),(0,[(1,3,0),(1,4,2)]),(0,[(1,3,0),(0,3,4),(1,4,2)]),(0,[(1,3,0),(0,3,4),(3,2,1)]),(18,[(1,2,0),(2,0,4)]),(0,[(1,3,0),(1,0,4),(2,5,4)]),(24,[]),(24,[(3,4,3)]),(0,[(1,3,0),(3,0,4),(3,0,1)]),(24,[(3,1,2)]),(0,[(1,3,0),(3,0,4),(2,5,4)]),(0,[(1,3,0),(1,0,2),(0,5,4)]),(0,[(1,3,0),(1,0,2),(2,5,4)]),(0,[(1,3,0),(1,0,2),(3,6,1)]),(0,[(1,3,0),(3,0,1),(1,6,2)]),(0,[(1,3,0),(3,0,1),(0,5,4)]),(0,[(1,3,0),(3,0,1),(1,5,4)]),(0,[(1,3,0),(0,5,4),(1,6,2)]),(0,[(1,3,0),(0,5,4),(3,6,1)]),(0,[(1,3,0),(0,5,4),(3,6,5)]),(0,[(1,3,0),(0,5,4),(3,2,1)]),(0,[(1,3,0),(2,5,4),(1,6,3)]),(0,[(1,3,0),(2,5,4),(1,4,2)]),(0,[(1,3,0),(2,5,4),(3,2,1)]),(0,[(1,3,0),(2,5,4),(1,6,0)]),(18,[(1,2,0),(2,5,4),(1,6,0)]),(0,[(1,3,0),(2,5,4),(2,6,2)]),(0,[(1,3,0),(1,5,2),(3,4,6)]),(0,[(1,3,0),(2,5,2),(3,2,1)]),(0,[(1,3,0),(1,4,2),(0,5,6)]),(0,[(1,3,0),(1,4,2),(3,2,1)]),(0,[(2,3,0),(1,5,4),(1,0,4)]),(0,[(2,3,0),(1,5,4),(3,0,1)]),(0,[(2,3,0),(1,5,4),(3,2,1)]),(26,[]),(0,[(2,3,0),(3,3,4),(3,2,1)]),(0,[(2,3,0),(1,0,2),(3,3,6)]),(0,[(2,3,0),(1,0,2),(3,6,1)]),(0,[(2,3,0),(3,0,1),(1,6,2)]),(0,[(2,3,0),(1,4,2),(3,5,6)]),(0,[(2,3,0),(1,4,2),(3,3,6)]),(0,[(2,3,0),(1,4,2),(3,2,1)]),(0,[(2,3,0),(3,2,1),(1,6,0)]),(0,[(3,3,0),(1,5,4),(1,4,2)]),(0,[(3,3,0),(1,5,4),(3,2,1)]),(0,[(3,3,0),(3,5,1),(1,6,2)]),(0,[(3,3,0),(1,4,2),(3,5,6)]),(0,[(3,3,0),(1,4,2),(3,2,1)]),(6,[(0,3,4),(2,1,5)]),(18,[(0,2,4),(2,1,5),(1,0,3)]),(0,[(1,3,0),(0,3,4)]),(0,[(0,3,4),(1,4,2)]),(6,[(0,3,4),(1,5,0)]),(0,[(0,3,4),(1,5,0),(3,3,2)]),(0,[(0,3,4),(1,5,0),(1,6,2)]),(18,[(0,2,4),(3,5,0)]),(0,[(0,3,4),(1,5,0),(3,6,1)]),(0,[(0,3,4),(1,5,0),(1,4,2)]),(0,[(0,3,4),(1,5,0),(3,2,1)]),(20,[(0,2,4)]),(21,[(0,2,4)]),(0,[(0,3,4),(1,5,2),(1,0,2)]),(0,[(0,3,4),(1,5,2),(3,0,1)]),(0,[(0,3,4),(1,5,2),(3,2,1)]),(0,[(0,3,4),(1,5,2),(3,6,1)]),(0,[(0,3,4),(1,5,2),(1,0,6)]),(26,[(2,0,1)]),(21,[(2,0,4)]),(18,[(0,2,4),(1,5,3),(3,0,6)]),(0,[(0,3,4),(3,5,2),(1,6,0)]),(0,[(0,3,4),(3,5,2),(3,6,1)]),(0,[(0,3,4),(3,5,2),(1,0,2)]),(0,[(0,3,4),(3,5,2),(3,0,1)]),(0,[(0,3,4),(3,5,2),(1,4,2)]),(0,[(0,3,4),(3,5,2),(3,2,1)]),(0,[(0,3,4),(3,5,1),(3,3,2)]),(0,[(0,3,4),(3,5,1),(1,0,2)]),(23,[(3,0,4)]),(23,[(1,0,3)]),(23,[(3,3,4)]),(0,[(3,3,2),(1,5,0)]),(6,[]),(0,[(3,3,2),(3,5,1)]),(0,[(0,3,4),(3,3,2),(1,6,5)]),(0,[(0,3,4),(3,3,2),(1,6,0)]),(6,[(0,3,4)]),(0,[(0,3,4),(3,3,2),(1,6,4)]),(18,[(0,2,4),(2,0,4)]),(0,[(1,0,4),(1,5,2)]),(18,[(0,2,4),(2,0,4),(1,6,5)]),(18,[(0,2,4),(2,0,4),(1,6,2)]),(0,[(0,3,4),(2,0,4),(1,6,3)]),(0,[(0,3,4),(2,0,4),(1,6,2)]),(0,[(0,3,4),(1,0,2),(3,5,6)]),(0,[(0,3,4),(1,0,2),(3,3,6)]),(18,[(0,2,4),(1,0,3),(3,4,6)]),(0,[(1,0,2),(3,2,1)]),(0,[(0,3,4),(1,0,2),(3,6,1)]),(18,[(0,2,4),(2,0,3)]),(18,[(2,2,4),(2,0,3)]),(27,[]),(0,[(3,0,2),(1,5,4)]),(0,[(0,3,4),(3,0,1),(1,6,5)]),(0,[(0,3,4),(3,0,1),(1,6,4)]),(0,[(0,3,4),(3,0,1),(1,6,2)]),(0,[(3,0,1),(3,4,2)]),(0,[(2,3,4),(1,4,2)]),(0,[(0,3,4),(1,4,2),(3,3,6)]),(18,[(0,2,4),(1,4,3),(0,0,6)]),(18,[(2,2,4),(1,4,3)]),(0,[(3,4,2),(1,5,0)]),(0,[(3,4,2),(3,5,1)]),(6,[(3,3,2)]),(0,[(3,4,2),(3,2,1)]),(0,[(0,3,4),(3,2,1),(1,6,5)]),(0,[(0,3,4),(3,2,1),(1,6,0)]),(0,[(1,3,4),(3,0,5),(3,0,1)]),(0,[(1,3,4),(3,0,5),(3,2,1)]),(0,[(1,3,4),(1,0,2),(3,6,1)]),(0,[(1,3,4),(2,0,2),(3,6,1)]),(0,[(1,3,4),(3,0,1),(1,6,2)]),(0,[(1,3,4),(1,4,2),(3,2,1)]),(0,[(1,3,4),(1,5,2),(3,0,6)]),(18,[(2,2,4),(2,0,3),(1,6,5)]),(0,[(2,3,4),(1,5,0),(1,0,4)]),(18,[(2,2,4),(1,5,0),(2,0,4)]),(0,[(2,3,4),(1,5,0),(2,0,4)]),(0,[(2,3,4),(1,5,0),(1,0,2)]),(18,[(2,2,4),(1,5,0),(1,0,3)]),(0,[(2,3,4),(1,5,0),(2,0,2)]),(0,[(2,3,4),(1,5,0),(3,0,1)]),(0,[(2,3,4),(1,5,0),(3,2,1)]),(20,[(2,2,4)]),(21,[(2,2,4)]),(18,[(2,2,4),(3,5,0),(1,0,3)]),(20,[(2,2,4),(3,5,0)]),(0,[(2,3,4),(0,0,4),(1,6,2)]),(18,[(2,2,4),(2,0,4)]),(0,[(2,3,4),(0,0,4),(3,2,1)]),(0,[(2,3,4),(2,0,4),(1,6,3)]),(0,[(2,3,4),(2,0,4),(3,6,1)]),(0,[(2,3,4),(2,0,4),(3,2,1)]),(0,[(2,3,4),(1,0,2),(3,5,6)]),(0,[(2,3,4),(1,0,2),(1,4,2)]),(0,[(2,3,4),(1,0,2),(3,4,6)]),(0,[(2,3,4),(1,0,2),(3,6,1)]),(0,[(2,3,4),(2,0,2),(1,6,5)]),(0,[(2,3,4),(2,0,2),(3,6,1)]),(0,[(2,3,4),(3,0,1),(1,6,4)]),(0,[(2,3,4),(3,0,1),(3,6,4)]),(0,[(2,3,4),(3,0,1),(1,6,2)]),(0,[(2,3,4),(3,0,1),(1,4,2)]),(0,[(2,3,4),(3,0,1),(2,4,2)]),(0,[(2,3,4),(1,4,2),(3,3,6)]),(0,[(2,3,4),(1,4,2),(3,2,1)]),(18,[(2,2,4),(1,4,3),(0,0,6)]),(0,[(2,3,4),(3,2,1),(1,6,0)]),(0,[(3,3,4),(1,5,0),(3,2,1)]),(0,[(3,3,4),(1,5,2),(3,2,1)]),(0,[(3,3,4),(0,3,2),(1,6,0)]),(0,[(3,3,4),(0,3,2),(3,0,1)]),(0,[(3,3,4),(3,3,2),(1,6,0)]),(0,[(3,3,4),(3,3,2),(3,0,1)]),(0,[(3,3,4),(1,0,2),(3,5,6)]),(0,[(3,3,4),(1,0,2),(3,6,1)]),(0,[(3,3,4),(3,0,1),(1,6,2)]),(0,[(0,3,2),(1,5,0),(3,0,1)]),(0,[(0,3,2),(1,5,0),(1,6,4)]),(0,[(0,3,2),(1,5,0),(2,6,4)]),(0,[(0,3,2),(1,5,0),(3,6,1)]),(0,[(0,3,2),(1,5,4),(3,0,1)]),(0,[(0,3,2),(3,5,1),(1,0,4)]),(0,[(0,3,2),(3,5,1),(2,0,4)]),(0,[(0,3,2),(3,0,1),(1,6,5)]),(24,[(1,2,4)]),(18,[(1,2,3),(2,0,4)]),(0,[(1,3,2),(0,0,4),(3,4,5)]),(18,[(1,2,3),(2,0,4),(3,6,5)]),(0,[(1,3,2),(2,0,4),(3,4,5)]),(0,[(1,3,2),(3,0,5),(1,6,4)]),(0,[(1,3,2),(3,0,5),(3,0,1)]),(0,[(1,3,2),(3,0,5),(1,4,2)]),(0,[(1,3,2),(3,0,1),(3,4,2)]),(0,[(1,3,2),(3,0,1),(3,4,5)]),(0,[(1,3,2),(3,4,5),(1,6,0)]),(18,[(1,2,3),(3,4,5),(1,6,0)]),(0,[(2,3,2),(1,5,0),(3,0,1)]),(0,[(2,3,2),(1,5,0),(2,6,4)]),(0,[(2,3,2),(1,5,4),(3,0,1)]),(21,[(0,0,4)]),(0,[(3,3,2),(1,5,0),(3,0,1)]),(0,[(3,3,2),(1,5,0),(1,6,4)]),(0,[(3,3,2),(1,5,0),(2,6,4)]),(0,[(3,3,2),(1,5,0),(3,6,1)]),(0,[(3,3,2),(1,5,0),(1,4,2)]),(6,[(1,4,3)]),(0,[(3,3,2),(1,5,4),(3,3,6)]),(0,[(3,3,2),(1,5,4),(0,0,4)]),(0,[(3,3,2),(1,5,4),(1,0,4)]),(0,[(3,3,2),(1,5,4),(2,0,4)]),(0,[(3,3,2),(1,5,4),(3,0,4)]),(0,[(3,3,2),(1,5,4),(3,0,6)]),(0,[(3,3,2),(1,5,4),(0,0,6)]),(0,[(3,3,2),(1,5,4),(1,0,6)]),(0,[(3,3,2),(1,5,4),(2,0,6)]),(0,[(3,3,2),(3,5,4),(3,0,1)]),(0,[(3,3,2),(3,5,1),(0,0,4)]),(0,[(3,3,2),(3,5,1),(1,0,4)]),(0,[(3,3,2),(3,5,1),(2,0,4)]),(0,[(3,3,2),(3,5,1),(3,0,4)]),(0,[(3,3,2),(3,5,1),(1,4,2)]),(0,[(3,3,2),(0,0,4),(1,5,6)]),(0,[(3,3,2),(0,0,4),(1,6,2)]),(0,[(3,3,2),(0,0,4),(3,6,1)]),(24,[(3,2,4)]),(0,[(3,3,2),(2,0,4),(1,6,5)]),(0,[(3,3,2),(2,0,4),(3,6,1)]),(0,[(3,3,2),(3,0,4),(1,6,5)]),(0,[(3,3,2),(3,0,4),(1,6,2)]),(0,[(3,3,2),(3,0,1),(1,6,5)]),(0,[(3,3,2),(3,0,1),(1,6,2)]),(0,[(3,3,2),(3,0,1),(1,4,2)]),(0,[(3,3,2),(1,4,2),(3,3,6)]),(6,[(1,4,3),(3,0,5)]),(26,[(1,0,1)]),(0,[(0,0,4),(1,5,2),(3,2,1)]),(0,[(0,0,4),(1,5,2),(3,3,6)]),(0,[(0,0,4),(1,5,2),(3,6,1)]),(21,[(0,0,4),(3,5,3)]),(0,[(0,0,4),(3,5,1),(1,6,2)]),(24,[(1,1,4)]),(24,[(3,1,3)]),(24,[(3,1,4)]),(18,[(3,0,4),(2,0,3)]),(0,[(1,0,4),(1,0,2),(3,4,6)]),(0,[(1,0,4),(1,0,2),(3,6,1)]),(18,[(1,0,4),(2,0,3)]),(0,[(1,0,4),(3,0,2),(1,6,4)]),(0,[(1,0,4),(3,0,2),(3,6,1)]),(0,[(1,0,4),(3,0,1),(1,6,2)]),(0,[(1,0,4),(1,4,2),(0,3,6)]),(0,[(1,0,4),(1,4,2),(3,3,6)]),(0,[(1,0,4),(1,4,2),(3,0,6)]),(0,[(1,0,4),(3,4,2),(1,6,0)]),(0,[(1,0,4),(3,4,2),(3,6,1)]),(0,[(1,0,4),(3,4,2),(3,2,1)]),(0,[(1,0,4),(1,5,2),(0,3,6)]),(0,[(1,0,4),(1,5,2),(3,3,6)]),(0,[(1,0,4),(3,5,2),(3,6,1)]),(0,[(1,0,4),(3,2,1),(1,6,0)]),(0,[(2,0,4),(1,5,3),(1,4,2)]),(0,[(2,0,4),(1,5,3),(3,2,1)]),(18,[(2,0,4),(3,5,2),(1,0,3)]),(0,[(2,0,4),(3,5,3),(1,4,2)]),(0,[(2,0,4),(3,5,3),(3,2,1)]),(0,[(2,0,4),(1,5,2),(3,4,2)]),(0,[(2,0,4),(3,5,1),(3,4,2)]),(0,[(2,0,4),(3,5,1),(1,6,2)]),(24,[(1,3,4)]),(0,[(2,0,4),(1,4,2),(0,3,6)]),(0,[(2,0,4),(1,4,2),(3,3,6)]),(0,[(2,0,4),(1,4,2),(3,0,6)]),(0,[(2,0,4),(1,4,2),(3,2,1)]),(0,[(2,0,4),(3,4,2),(1,6,0)]),(0,[(2,0,4),(3,4,2),(3,6,1)]),(0,[(2,0,4),(3,4,2),(3,2,1)]),(0,[(3,0,4),(1,5,3),(3,0,1)]),(0,[(3,0,4),(1,5,2),(3,0,2)]),(0,[(3,0,4),(1,5,2),(3,2,1)]),(18,[(3,0,4),(1,0,3),(3,4,6)]),(0,[(3,0,4),(1,0,2),(3,4,6)]),(0,[(3,0,4),(1,0,2),(3,6,1)]),(0,[(3,0,4),(3,0,2),(1,6,4)]),(0,[(3,0,4),(3,0,2),(3,6,1)]),(0,[(3,0,4),(3,0,2),(3,0,1)]),(0,[(3,0,4),(3,0,1),(1,6,2)]),(0,[(3,0,4),(3,2,1),(1,6,0)]),(0,[(1,0,2),(0,3,5),(3,5,1)]),(0,[(1,0,2),(3,3,5),(3,5,1)]),(0,[(1,0,2),(3,3,5),(1,6,4)]),(0,[(1,0,2),(3,3,5),(3,0,1)]),(0,[(1,0,2),(3,3,5),(1,4,2)]),(0,[(1,0,2),(3,0,1),(1,6,2)]),(0,[(1,0,2),(3,0,1),(3,4,2)]),(0,[(1,0,2),(3,0,1),(3,4,5)]),(0,[(1,0,2),(1,4,2),(3,5,1)]),(0,[(1,0,2),(0,4,5),(3,5,1)]),(0,[(1,0,2),(3,4,5),(3,5,1)]),(0,[(1,0,2),(3,4,5),(3,6,1)]),(0,[(1,0,2),(3,4,5),(3,2,1)]),(0,[(2,0,2),(1,5,3),(2,6,4)]),(0,[(2,0,2),(1,5,4),(3,2,1)]),(0,[(3,0,2),(1,5,3),(3,0,1)]),(0,[(3,0,2),(1,5,3),(1,4,2)]),(0,[(3,0,2),(1,5,4),(0,3,6)]),(0,[(3,0,2),(1,5,4),(3,3,6)]),(0,[(3,0,2),(1,5,4),(3,0,1)]),(0,[(3,0,2),(3,0,1),(1,6,2)]),(0,[(3,0,2),(3,0,1),(1,4,2)]),(0,[(3,0,2),(1,4,2),(0,3,6)]),(0,[(3,0,2),(1,4,2),(3,3,6)]),(0,[(3,0,1),(1,5,3),(2,6,4)]),(0,[(3,0,1),(3,5,3),(1,6,4)]),(0,[(3,0,1),(1,5,4),(3,3,6)]),(0,[(3,0,1),(3,5,4),(1,3,6)]),(0,[(3,0,1),(3,5,4),(1,6,2)]),(0,[(3,0,1),(3,5,4),(3,6,2)]),(0,[(3,0,1),(1,5,2),(3,3,6)]),(0,[(3,0,1),(1,5,2),(3,4,6)]),(0,[(3,0,1),(1,5,2),(0,3,6)]),(0,[(3,0,1),(1,5,2),(0,4,6)]),(18,[(2,0,3),(1,5,4)]),(0,[(3,0,1),(0,4,2),(1,5,6)]),(0,[(3,0,1),(0,4,2),(1,3,6)]),(26,[(3,0,3)]),(0,[(3,0,1),(1,4,2),(0,3,6)]),(0,[(3,0,1),(2,4,2),(1,6,3)]),(0,[(3,0,1),(3,4,2),(1,6,5)]),(0,[(3,0,1),(3,4,2),(1,6,3)]),(0,[(3,0,1),(3,4,2),(1,6,0)]),(26,[(3,4,1)]),(26,[(3,0,1)]),(0,[(1,4,2),(0,3,5),(3,3,5)]),(0,[(1,4,2),(0,3,5),(3,2,1)]),(0,[(1,4,2),(0,3,5),(0,0,5)]),(0,[(1,4,2),(0,3,5),(3,0,5)]),(0,[(1,4,2),(3,3,5),(1,6,4)]),(0,[(1,4,2),(3,3,5),(0,0,5)]),(0,[(1,4,2),(3,3,5),(3,0,5)]),(0,[(1,4,2),(3,3,5),(3,6,0)]),(0,[(1,4,2),(0,0,5),(3,2,1)]),(0,[(1,4,2),(3,0,5),(3,2,1)]),(0,[(2,4,2),(1,5,0),(3,2,1)]),(0,[(3,4,2),(1,5,0),(3,6,1)]),(21,[]),(0,[(0,3,0),(1,5,4)]),(0,[(0,3,0),(1,5,2)]),(0,[(0,3,0),(3,5,1)]),(18,[(0,2,0),(1,2,0)]),(18,[(0,2,0),(1,0,3)]),(18,[(2,0,2)]),(18,[(3,0,2)]),(0,[(0,3,0),(1,4,2)]),(0,[(0,3,0),(3,2,1)]),(20,[(0,2,0)]),(18,[(1,2,0),(0,2,4)]),(0,[(2,0,4),(1,5,3)]),(0,[(1,3,0),(3,3,4)]),(0,[(1,3,0),(1,0,4)]),(0,[(0,3,4),(1,5,0)]),(18,[(1,2,0),(1,0,4)]),(0,[(1,3,0),(3,0,4)]),(0,[(1,3,0),(1,0,2)]),(0,[(1,3,0),(3,0,1)]),(0,[(1,3,0),(2,5,4)]),(18,[(1,2,0),(0,5,4)]),(0,[(1,3,0),(1,5,4)]),(18,[(1,2,0),(2,5,4)]),(0,[(3,3,4),(1,5,0)]),(0,[(1,3,0),(1,5,2)]),(0,[(1,3,2),(3,0,5)]),(0,[(1,3,0),(2,5,2)]),(0,[(1,3,0),(2,4,2)]),(0,[(1,3,0),(3,2,1)]),(0,[(2,3,0),(1,5,4)]),(0,[(2,3,0),(1,5,2)]),(18,[(2,2,0),(1,5,3)]),(0,[(2,3,0),(3,3,4)]),(0,[(2,3,0),(1,0,4)]),(0,[(2,3,0),(1,0,2)]),(18,[(2,2,0),(1,0,3)]),(0,[(2,3,0),(3,0,1)]),(0,[(2,3,0),(1,4,2)]),(0,[(2,3,0),(3,2,1)]),(18,[(3,2,0),(1,5,4)]),(0,[(3,3,0),(1,5,4)]),(0,[(3,3,0),(1,5,2)]),(0,[(3,3,0),(3,5,1)]),(18,[(3,2,0),(1,0,4)]),(18,[(0,2,0)]),(0,[(3,3,0),(1,4,2)]),(0,[(3,3,0),(3,2,1)]),(18,[(0,2,4),(2,1,5)]),(18,[(0,2,4),(1,5,0)]),(0,[(0,3,4),(1,5,2)]),(18,[(0,2,4),(1,5,3)]),(0,[(0,3,4),(3,5,2)]),(0,[(0,3,4),(3,5,1)]),(23,[]),(0,[(0,3,4),(1,0,2)]),(0,[(2,3,4),(1,0,2)]),(18,[(0,2,4),(1,0,3)]),(0,[(0,3,4),(3,0,1)]),(18,[(2,2,4)]),(18,[(3,2,4)]),(18,[(0,2,4),(1,4,3)]),(0,[(0,3,4),(3,2,1)]),(0,[(1,3,4),(1,0,4)]),(0,[(1,3,4),(2,0,4)]),(0,[(1,3,4),(3,0,5)]),(0,[(1,3,4),(1,0,2)]),(0,[(1,3,4),(2,0,2)]),(0,[(1,3,4),(3,0,1)]),(0,[(1,3,4),(1,4,2)]),(0,[(1,3,4),(1,5,2)]),(0,[(1,4,2),(3,3,5)]),(0,[(1,3,2),(3,4,5)]),(0,[(1,3,4),(2,5,2)]),(0,[(1,3,4),(3,2,1)]),(0,[(2,3,4),(1,5,0)]),(18,[(2,2,4),(3,5,0)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(0,0,4)]),(0,[(2,3,4),(1,0,4)]),(0,[(2,3,4),(2,0,4)]),(18,[(2,2,4),(1,0,3)]),(0,[(2,3,4),(2,0,2)]),(0,[(2,3,4),(3,0,1)]),(0,[(2,3,4),(2,4,2)]),(0,[(2,3,4),(3,2,1)]),(18,[(3,2,4),(1,5,0)]),(18,[(3,2,4),(3,5,0)]),(0,[(3,3,4),(1,5,2)]),(0,[(3,3,4),(0,3,2)]),(0,[(3,3,4),(3,3,2)]),(0,[(3,3,4),(1,0,2)]),(0,[(3,3,4),(3,0,1)]),(0,[(3,3,4),(3,2,1)]),(0,[(0,3,2),(1,5,0)]),(0,[(0,3,2),(1,5,4)]),(0,[(0,3,2),(3,5,1)]),(0,[(0,3,2),(1,0,4)]),(0,[(0,3,2),(2,0,4)]),(0,[(0,3,2),(3,0,1)]),(0,[(1,3,2),(0,0,4)]),(0,[(1,3,2),(1,0,4)]),(18,[(1,2,3),(1,0,4)]),(0,[(1,3,2),(2,0,4)]),(0,[(1,3,2),(3,0,4)]),(18,[(1,2,3),(0,0,5)]),(18,[(1,2,3),(3,0,5)]),(0,[(1,3,2),(3,0,1)]),(0,[(1,3,2),(1,4,2)]),(0,[(1,3,2),(3,4,2)]),(18,[(1,2,3),(3,4,5)]),(0,[(1,3,2),(3,2,1)]),(0,[(2,3,2),(1,5,0)]),(0,[(2,3,2),(1,5,4)]),(0,[(2,3,2),(1,0,4)]),(0,[(2,3,2),(2,0,4)]),(0,[(2,3,2),(3,0,1)]),(0,[(2,3,2),(3,2,1)]),(0,[(3,3,2),(1,5,4)]),(0,[(3,3,2),(3,5,4)]),(0,[(3,3,2),(0,0,4)]),(0,[(3,3,2),(1,0,4)]),(0,[(3,3,2),(2,0,4)]),(0,[(3,3,2),(3,0,4)]),(0,[(3,3,2),(3,0,1)]),(0,[(3,3,2),(1,4,2)]),(0,[(0,0,4),(1,3,5)]),(18,[(0,0,4),(1,5,3)]),(0,[(0,0,4),(1,5,2)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,0,4),(3,5,1)]),(18,[(0,0,4),(1,0,4)]),(18,[(0,0,4),(1,0,3)]),(18,[(2,0,4)]),(18,[(3,0,4)]),(0,[(0,0,4),(3,2,1)]),(0,[(1,0,4),(1,3,5)]),(0,[(1,0,4),(2,3,5)]),(18,[(1,0,4),(3,2,5)]),(0,[(1,0,4),(3,3,5)]),(18,[(1,0,4),(2,0,4)]),(0,[(1,0,4),(1,0,2)]),(18,[(1,0,4),(1,0,3)]),(0,[(1,0,4),(3,0,2)]),(0,[(2,4,2),(1,5,0)]),(0,[(1,0,4),(3,0,1)]),(0,[(1,0,4),(1,4,2)]),(0,[(1,0,4),(3,4,2)]),(0,[(1,4,2),(3,0,5)]),(0,[(1,0,2),(3,4,5)]),(0,[(1,0,4),(2,5,2)]),(0,[(1,0,4),(3,5,2)]),(0,[(1,0,4),(3,2,1)]),(18,[(2,0,4),(1,5,2)]),(0,[(2,0,4),(1,5,2)]),(0,[(2,0,4),(3,5,1)]),(18,[(2,0,4),(1,0,3)]),(18,[(0,0,4)]),(0,[(2,0,4),(1,4,2)]),(0,[(2,0,4),(3,4,2)]),(0,[(2,0,4),(3,2,1)]),(0,[(3,0,4),(1,5,3)]),(0,[(3,0,4),(1,5,2)]),(0,[(3,0,4),(1,0,2)]),(18,[(3,0,4),(1,0,3)]),(0,[(3,0,4),(3,0,2)]),(0,[(3,0,4),(3,0,1)]),(0,[(3,0,4),(3,2,1)]),(0,[(0,0,2),(1,3,5)]),(0,[(0,0,2),(1,5,4)]),(0,[(0,0,2),(3,5,1)]),(18,[(2,0,3)]),(0,[(1,0,2),(0,3,5)]),(0,[(1,0,2),(3,3,5)]),(0,[(1,0,2),(3,0,1)]),(0,[(1,0,2),(1,4,2)]),(0,[(1,0,2),(3,4,2)]),(0,[(1,0,2),(0,4,5)]),(18,[(1,0,3),(3,4,5)]),(0,[(1,0,2),(3,5,1)]),(0,[(2,0,2),(1,5,3)]),(0,[(2,0,2),(1,5,4)]),(0,[(2,0,2),(3,5,1)]),(0,[(2,0,2),(3,2,1)]),(0,[(3,0,2),(1,5,3)]),(0,[(3,0,2),(3,5,1)]),(0,[(3,0,2),(3,0,1)]),(0,[(3,0,2),(1,4,2)]),(0,[(3,0,1),(1,5,3)]),(0,[(3,0,1),(3,5,3)]),(0,[(3,0,1),(1,5,4)]),(0,[(3,0,1),(3,5,4)]),(0,[(3,0,1),(1,5,2)]),(0,[(3,0,1),(3,5,2)]),(0,[(3,0,1),(0,4,2)]),(0,[(3,0,1),(1,4,2)]),(0,[(3,0,1),(2,4,2)]),(0,[(0,4,2),(1,3,5)]),(0,[(0,4,2),(1,0,5)]),(0,[(0,4,2),(3,5,1)]),(0,[(1,4,2),(0,3,5)]),(18,[(1,4,3),(0,2,5)]),(18,[(1,4,3),(3,2,5)]),(0,[(1,4,2),(0,0,5)]),(18,[(1,4,3),(0,0,5)]),(18,[(1,4,3),(3,0,5)]),(0,[(1,4,2),(3,2,1)]),(0,[(2,4,2),(1,5,3)]),(18,[(2,4,3),(1,5,0)]),(18,[(2,4,3),(3,5,0)]),(0,[(2,4,2),(3,2,1)]),(0,[(3,4,2),(1,5,3)]),(0,[(3,2,1),(1,5,0)]),(0,[(0,3,0)]),(0,[(1,3,0)]),(18,[(1,2,0)]),(0,[(2,3,0)]),(0,[(3,3,0)]),(0,[(0,3,4)]),(18,[(0,2,4)]),(0,[(1,3,4)]),(18,[(1,2,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(0,[(0,3,2)]),(0,[(1,3,2)]),(18,[(1,2,3)]),(0,[(2,3,2)]),(18,[(2,2,3)]),(0,[(3,3,2)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(18,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(18,[(1,0,3)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(3,0,1)]),(0,[(0,4,2)]),(18,[(3,3,4)]),(0,[(1,4,2)]),(18,[(1,4,3)]),(0,[(2,4,2)]),(0,[(3,4,2)]),(0,[(3,2,1)]),(0,[]),(18,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[13,14,15,19,21,23,29,30,31,33,35,41,45,46,47,51,53,55,61,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,20,22,24,25,26,27,28,32,34,36,37,38,39,40,42,43,44,48,49,50,52,54,56,57,58,59,60])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[11,4,3,13,6,30,37,23,2,34,199,211,35,74,36,0],[15,32,117,24,33,42,16,51,64,555,80,9,65,41,18,17],[40,60,95,67,321,136,302,561,38,66,575,121,202,309,132,19],[220,326,457,22,227,138,288,255,52,216,626,106,120,21,143,317],[139,703,704,134,166,410,322,581,830,768,141,272,828,73,1062,271],[320,805,835,76,210,567,688,786,84,203,327,761,57,68,301,331],[610,747,773,806,807,812,836,69,78,129,613,673,734,769,819,826],[827,1033,155,158,201,228,617,627,791,798,813,815,825,834,839,872],[890,1015,1043,128,351,564,570,579,611,638,689,690,707,780,809,818],[837,838,831,857,70,899,926,930,1010,1017,1037,1155,1156,1187,1229,1230],[1237,303,332,334,562,574,605,614,700,708,755,775,788,795,803,820],[823,824,843,846,851,852,854,869,887,892,894,902,925,932,1008,1009],[1063,1066,1077,142,1157,1159,1196,1231,1233,208,222,236,344,441,454,578],[592,623,630,635,656,699,712,715,721,726,745,771,777,785,787,789],[821,841,810,816,817,840,58,874,877,878,885,889,891,895,896,898],[903,904,908,915,927,978,990,991,997,1012,1013,1014,1020,1039,1040,1042],[85,1046,1047,1048,1056,1060,1064,1065,1070,1093,1108]]
def rd3:=mD WD WP 15 30 [0xfd155f6f143c008f5c30fd156babb3]
def rx3:=t16 rd3
def rd4:=mD WD WP 219 6 [0xb2b1f191b43b2b181f5d3b80f421b43b3b12f35d03b1f0e1d353b1c414f7d3b1f4221b43b1c3f0e153b1f7e21b43c0b121f5b3fd1bcb9b1fd1bd1563b1f6f14b,0xb3b3b12fd12353f0ab3fb6213f0afd1be2143f0afd155bef0ab1fd1bd163fd157b1f6f143f0ab3b12fd1233b12fd124153cbb12babb3fa1b12153b1f0214bb30,0x8f5cb663c008c7b43708f5c53b2081f5c3f28014f513081f7fbb3f5e081a081fd125acbf2802ba3f02f280143c0b702f5c370fd156ba53b70f29babb3fd1bf0d,16712515]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 423 5 [0xb20cd1f5d43fd1580214bb3021fd159ac27b12153c202f0eac2b1f191563b1f1915b49b2b1f191453b2c2b1819b181f5d563b2b181c1b43c2f1901d063c2f19d,0xb0153b2f19014d03f1ef1901453f1ef19014d03b2f19081b43f1901f4a63b2c2081d03f1ec208153f1ec2081d03f70708c153b2f700819c008bac19708c1fb79,0x8bac15bb3c0c2081530f421c149c20f0e1c19c20815bb3c2708c753b2081f5d43b2081f5d3c0c202ba53c202ba5bb3f52b20c814302c745bb3021f01fd27953,0xc270f5319fd1c002149fd1c0021f019c202c75bb3c270ddc753021f35f01f4a3fd1262145bb3021fd27a453b3b808f009b8f2601b463081f43b69c0b8081b43b,0x80f4214537081f439b2081f43b43b8081f009b8f7e01453b2b3b1219c9b121563b12145fb83b12145fb93b1fba14563b1d61d3ab1d6c31ab2b1d621b43b2b3b1,138499]
def rd5_1:=mD WD WP 426 31 [0xf1eb3b12153b1f0214d063c9b121ac0b1214d03b1214bb9b12145f7d3b121f004d03b121f35453f1eb3b121d03fd15ab121497b121d79b1214d0f7d3f1eb1fd1,0xc114d03b121f35ab3b1f4b2153b1fbb21563b2b3b1ca213c9b1ca2163c0b1ca2143b1fbc21453b1ca214bb37b1ca21b43fd1c2b1ca2143b3b1caf4b213b1cafb,0xb2163b1cafbc21437b1ca21d73b1f02db1453c9b1db2197b181d39b1f5e81563b1c4f0e1453b1c4814bb3b3b1f442153b1f2621b463c0b1821b43b1f4221453b,0x12f0e1d79fd127b12149b12f0e15b43b1f28214537b1c3819b2b1c381b43b1f442ab1821f00afbdb121453b1f7ebeb12145fd27b3b2b121fd14e53b121fd1c35,0x63b12145fd27c3fd1c4b121563b121f5bb697b121f5b53b2b121f5b3b3b12fbe153f0ab3f1f2163f0a7f1f2143b1fd1c521563b2b3f1fb1213c9f1fb12163c0f,0x1fb12143b1fd1c621453f1fb1214bb3]
def rd5_2:=mD WD WP 412 73 [0xb121fd15bf5b63fd1c4f1fb1219fd1bcf1fb12143b12fbe1f5b37f1fb12b5b3f1fb12fbe13f1fb1fd1c52163f1fb1fd1c621437f1fb121d73b3b1f6f15637b1f,0x6f1453b121fd123afa2b3b1219f0ab2b3b1213f0afd15c21463f0ab1f02b5f0ac9b1219c0f0ab12143fd157b121453f0ab1214bb3f0afb62143f0ab121f00af0,0xab3b1f6f163f0a7b1f6f143f0ab1fd27d1463f0ab121fd1c39fd27ef0ab12143fa2f0afb6b5fa2f0ab1fd27faf0ab121fd1239fa2f0ab3b1213fd157f0ab1214,0x3f0a7b121d73fd15cfa321453fa3b1f02b5c9fa3b1219b1214bbcf3f8bb1215637b121d353b3b12f3119b1f5e21563b1f8021453b1c4214bb3b1f02ba1563fbf,0xb12b5c0b12ba153b121f8c563b12ba1f1c53cb7b12ba97b121fb79b12ba15bb3b12ba1f0053b12145f363b3b1c31563b2b3b121b43b3b121f3953b2b3c6b1213,0xb2b3b1dd153b1c815f1763b2b3b1c8153fa4b3b12ab3fd128beb3b1215f363b3b1f021563]
def rd5_3:=mD WD WP 413 117 [0xc0b3b12153b3b121f1c9b3b1215bb3b3fc0b12153b3fb6beb3b121f009c9b1f321563c0b1f321453b1f021de563c9b1f021ac0b1f0214537b9b1f0214b463b12,0x14bbb63c97b12153c0b1214b43c0c6b12143c0b121de53c0c9b1219c9b121fd1299b2c9b1219fd1beb12149b12145bb37b121f1553b121f1c4b43cbb1214bb3f,0xd15db121d753b12145fd2803b12f301d753b121d75bb3b12f1d1afd155b1214537b1c3b5d57b12af45b121ab2b1c314b43b121f00ab121fd281453fd282b121a,0x8c7b6b463c008c7453708c7d7908c745bb3708c75b43081f5c563b2081c7b43c0b7081902f35f064d03f28021453ca0214fb83caf2802143f81081d353c4081,0x4fb830f4421f06b43ca0214fb93ca0214fd283308fa51d353c40814fb93d602f35453f7e0214d03d602f35afbadb01453d6db01d39d60f4421b43]
def rd5_4:=mD WD WP 399 113 [0xfbdd602453f1eb3ca0213fbc0214d03ca0214f7d3ca021f3543b30f4421d03b3082f35530f42214d03f280be0821f35b43fbd0214d03b3082f359fd15aca0214,0x302f354bcd03fd28402149b302f35ac9cadb0213ca0f422143fd127ca0b5ca02f0e1b43cafbbdb0213f5edb08153f717bef71fd12abefd12b0214bb3f280214c,0xf30214f51bb302f0e1d353c4f2802143081fd2855630f0e14f51530814f51bb3081f0cf1463081fd28659081f0c4bb3f27708453fd12c081d39708f2caf27708,0xa08f0e1a7081f7f9fd1c7b9c408ba1bb37f5e08153b3c4081bb3c40814f7d3c4081d7bb3c408f1d197081fd1255308fd15e14bb3c4f28081430821f00f143082,0xfd124153cb082babb3f2802ba153fa1082afd1c802149b20c8f8d19b3fd1c802ab3f28bec0fd1c921490fd287bef260214bb3ca0fd1ca2143]
def rd5_5:=mD WD WP 417 126 [0xf260214fb93f020814bb3f280214b630f42214b4308f422190bec60f4221430f42214f7d302fd12d14bb30fd28821453cbf2802143c308f0e153c30f0e149d50,0x2f0eaf28021d79f2802f1d197081fa69fd2892145bb3f280fd12e2153081fa65bb3f7e0214b43b208dff0313b2081f3eb43fbd08219f7eb902c74f54bb302c74,0xfd1cb5302c74f3fbb3702c7d353b702f5cb663c0b702c7b43fd10b02c7d753b7702f5c9b2b7021f5c302c74bbcf3f8002c7453c402c74bb302bac75902c745fd,0x15f3c002c74b43c0c602c7437f8e0c745370f53c7d797f8e0b502f1dc75bb302c745fd28a37c30c7453f4502b570f5fb5b202fd1cc14302d84f54bb302d84f3f,0x9702d8d353c0b702d8b4302d84bbcf3c402d84bb3c002d84b43c0c602d8437c30d8453b7021f00f1430fd156ba1563b770f29ba53b7cb02babb3b7fa102153]
def rd5_6:=mD WD WP 404 14 [0xfd28b0214530214f55bb3fd16002149b70f29b502fd28c4597fd1cd02453b7702fd1ce9b2b70dff0313d901f0c4bb3f277d90453fd1610214bb3f3702baa0c81,0x4cff3630c814bbcf30214f8ff3630214f8fbb30f3a14bbcf3f37f4502143f900c814537c30f2caf277c30a70f231d3970c8b570f53b57c30f2caf277c30af277,0x2f2c9702f2cd3f143fd28d021563f27702fd1cf53f27702fd1d09021f7f4bb3c40f231af5e02b5c40c8b50fd1d12b5c40f53b5021fd125af460fd15e2143c40,0xfd1d214bb3c0c602babc3c0f7202143c0021f60902f29ba4bb37f610ba453b2f72c30143fa10214b43fd28e021453fa7b20c81430c814f73f3630c814bbf7330,0xc81fd162b66370c81fd16253fd12f0c814bb3c00c814b43c0c60c8143d570c84537fd13001ac502f294bb3c57f6104530f56fd28f1563c502fa84bb3b2c301f6,0x43c0c9021f403]
def rd5_7:=mD WD WP 142 124 [0xc0fd1d3021430f322fa8ac00214fd131302fd1d4b5f620fd2901463c902fa8143c9fd1d502af3b02c75f203f3b702c753d570f56490fc12fa8143f460bef910f,0x531453702f2cfa69fd163702afd1630245bb302f2cfa6afd16302b5fd291214ab20f47df1430dffd1d6f03a0dff031fd1d790dff031f009fd1bf0df14b43]
def rd5:=(((rd5_0++rd5_1)++(rd5_2++rd5_3))++((rd5_4++rd5_5)++(rd5_6++rd5_7)))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 461 31 [0xb2fd1d821453c00214fa090214fa05bb3b20c81453c2f2f01c1563b2f2f01c1453c9f2f021563c0f2f021453fd2920214563f2f021f159f2f021f1c453f2f021,0x45bb3f2f021f00453c2f63021b0f63021d39f630214f159c20fd1d921563c20fd1d91c19f9201c1490cd1f5dab20cd1c14b437fd1580214530cd214bbcf37021,0xfd159453fd1da021d356370cd21d353c40cd214bb3b2fd1db021453fd29302145630cd2f004bc53c00cd214b43c0c60cd21430cd21f1c4b43b802145bb37f920,0x214537c30cdad570cd2970fd1dc219c3f92014563b2f920214b43b2f92021453b2c30cd14b430cd21f009fd294021453c2f70021563b3b121c197b121c1453c2,0xb1215637f19021453c2021d063c2db0215302f0e1c149c270821b0b1f191c14563b1f191ac2b181c1ac2b1819b181c15b49b2b181c1453f1901c14d063f19db0,0x1c1453c2f19081563c2bef190145d09]
def rd6_1:=mD WD WP 448 125 [0xf19014d063f19db01453f190815b463b2f190814537f1901c19f1901f01563c20815d09b2081c14d03f1e081c1453c2081c1d063c20819f1e081c14d03c2ca08,0x163c2db081c153c2db081b0f70081c1563f700819081c1f14908bac15b69708bac153b208ba1ab2b308af2601c14563c20815b6b0c9081c15b0c0081c14530f0,0xeb57081c1d79081c145bb3c27081c153c27081b0081c1f4a63fd29501459c2081c7ab2c208153081f5d4563b2081c14b43081f5d563b2081c1b43081fd1dd563,0xb7c2702153f70702c14b0b2f700219c2021f1463c2f4c02153c202ba5b663c002bac1453702c14fb7b002bac145bb3c2702bac153c2702bab0b2c202ba19fd29,0x60214563fd16402ba19f52b202ba143c20f231563c20c81c1ac20c8190c8145fd1329f520c8145b0b20c81c1453c2021f12b00214fd297563f52b2b302143]
def rd6_2:=mD WD WP 430 16 [0xf520f3a14563ce02c7a702c7453c502c145bb3c2fd298021563c9021f019c0021f01453fd299021f01563c0021f0153c0c202149c2021fd29a563c0c20215302,0x1f015f203c20214ac20219c2fd29b021563cec202c7970f531c14537021f01d7b0c270219fd29c70214b0c2702f1d1b0021f0145bb3021f019c20214ac20219c,0x27021453c27021f01b0021f01c1fd165b0c27021b07021f01fd1659b9f81021f0197021f01f4a3fd1de7021f0137021f0153c270dd149c2702c79c27fd29d021,0xb0fd29ec27b5c270dd9c2702c79c2021f4a63c2fd13302153b2021f01b43b2021f01f4a3fd1df021f0153fd16601f01f4a63fd16702befd1df021f01f4a3c20d,0xf1563b2c2021b43c20dd1c7563fd1e0b2c20213b2021f5d437fd12621453b2b9fb502145bb3c00214f6c530214f6c5f2030214f6c5bb3fd29f0214563f640214,0x5bb3f0201f744563]
def rd6_3:=mD WD WP 471 50 [0xc0021f74453021f1ca021f7445bb3021f00f74453b80214fc2bb30214f15fc263b802145fd2a03b8021fd1684bb3b80815f1763b2b3b808153b8f26014563b80,0x81b6b4b0c9b80815b0c0b8081453b80f0eab87081d79b808145bb3b870815b43081f435b463081f435b0b2b8081b43b8081f00453b80fd1e114563c0b8d90145,0x3b8d90145bb3b80214bbcf3021fd1e2d3563b87021d353b8f800214b0b8c40214bb3b802145f363b3b802f00453b8f02014b463021f434b6b0c0b80214b43fd1,0x690214b663c0c6b802143fd2a10214563b80f2914b4b0021fd2a245b0b8021f1c4b43cb021f434637021fd2a3453b87f8e0197021f439b87c3019fd169702ab8,0xf45beb870f5fac301f434563b2021f434b43b2021f43453b2b8c3014b43b8021f009c00214f57530214f575bb3b2021f57b43fd2a40214563c902f4919c002f4,0x9145302f49145bb3b202f491b43b12f9314530214bc5fd16a3]
def rd6_4:=mD WD WP 439 11 [0xc502145fd16a3c0c5f0402453c5f040245bb3b3b121563b12145fc39f81b121453b2b121f06ab12145fd16b63b12fa51453b1d6c414563b1d6215b4b0b2b1d62,0x1453b3b1215d063b1214d0b6b07b12145d03b2b1214b0f1eb121453b3b121d063b1214d0fc397b1214d03f1eb9b121f654563b1f4b21453b3b1ca21563b1ca21,0x4b6b07b1ca21453b1ca21b463b2b1ca2143b1ca21f65463b1caf4b2143b3b1ca21637b1ca2143b3b1db2153b1db2145b63b181f0c4563b181d39b3b1c481a7b1,0xc481453b18dd1563b18215f179b2b3b182153b1f26214563b1f028b5b1821b6b4b0c9b18215b0c0b18214537b12f0eab97b1821d79b182145bb37b18215b43b1,0xc3815b463b1c3815b0b2b1821b43b1f4421453b1821f00ab1fd13d14563b12145fd2a59b12fd2a61453b2fd1e3b12b5b121fd14e563fd1e4b1214afd2a7b1214,5751763494329]
def rd6_5:=mD WD WP 439 30 [0xb121fd15b4563b121f5b9b12fbe1453f0af1f21463b3f1fb12159f1fb1214b6b07f1fb121453b2f1fb12143f1fb121fd15b463f1fb121f5bb0f1fb12fbe143b3,0xf1fb121637f1fb12143b1f6f14563fa2b121453f0ab3b121563f0ab1214b6b0f0a7b121453f0ab2b12143f0ab1f6f1463fd1e4f0ab12b5fa2f0ab12143f0ab3b,0x12163f0a7b12143b3fa3b12153fa3b12145b63b3b1215cf637b12145cf3b121f0c4563b121d39b12f311453b3b1c4215637b1c421453b12ba15b663cbb12ba15,0xb07b12ba153b2b9b12145f9463b2b1214bc53b1dd14563b12145f179b1214f1253b3b1215b463b3c6b1215b0b2b3b121453b3b12dd1563b3b1b5b3b1c8b5b3b1,0x215f179b3b121f7a5b0b3b121f1253b3b1215b663b3cbb1215b0b37b12153b2b3bef95b12149fd15cb1214563b1f32145b6b0b1f02beb1f02145b07b12145b63,0xb1214b6b463c6b1214b6b0b121de59]
def rd6_6:=mD WD WP 436 101 [0xc9b1214563c9b1215b6b0c9b1215b0b2b12145b63c0b9c0b121453b12145b663b12145f203ceb2b121453b1214f15563b121ab121f1c453cb7b121acbb1214b4,0x637fd15db121453b97b12f30b57b1214d7b07b12197b12f1d197b12145bb3b97b12f8214537b12145b43c67b121453b1c3145b463b1c3145b0d5b12beb2b1214,0x5b43b2b1214b0b121f334563b1214f3953b2c6b12143fb6b121453b121f00a08c745b663708c7453081c75b463b2081c74530814f55563b7081b6b4b0c0b7081,0x453b77081d7b0b708145bb3b770815b43b2b7081b0b2021f064d03f1eb9ca0214fc363f81ca021453ca021f06b463b2ca021f0643ca02f65f06463ca0f4b21f0,0x643f81ca021b008f0cf0645630814fd2a89081f06d39f81c4081453b2b30821b0f260214563c90821902f0e1453082145fb83]
def rd6_7:=mD WD WP 469 14 [0xc3081f06563b20821f06b430f4421f06453021f06d3563021f0645bb3021f0645fb83c301f064563b2021f064b43b2c6021f0643ca0214fd16b63ca02fa51453,0xca02fa5143c408fa51453082145fb93b2d60214d03f1ed6021453f1ed60214d03d602f654563d60f4b21453d6ca021b463b2d6ca02143caf26021463d6ca02f6,0x59d6ca0f4b2143d6c4db01453fba0814563d6014f519d608f0c49d6081d39d6c30819b2d60821b43d60f4421453fba0214563d602f0cad6021d39d602f311453,0xd6c3014563d5d602ab2d60214b43d602f334563d60214f3953b2c6d602143021f654d063b3ca02197ca0214d03f1eca02143b2b30821d03f1eb3082153f26021,0x4d063f0208b5c908219c008214d0302f0e145b008214bbb0082145f7d3c3081d063f1e0821b43b2b90f44214d030821f00a0821f3545308dd1d063f1eb30821d,0x3fd15a08214b0]
def rd6_8:=mD WD WP 440 119 [0x702f0e14d03b970821d7908214d0f7d3f1e0f44214d03f1e08fd1c1a0821f359b20214bcb0b2b30214b0021f009f1e0214bc90dd14d063f1eb30214d03021f35,0x90821f65b463b308f4b215308f4b21b43b3cadb02153cadb0214b63cadb021b43fbb0821563ca0821f17b0b2b3ca08213c9ca082163c0ca082143fbc0821453c,0xa02f0eaca08214bb37ca0821b43cadb021f6543fd1c2ca0821b0b3ca08f4b213b3cadb09cafbb082163cafbc0821437ca02f0e9b97ca0821d73ca0214f1237ca,0x214d73db081f0c453db081d3b0b3c4db0819db08dd9f26db02149f02db08ac9db0821b0c3db089fd2a902149db021d39db0dd149b3c6db0219db0214f15b0c0,0x814f18b00814f185bb3b3081f585637081f58453f71081f58563f710819fd12a081f5845308fd1e61563b3708f2b153708f2b1d7b07fd12b0214b0]
def rd6_9:=mD WD WP 459 125 [0xfd12b021b46302f0e145cf308214bbb0b3021f5156370214f5153f8b08215630821f0cb4b070821d353b3082f311b0082f311b43f5e0821563f800821453c402,0xf0eac408214bb3b3081f5156370814f515308ba1f0c563b308b57081f0c453081fd16cf0c563f8b081af90081f0c453081f0c4b463f2708145b070814d35308f,0x2c1d3563f2708b57081d353081f7f563c4081f1497c408ba153f5e081563c408f8db5b37c408153c408f0e14b07c4081d7b07c408f1d1b07c40814bb3b97c408,0x14b43cb0821f1463b20821f143fd166081f146370821f143f66b9f0208ba1563fbf082ac0082ba1530821f8c563082ba1f1c53cb7082bab070821fb7b0082ba1,0x5bb3082ba1f0053b2fd1e70214b0c3081bc563b20821bcb43fd2aa0214563b202f8d1453082145f363b3c3081563b2b30821b43b30821f3953b2b3c608213]
def rd6_10:=mD WD WP 458 10 [0xc8f8d1563b2b302f8d153b208b508dd1f12b0b2b308dd197be08c815f1763b2b308c8153fa4b30829fd16d821563b3fd128082153b308215f363b3f02081563,0xc0b3082153b30821f1cb0b308215bb3b3fc0082153b308f44ab30821f00b00214f55563fd1c92145b6b0c00fd1e821453f260821b463c0f26021453f260fd1ca,0xb57f260b5f260214b463f260219c6f2602149b2f26021453c908f321563c008f321453f02081de563c9f020819c0f020814530814fd2ab5637f02081453f0208,0x14b46302f0e145b6308214bbb0c97082153c008214b43c00821b0c0c6082143c00821de53c0c90821b0c90821fd129b0b2c90821b00f422145b6308f42214530,0xbe082145bb3b20fd1e921453f3b081563fa90214a702fd12d145302fd12d14b46370821f15530821f1c4b430821f1cb0cb02f0e1453cb08214bb3cb70821b430,562387081043]
def rd6_11:=mD WD WP 450 3 [0xfd1270821453082f0e15b4302fd2acf0e1453fd12702b502f0e145b43c602f0e14537fd2ad2a082f301d790821d75bb3082f1d1970821fd10e37f280214537f9,0x108ab702145bb30fd2aebef280821453f2802145bb3f2802145308fc1145bb3f9108b57c3081453d5708297c3081b07082f039f45082149b2c30814b43081f3e,0x45630821f004b43b2b7021b008dff031563b208df1b43081f3e5b463c308f0315b0d5c308ab2c3081b43b2082f03ab2082f03153b2d50821b4308f44a0821f00,0x9b2082fc4153fbd08214b0f7eb9f7e0b5f9a02145bb3702d8c7453702c745f543fd1ea02c74563702c74f3f53fc50214f3f63021c7d35b0b7b3702c753b702c7,0xb6b463c0b702c7453b702c745f2037fd10b02c7453b7702c7d7b0b702c745bb3b7c2702c753b7702c75b43fc5b2b702143b7021f5c563b2b7021c7b43702c745,3315]
def rd6_12:=mD WD WP 448 128 [0x7c402c7453702bac7b0b3702c74902c74f12b0702f0dc74902c74b6b463c602c74b6b0c002c7453ce7b9ce02c745f203b9ceb202c7453021c745bb3702f30c74,0x53702c74d7b0702c79702f1dc79702c745bb3b9702f82c7453702fd1ebafc5702a702c745b43c6702c7453c301c74563b2021c74b430f5f1c7456302fd134b50,0x2fd1cc1ab2c6021c743702d845f5430214f3ffd1ec63fd16e0214f3f5302d84fd16f563702d84f3f5302d81d3563fd17002d81453b702145fd2af3b702d8b6b4,0x63c0b702d8453b702d845f203b7702d8d753b702d845bb3b7702d85b43b2b702d81b0702d845cf3021fd2b0456302d8f0ca02f31d814537c402d8902d84b6b46,0x3c602d84b6b0b202d845b63c0b9c002d845302d845bb3702d845b43c6702d8453c30d814563b202d814b43021fd2b1456302d8f33a02d814f3953b2c602d8143]
def rd6_13:=mD WD WP 462 55 [0xb70214f54bb3b7021fd16fb463b70214fd1cb53b70214f3fbb3b77021d353b77021f3fb43b7fd170021b0b70214bbcf3b7021f0cb463b702f311b43b7f800214,0x53b7c40214bb3b7cb021f1463b2b7021f143b77bef66b7bec0b702ba153b70f29ba1563b7021f8c9b702ba1f1c53b7cb702bab0b77021fb7b0b702ba15bb3b70,0x2ba1f0053b770dd14b0b7fd16d21563c0b7b302153b7b30215bb37021fd1ed453b7021f40b663b77021f4053b7f62021463b702145fd15f3c0fd1ee021453b70,0x21f55b463c00214f55537b90214f55b463c60214f55b0fd2b20214f5553b2b9b70214bbb63b7c9702153c0b70214b43c0b7021b0c0b7c602143c0b7021de53c0,0xb7c9021b0fa902145f203f3bfa9021563fa97021453b2fa9befd1ef02145f2037fd160021453b770f29ab70f291b463b77021f1553b7021f1cb43b7cb0214bb3,0xb7cb7021b43b7fd10b021d753b702f30ab77f8e014b0b7021d75bb3]
def rd6_14:=mD WD WP 455 58 [0xb770f531d753b77f8e0ab702f1d15bb3b77021fd10e370214fd1f053fd2b302145bb30214fd1f09b77c301453b7702f039b7d57029b7702f03b0b7f4502149b7,0x70f5fafd1cd0214563b70dff0319b2b70df1b43b2b7c30ab2b702f03ab7021fd1ce563b2b702f03153b2b7d5021b43b7021f00b002fd2b414563021f7645bb3b,0x2021f764b43d50f8a24563b20f8a214b43b20214bcfd0f23b2b30214b07d901f0c453f90b9d901f0c4b463f27d90145b07d9014d353d9c4014bb3f717021453f,0x71fd12abe02fd11014cf302fd11014bc530214fd2b5b0fd1f1702149fd1f102fd110a7fd16102af37702ba902ba14bbcf3f3c702ba153f3c021fd2b6563b2f3c,0x2ba1530214bcbbcf30dd14f8f5630c8145fd171b00c814f125cf370c81490214f8ff125370214f8fb00214f8fb463b30214cff363b30214bbcf3b3f3c702153,0xb2b3021f96b070f3a145cf37021fd1f2453c50214bbcf370214fd13553]
def rd6_15:=mD WD WP 414 6 [0xf370214bb3c6f37702143f450214cf30214fd2b753fd1f3702149fd1f40214f12b0021f0c4f14630c81f0c45b0021f0c4bb3f8b70214537021f0c4b43f90021f,0xd16c453f8bf900219f90021f0c4b43c301f0c4b46302f03b5d502b5c30ba1d35b0c5c30b5c30f2c149f27c30b57c3014d353f4c0219702bab50f231d35637021,0xd3bc530c81d3563021f12d353b37021ac5b9fd12c02149702f2caf27702af277024b07021d7d39702f1d19c30f2c1d3563f27c30b57c301d353f2702f2c15630,0x2f2c1d3f14b0fd12c02f2c1d353fd12c02a02f2c1fd136563702f2c1d353702f2c97021d3fd1369021d3fd2b8b0fd172f27021563fd1727021d353f27b9f2770,0x297021d3fd1cf9702fd1d01d3b00f3821f12b070f3821d7970f3821b43c30f381b463d50f382b50f382fd2b915370f382fd2baa0c8f3114b0021f7fbc5637021,16249939]
def rd6_16:=mD WD WP 463 49 [0xfd1c7021f7f453c402ba14bb37c40f231453f800214bcb0c40214bcbb37f5e0214537c40c8a0214fd2bbb0c40214f363b3c40214bb37fd1f5021453c5f80bec5,0xc40214bb3c40214d7b070fd1d1214537c40f53ac402f1d14bb37021fd125453f467c4021430fd15e214bb3c4021fc6af46c40219f25f02014563c0f25021453f,0x2502145bb3f25021f00453f66f4d0214f143f66f4d0214302fd17314f143f66fd001b20214bcb0021f004b0f660214bc9f4c0214f1553c602babcb663c002ba4,0xbc5302ba4bc5bb3c6702babc53c30ba1bc563b202ba1bcb43b2c602ba1bc3fc70ba14563fd17402b502ba1faa9c0fbf021453f720214b663c002ba14b43021f6,0x4b663c0c602ba14302fd124145b6302fd1241453fd17502ba1563702f29ba453fd2bc0214f8cb0f610ba14563702ba4f155302ba1f1c4b43cb02ba4bb3cb702,0xba4b43c502145bb37c30ba14537f7202ad5702ba97021f609]
def rd6_17:=mD WD WP 468 52 [0xf72c3014563b2c30ba14b43c301fd1e24563b2c30ba1453b2f720214b43b2f720214302ba1f004b43fd2bd021f60453b2021f6043fa1021453fd2be014563b2b,0x30f232153fc70f2314563c90f23219f020f23149c00f232145370f2321d7b00f232145bb30f2321f00453c5024bc5bb3c00214bcb43c0c60214bc30214bc5bb3,0x214fd2bf970df14bc537c30b5f4502b5c30fd2c014563fd2c10214b0c20c8dd159fa70c8149b20c8dd1453fa7b2b302143fa40dd1453c20dd1f1290dd145f36,0x3fa7b2b30dd143c00dd14530dd145bb3d50dd14563b20dd14b43fa40c8214530c82145f363fc00c8214530c814f17f7363fa40c81453fd128b90c814f125f733,0xc8145f363fc00c81453f020c814563c00c8214530c82145bb30c821f004530c814f73b66370c8145f7330c81fd1625630c8fd2c21453fd12f0c814b6637fd12,0xf0c81453fba0c8145630c814b6b4b0c60c814b6b0b20c8145b63]
def rd6_18:=mD WD WP 464 41 [0xc00c8145b63c00c814530c81f1ca0c8145bb370c8145b43c670c81453d50c814563b20c814b430c81f3345630c814f3953b2c60c81430c81f004530214f7af36,0x3cb02149c00214f8c53c0b30214b43c0b3c602143fa102145b63b370df1453b37c30ab3d57029b3702f339fd1300214563c3fd1300b5b9d5fd17402b5b3fd176,0x2f33453c90f3a21563c00f3a214530f3a2145f20370f3a21d7530f3a2145bb30f3a21f00453021f004f973c502145fd2c33c5702fab453c570245fd15f3fd2c,0x40214563c0c50214b43c0c6c502143c9fd174021563c5702f29453c5f61014563c57024f1553c50f561f15563c5f610b5c5021f1c4b43c5cb024bb3c5cb7024b,0x4370fd2c5214537021fd1f69021fd1f645bb3c57c301453c5f4502ac301f604563b2021f604b43b2c5c3019c3fd1da014563b2c5c301453c5021f004b43fd1f7,0x7021453c9021f40b663fd1d302149c00214f40b63]
def rd6_19:=mD WD WP 455 83 [0xf620f3221463c00f322f0d1430214fd131b663c9f620214b0c0f6202143f620fd2c621463f620214fd131b0f6202fd1d4143c0c902f0da02fa814b63c0c60f32,0x2143021defaa563c00214faa53c90fd17721563c00fd17721453fd178f02014563f020fc8b5f020214bb370214faa53f450214b63c9fd2c7021453c0c6021de4,0x3c0c6c9021b0fd1d50214b63c0fd178021453021de4fd2c8b0c00fc8214b0c9fd2c90b50fc8214fd129b0fd1790f7514563f3b021fc990fd137215f203f3b021,0x4af3b0219cef3b02c756370fd1372153f3b702149f3b021c7563f3b702153fd17902145f203fd175702145302f2914bb3fd1f80214f15530f5614f15d063fd1f,0x80f5614f1553d50f561456370f5614f155370f5614b0d5f610145637f61014f15537f61014b0d57024f159702fd2ca14b070214fd2cbb0f46cb70214302fa814,0xbb3cb0fc12b5cb021fc69f46cb0219cb0dff031463cbc30b502fd17a145bb3fd13802b5f4602f301453]
def rd6_20:=mD WD WP 419 28 [0xfd138702d84530214d7fd10e30f532145bb3f910214d7537fd2cc0214d73fd1f902145bb3f4602f1d145370214fa6b07021970fd12e219f46f4502149fd2cd02,0x145bb3021fd2cea0214fa69021a0fd12e214a0fd12e219f46f91021453fd2cf02145bb30214fd2d09fd2d102149f46021fc64530fd1d22145bb3021fd2d2afd2,0xd3021a02fd1fa14530dfbe7c301f3ea7c30f4719d570fd1fb29fd2d4f450219c3014f24b463d502b50df1f3e45b00f47df1ab2c30df143b20df2f03a0df21f00,0x4b43b20dff031430dffd1d614b430df1f00af710df156302f03f3e4ab2021f3e4b43d50f4724563b20f47214b43c30f03f3e4563d5c30b5b2c301f3e4b43c30f,0x47f034563d5c30f47ab2c30f4714b43c30f031d3563d5c30b5b2c301d3b43c301f00490f471f3e4563c3fd2d50f471453b2d502f0314302f031fd1d74b4302f0,0x31f009d502b5fd1760fd1fc21453]
def rd6:=((((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++rd6_6)++(rd6_7++(rd6_8++rd6_9))))++(((rd6_10++rd6_11)++(rd6_12++(rd6_13++rd6_14)))++((rd6_15++(rd6_16++rd6_17))++(rd6_18++(rd6_19++rd6_20)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 461 29 [0xb2b80cd1453fd1d8214563b20fd153214530214fa05b66370214fa053b2b90c814563b2fd1fd021453f2f01c14563f2f02145b6b0cbf2f02145bd7f2f021453b,0x2b9fd2d60cdb50214bc5fd13963c60214b0fd2d702145b00cdfd2d821453fd1fef630b502145fd2d93f63021c1453c4f630219f630214bcb0cbf630214b0c6b9,0x70cd2c19c20cd215630cd1f01c19c20cd1c149c20cd1c1b00cd1c145b4b0b20cd1c1453fd158021456370cd2145cf3021fd15945630cd21f0ca0cd21d3b00cd2,0xf3114537c40cd2afd1db02145630cd2145f94b0b20cd214bc530cd214b6b463c60cd214b6bdc90cd2145bdb20cd2145b63c0b9c00cd214530cd214f155630cd2,0x1f1c453cb0cd214b4630cd2145bb370cd2145b43c670cd21453f9202145b463f9202145bdc30cd145b4b0c30cd145bdd50cd2b5b20cd2145b43b20cd214bd0fd,0x1dc2145630cd21f33a0cd214f3953]
def rd7_1:=mD WD WP 441 88 [0xb2c60cd21430cdfd2da214530cd21f009b8702c19c2b80215630f491c149b12bef19021a021c14d0b0db021c1453b30821c156370821c1453c20821563b181c1,0x49f190b9f190819f1901c1a081c145d0b0081c14b0ca081c14b0db081c145308ba1c1563b308b5081c145b6b07081c1453081f01c15630814f999c2081c149c2,0x81c1b0c208149c20819081c145b49081c19da081c15b0b2081c1453081c14563021fd2dbab7b3021c19b77021c1453b7c20215630dd1497d901c1453c2d9014,0x563f70021c1af700219021c14f14b0f4c021c145302bac145b663702bac1453c202ba1c1563c202ba1b002ba145fd132b0f5202ba145bdb202ba1c14530f231c,0x14563021f01bc9c2021a021f0649f520214bc90c81c14b0021c14f1253b3021f01c1563b3c20219b3c2021b0]
def rd7_2:=mD WD WP 447 1 [0xb302145fd13263f52b302145bdb2b3021c14530f3a1c14563021c7acec502c1ac5702c1453c2c5021563f52c5021490f321c19021f0145b6b0021f019c20214a,0xc20219c9021c145b0c0021c1453021c14f67563021c145f203ce021f01563cec202149cec2021b070f301c145370f83b57021c14d7b0702f1d1c14bd021c145b,0xb37021f01c14537021f01c1bd7021f014b07021f01b070214f999c27021c14b0c27021c1bdc270214b0c27021b0fd1ff702149c20214563021c14f4ab0fd1330,0x21c1453c2021f01563c20219021f01c1f4a9fd133021f01c1530214f4a63021f015b49b2021f01453021f01f06563021f015f4ab0021f019fd1de021f019fd13,0x3021f0153b2b9021f01563c20dd14ac2021c7ac20215b4bddac20215b0b2c2021453c20dd1563c2021c7af64c20219c20215fd2dcb0fd1e0c20215b0b2c20215,3]
def rd7_3:=mD WD WP 454 5 [0x21f764563f37021a021fd2dd9fd1640214afd1640219f52b2021430df1c14563021f5dab2021c14b43021fd1dd4563fd12621afb57021453b2fb5be021f6cbc,0x5630214f6c5b6b0ce0214f6c5bd70214f6c53b2b9f64b3021563cef6402149f647021453b2f64be021f74bc563021f7445b6b0cb021f7445bd7021f74453b2b9,0xb8702145fc230214bc5fc263b302149cb0214b0c6b9fd2de02145b0b87021fd168453b8fd2df021b0b3b8081563b808145b6b0b87081453b80815b463b2b8081,0x453b8d90145b663b87d901453b2b8beb8702145cf3b8021d3563b802f311453b87c402ab8f77014563f5ab802b5b802145f17bdb80214f1253b2b3b80214b0b8,0x214f40563b8f95021453b8f02014563b80214b6b4b0c6b80214b6bdc9b802145bdc0b8021453b80214f67563b802145f203ceb2b8021453b80f2914563b8021,323929]
def rd7_4:=mD WD WP 469 28 [0xb8021f1c453b8cb0214b463b8702f301453b870ab870f83ab870214d7b0b8702145bb3b8beb8702f821453b8702145b43c6b87021453021f4345b463021f4345,0xbdb8c30145b4b0b8c30145bdb2b802145b43b2b80214bdfd1690214563b80f5fb5b80214f3953b2c6b802143b8021f004530214fd2e06302f9314f57530214f5,0x75b66370214f5753021f575b463da021f575b0b20214f57530214f5756302f49f93145302f49145b663702f49145302f4915b463b202f4914530214bc5fd17b6,0x3c5021490214fd2e15bd082f931453b70be02145fd16a302f9314bc53c502f9314b0b1f04214563f040214d0b0f04db021453b77f04beb2f040214bcbdc5f040,0x245b663c57f0402453b2c5f040219c9f040214563c0f04021453f0402145bb302fd2e214563f040dfb5d5f0402b5b2f040214b43fd2e30214563b121f06ab1d6,0x21ab12145d0b0b12149b1ca21459]
def rd7_5:=mD WD WP 458 116 [0xb1ca21463b1db21453b1c4814563b3b18219b182145b6b07b1821453b18215b463b2b1821453fd1e3b1214563fd1e5b9f1fb9f1fb1214b0f0ab121459f0ab121,0x4b0fa3b121453b12145cf63b1c42145b0b12ba19b1214bcab3b12149b3b1219b12f0d14ab12145b6b0ceb12145b0cbb97b121453b12145b463c6b12145b0b2b1,0x21453081c74563b7b30819b708145b6b0b77081453b70815b463b2b7081453021f0645d063021f064b0ca021f0645b0ca021f064bddb021f06453c4081f06456,0x3b30821b0082145fc3b0f8108214530821f065b463b20821f06453021f0645cf63c4021f0645bd02ba1f06b07021f06453f81b9021f0645b463c6021f0645bdb,0x2021f06453082145fd16b63082fa51453d602145d063d60214b0d6ca02145b0d6ca0214bdd6db021453d6c40814563d608215b4bdb2d60821453]
def rd7_6:=mD WD WP 450 87 [0xd602145cf63d6c402145bdd602145b4bdc6d602145bdb2d60214530f8a8215637d9082153ca0214d063b308215908214d0b6bd7082145d030821d0b463082159,0xb208214d03f1e0821453db0214d03b30821d06308214d0fc3b0708214d03f1eb90214bc5d063b30214902f0d14b0cb02b5fd16702145b0b20214d030214bcd06,0x3b30214902fd2e4b5fd16702b570214d03f1eb90821f65456308f4b21453cadb0b5b3ca0821563ca08214b6bd7ca0821453ca0821b463b2ca082143ca0821f65,0x463ca08f4b2143cadb0ab3ca0821637ca082143ca0214bc63b3ca0214b07ca02143c4db081453b3db0821b0db082145b63db08215b43021fd2e545302145fd2e,0x63c4db021453db0214bcb0b3db0214b0db02f0dacbdb02ac6b970821f18b00814f185b66370814f1853b2b9]
def rd7_7:=mD WD WP 439 76 [0x81f584563b308f2b19708f2b1453fd12b0214563b308215cfb07082145cf30821cfb4630214f515b00821f0c490821d3b0082f311453b3c408215637c408214,0x53c40821b4630814f515b0081f0c490814d39081ac408ba1ab3c408a7c4081453c40814b46308215f14b008219082ba15b69cb082ba15bd7082ba153b2b9fd1e,0x702145630821bc5b4b0082145f94bdb208214bc5302f8d1456308ddb5082145f17b008214f1253b308215b463b3c608215bdb2b30821453b302f8d156308beb3,0x82ddab308ab9b308c8b5b308215f17b0b9fd17c08215b0b30821f7a9b30821f1253b7b3021563b308215b6b0b3cb08215bdb37082153b2b3be021fd2e745630,0x81faba0821f409f950821453b702145b6630fd1e8bef26082145bdf2602145b6bdf2602145bd]
def rd7_8:=mD WD WP 446 63 [0x8f32145b663f0208b5f0208145bd7082145b6308214b6b46308219c608214b6b00821de5b0c9082145bdc908215b6bdc908215bdb2082145b63c0b9c0082145,0x30fd1e921456308f75b5082145b6b0082145f203ceb70214563ceb2082145302fd12d1456308214f159082190821f1c453cb708219cb08214b463cb0821b0708,0x2f0e145370b508be0be70fd2e82b57082f30a708214d7bd70821b07082f1d1b07082145bb3b97082f8214537082145b4370821b0da7082153c6708214b0c3081,0x45b463c308145bdd5082b5b2082145b43b208214bdb70215b46308dfb5c308b5c30815b0082f0315b49082f0315bdd508215b4b0b208215b43b20821b0082fc4,0x1563dab20821530821f33456308214f3953b2c608214308f44214530821f009]
def rd7_9:=mD WD WP 457 25 [0xb77021f18537d9014970214f18bcb00214f12f18bdb3702149b202fd20014bdcef9a0214563f9a7021453b2f9abec00214f18b00214f185f20370214d7f18537,0x214fd2e9bd702fd2ea14b00214f185bb302f0314f18563d502b5b20214f18b43c3014563fd2eb02bef3cb902d81c7a021c745f54bd021c74f3f5bdb7b3021c7,0xb0b7b3029b702c745b6b0ceb702c745bdb77021c7453b77029b7c2021c7563b702145fd2ecbdfc5b702145bdb7021c75b4bdb2b7021c7453021c745cf63c4021,0xc745bd02ba1c7b002c74bc9b3021c749b3021c7b0b302c74902f0d1b502c745b6bdce021c745b0ce02a7021c7453702a021fd1ebc74563fc5021a021c745b4bd,0xc6021c745bdb2021c745302d8145f546302d814f3f5bdb702145fd1ecbdfd2edb702145bdb7fd16e02d81453b7fd16e029b7b302d8563b702d845b6b0ceb702d,0x845bdb7702d81453b7702d8b0]
def rd7_10:=mD WD WP 485 51 [0xb702d815b463b2b702d8145302d8145cf63c402d8145bd02d84bcb002d845b6b0702d845302d8145b463c602d8145bdb202d81453b7702145f543b7021f54b46,0x3fd2ee02145b0c60214f54b0b70214fd16f5b0fd1eab70214b0b770214f3f53b7021d3563b7021f3fb4b0b7fd170021453b7b30215cf63b7702145cf3b7021cf,0xb463b7021f0c45b0b70fd201219b702f311453b77c402ab7c4021b463b70215f14b0b70219b702ba15b69b7cb02ba15bdb7702ba153b2b7beb7f77014563b770,0x214bc53b70dd14563b70214f1253b7b370214b0b7b302dd1563b7b30ab7b30c8ab70215f17b0fd17cb70215b0b7b3021f1253b7b30215b663b7b3702153b2b7b,0x3b5021fd1ed4563b7021f409b7f95021453b702f0d14b663b7702f0d1453fd1ee02145b663b70214f555bd0214f555b6bd0214f555bdceb70214b6b0b7702145,0xb63b70214b6b463b70219b7c60214b6b0b7021de5b0b7c90219]
def rd7_11:=mD WD WP 427 109 [0xb7c9021563b2b702145b63c0b9c0b7021453cefa90214563b7b9b9cefd1efb9ceb702145f203b9ceb7cb021463ceb77021453ceb2b7b5fd1600214563b70f29b,0x5b7021f159b7021f1c453b7cb70219b7cb021b463b77fd10b021453b9fd2ef7beb7702f30ab770214d7bdb77021b0b7702f1d1b0b7702145bb3b7beb7702f821,0x453b7702145b43b77021b0dab7702153b7c670214b0b7c3014563b702f03b5b7d502ab2b70214b43b70df15b463b7c30b5b702f03b5b702f0315bdb7d50215b4,0xb0b2b70215b43b2b7021b0b702fc41563dab2b702153b70f5f14563b7021f33ab702fd13419b70214f3953b2b7c602143b7021f004537021f769021f7645b463,0xb2021f76453d9fd2f002190f8a2145b463b20f8a214530214bc5fd0f263b302149b20214fd0f23021fd2f14563d901f58a7d90f2b1453]
def rd7_12:=mD WD WP 476 51 [0xd901f0c4563d9014d397d9c401453d9c4014b463b2d90214bc53d90214f12bdb2b3d90214b002fd1e114563c9d902b5c0d9021453fd2f20214563d902145f203,0x7fd2f30214537fd2f4be7d90214d7b0d902145bb3d5d90214563b2d90214b43b3021f5845637021f584530214fd2f5563f71021f5849f710219fd12a021f5845,0x30214fd2f656370214fd20253021fd2f745637fd152021453fd17d0214bcb0b3fd17d0214b070f2b214cf3fd2f8021456370f2b214bc5302fd1e6145630f2b21,0x4f1253b370f2b214b0702fd1109b970f2b214d79b302145cf63fd16102145bd02ba1bc5cfb0f3702ba145bd702ba145cf3f3c02ba15cf63f3c02ba15bdb202ba,0x145cf3b3021bc5cf6370214bc5cf30214bccfb463c60214bccfbd0214fd2f95bdfd2fa02149b20214bc5cf3b30dd145cf63b30c8b5b90214bcab302145fd171b,0xdb30214f8f5bdb9b30214f125cf3b3f370214563b3702145cf3]
def rd7_13:=mD WD WP 456 56 [0xb30214cfb463b3c60214cfbdb3021f965b0b3021f965bdb3f3c0215cfb0b3f3c0215bdb2b302145cf30f3a145cf63021fd1f245b0c5702145cf3b2c5be0214fd,0x2035cf630214fd2035bdb202fd17e14530214fd1355cf63f370214fd1355bdb9f3702fd2fb149f377021453f370214b463c6f370214b0b2f370214530214bbcf,0x3c67021497021f96453f3c702190214fd2045cf63fd2fc021490214fd2045bdb2021f96453021fd17f45cf6302fd2051af3c021fd17f45bdb9f3c02fd2051ab2,0xf3c021453b3021fd18045637021fd180453fd1f302145630214fd2fd970214fd206530214fd2fe5637021fd207453f41b3021bc563f4170214bc53f41b2beb3f,0xd1f40214563f41b30ddaf41b30214f1253f41b370214bdf41b2b3b502ba1f0c4563b302b57021f0c453021fd16cf0c45630214fd136b0f8b021f0c49f8b0219f,0x90021f0c453021f0c4b4630214fd2ff5b0c3014d3902ba1a021d3bc9]
def rd7_14:=mD WD WP 422 105 [0xb3021d3563c5b902f2c14af2702b5f270214b070214d353c301d356302f2cbe021d3fd1369fd172021d39f27b97021d353021fd20845630f3821bc9b30f38219,0x70f38214530f3821b4630f3821fd20859fd3000f3821970f38215302f31ba14902f3114bcb0b302f3114b0c5b902f3114b43021f7f4563c40214f14b0f4cc402,0x1453c402ba1bc5637c402ba14530fd301214563c40f23b57c40214bc53f5e0214563c40c8b5c40214f1253b37c40214b0fd1f50214563c40214f97b0c57c4021,0x4537f80b5b97c40214d797c402f1d14bd7c40214bb3b97c40214b43c4c3014b463c402f03b5d5c402a7021fd154453f2502145b663f257021453b2f25beb2b30,0x2ba9b2c502ba1b0f4d0214f1463b202ba145f143b202ba14bdf6602ba145b0f6602ba1453f4c0214f143f6602bab50214bc5f1463]
def rd7_15:=mD WD WP 470 37 [0xcb0214f1463b20214f143fd1660214f14630214bc970214f143f66b90214f146302bafd2091453f4df4c02ab2f4d02ba143f4d02bafd2099f4df4c029f4d0214,0xbc637f4d0214302145fd3023f4c0214bc53cbf4c0214b0c6b902ba4bc5b663702ba4bc5302ba1bc5b463c602ba1bc5bd02ba145f94bdb202ba14bc53b202ba1b,0xb202ba49f0202ba14563fbf02145b6bdfbf02145bd02ba14b6b4b0c602ba14b6bdc902ba145bdb202ba145b63c0b9c002ba145302f29ba145630214f8cb002b,0xa14f15902ba1f1c453cb702ba9cb02ba14b46302ba145bb3702ba145b43c6702ba1453c30ba145b463c30ba145bdf7202145b4b0f7202145bdd502bab5b202ba,0x145b43b202ba14bd021f60456302ba1f33a02ba14f3953b2c602ba14302bafd173145302ba1f0090214bc5fd30363fd3040214bc530f2314f99563b30f232190,0xf232145f94b0b20f23214bc530f232145b663]
def rd7_16:=mD WD WP 436 112 [0x70f2321453b2b9f64f770145630214bc5fd305b0b2f770214bc537f770214bd02dd14bc5630be0c8be0214f12bc53b2b302190214bc5f9763c57024bc53b2c5b,0xe021fab4bc563fd3060214b0f950214bc53f020214bc5630214bcb6b4bdc60214bcb6bd021debc5bdc9021ac00214bc5302f7514bc5630214fd307b00214bc5f,0x203ceb20214bc5302f2914bc563021f15902fd1811a021f7949021f1c4bc53f5acb021463702f3014bc5370f832a70214d7b070219702f1d1970214bc5bb3b97,0x2f8214bc5370214bc5b43c670214bc53fd3080214563fd13a0214bc530df14bc563c302bec30b502f03b5d502b5b20214bcb430214fac56302f5f14bc902f33,0xa02fd134b50214f6790214f39bc53f5ac6021463b2c60214bc30214bcfd309563fd30a0214bc530214fd20af94630fd30b14bc5b0fc702be]
def rd7_17:=mD WD WP 460 25 [0xfc7014bc563fc70149d502bec9b9f5afd20b0214b002fd30c14bc5b00214bcfd30d53021f004bcb00c8dd1456302dd14f1253b3c202dd1563fa7b30214b0b2b3,0x2dd14530dd145f17630dd14f1253b3c20dd1563b30dd145fd171b0fa7b30dd145bdb2b30dd1453702b50dd145b66370dd14530dd145b463da0dd145b0b20dd1,0x4530c82145f17630c8214f1253b302145f7363b2b30c8214530c8145f17630c814f7a5b00c814f1253f64b30c81563b30c8145f73b0b2b30c814530c82145b66,0x370c821453b2b90c8145f7363fd12f0c8145b00c8145b6b0cb0c8145b070c814530c8145b463c60c8145b0b20c81453fa4b302b5c60214f1763fd16d2145b00f,0xd30ebe0214f7af1253b30214fd30f563b3fd128021453b302145f363cb0214f1253021f08ac6021a02145f3630214f8c5b663b3f0202145bdb30214b6b4bdb3c,0x60214b6bdb2b302145b63c0b9]
def rd7_18:=mD WD WP 466 14 [0xc0b3021453b302f2914563b3021f1c453b302145bb3b3702145b43b3c67021453b3fd13ab5b30df14563b3c302b5b3c30ab3d502b5b3d5029b2b30214b43b302,0xf5f14563b3021f339b302ab30214f3953b2b3c602143b3fc0021453b3021f009702fd13f190f3a2145b663ce0f3a2145bd70f3a21453b2b9c5702145f973b2c5,0xbeb2c50214bdcb0214f9763b20214f973c57021fd182453c5fd310021b0b2c5021fd18243c5021fab4563c5f95021453c5702f0d9c5f020214563c50214b6b4b,0xdc6c50214b6bdc9c502145bdc9c5021b0c0c5021453c502f7514563c502145f203ceb2c5021453c502f2914563c50214f15b0c50219c5021f1c453c5cb7029c5,0xcb0214b463c5702f301453c570214d7bdc57021b0c5702f1d1b0c5702145bb3c5bec5702f821453c5702145b43c6c57021453021f6045b463c5c301ac5c30145,0xbdb2c502145b43]
def rd7_19:=mD WD WP 452 5 [0xb2c50214b43c50214f3953b2c6c502143c5021f004537021fab9fd1f70214563f5070214530214f40b66370214f4053fb370214b00f322f0d14b663f6202af62,0x214b0c902f0d14b69c002f0d14b63c60f32214b663c90f322145bdc00f32214537b9b2b90214faa5b6630fd1772149f02021de45bdc9f020219c0f020214530,0x214faa5637f02021453f020214b4630214f67b6b00214bbb63c67021497021de453c970219c00214b43021fd3114b663c6021deac6c90219c0c60214b63c0c60,0x2143fd17802145b663c9021de45bdc0021de453b2b90fc82145b663c0c9021453c902fd31214563c90fc82ac9021f339c90214fd12953b2c90214b002f7514f6,0x756302f751fc94b002f75145f203ce0fd13721563cef3b02149cef3b021b00fd137b5f3b0214af3b0219702f7514530f7b214f675630f7b2145f20370f7b2145,242361]
def rd7_20:=mD WD WP 434 10 [0x214f675f203cb0214f676370214f6753b2b9021fc945f203cefd17902145637021fc9453b2b9fd1750214563702f29145302f2914b46370fd20c214530f5621,0x4f155630f56b50f56149f61014f15af610149d50214f15a70214f1553702fd18114b0021f1c4b43cb70f8321453cb70214d7bdcb702f1d14bdcb70214bb3cbbe,0xcb70214b43021fd3134b463cb0df21acb0dfacbc30b5cb02f03b5cbd502a0f832f30145302f3014d7b002f30145bb3702fd17af301453702fd17a9fd138702f3,0xafd13870290f832145bb370214fd314537fd3150214b0c670f83b502f1d14d7bd0214d75bb370f53214d75370f53214bd7f8e0214d7b07f8e0214bd7021f084,0xd7b0c67021970214fd316b002f1d145bb37021fd317453fd1f970219702f1d14fd10e3702a7fd18302f1d14537fd18302f1d1437fd183029c6702f1d145370fc,79859093685]
def rd7_21:=mD WD WP 399 71 [0x7021fc6453f46702190fc12145bb3f910be021fc6af46021a70214fd20d53b970214fd20e9f5970214b070214f24b07021f084b4370df2145370dfa7c302b57c,0x30a702f03ad57021ad57029702fd20f1a70fd1212a7021f7997f450219b9702f5fb570fd2102a7021f3390214f24b463fd3180214f2453fd13a0214b43c301f0,0x84b463d502bec30df145bd0df2f03b5d50df2ab20df214b43021fd2114563b20df214530dff0314563d50dfb5b20df14b430df1fd2114563fd3190df1afd31a0,0xdf1453b2b9021f3e45b4630f4721ac302f03145bdd5c302ab2c30214b43021f3e4563c301f3e45b4b0c30f471ac301d39c30f03145b0d5c30b5b2c3014b43c30,0x1f3e4563c30f471ab2c301453d502f0314563b202f0314b43b202f031453b2d50214b43]
def rd7_22:=mD WD WP 87 8 [0xd502fd31b14563d50fd1fb2ab2d5021453021f794b463021f004b43021fd31c4563b20fd12121453b2021f799b202fc419fd31d02145630fd1fc21f33afd1760,569586771]
def rd7:=((((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))++((rd7_5++(rd7_6++rd7_7))++(rd7_8++(rd7_9++rd7_10))))++(((rd7_11++(rd7_12++rd7_13))++(rd7_14++(rd7_15++rd7_16)))++((rd7_17++(rd7_18++rd7_19))++(rd7_20++(rd7_21++rd7_22)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 399 53 [0xb80cd14563f040cd2a0fd15321a0214fa09fd1fd02149f2fb90cd2145fd139b00befd1fe0cd2145b0f630cd21453f630b50cd21c145630cd2a0cd1b50cd2145c,0xfb0c40cd2145bd0cd214bcb00cd2145b6bdcb0cd2145bd70cd214530cd2145b463c60cd2145bdb20cd21453b8021c14563b802af0401b5082be08b5b702bed90,0xb502babe021c14bcb0b3021c14b0c5b9021c145b6bdce021c145bd7021c1453021f01c14563021f01c1b0021f0149021f0190214f99ac2021c149c2021c1b0c2,0x2149c20219fd1ff0214a02145fd132b0f5202145b0021c145b4b0da021c145bdb2021c1453fb502145630214f6c9f6402149021f74ab802145fc2b0b9b8021f,0xd16845b0b80819b8d90b5b802145cfb0b8c402145bdb80214bcb0]
def rd8_1:=mD WD WP 402 26 [0xb3b80214563b802f0dab802145b6bdceb802145bdb8cbbeb87021453b802145b463c6b802145bdb2b8021453fd1bb0214563f040214f579b9fd31e02149f0402,0xf49b5b902145fd17bb0fd31f02145b0f0402f931453b9f0408214563b7f040b5f040214bcb0c5f040214b0f0402145b6bd7f04021453f0402145b463daf04021,0x45bdb2f04021453b18214563b1beb708be0821f06a0bed60821ad60b5d908219082145d0b008214b002145902149ca0821459ca08214bdca0b5db0821453db0b,0x50821f185630814a08f2b149082145cfb0c4082145bdc408a082ba1908214bc9b308214b0b30821b0082f0d149082145b6bdce082145bdcbb970821453082145,0xb46308219da08215b0c6082149]
def rd8_2:=mD WD WP 424 89 [0xb20821453b7021f18563d9014a0214f18bc9b30214f18b002fd20014b0f9a02b50214f185b6b0ce0214f185bd70214f18530214f185b46302145fd320bdfd321,0x2145b0b20214f1853b7021c74563b9b702d81ab9b702145f54b0b9b70214f3f5b0b702145cfbdb7c402145bdb702ba1b0b70214bc9b7b30214b0b7b3021b0b7,0x2f0d149b702145b6bdceb702145bdb7cbbeb77021453b702145b463b70219dab70215b0b7c602149b2b7021453d9021f764563b9d90f8a21ab902145fd0f2b0,0xfd32202145b0d90f2bb5d9c40b5d90214bc9b3d90214b0d902145b6bdced902145bd7d9021453d902145b463b2d9021453021f584563fd1b5021a0214fd2029f,0xd15202149fd17d0214530f2b214cf630f2b214bc5b0b30f2b214b070f2b2145302ba145cf630214bc9b302149]
def rd8_3:=mD WD WP 422 79 [0xc502145cf6302fd17eb502fd17e145bdf3702145cfb0f3702145bd702145cf30214cfb463c60214cfb0021f96459021f9645bdf3c02145cfb0f3c02145bdb202,0x145cf3021fd180456302fd3231a0214fd2069021fd20749f410214bc9f41b30214b0f417021453f41b2be021f0c45630fd20121a0214d39021a0f38214a0f382,0x1902f311453c402ba14563c40214bcb0b3c40214b0c5b97c4021453c40214b463021fd15445b0f25021ab302baac502ba1902ba145f14b002ba14b0021459021,0x49fd324021459f4d02bab5f4d02ba14bdf4d02af4c02ba1453f4c02a02ba14bc56302ba1902ba4a02ba145b6b0cb02ba145bd702ba145302ba145b463c602ba1,0x45bdb202ba14530f23214bc5630f23214b00214bcf999f640214bcb0f77b9f770214b0b30214bc9]
def rd8_4:=mD WD WP 406 57 [0xb3021bc563c50214ac502a02f0d1b50214bc5b6bdce0214bc5bdcbb970214bc53021f084bc5630214bc5b4bdda0214bc5bdc6b90214fd20a90214bc5f94bd021,0x49f5a0214bc5b0f5a0214b0fd20b0214bc9b20214bc53b302dd14563b30b502be0beb30c82beb30c8a0c82b50c8b5b302145f179b9fd17c02145b0b30214f7a9,0xb30214f1253b9b302145b663b3cb02145bdb37021453b3021f084563b302145b4bddab302145bdb3c6beb2b302145302fd13f145630f3a2b5c502145f97b0b9f,0xd32502145b0c5021fd182ac502f0d19c502145b6bdcec502145bdc5cbbec57021453c502145b463c6c502145bdb2c5021453021fab4563f50021a0214f409fb3,0x2149f9502145302f0d14b663702f0d14530f322145b6630f322145bd]
def rd8_5:=mD WD WP 406 38 [0xf0202145b663f0202145bdce0214b6b0702145b630214b6b463c60214b6b0021de459021de45bdc902145b6b0c902145bdb202145b63c0b9c0021453ce02f751,0x4563b9ce0f7b2b5b9ce0214f679b9ce021fc949b9ce02145f203b9cecb021463ce7021453ceb2be02f29145630fd20c2b50214f15902fd181149021f1c453cb7,0x21acb0214b463702f30145370f832a70214d7b0702f1d14b0702145bb3b9702f8214537021f089702145b43da7021453c6b90214fd20e563f59021490214f24,0x9fd14802149fd13a021453021f084b4630df214590df2145bd0df145b4b00df145b0c302145b49c302145bdc30145b4b0c30145b002f03145b4902f03145bdd5,0x2145b4b0d502145bdda0214b4b0b202145b43]
def rd8_6:=mD WD WP 84 124 [0xb20214b4302fd20f145630fd1212b5da021f79ab9da02fc41ab9dab202145302f5f145630fd2102b5021f33a02fd1341a0214f3953b2c602143021f00453]
def rd8:=((rd8_0++(rd8_1++rd8_2))++((rd8_3++rd8_4)++(rd8_5++rd8_6)))
def rx8:=t16 rd8
def rd9:=mD WD WP 132 50 [0xcd214563021c1ab8021af04b908be0214f189b702149d9b90f2bbe02145cfb0f4102145b0c4b902bab50214bc9b302149c5b902f0db502145b6b0ce02145b0c,0xbb97021453021f08456302145b4b0da02145b0c6b9b2021453]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [2180451]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 1 rB s10B s10L (zS 32 rB s11B s11L (zS 50 rB s2B s2L (zS 34 rB s1B s1L (zS 18 rB s2B s2L (zS 32 rB s12B s12L (zE 1 4 rB s15B s15L (zS 1 rB s2B s2L (zS 1 rB s2B s2L (zS 1 rB s9B s9L (zE 3 5 rB s20B s20L (zS 40 rB s2B s2L (zS 4 rB s21B s21L (zS 33 rB s2B s2L (zS 1 rB s7B s7L (zS 16 rB s16B s16L (zE 1 2 rB s23B s23L (zS 1 rB s9B s9L (zS 32 rB s25B s25L (zE 2 5 rB s28B s28L (zE 4 5 rB s28B s28L (zS 0 rB s28B s28L (zS 33 rB s5B s5L (zE 1 3 rB s31B s31L (zE 2 3 rB s32B s32L (zE 2 4 rB s33B s33L (zE 3 4 rB s35B s35L (zS 48 rB s16B s16L (zN))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 805 8796093022207 21 43 8796093022208 (oL [8796093022209,67108864,4503599627371008,34359738368,262144,17592186044418,134217728,9007199254742016,68719476736,524288,35184372088836,268435456,0x40000000000800,137438953472,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) [8192,16384,32768,524288,2097152,8388608,536870912,1073741824,2147483648,8589934592,34359738368,2199023255552,35184372088832,70368744177664,0x800000000000,0x8000000000000,9007199254740992,0x80000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,4294967296,17179869184,68719476736,137438953472,274877906944,549755813888,1099511627776,4398046511104,8796093022208,17592186044416,281474976710656,562949953421312,0x4000000000000,4503599627370496,0x40000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000] rC1 rK1
  have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
  have n3:3=rd3.length:=by decide +kernel
  have l4:=lSF2 rd4 3 rx3 (dH rP 5 15 [0xb4fd001fd0018e5]) c l3 n3
  have n4:38=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 38 rx4 (dH rP 45 95 [0xf16f16f28f16f282e01f1622fd0052fd005224221fd007fd0081fd008882c0211212e0fd00af28fd00a212e0f29f290]) c l4 n4
  have l5_1:=lSF2 rd5_1 38 rx4 (dH rP 31 90 [0xfd00cfd328fd00cfd3283f53fd00ef53fd00cfd00cfd32bfd32bf2a3f2ab50b5f3ff3f3bbc43c3b5b5c3c3b5d4]) c l4 n4
  have l5_2:=lSF2 rd5_2 38 rx4 (dH rP 43 105 [0x3f40f40fd014b5f02b5b5f40f403d8b4f54f54f33f74b4fa5b57b8f33fd336f75f74b57b5f76f33f76fa5f7503f410f34f340f350]) c l4 n4
  have l5_3:=lSF2 rd5_3 38 rx4 (dH rP 26 59 [0xf35f33f41b50f11e00fd0190f74f34fa5b58f0de08e1f0d8f0dfd01a820]) c l4 n4
  have l5_4:=lSF2 rd5_4 38 rx4 (dH rP 29 81 [0x22fd32822fd01bfd341f53fd01cf42f4282f17f17fd00cf2bf2b2fd341fd001f418f34f552f55f352]) c l4 n4
  have l5_5:=lSF2 rd5_5 38 rx4 (dH rP 43 96 [0xf11f56f56fd01dfd32bfd01d2fd01d22f292e2f55f2a225882212fd01f1f3f518f43f0df438f43f438f0db68e0fa6fa6]) c l4 n4
  have l5_6:=lSF2 rd5_6 38 rx4 (dH rP 9 20 [0xb99fa622f42f17f2bfa6]) c l4 n4
  have l5_7:=lSF2 rd5_7 38 rx4 (dH rP 11 22 [0x2b12818fd34a2e0b9fd34a]) c l4 n4
  have l5:=(LNa (LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3)) (LNa (LNa l5_4 l5_5) (LNa l5_6 l5_7)))
  have n5:472=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 472 rx5 (dH rP 240 96 [0x77b3b3007700775b30e07e00e021204816810e0402122144081221401010200cdcdf16fd027f16f28f2821f29202f2921e022114221202212e0b382e0b321229,0x21020e1fd328b50e030b5c5c50030fd3280b5010202fd007c524202e142210401404221014010020f531f534c2fd328410fa703e100fa70303fd32b00f2ac2fa,0x733b50303e00030e230f3ffd32bfd32ef40c0f2af3ff02f400fa80fa92fa7fa8fa933220013310110131188220f54f33]) c l5 n5
  have l6_1:=lSF2 rd6_1 472 rx5 (dH rP 502 12 [0x2fa88703e100303220f741fa930030f3303e003441fd32b24fa5f3318f2af54fa5ba30313311302fd336211011fd02b10f751f761fd02cf54f7572fd02df33f7,0x672fd02bfa83322fd0070fd02b0fd0073e0003110e030f411fd02df74f4172331e03101100311013fd02efa933113011030f7630fd02e00330300baf34332100,0x3e20e530f35003232420221240224282288f113300fd02f0f0df11003e10ba0e0f340088f11f3528052081f570fd340b3f11f57b923e30b10e13fd3410b1f0df,0x42b90fd341c23311f1703e111f42f573e30032324202fd336122402242e10313311311f17fd03011f761f57115fd0302215fd030f3f1fd030f751c0f2bc015f2,0xbfd031fd32efd0312124212212421242e5f5521121288fd032f40fd0322fd0322fa521202e0f552200321242212124242239baf3402282f352202ba242242240,0x402122ba41f56f11f56b60fd02f5f0df43b60bae0090baba50f43f56baba0012f56212821241212213e00e130505c521005c5c500ba0505faa057faa43504554,36429947350954]) c l5 n5
  have l6_2:=lSF2 rd6_2 472 rx5 (dH rP 487 16 [0x9e0bc8190bc9bcbc0e09dd92424522121124242fd0352e01fd34a2e012212912f57f562182242fd036212e0f579f56121212422121242e093ba239ba12422122,0x93f77491f771012130041212fd34c12fd0372e1121212fd34d2e0dd21f42f432f42f78f432112fd0382e11212210301054304132513904c22e114403e2003021,0x4400224340402234404322042234e41e2314331100432204221441f2103baf210f170020141f7710931fd34fba4ba2e11409fd34ff17009fab21f789fabfab22,0x2e10fd03b24202e142212104014042210140121128112822b82e21221122112e3b82e2122b82292212212212e3c62422412242e0442b822fd350221122b82e2,0x12211242e3422882112e2521822fd03d2e0fd34f2e012fd03e2e2112e052211282282e0c0c02f162e1f2bf552e28330090fd35193303779900770900b4fd3512,0x12fd352b33b1dd21]) c l5 n5
  have l6_3:=lSF2 rd6_3 472 rx5 (dH rP 159 2 [0x214819681255f79f35f7afd355f7a30f7b5fd357b3b3f7b030303e0b1b9b1fd358f7b3f58007e40e0810e1fd35570fd35807887700fd35af7b0700220f58007e,0x100115b3fd35bf79fd35a1f2920f28251f790fd355f7b22787711fd35846102f5802720fd35ab32b1211288fd03f2e388421221881202b82e1022123e100b5b5,3]) c l5 n5
  have l6_4:=lSF2 rd6_4 472 rx5 (dH rP 503 15 [0xbd030e13e10030c10b50ce0c83300c80fd35ec83303b5c800f22b5ce0f2c3e100f590fd35ff2c03fd360fd36100fd3623fd363b5f2c0f220fd363fd00e00fd3,0x640f7c0fd3660fd36700f44fd369f44facc8fd047077f020fd36bf440e1b570f020fd364007b5f020fd36cc800770f7c0030e13e100fd00e030fad0fd3660fd3,0x670fae3300fd36f0fd370fae330fd0470377fd3710fd372fae0077070fad0e0b50ce00c87b5b57b5c80e2fd37300fd37430fd3730faf0b50fd3760f7dfd378c8,0xfb0f7d0f4570e1b50b5330f457b500b5f7db57b50e1faf0b50fd3760fb1b577b500b50e0b5fb10f7efd37d330e13e100f7e03e0f7ffb100fb2033f450030330e,0x3033030f7c0c80fb30fd381fd36070b57f027700fd3610b50e2fb40f02f5afd00efd384fd385fb4fd047303e200b5030e230b5fd374f80f7cb5fd364fafb5ce,0xf59fb5fd366b5b5fb3fb50fb6fd367fd376fd048fd381fd389c8d4f44f7dfb6fd38a0c803e003e10e3fd38400fd38a0facfd38b03fb70fd38ac8fd36ffb2b4,0xfd369fb0facfd38dfd385fb7fb6f45fd38e3b5fd38fb5770b5770b500fd3620e2fd38e0b577b50fd39000f020fd391fb6c300c3b5c30e0fd3630b5f4000fd38f,0x7b5b57b5fd3920e2f800b5fd39000b3b5fb8fd36bb5fd3913e2b53b53e1b5b50f2c3e100fd394f2c33b5f2cb50b83e30303e2c1c1b50ce0c80c83c83c83fd397,0xc83e1c8b5f120b8]) c l5 n5
  have l6_5:=lSF2 rd6_5 472 rx5 (dH rP 534 12 [0xb50ce30c8b577b5f02b5e033bbb5b5c4b53b5e1c37b5b57b5c8b500b5b8fd39cb8b533b577b5e2b2f81b5f5bfb930fd39cf81fd04bfd3a0bb7b53fd3a1b5f5c,0xfd3a3c8f82f5cc40f5bb5b57b5b5f5cb57b5c3c3b5b5b8fd3a0fd3a57b53fd3a6b5fd3a7b57b5b5fd3a5b533b5e1fd3a87b5f02b533b5fd3a9b57b5e0b8fd3a8,0xb5b57b5b5fd3a7b8fd3aafd3ab3e6f813fd04bfd3aa3e1fd3acfd3a733b53fd3ad3f5b3fd3a93e0b577b5e4c6d8b5f18c6b5e2f2c7fd3b0c8f2c7e0b8fd3b1b8,0x7d80fd3b10f81fd04dfd3b23fd3b37fd3b43fd3b5fd04dfd3b6c8fd3b7f2d0fd3b8fd3b6f5b7070b5b57e0c37b5b57fd3b9fd3bafd3b6b8fd3b2b5b57e0c67e5,0xc6fd3bbfd04ffd3bcfd3b3fd3bd7fd3be3fd3bffd04dfd04d7fd3c07fd3b9fd3c17fd3c2fd3bf7e2b8b8fd3c3f813fd3bbc5fd3c3fd04d3e7fd3bffd3c4f5b3f,0xd3bcbf33fd04d3fd3c53e40e133fd051fd3b133fd051c8fd3c630fd3c70fd3c8fd3c9b50fd3ca0c8b50b57700b50b5330fd3cb0b57b5b57b5c80e0fd3cc00fd3,0xcd30fd3ccfd3cec8fd3cffd3cb00fd3d0fd3d10fbafd3d30fd3d4fd3d533f220fd01900fd3d7fba3e10e03003fd3d5b8b800fd3d8fba00b8e10f220e0b5cef22,0x303e000b503030b5ce0f2c3e10300fd0190fd3d9f2c0b50fd3da3fd3dbce30fd3dcfd3ddb5f2cb500fd3dbfd3dd0330e13e5fd052fbb3e00e0fbc303e10030fd,0x3e0fbc0fd3e10fd3e2330e13e103fd3e3fd3e1fd3d30fd3e40fbdfd3d10fd3e60e033003300fd3e7fbd33fd3e8fd3e1fd3b1fd3e9fd3eafbd00fbbfd3e000fd3,0xa0fd3b2330e13e20f59fd3b3fd3c6b50fd3eb0fd3ec0fd3edfd3eeb5fd3efb5fd3b4fd3c7b5e0fd3d0fd3e4b5f83f84b5e0f5d0c80f830fd3f3f840fbeb50fbf,0xfd3edce0fc0]) c l5 n5
  have l6_6:=lSF2 rd6_6 472 rx5 (dH rP 401 27 [0xfd0190fd3ebfd3eefd048f4600fd048fd3f8fd3a1fd3b5fd3c8fd048fd048fd3f3fd048f5eb50c80b50f5eb5f5d0fd3ecfd3effc0f46c8fd3fac8c8b5b5c8e0,0xfd053f5cfd3b6fbafbdfbefbf0b50ce0c83e300fd053c80c8b50b5b577b5f02b500b5fc1b5b57b5b57b5c8fd3d4fd3e600fd3fdb50c8fc10fd3fefd3d50fd3fd,0xc8fd3ff3c8300fd400fd3b73e3fd4010c8fd3fffd401c80e1fd402c8fd3adfd3c503e0c80e0fd403c8330300fd402fd403c8f82fd3b8fd404fd3b7fd3c9fd3cf,0xfd3d7fd3e7f5dfd3fe00c8c8fd053fbe0fd4053fd406fd407c8fbf0fd40870b5c6c60b500fd3da0fd4050b5b50fd4060b5b5b8b8f36fbeb50e0c30b5c30e0fd4,0x80fd3db0b50b50ce0c87b5b570fd3dcb5c80e17b5b5fbfb57b500fd3ddb57fd40ab5b50b50b5b57b5fd3b9b8fd3e9b8b5fd40bb5b5fd3bac8b5fd3d8fd3eab5,0xe100f36b58fd40cf5f3300fd40e0fc2f5f0e03e00e2f17fc30fd40cfc38fc4f5f18fc4fd40c0f472f5ff47fd40eb4fc2b9fc3b9f4738877005f470722fc40850,0x771e022fd414122018f1dfc52fc6f1d4431848f1d01808f1d01fc7f1d3300fd0560334003fd057fd058fd0598fc8fd05afc8fd05b42f228842ce2403e003e10,0x8122fd05cfd35e2fc62fc5fd05a]) c l5 n5
  have l6_7:=lSF2 rd6_7 472 rx5 (dH rP 358 1 [0x24fd41a12fd05d02098201fd41a0284221802298022412286018f1d244fd41bf1d433fd41cfd056403381fd41d4fd05ab1fd35f2fd41b2fc5fd05a12012fd41f,0xfc92fd421084020848f1d028fd0568fd0560fd4228fd423fd360fd05efd422808fd41dfd361fd05efd42324fd36212fca20fd36308c70fd425fca0840840845,0x22441202084860022024220f13f854fcbf1d4401017780fccf1d1722110f13f862fd364fd42b2f7cf13228242fd060fd36624fd061fd36724fd42c2fd062f441,0x20fd01c02e1fd063fd3692fd42d1b4b1fac2fcbfc5fd05a2720e072421224242e0fd01421122fcd20e02fd01420212202e0181128e0120e02c32021220227101,0x7e0881fd42f8228102102080f8612128fd064fd36b1fc981fd065fd36c9fd41f816fccfd42bfcd003232420212242422f86fd4302fadf13fd42cfd066faef1d,2]) c l5 n5
  have l6_8:=lSF2 rd6_8 472 rx5 (dH rP 413 110 [0x3e003e10e1fd01c20224fd36ffd067fd370fcbfd42dfd05a80822128fd068fd37182fd065fd372fd414fd4211fc9fccfd430fcd1220fd0641fd0646b982e118,0xfd4323242e18242e1fd4332fd43420fd069fd065e26e022fd432fd4342e16f00fd06b21041fd373004101741818201e088141041440f130f1d010f8712144004,0x4134fd37424f131faf2fd376f87fd436f1d22fd06cf7d2fc5b1fd378f851b92c70fcbfd437fd4382b4fd06dfb0fcbfc74fd4384fd06ef45130f1d010f87fd436,0xf1d44fd06ffb11f7ef13fd43940330e1f133e00032fd37dfd439f85b9fcbfc7fd070f7f33fcbfd436fd438003e0033081fd056fb23340553381fd071fd422708,0x80fc80770fd072007e10fd4231100fd43a402204220031140141121414fd073fb341fd074fd3814f871710402204220014419b72e1b760022408404221014010,0x140042122141140fd06901fd076fd077880fd43b80fd43c5c5220e05005c5c50e3fd43b0580fd43c005252422020242e042284fd43d114]) c l5 n5
  have l6_9:=lSF2 rd6_9 472 rx5 (dH rP 380 55 [0x827242e142f01fd3c92fd43efd43db4b14fd43f144fd3ca24fd4404d0fd3cb41132fd3cc0e02427202241288202e04fd3cdb14b1fd3ce41b1c7fd44002fd43fb,0x4fd3cf2fd4412fd442fd07a5fd443fd444fd07bb9b95fce8fd447fce8fd44718fd4481fd448088fd449fd44afd44bfd07cfd07cfd44cfc888b9b9fd07cfb4fd0,0x7cfd07cb9fd07c11fd07db9fd44afd44b00c6e18c6c68001208808fd44d088fd44e8e0c680fce8828800c6248218484825fd44ffd44d845fd07e5fd44255fd07,0xef5a5fd07efd07e5fd07f55fd43a5fd45055fd4428fd450fd451fd443fd44cfd384fd01cfd05afd453fcffd455fd453fcfb4b4b9fd444fd447b9e1fd456b4fd3,0x85b4e122fd05afd457fd44ffd451221882442b80288fd4582e00e02b820221202e0c620fce82e100c62422124242243042e10e04340441404e12b802e0fd4582,0xe00e02b8202202022fd3d022fd3d1fd459fba2f112fd3d322fd3d41408fd45afd3d54f22fd02ffd3d72fd45bf0dfd44f22fd45a0fd3d819fd45cfd45805f4802,0x8822b1fd3d9252fd45d5224fd3da12520fd3db1fd3dcfd0691fd3dd]) c l5 n5
  have l6_10:=lSF2 rd6_10 472 rx5 (dH rP 357 58 [0x3e2003030fd45efd45e23e044334343443212212fbb543342e13e01143141fbc55fd45e2fd3e02fd3e13e023242322324232e0324221fd3e222fd3e3fd45f52f,0xd3e4fd45c2fbd1fd3e62e0fd3e7fd460fd4511fd3e81f80f861fd459fd3eaf79840fd461f2ed4fd4612114fd082fb5240fd463128fd056fd465401fd46314214,0x2e04fd0822fd0822422f7a2e24268282fd3eb22421fd3ec2e0fd3ed242fd3ee2402fd466fd3ef2fd0834fd466f834f8414282b1f5d2fd4672fd463fd46604fd3,0xf34fd4682d4fbe1f472d42fd469fd46a2e2122d4fb6d42d42f472122f7b2e1fd46b622d3fbf2fd019fc02202f462fd3f8242f5e22822fd085fd3892fd42cfd43,0x6fd469fd085e581fd46c22fd436fd340fd357fd4682fd46a2fd46bb4fd053212fc5b482282332233133131131311202fd46d0474fc111f08fd3fd1417e114174,0x71141e078841120fd46eb1fd46d1b9b1fd3feb1fd46ffd45a23fd38a44]) c l5 n5
  have l6_11:=lSF2 rd6_11 472 rx5 (dH rP 425 19 [0xc72fd087fd38b2fd4372fb7fd438fd47023220fd47123fd4722c763300b1c833fd401cafd402fd473fd4532fd4032fd474fcf243042e10e04340441404e21fd4,0x73fd474f1d11b1fd475b14ddb121b4fd47621fc52fd089fd38dfd42dfc7fd457212e0f1dfd089fd089002fd477fc72f1d2fd089fd089fd43efd441fd45bfd460,0xfd467fd46f22b122b4fd478b4b122fd4714b9dafd40541fd4724f05fd4064bd4fd08cfd47042e11fd08c1b9fd08cfd38e144143342e13e0434344343884326b1,0xfd40761b9125f0ffd40811f885f03f361fd47915882112028272e082e14fd47a2780b92882b928b920e0272881212022fd47a20fd47b0224e088212112212e1f,0xd09025fd47b2e0fd090fd38ffd090212b612e00fd47a282bd202070fd09170fd390071017722010fd41a0fca11881fd47c1001fd092fd391fd0921fd0921fd09,0x2fd092511fd47d1e0fd35a88b912e0c72fd093fd3929fd425fd42f11fd47c8fd094fb85fc91fd47dfd094fd0948b992e0fd0941fd094fd0941fd0941fd35b158,0x8fd4791e000bafd47e9fd47f9fd480fd4814fd48129fd40cfd482f60f5fb3f60330f61800f61fd40e9fc2b1fd47efd480f17bafc3fd481f60f8928fd482f892f,0xd486f60fc4fd4862f8a]) c l5 n5
  have l6_12:=lSF2 rd6_12 472 rx5 (dH rP 234 74 [0xfd4889fd489fd48109ba90fd48a9ba9baba0900f210955fd0950e05e0ddfd40cb6fd48cfd48d9fd096819e0ddfd096fd096f5ffd0769e1fd48cfd48dfd097fd0,0x979fd0973399dd998fd48a99022120fd40e0fd48e00fd098fd098fd48ffd490099fd09990fd4919fd099fd09909002fd4919fd09ae1fc2fd077f8afd489fd48a,0xf789e1dddd099fd48cfc30fd493b69fd4949fd4950fd48dfd493fd48cfc42b62fd4952918fd496fd48d8fd4961fd4972244f37b1f37fd498fd4992884fd49984,0xf37fd49a9fd49a99f37ddfd497fd498fd499fd49aba12fd49afd49b84f3784f37b1f37fd49cfd4990fd49dfd49e8b35b1b3b355b1b1b3e1fd49dfd49eb1e3fd4,0x9bfd49cb1b100b3b1fd49d0fd49f3bdb1f37fd49e124fd49f12fd49d284f3784f3786fd49e]) c l5 n5
  have l6_13:=lSF2 rd6_13 472 rx5 (dH rP 227 54 [0xfd47efd49714fd47fb1b9fd480fd4982b9fd481fd499ba4018141147441f8afd49bfd43f402824272e14fd488b1fd43db4fd489fd49c202442fd09cfd4a02e00,0x2fd09c204004ba2e1ba4e02fd09dfd4a02e002fd09d259282fd4a2240fd4a2f6249fd48a22f620fd4a4fd4a0f213325e0242252422fd4a42e10ba14dd3f381b3,0x240fd4a6b301fd4a60468829b12fd4a610fd48cfd49df472e0fd09f2122f472f60fd49a22fd09f2e2fd48dfd49e25920292012291fd4a70b99fd4a8fd4a24728,0x27242e141718141744112fd4a719b1fd4a8f6224baf61c7fd48e22]) c l5 n5
  have l6_14:=lSF2 rd6_14 472 rx5 (dH rP 202 9 [0xfd48ffd490fd491204004fd0a02e1fd0a04e011dd121212fd493fd49ff2133fd4aa934fd4abba4ba2e1ba44bafd494b161b9fd495fd4aa224f8b882722528202,0x8202b972e0f8b2e111252e2122f8bfd4ab2e05181fd0a11fd0a15115122841412121220fd4ad2fd4adb92fd4aeb9b9fd4ae2e0b42fd0a2fd4ad2e2fd0a2201e0,0xfd43b021fd43cbf2bf2e0b1252e0812210101fd4af1fd0a3fd4b04212fd4affd4b0542025fd4b1fd4b20fd4b3fd4b402fd4b12fd4b32fd4b22fd4b4102fd4b52,67993178129]) c l5 n5
  have l6_15:=lSF2 rd6_15 472 rx5 (dH rP 326 24 [0x9fd0a42e191fd0a49fd0a4622fd4b0922fd4b6fd0a5fd0a5f001fd0a51e1fd4b603e281221044fce240f09fd0a79fd0a79fd0a7fd0a72e1fd447fd4ad2219190,0x104fd019410f0924fd0a844212422124fd4b82fd4b9b9fd4b8fd4b9408122b640454197e00820e0fd4ba07fd4ba117e20820fd4bb074554548155220fd4bb13f,0xd4494fd44afd4b893fd44bfd448fd4b9189e0fd0a999bd9bdfd0a9fd448fd4aefd4bc914192124fd4bdfd4be4fd0aa2e11b914fd4bdfd4be8fd4bf824fd4c08b,0x64b64fd0ab8122b64fd4494fd4c1541fd4bffd0acfd0ac55b6b6fd0acfd0acb6fd0ac3fd44abafd4bdfd4bfbdfd4c0b6fd4ba1bd455454558122fd4c1b61fd4b,0xbb6fd4bf18fd4bfb6fd0a9fd0a9fd4c2fd4c3bde0fd0a9fd44bfd4befd4bc1fd4c2b61b6841fd4c34334408122432234114e122c62421224e03344081227707e,0x5f090e2351fd4c4fd44d314]) c l5 n5
  have l6_16:=lSF2 rd6_16 472 rx5 (dH rP 251 118 [0x8fd44e44fd4c42b6fd44f21fd4c5fd4bafd4c5201fd4c601fd450b1f09fd4c7fd4bb04554812e0fd0ad2292e2fd0ad252fd4c622fd4c7fd4519109fd4c8fd453,0xfd4c921fd4c811b1fd4c9fd4bc4fd4cafcf11fd4cafd455381416fd0ae2fd0ae2e192b4fd4562e0122fd4cb2fd05afd4cbb3b1210800b8b881b8b820b8e10b8e,0xb628228b30e0188205b3e0b6b3b3fd458fd4a022552e118504fd0aff63fd0b0f63fd0b1f63fd0b25fd0b3f63fd0b42124820b118f645f64f8c5f8cf638282,0xb35b355b3fd459582522559552fd4d0fd4a2842124f8df8d414bdb6b1fd4d0b6b6b1b6b1e2fd45af62995b6b1b1bd90541f6441bd54bd21f8c4b64]) c l5 n5
  have l6_17:=lSF2 rd6_17 472 rx5 (dH rP 281 78 [0x1fd4d212fd4d202122180fd4d288b8b8bdf64b8b828b8b800fd4d3bd804b8b8b6f8c8008b8e10e128b3b382e0b3b3b6b3fd45cfd4a499fd4d3b63e00030524e0,0x124212fd4d4fd4c582b4f6352243e321f65257f65122f652512e052e2552534554554212252b12e25525212212f652b3212212e2b3fd0b02112b12e2b1fd0b12,0x1212242112e2fd0b52e2b9221225fd4b1500b355b355b355b355775b3007e157fd4d6b155b1b15fd4d65b150055b355b300b355b3550f0921fd4b2fd4c700fd4,0xd77e2081fd4d870fd4d907e007e05f090e3fd4d80b1f09fd4dafd4d900f09130fd4dbfd4dc50b3]) c l5 n5
  have l6_18:=lSF2 rd6_18 472 rx5 (dH rP 215 46 [0x5b10b3b355b1b1b3e1fd4dbfd4dc7e35b30057b1e3fd4d7fd4dab1b100b3b1fd4db013fd4ddb1f09fd4dcfd4ddfd0b655fd4db50e15fd0b650e0150070f0907e,0x25f090e1775fd4dc7e0007b35b355b3b35e0005e0b1b15225525e1b12e155b15e00b12fd4d32fd4dbb61fd4dc82820400fd4de14fd4dd1b62052fd0b755fd0b7,0xfd0b755fd4de55b61b69e1dd21fd4b5fd0b89fd0b8622189022f8cf64fd4dffd4e0b6fd4e08b6929b69fd0b9fd4df9e1fd4e2fd0b9fd0b9b602990bd224fd4e3,0x120fd4e38fd4e30221b6510bafd4e4fd4e51fd4e4fd4e5]) c l5 n5
  have l6_19:=lSF2 rd6_19 472 rx5 (dH rP 260 96 [0x191fd4e61fd4e719119b311b3b3fd4e7fd4e5fd4e8fd4e91b3b311fd4e8fd0ba9b319fd4eafd4e5fd4e4b3e09fd4e69121b3119fd4ea122b3922122fd0bb2292,0xb42fd0bb2fd0bb229fd4662e0109b1b11b1e01e262fd4eb02fd0bcfd0bc16fd0bc61e16fd4ebb322612e00665012422124212e093323fd4ecba12422122fd4ec,0x43042e114411033fd4ed13fd4edba4ba2e11490fd0bd2fd0bd2fd0bd2e192fd4a82e0922fd4d0fd4df0121fd4ee1fd4eebfbf0088b9b90bfb9bf0040f8d44fd0,0xbe2e11e04f8dfd4e0fd4ee42b112b18416b1e222fd4efb11211b1fd4e219b1fd4f02e0fd4efb191fd4f0b12266262b16]) c l5 n5
  have l6_20:=lSF2 rd6_20 472 rx5 (dH rP 331 40 [0x3e200302035442e012fd4c9fd4f10fd4f1b12146fd4751304fd0bf2e114fd4751fd4f2fd4f343042e1144162121e028fd4782b6dd1212fd0bf2fd4782e0fd4,0xf5fd4f6212112e11fc5212fd0c02212fd4772e012122fc56621028b4b4fd4f721fc5fd05a902802b12b12e1022812202bf2bf2e1022802e0116144282884fd4f,0x888212e112e1fd0c12e0fd4f820b98202e11b62e0fd47af8b2218b9516fd0c2fd4f968fd4fa682fd4fb26688fd0c2e12e1fd47a8225855fd0c32fd0c32e10b98,0x2e1fd4fc2288fd4f9288fd0c45fd0c4522b981122fd4fb5e08820e0245242e342212fd47b41212fd4f821fd47b244121fd4f8224e02112e3522b9fd0c52121e2,0x5fd0c61fd0c6522112262fd4fa22fd4fb2252521]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 l6_6) (LNa l6_7 (LNa l6_8 l6_9)))) (LNa (LNa (LNa l6_10 l6_11) (LNa l6_12 (LNa l6_13 l6_14))) (LNa (LNa l6_15 (LNa l6_16 l6_17)) (LNa l6_18 (LNa l6_19 l6_20)))))
  have n6:1343=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 1343 rx6 (dH rP 1534 27 [0x7700990e071e2707e1110e53e10e17b237b230b20ef603a370e2a0eaf167728012068b3b30e0c00c370f16c007e007e00e0b30080262081b30e1512210f28330,0xb104140f29f280b43b4330e0101030310e01441fd0c855f2828280e0c05c05fd0c80e0202051520e282280e13e10e1b707b737b730b70ef603a370e2a0eaf39,0x28012068775b30e0c0c0700d10b300822807e000c0c0210cd003e40e13030f530fa72112210fd32b0f2a8f3f82fd32e00f40684b1413300b10fa8f2a0b4b4301,0x10130300144103e2030e232828b8b8fa9f2a0e0c0c0b80220250100802620810b8e2fa70e1b300771e1b30e077007e200220e1122129020012122809171e0322,0x10117e01181816001171f1e7b4b47028031832282284081874607e100622070770710177171181801601e00e181181b31e10101e000114613171e24131010117,0x810101e071e03010220b17b170e11b722610b7220e02020202e002202e10e1122112120bc122102202604014221141142210b711314101e1010100100110f54,0x1e440114613171e0913110f331100114081420211401e24130034140093e301010030e131441e000114613171e241f7410117781e17113161e000114613171e2,0x91314117081e001f1e171161e0014bf2214142201bf1140101f21001101e00fa55010e1c5c5001c5c51c5c5101221221e021201f5421021e2ba11303e0113312,0x20e01fd0cc1001130101101e1cd0fd0cdbaf530fd336ba01c2c2ba9ba11ba9122ba1fd0cd1901191e3fd0ce0f75f761f4191191911c0c0b39b311b322b31fd0c,0xfb3fa701e2f4117b4b47128182110e182281881771771221e0f3401e02f35f347e0b47b4177122121801e2281f110e182281181871601e02219101f8e0770017,0x717710122050fd33d82281181801f33210201e3f0d1107700171771701e0818016220e1822821021f8e1101b1f8e2f57f11f0d03b4b430220200101208228488,0x403e303003030fd340fd341240159f42fd34012430f17116f2b01101fd0d15fd32b561211b31e0b111b3b31e2b1b1b3d4b3d4b3e39922b3f28b3f2a12212992f,0x17f2b5fd32e020f3f1f74017e217e011771e2818716757f40811811711b311f5512f5516b1b4b1b4b1e6f1922b1f29b1fa81b1262b11b011212b1b1b02b1b12f,0x35f57b1e110b3b12f174b0044f430faa3fa6b1f8e1fd34a101f2b6121200f77fd34cfd0d4b4b4fd0d4002f7721022910180822848840fd0d4e30f750e1f430fd,0x34d021022f7724f781fd0d51091e00c6fd0d50fd0d5fd0d51fd0d5fd0d51220e11221e02120161faa11201bd9fa6121221022fd34d011fd0d6fd0d6210b02061,0xfd34ff171e10c0fd0d6c00fd0d6e200220e222fd34c2f41020e0f78117b47b4017717711281e082020082281181871611011fd34a1e2911f8e0770017e011701,0xe00e111818016811811011f8e11]) c l6 n6
  have l7_1:=lSF2 rd7_1 1343 rx6 (dH rP 1864 59 [0x1171181e00f1e81f2b178181100770017701e00e1110107707101771701601e00e181181b31e10101b3e21b3e011b391e0b31fd350b355fa981181191b31f42b,0x31e1fd34f1120101c4004bf14142210bf1141101e00fd3515010e1c50c501221221122110c591c59102211911c0c03103133103112201031311221130b73b53b,0x5b7b70e13030e2fd3520f790e1b50f7a0b5e10e2b5b7b4b4b71122010e12e01e182281881010b71b7b71e100221e20ba1fd355221120b7223b7242202e102e00,0x224200220f7b2e840140441142210b711314101e10101100110fd3571e220fd352ba0fd3584c2f7900fd3554100100f58c5c52201211200220c50c2c50f7a001,0x101c5c5101090ba102f7b21e221201fd3570101e7f581130c23303e10030fd35afd35b0e630300fd35c0fd35df02f02fd35e00fd35f21fd0d7fd35a2fd36011f,0xd36100fd36233110011fd3620de880030fd35b03e1030110fd364f7c0e3fd3660303fd36700f44c0c030012211fd0d71fd0d7fd0d71fd0d7fd0d7101baba1fd3,0x6910fac1e32211fd0d9fd3641fd36b7e082e10fd36c1fad30fd0d9003303e10030fd360f7c22110e230300fae0fd36f77220fd370131011881e130fd0da00310,0x3310301e100103131e00fd3713011030fad30fd0db003303e0030fd361fd366110e2300fd3720fd37377440e03e50120e0ba0e230fd374faf02fd37620e2f7d3,0x30fd378880fb03e10e2223e8ba3e1003355fd02ff45a0fb1f7df7eb90820fd37d1f7f33b13fb23311fb33fd381f7f33c23e503033fd36911330030fd378303,0x3fb43f5ab9b94430d50e03311331032201fac011003011301de02fd38421101e10e033113312201fd3850110011301de88112c22011dede22300122c2dec2fd3,0x5cc2de1131dede1babafd3621fae11fd372011fb41e7331e00011880e03303e00110e23300315010110055de33dede1e03f80001551511503de3fd35d03e11de,0x3dede1fd051de11de303031fd36bfd36f01fd37101fd0dd10fd3731f7e3131fd0dd1fd0ddf5a11fd0dd11fb5f8f155fb612fd389fd0dffd35efd0df212fd0df2,0x42fd367221122402213224822822fd38a2e5fd38b2312232e1fb7220032124202212402248822fd0e011fad1f7f8811c0fd0e0fd0e0fd35fc0fd0e01fd0e0fd0,0xe01fd0e0b3b3f44122fd36c101fb0f451e05fb518b918fd3892fd38b21c00c20c03103133103012201100103131e00de8822113b43b4031331e1212e00e23131,0xe12e08228118183162211233039a300fd38d220c50c501de090ba122112215c51220e0221c5c511fd38d1e02213e103301122a11a221e0212112112e60330122,0x112121a1221122122122141432e131e131e1a13311401001e031151fd3853300221e00de0313313013221e1202023fd374fd38e0fd351ab4b4a0a2120e0210e0,0x2fd3511108228488430aa0ae100300faf00900a0fd38f20a223a242202e20fd3762e10224200220fd3902e84044214e12240a443a4404e10404400440fd3914e,0x2f7d1fd392b60fb8aab10fd0e10e0fd395fb830aa0ae00e2300fd3780e0fd38e0e3fd3960fd397b6b600ba2fd35121240fd396baba0ba0090e3c5ba0bae20020,0x20e05102fd39020114021204fd391fd392ba00ba0fd3970fd39821fd399240fd39a21282124fd39b12fb8b32fb0fd38f210fd398b6fd39bc0c03e201209120e2,0x3030090fd39c77093e400202030e03030e112214224095335005320101fd0e255c55fd0e29503fd39c2023005912214224553b43b43e00e12020e13003011030,0x28228408183460921219c0c0b73b730b7e10e1303120e2a0e1f810f5b07fb9fd3a070e2fd3a143a4434aa4434e13404002140d9445f5c4e62e000243052f8102,0x430e05c55ba0521250f5b0012214521254f5c5ba053059005baba55ba55]) c l6 n6
  have l7_2:=lSF2 rd7_2 1343 rx6 (dH rP 2226 109 [0x2fb9fd3a3240521282fd3a02124f82122fd3a10f45f3a55f82c0c0b79b79b7b79012030e29090e0909fd3a50e09bc9bcb49b4bcbc90e12020e3909bc0090bc00,0x2911082284884099dd120e49bc009fd0e590e090fd3a8930fd0e59fd0e5fd0e5030e190bd9fd3a90fd0e60e1c50fd0e702200512214224fd0e79fd0e7fd0e790,0x90921212fd3a592c0b72124212e002e002242002e5012102252421022fd3aa1fd3ab12fd0e822342e002e1112e0122421022fd3ac242e412e0fd3ad2912022b,0x6f7efd3922102251fd3ae2f7e9fd39212522fd3af12fd0e922c542e212e012242e412e0fd3b0201028024fd37dfd3aa52fd0ea2e012e4b3fd0ea22d412292e1f,0x7f292fb892fd3abfd3ad22fd3aefd3b02e0b02e0622102a135327223a2231242232e13292a92123fd3b122fd3b2fd3b32e93232e2123202e212e0fd3b11242e0,0x122421242e002725201fd3b22dd3ba2fd3b4252c52ba2e212e212e0fd3b323fd3b5ba1242e01224224b1412241e0b142213b1114131e1c4113191b19114b11e1,0x41414e03b14b1443114434040044b106fb3fd3b61901fd3b7fd3b801b1131302011fd3b94100fd3ba2b1fd0ebb42b412fd0eb22b12e1fd3812e0f192fd395fd3,0xa821212fd3bbfd3bc22fd3bdfd3be2e162e0b02e3fd0e1431310e1c2411fd3c014f901422fd3c1441142213f9011314131131e00e01fd3c01c241e233114b10d,0x140604fd3b740fd3bbfd3ab0b43b403303301010101033003301e0046401b014414f9034f90f9041141e04fd3c3fd3c44fd3c5014fd3bc4fd3ad101103e10330,0x1f9044f90101010101e20330144114fd3c641fd3c74fd0ed22411422fd0edb41b41431e00e01c21c21e23900fb41fd3969fd3c01e0fb49fd396fd3c01f904c21,0x4224114221c2c211c214191e191e240b14c2b4b4c20fd3c91a1303fd3ca9bc0e01e0441c2c2114fd3b84fd3bafd3bdfd3aec2e3f583f5a1fd38d13ba0fd3979b,0xa9014414fd3cbfd3cc4c2e1fd38d1fd3cd1f58f5aba9fd3ce9bafd39714414c2c24c2c241141e14fd3be4fd3b01c211c2c299c21c244c21ba191e344114141b4,0xb431e0310f901e1432e1145b4b4c211212010e1228228188105501c2c2110de212105501c212211221e020fd0ee223fd0ee242202e20fd3842e10224200220fd,0x3cf2ea4014044114212210fd0ef11314101e10101100110fd3d01e2fd0f033fd0f011212010e12212211221100c5fd0f001fd0f0fd0f01101e00de212109501f,0xd3c0102fd3cf21e221201fd3d0115c55c212121de5900122112211221c299c51122c211c2221e0212e6122112121c222122120fd0ee223fd0ee242202e00fd38,0x42e3022402fd3cf12242e74014042241142210fd0ef11314101101e00101fd3d041e202203e10e16b222634622040202002002202e062e10e132264202460022,0x11422422022612b222342e402e11213229248218112242e3fd3d12e1b811fd3ab281120682121e00c0b8c00b8b801b812121212095009f3a02280262181102fd,0x3d121e03e40e12020030e13030e112214021234fd3c5091221b222342e602e11122132292412212112242e202e0fba2e012e0fd3d302203e10e1b2b222b234b2,0x22040202002002202e0fd3d42e10e1322fd3d542024fd3c61e042024022022fd3d61e2b21e701e73e10e11b21ed0e11e2fd3c71e204b2040041144004fd3c501,0xe1404fd3d3101103e10e11b244b2101010101e20e114411404102fd0f112112e2112fd3ad12112fd3d3121e0221fd0f1b89b80b8b801122fd0f1112121212e20,0x9f3a0122112fba21e02213e10e11122b211b2221e02121212e60e1122112121d512021e021210221221533fd0f2013cd002212211221fd0f255ba1fd0f2fd0f2,0x110de221ba55fd0e61fd3c912211221e0cd0e1f8055fd3ca02022528218182212112fd0f322c542e2fd3d72e21ba229242e3fd3d82e2125252e25252e5028812,0x42242e0828fd0f411fd3ae2121e05c0c0fd0f4112125159002218125268fd0f455fd0301fd0f415fb52121fd398559152fd3d821e05ba5fd0f21de15fd3d95ba,0x122112211221bae11122fd0f211fd0f2221e0212e6122112121fd3cd221221fd3d9f80590e1fd0f59fd0f599c5fd0f5fd0f59fd0f50e0202009fd3b59e1fd3ce,0x12214224fd0f69050c50c500fd39c091221422450e25c5900905225212e01212522542e25225242e612c52fd0f72e012e0fd3d7292ba2e552e0121242e11242e,0x1fd3da21212fd0f412112e2112fd3b012115fd0305fd0f412121fb5595fd3981122fd3da11221fd0f499fd0301122fd0f411212e21221]) c l6 n6
  have l7_3:=lSF2 rd7_3 1343 rx6 (dH rP 1629 98 [0x3e0b43b41331221212e000130e182281881e07b4b471281220570822818817717712e11961e12213e10e111226116221e02121212e60e1122112121612021e02,0x12102212215b4b4fd0f8122109702282281881fd0f855fd0f816611212fd39a5591612211221e05fd0f85fd0f81221595fd39a122112211221fd0f899fd0f811,0x226116221e0212e612211212162212212212122612112e21212112612612112e21126121211221fd0f999fd0f9e212121212fd39b9f8292c0b7227124202e012,0xe20224200220fd3d7282282882e1c0fd0fab42b41242f762e002e2fb6fd38a2e13220212421122828220228228182262e3fd3db2112e7c0fd0fb22c0fd0fb22f,0x412e2fd389fd38b2e10220fd3d1225fd3d82e0fd3db2e062125b42b41242e30fb722022024282211282282882e20e13e10e17b237b230b20ef60d9039370e2fd,0x3dc0eafd3dd409bc104600b4c4b403fd3dc0e03001046401b0330090fbb93e10e032801206877990e1c0c3c007fd3dd0e0900802620817e10900fd0fc55fd0fc,0x90e330030e190010305a2102250fbc5021210fd3e03fd0fdfd0fd004b110fd3e1fbc0fd0fd0b4fd0fdb4fd0fdfd0fd0e3a1010900130e01441fd0fe55fbc2828,0xe050c05c05fd0fe0e3d120205002510e182280510c50e0950e155c5900905fd3e209dd49140b4b4bf0e09bc0014419bf0090fd3e39bfbf0e09282877590e0c0,0xc070e09008228770e05003e40e130e0303d9090fd3e42102250fbd8dc800fd3e66833001b140fd3e7fbd330b43b403e00e01010e033130e01441b8b8fd3e8fbd,0x282800b8b80c0b8c00b8e002020e015290e0802620810e041fd3e921322702021822124050171122fd3ea117120217e018119571711912210120217e01181e06,0x117b4b470280897122822848847e000567062207410f199fd3ec1881070701e00e1811871191e20771701e0010130faf3e00e0fd3ed303030e0305003e20e5,0x30fd3eeab98b9a0fd3eff830f840f5d0300a0e030e2b933b10fd3f30e1fbe0fbff5d30a003303e00e030e23fc0007002280080e0f46fd3f8007e40e21100f837,0x330fc00e170f5e887700fd3faf5d0e0700d100110e18870fd0fe007707e00e0b3110e0fd3ee07f5e001e1fd3fb1fc10e03110011b103311fd3fdfc13003003e1,0x11fd10011fc111010fd100220011711b31011fd100fd1001fd10001f11fd3fe07070122050fd3ff82281881107717710221011fd400110707011881220e18228,0x10717717022101191101f34fd4019fd402fd4000010322001131101033133113112120258225fd3ed19030a00440e14504044530a99ae004430010fd403919fd,0x404fd38f1095fd3ee5302033011881733731e03573811871101e03771731e031919fd101229fd3e422113110101e0fd1019119fd4051e02b02fd406f83fd405a,0xfd407fd4081e1f368fd40a5110199565f8429219fd10299119f199d4d4fd1029b3229fbc9fbd1221b3b3fd1029fd102fd1029229f5dfc1fd407f36530101019,0x33a33223fd3e0931221422133a9aa9a3223e010f199191e027e01225788131771010119fd40b1e077052fd40cfd3ea1701]) c l6 n6
  have l7_4:=lSF2 rd7_4 1343 rx6 (dH rP 1752 126 [0x7e21e1881757fd3e6811817e111771e0711911f5f1625fd40efd40bf5f712f8e0021e104119b19b1119b10011b19b1933b19b1b101130040040b104c440449b1,0x90e0b1930b19b1b1044300b16990b11fc2b1fbe0fc34b1224b00411b1b19fd103b4b4fd103b1b122fbbfd3e1fd3e3fd3e71fd3e9262fd3ec1b0f19221b1b1fd1,0x3e3b122b1fbffd3fdfd3fefd402991099144141f194b0044fd411fd407fc00fc4a91f4710fd4149fd415061f362f460fc6120fc7fd1040fd104e0b4fd104b4f,0xd104e000fd0ce00202fc6100fd3f8003122fd406fd40e0fd4110180822848840fc821022fc600fd419010c60fd105220e11221122131131e00fd105fd1051fd1,0x5fd10511fc41e0221022fc870112121fd106fd106fd41afd4071e10c0c0fd10600220e222fc7fd1060fd106e1022fd02700f5e0e0fd419117b4b47128182110,0x20082281881771771e0fd40811f471107012200881377177131011fd41511070701e00e118818118107e011701e001191e2818711f368181171e00070701e00e,0x1107701e0019b39fd10791e1881955fd3e881181b3fd1079fd10711fd10791e2fd3fa1919fd4041e1fd41a112213e10e111226116221e0212112112e60e11221,0x12121612211221221221313e31322121213221212113e1002e11221a20502271fd41b3311b134043fd41cfd41b3e0b43b433110101303033a30e01144144112f,0xd108242e7132241828121282e3fd41d232e0321221242e148822fd10911fd41b282811fd1095fd109c05c01fd109221212b35b35002252fd41d218228033b43b,0x41331221212030e1132e182281881e00103303103131212102212210303221221102211032e01022fd41e20fd41f1fc9334b14011b10fd421fc9030b43b403e0,0x101301103031e044103440212b2242e102e311828122132242e3fd422b8128281fc911010c0b8c00b81b812121022050b322802621810b302fd422211212280,0x9218221093e0b43b413312212123e0030132e182281881e0030a30fd42300131031301e0212016030322102621e1021021e0022110322030bf01122109032212,0x21bf10bf1bf02211022110ba221221b1e1fd10ab1fd10ab11122611fd10a221e02121212e6b1fcab1fd425122112121bc122112212113e50202034242fca9303,0xe0331221030302204224030012213e300fd425900303e103e1030e43b53b50e230fd423030e2b503030b523232e0020202e402e06023242e10202e042211401,0x14613131e0010101e140042201141e001011fd355f21301105901f1312030e333b10f85f133e00e03bd03e0bd9f13fd340212fd41e721245fd41f5622fd3502b,0x3212e0d42b32e0b32fd41b2fc92e1b3212e19b3f13212b4b4b12e0b12fd41c2fd4212e062e0b02e002e0b0b1212b12e1b12e1b1f85212122fd10b2fd10bb42b4,0x1242e002e2fd0ce220292128282282882242e072b72e002020822822808226021242202e2422fd34102bd942e0b022622112e3c02fd10c2e00225fd41d220fd4,0x222e1fd10c2fd10c2e1fd0272e1122b4b432e202021288228288212422421223e60e930030e130c103fcc3b50e230f860fd42b3e103e003e10030e730c103fd4,0x2c3b50e230fd42d030e4fcd0e03003fd42f00fd4307373b537370e3f02fd10d0e3f020fd4313fd432373fcc370fd4330ec70fd4340e270f870e13e10e17b237b,0x230b20eefd10d0e5fd43603fd437370e2fd4380eafd439b5373b537370e23fd43ab530b50e9b50fd43b0e2fd43c3fd43d3b50fd43e00b5fd43f0e5b50fd440]) c l6 n6
  have l7_5:=lSF2 rd7_5 1343 rx6 (dH rP 2130 49 [0xb5b237b230e13e10e2b20e53fd441b5300fd43f0e5fd4420edfd4430e3fd4440e2b20e53e10e17b237b230e5f860e6f870eefce03fd446370e1f027d8007f027,0x70f020fd447f02f020fd4480e2f020fcd0e0f02fd10d0e2fd4490fd44a0f020e0f023e0030fd44b0e1fd44c3033003e10e130300fd431fd43600fd43cfd4430e,0xf220e0fce300fd449030fd44dbbfd432fd43d0fcc0fd44efd10efd4460fd44ffd4500fd4510fd452330fd4530fcfc80f860e0fd4550fd456fd45230c40303e0,0xe03030e1fd433fd43800fd43efd44430e3fd44a03fd4570bb007e0b5770e1fd42f0e0b5fd43f0b500fd35e0e1f020e0fd458fd459fd4507330fd4570e170fd4,0x5a770b50fd45bf2c0f870f020fd45cfd45200c30c30707e00e0fd42b0fd4300e17fd43400b5fd440fd35f0e3f020fd44d07fd45a003303b5f1433003303303fd,0x45e3b5330e03f59fd45f3e6733b23e1b7fd4603303b5033033c13300b53fd46233f59fd46303003e7733b23e1b7fd464b570b5b503fd465b530b5b2f10b5b500,0x33b5b50e0b5b5fd4673b57b5fd46837b5e2b2fd4693fd46a3b5b5fd46b3b23b5e1b7b5e0fd46c7fd468b2b5e13fd46db533b2fd46eb53b2b5b5b7b5b5fd46f73,0xb53e6b2b23b5b233b5733b573b5e13b233fd47033b5b73b7fd4713b53b2b5b507b5f18b570037fd462307b20337f59fd473070077b5fd46833b57e3b2fd4743f,0xd47537b7fd4763b237e0fd04db777b7fd4777fd468b277fd47877b737fd479337b23b7fd47a7fd04db777373e6b2b23b2b233b7733b2737fd04d7fd0513b233f,0xd47b33fd04db73b7fd47c3b23b20e1fd051f5903fd051b7f59fd46330b2f5907fd051b7f59fd473703703e103307b237b230b7030e27070b233fd47d03fd47e3,0x70b207b5773b5370e1b50b50fd47f3b5370fd4800e6b50e1b5373b50b5770b503fd481b530b50fd4820e8b50f600b50e0b50e0f610f890e0b50e53b233b23b2b,0x23b2b230b20ef40c10e93fd4863f8a0e2fd4880e2fd4893e40e430e1303c13fd48a3b50e2fd48b3e1030fd48c0e3303fd48d3b50e230fd48e03303e00e530e03,0xfd48f0fd4900e2fd4913e10fd492fd49330fd4940e03fd4953fd49630f220f22fd49703c503e1fd469fd4703fd474fd47b3f22fd47d00f2230fd352030fd47f,0xf610e13fd4983fd49930f220f22fd49af220f220f22fd49b3e50b503e003303b5330e03b5fd49c3e0b53e1b5b5fd46afd475fd49d3fd4623fd47efd10e0fd49,0xe0b50b5fd49ffd4a0fd486fd4983b53b5e0fd10efd4a1fd4a2f620fd4a40fd48a0fd4a5fd4a6fd4a733fd10efd4a8f59fd10e0e0fd4a9f59fd4aa3e10b530330,0x3303fd10e330e03f59f8b3e6b533fd053fd4adb53370b5b50b5fd10e0b5fd4aefd4afb5b50033b5b50e0b5b5fd4b0b577b5f8afd4993b53b5b5fd4b1fd4b2b5e,0xc8fd46333fd4b3fd4b40fd4b5c80e2fd4b6fd4b7c80fd4b8c8fd4b9fd4bac8fd4aafd4bb03bf03e10330fd46bfd4713fd476fd47c30f79030e2fd4800f890fd,0x48833fd49a03fd4a13fd4b10fd4bc0fd4bdbb0b2b2b53b23b20e8fd4befd4bf0fd48ffd4a2fd4b23fd48a3fd4c00fd4bc0e0b50b50e1fd4c10fd4c20e1b53370,0xe13fd4c3b53b50e5b50fd4c4b5770e1fd490f62b50fd4bd0b50e1b50fd4c5f2cfd473b57b5fd4c60b5b50f2cb5fd4c7f2cfd4aab50b5f2c0e2b5b50fd4607fd4,0x6470c3b80b5fd46c77fd477b50b50b50e2b50b50fd489fd48bfd491fd49b0b5fd4a8fd4adb50fd4c1fd4c20b5fd4c5003e103e10e010e830fd4c830030fd4c90,0x1f800de88fd4ca00fd4cb03de01030e030e053e00e05303003e00e33052fd4c80fd4ccf63050f640300c403fd4c90e2b9330e1f8c0fd4d0f640e03e00e23f8d0,0x722fd4ca080088105b9007e20e01100f637330f8d0e170fd4d28877005f640e071e0fd4cb011880e07e0110e0507fd4d200fd111037212211228240fd4d3093,0xe40e12020fd1110e13037030e13023221402023460fd4d4938283009018f65388fd4d6fd4d70fd4d833fd4d938f6583fd4d700fd4da3e20e11010e2300301103,0x10081830fd4db30e13041014360093e30e01010e130e23011441fd4dcfd4dd8fd4defd112fd11101d88fd4df3e0032120e022030030c103e10e030e2300d803,0xc1fd113fcc2f65f2e240121ce1c733c70fd11400c70fd4e4c7030fd11530f8600303e00e030344004640fd4d6fd4db3040040fd4df0344fd116fd4d7020fd4e,0x53211224fd4e6fd4e791c7fd117fd42b00b3fd4d3fd4d801001f12fd4e6372322724938983fd4e800902843e40e3303d90e33903030933004101436393fd4e99,0x3b43b4330e010100303030f903e011441330e2193fd4ea93e30e040400303030fd3c53e0434490fd4eb39221122124fd4ec93828309016886fd4ed9fd1179928,0x91296800fd117c09c0fd117fd1170e020200909091159528228fd4ecfd4edafd42c2fd4ee822f2e240121ce1fd118030a30fd42d003e003e00040b1fd1140046,0x30344004640fd4effd4f03040040fd4f110fd1190fd4f2fd1180344012218221240fd05e0370fd4f30fd4f43e103220e220e01227402023460303e10030e2fd,0x5e0037030fd4f58f2e2808fd4ee388fd4effd4f6300fd4f7fd4f80fd4f98fd4fa383e103110e210010081830fd4f033fd4fb3fd4f800fd4fc030330030e2340,0xe013463e103110e210e0144130e1300fd4f40303e0030e2fd4fd00fd4fe82d88fd4f1fd4fffd500fd501fcdfd05efd4fd020211224fd42ffd4f80fd5023fd503,0x1fd118fd504fd4f49102f12b3fd43000fd4f3fd4f900fd503]) c l6 n6
  have l7_6:=lSF2 rd7_6 1343 rx6 (dH rP 2311 104 [0x322724378fd50538084fd5063fd50700fd50802211221240fd5093fd50afd50b8fd41e82fd50c30fd50d06886fd50e28b312b368b3e100b3c0c0b30b322b30d,0x10025518228b3e30b30b300fd50bfd50e330e0133133100121202e113010e011021021e03114143042e11310c41e03110e01140141101e031781282b911fd50f,0x132e011001011202116010773737110210210011880fd5103f65371fd51111211281181871fd5122e2fd431fd5100fd07f0d80fd5130fd514fd11afd4321022f,0xd515240fd51620fd51700fd518fd5194fd51afd518fd51bc7fd11bfd43304fd51110fd07d0b94e010e027272420212112124202e5fd51c2732242e3fd51d0e02,0x12bb242028218112242082282e112132242e3c377210fd51f2061b90fd520fd5181001070fd11c70fd43400707e00e0fd4d30fd4f3221e0fd36c02002070fd51,0x302c321771e0b90fd521c70e0fd0140fd11d70f8700707e00e090fd4f4221026201fd512fad02002070fd51402fd51d204604004e200460404044046404403e1,0xe17b2446304040404404e060e1344704403e0032fd52220e022030030fd43603e10e0300fd51000300fd07f030fd523fd11efd437f65fd515240fd51620fd51,0x70fd524334fd5250fd5264060e0fd5270fd528fd524030fd11b30fd43800303e00e0303440fd511b03040040fd07d034477fd5290fd51ffd52a0fd52bfd5240e,0xfd0140fd11d70fd43900707e00e0fd4d40fd4f52207fd512fd37002002070fd52302fd51d2050122112280fd52c0920122182212450fd11f00fd52d0db13313,0xe01121278221310171120211633131713171221221dc1013112021167e0178331618177b4b4702802201808720238478187467e332329967e026121fd11c22b9,0x22b921fd52e2612121221026210220fd11c7fd11c707b807fd11c226702020202262e0b90fd52cfd52d0722702c32113e400202050030e1303322142240fd52f,0x3e1032fd53020e23012274020234603e10e15030e030fd11f0fd5313e702027722031037432023463223e07e03370220220dc1033472027467e53232fd121667,0xe046346fd11b4e10e0464044646404403e103306fd11b446304040404464e0603303446044626fd01426fd11d22622626fd532266262020e0220fd11dfd014fd,0x11dfd0140fd014b807fd11d226fd01402020202262e060fd52ffd5310722702627f1efd122fd43a9fd4f6020f2efd50f1191010ce11c7fd533070fd12370fd43,0xb0710107171181801601090fd4f71180161181881c71e201101880fd53401fd5351e100114613171e2913114110011700fd4d6101001fd51211371e20fd5361f,0xd53731101fd538011fd53921fd53a30d80fd534fd43cfd510fd536050fd53b22fd124fd43d0f650fd4fa1fd537010fd53c1fd53dfd53ec7fd53ffd4d6fd540fd,0x53d40b940fd125fd43e1fd51100b9fd541017228282fd5331101e1fd535070fd12670fd43f0017e01010fd4d70fd4f81e181801fd5381001e1331fd541117118,0x1e00fd5128e01fd53d171068810c311070fd12770fd44000107010fd4d80fd4f91e0011010fd53bfd50ffd533fd122fd441fd4d9fd4fb0f650fd4fa1fd542101,0xfd53c1fd54317106118810fd53511070fd12370fd44207101071181801fd512010fd4da0fd4fc11881fd5431011010fd54410010fd5121b2317b21e2fd54213,0x10fd53810e0b20e2110e2fd4db0110e01103e10e210101010e1fd5450fd5463e1031e00e13e0fd5100050fd5440030fd4430330e030e2fd5453003fd547fd543,0x330fd5480fd549fd0560fd4db011fd54a033fd511060b9fd5410030fd12530fd444003030e03031130100103e0508583053e2001010030e1303088085383e103,0x1e00e230e081830fd54b3350050330e130e03001b0b0fd056b01fd056fd12533fd125fd12501101e00fd54cfd05601b031b0fd1251e2b0131b0b010b001103e1,0x33001010101033007e10fd54d770fd54e0e170880fd4df0770fd1280e07e00fd4fd11046400fd54f044003e1031fd55010e04430e130fd5140030fce03e0003,0xe1fd536fd545300fd54f20c7fd129fd4464fd537044fd5510fd55240fd5534022044242fd51d0e047474041401fd53811404e2114fd5544734e00e13b733b73,0xb70e5b7b736b730ee60e239390e560e3220b77b770e11b722610b7220e02020202e60e1122102020fd555122112202601140114613171e0913110fd55611001,0x14084042210140101e24130034140093e301010030e13144140e013463e1031fd55710e230144130030e0db03e00e030e0fd5583310104161331e0331131e241,0x3101131e200114613171e241fd559101177991e07113161e000114613171e2913141170061101f1e17110fd55861e0014bf042214220e0101140101fd12a41e0,0x1e0fd12b05011fd55a330011fd55bfd55a0e0303e01100fd12a0030e1b9b81101fd55a88110e0b8011b82201fd12c0110010188]) c l6 n6
  have l7_7:=lSF2 rd7_7 1343 rx6 (dH rP 2007 67 [0xb7b70b7b9b7b70e2220e1880e0fd55c0880fd55d00fd55e0fd55f880fd560220b95c55052fd561200822050e0c55c5c50e4fd55c00d80e0fd56205bfbf0e18,0x8fd5630b9b90e0bf0bfb9bf04640110440fd55d040040b90fd562447b4b47128139738221e281202818810717712211051fd56402fd56521e02e0fd47f5d8fd5,0x664fd567f01fd48041fd564b94110e027272420202fd5651224202e27242e110077b47b4177101022110218818180fd56839371fd5691e122802dc2180202181,0x181871611f23fd4819fd506090fd505cb11910110fd56a1c7fd56b070d070fd48200110771771010fd4e80fd50722802dc2181e081801fd55601012102118118,0x1881331fd56c2211070f6670f6000171071701e0818016090fd508228026218188102102881c7110fd56d02fd56e21fd56f32fd5680fd56df610fd570c7fd571,0x4fd572fd569fd56c0f2df89411042720dc22fd56b2e4fd56e0e0272420212242022882470fd1300e07e300fd4ff118e0008b90e0fd573fd4dd70fd57407b9180,0x70080080707fd131fd447fd131e3b9fd131fd131b9fd4dcfd500fd4ddfd4fe11fd132b9b9fd54d88fd575fd57688b9fd577fd5785fd579588b9fd57afd57bb9e,0x20e0750c655c6c601e20e25505fd57c0fd57d8e05080880880507fd1337fd4480fd1337fd1337fd133fd13375fd13378b977fd1338b9fd13388b970fd4de0fd5,0x11e087fd13208b908b980fd54efd57e55fd57f8b9b98b98b98b9fd5808508588588b988b98c68080fd58188fd5758e20e0c6e08c6c68120e08800d808fd5828,0xe008fd5838855fd58455d8d85fd585082255d8d85fd573fd57650055d8fd449d8e1fd07f55fd54f5fd58655b9b9f2df2dfd587fd4df88fd588fd589fd58ab9fd,0x58bb9e0f2db9fd574fd577b9b9fd57dfd580b9b900f2dfd44af2df2db9f2d11fd07d464b9fd583fd586fd58c44b95c650fd57b550e150e05c65c60221e000500,0xfd58c8e10e02b2223b22420202202124202802e08fd5822e11322fd58d32242e202e0fd58e220e522b203e1b2b222b234b222040e52020142024002fd3760022,0x2e0fd58f2e1322fd58d42024fd59022022fd591fd4862f7d0fd5922fd5930fd59488fd5950fd596f8a19fd58dfd5973300fd1340fd13400fd599fd5940030fd,0x4880303e20e1f9001030e1100103fd3780e0fd5830304fd590403fd597b8b8008800fd59afd5940e1b80fd4890b80b8e20010102090e12002fb00880f1202fd5,0x8e203b4b4303220e11202001822848840303e1030e150e030fd59bf48505fd59c212fd59dd2fd48a25fd59e2401ce59f48fd48bfd59bfd52c510f12fd59d033b,0x43b43e00023100230e3510020103028228408183460030030fd59f030a30fd48c0310330133101030322102fd53021e221201fd557102110de28803301312211,0x221e0afd48d2582252450122ce1fd118030a30fd48e00303e20e03034e005d100460046405fd54b304004050310fd119044fd5a0fd11820212124fd48f50fd5a,0x13fd5a2ce21030fd5a3fd490fd11ffd5585fd5a41fd1185dbfd59f10b3fd491fd52d550fd5a2fd5a40330fd5a50e13e70303e055303e1fd136fd5a60e03e30e1,0x3030e123102300fd58512e003030fd5a702024fd492553e30e112214321234fd5a83e1fd4933e453e405533fd137fd5a903fd1383fd44b01fd13822113e11122,0xfd13811fd138221e0de1030312fd52221e02121fd5501212e6122112121fd5aa2212213e00fd5a530100fd5ab3030030fd49403e10e030e23005030fd5ac2fd5,0xab224fd495050fd5adfd139fd44cfd1392fd1392fd139242522fd53a2fd539242fd3ed2e33202242e63fd5ae232212e032e13e023242322324232e032422123f,0xd496050fd5af3e24fd5a8430e1443e1fd4973e453e55503fd5b0fd5ad151020c50e09005c55220e022055c5c500ba0522fd595fd4980fd5b10fd5b2fd5931305,0xfd5b3fd4990e03e21fd5aa1300443e100fd5b4fd5b23e1fd49a3e2ba3e3fd562fd586fd5b5fd5adf12f12fd5b6fd51455fd5b7fd5b200f12f12fd5a6fd5a7fd,0x5a9212fd5ac0022f12e0fd44dfd49bf12e15599fd513fd53bf45fd3ee553b43b413311218e030203e011311828320218118183161133a3e013313313e0122831,0x8113103313213288221133a3e01331331313311831811313213288323113221131181e036810113e0a33fd49c3313313313e111831611811311318833119a022,0xf382051cabbfd5b921f2e2420fd5ba2012ce11fd119fd13afd44efd515fd4faf2efd551fd5bb1202423f2efd5bcfd13ab4b4fd13a022001802251fd4fa812328,0x4f2e818fd5bd46fd13ae4f2efb1fd3ef33f2efd5befd5bf2fd5c02fd5c1f2efd5c2]) c l6 n6
  have l7_8:=lSF2 rd7_8 1343 rx6 (dH rP 2032 45 [0xfd49e2e14120fd5c30fd5c40fd49f2e042fd5c5fd5c61fd5c71fd13b1fd5c8b9825218811fd13be0fd44ffd4a0fd13bfd13b1fd13bfd13b19922fd5162621e0f,0xd55216fd592fd5b11fd5c9fd5ca221e0fd5cb4fd5cc1c7afd4a14b0044fd5be0fd5c940fd5cdbbfd4a22fd5bf124f63fd5ca20fd5cebbfd450bb2bb2bb242f63,0x2e0fd5bb2fd5c012242f832e31232e142202e3fd5cf22d3f626fd5c11610fd5d0fd4a42e140fd5c52ce0fd5d12011fd119cefd4a565565520fd4a62e04fd5c3f,0xd5c6fd13cfd5d2cece2252520022fd13cfd5d3cee0fd451fd4a7cee35599fd517262fd53c4fd13cfd55346fd37df8455fd13cfd5cdfd13cfd5d41211c7f04fd4,0xa821022fd5c20120fd5d4fd5d521fd5cc1d3fd4a92b0fd5ba22fd5bcfd5c4fd5c72fd5d1fd5d2c7fd13e2c7fd5d6fd5d72c76c7e011c7e0fd13ffd13ed4fd13e,0xd3fd13efd452fd4aad4fd13ee3f64cab399b3221fd518262fd53d1b0f7ff5d2fd55af642b9b9fd594fd5b2fd5ce2fd5cf2fd5d03b43b43e10220100831132e08,0x322381438183463e322fc5fd5d933a3e013313313133223262113101e03fd5da8833132211bbfd10e21022f2e240120ce1c73e0a33f8b3e7f153e1221326231b,0x432c92346332332b9b933102e1fd13fc72f1520221f15dd31c72fd5d9201022121b3fd4ad21b92717b47b477177117021881717880270118287202181181871,0x6131fd5dcfd5dd1e0f0bfd4ae1dc11fd5597017e1fd4af717717717197118718117177221188001fd5de22117e0f0877fd4b077171771771797b311818716118,0x716118117881171881c7fd596fd5b311fd5df1fd5e0110c71fd5dc100b9fd5de0fd5e19fd5e2afd4b161fd597fd5e3fd5dd150fd5dff08fd4b2116717718282e,0x131e1fd5e07e017e0171e171771331fd5e30c70fd5e40b1fd4534fd525fd548c71b133b10b1c70e3b1c70c7b1c7b1e1b4b1b4b1e10101b1b101930b14114410,0x30fd14330fcf003e003e00e0c7603030e1fd519fd52600fd53ffd54930e3fd58710fd5e40fd51bfd5e503fd5e600fd1433bffd1430b1fd1433b1fd1433e20fd1,0x4333fd1430fd143fd1433fd143fd14330b10c70fd358fb20fd3f330e2fd5660fd571001b1bc30b1c70fd5e7b16fd5e86b103303fd5cb3fd5e10fd5e90fd5ea33,0xb10fd11400b1c70b40c430fd5ebb40303e00e0313441046401b030b14fd5ecb1fd4b5ca41e0b160b1fd4b646fd54cf8cc7fd1444fd5e44c76fd5ecc70e1fd5ed,0xc7fd144e0fd455fd4b7fd144e3f8cca9944fd527fd54afb3fbe11fd563fd5880344334040c70e0fd5eec70030fd4b80303e00e164130e01001300fd5890304fd,0x5ef404b14b1fd5edfd5eec7b1fd4b94b0044fd5f0fd58a0fd5f144fd145b4fd145f01fd145fd456fd4bab4fd145e5fd4d0f15b1fd4e9fbbb1221fd51a262fd54,0x1b0fd5f3fd51b262fd5f4fd5f5fd5f6fd381fbf2fd55bfd4d02b9fd567fd572b9fd58bfd5f7fd5f8fd599fd5b4fd5ccfd5e2102e1c7c7b14fd13fb1fd4bb144,0x141b944fd5e94fd5cec4fd4bc4b01f8dfd58c0fd5f93fd5fa44c4fd5e64224242fd5cf44c4fd457c44c44c44f8d414fd5411b0114fc04e2114fd5fb4fd5e334f,0xd5fc4e4340b0114114434e03042e10e04340414014044fd5fdc740b94fd5ea6fd5d0d6fd4bd61b9500dafd4be2112421fd5fe1c610fd5ff1210b928e00c60dac,0x60fd4bf007c601c6c610fd4eb0fd50922102621e22120160fd59cfd5a101fd5f912211221e001100110f05fd4c09fd50a6bdbd9fd5fa12c3fd4c112211705011,0x21c3c3210b0206150fd600fd5ce2121e00c00c3c30fd4c2c00c30c3c30c3c30e0fd4ec0fd50b221e0fd389020e0fd4d220fd5fe0fd59dfd5a201102821882121,0x127242e51ba2242e3f1f0e027272428e0208b9121242082282212e07fd6022242e3fd6032fd14825fd6042282822fd148fd45812fd14822742e0121122421fd6,0x522fd606242e3fd6072e21121fd14811b921212e507fd1487fd4590fd1487fd14871122fd14811fd14822110fd4e50fd50212fd51c21e02121fd55412211212,0x1fd5fb221221b620fd602fd6052124224fd6083eaba113e3233233882232023e12234334fd5fcfd149fd60902123bdfd60624fd60a2181128e012e0c37c32122,0x1c32721822181122728b92e082e111221fd6092e1c3121c3211fd60bb02fd51d1122b922b921fd60c2fd5cf12e10c3e0fd45a00c322c30c3e322c3c30fd4d2fd,0x14a0fd4e60fd5031e002fd38b0f5e22fd6032e0fd607fd60822fd60a0e03e30e62310230052e10322030fd60d27211282e2fd60d22c32181128e012e00e02120,0x282182088f24fd4c39fd50c020fd41edc1191010ce1c7070f6770fd4c400107711701090fd50d1e1818016801611811011018e10fd5a31c71e371181e00f1e8e,0x1fd5d01710fd14d8810c3070f6870fd4c500107010fd4ed0fd50e1e0011010fd5a4070fd14f70fd45b071010717016010fd4e70fd50411801fd51f1181881fd,0x60e1e201101880fd5b601fd60b11fd150b3fd150f03fd150fd45cfd4c7b3fd1501fd1501fd150fd1501fd15051b399b311818fd60f1fd610118fd5201fd52e11,0x811fd3fa88115188c71fd59afd5b71e3fd6001fd60c11]) c l6 n6
  have l7_9:=lSF2 rd7_9 1343 rx6 (dH rP 1252 98 [0x10e01c44bf22142201141101e0432e11011c401141001e0010e010145044054404e121044004e2224e10100110e0bab31281120681b3110c0b3c0b3b31b3121,0x2e011220e182280e01e0949110b4b4fd1510110110e114419fd15111fd6119fd1519fd151fd151110e11128289119110c0c0fd1521221220e18228fd15291fd1,0x5222010e012fd153212e3fd15322d4122fd55a2e1b3229ca2212e1fd1542231242232e1322921f152e80e01ca01104b1224122b1b41b4141e10119ca1e24b11e,0x304e00b44b4b14414144041104041441fd155b42b412fd15522fd55b2e3b122fd6112121f152e802802244ba028042112e6022c0fd1562202e3022002fd14a12,0xe312121212112112e5dac6dac6055011226116221105501221121216122112212212219b4b4fd157122122057082281881fd1579169122552211916117b4b471,0x281397322822818810717712205162211010090bafd612ba77fd61321212289fd614fd615182f9188fd616fd61709930ba00fd61850e1ba5c550e055055c5c50,0x5fd4c8a001fd6195fd61a005fd61b3e000fd61230fd6180fd38d0fd61c090fab0bf00fd4c90fd612a0e0fd6130fd615bfbf10fd61d0fd61efd61a0bfe00e2fd,0x61ffd6200f8000ba00fd61ff382012f91282e0fd616fd621fd4cafd617fd6195fd62021fd6222fd623fd61afd4cb00b35011fd621fd6230077fd62421272279c,0xd898cdfd617009fd625282ba9ba9baba90e390910e39ba0090fd62609fd15955fd15990e330050e010e05e00e05cd0e093050fd62750baba0e2ba9ba9baba9ba,0xe399fd15a95fd15b050e250550050fd6285fd15bfd15b0e45005ddfd3e209fd6291fd15ce099fd15cfd4c8fd12b009e089801108fd62afd62b9559dd9fd15d9,0xe2fd62c709ba9ddfd62d2fd15efd15e0077559e0ddfd62e9fd62ffd15ee0dd33bafd3b588ddfd6309f49004149e0fd6319f4999fabf49b49b4f49f49090f2101,0x1330090fd62699fd6270fd6299fd62d99019c2c2014419f49fab9f49f490fd63290e0199bc0fd633fd63490fd6359fd636fd6379fd62cfd6380fabbf0f4999f,0xab0fabf490f49f49fabf49f49fab090f210fd4c90e0fd12a0fd6240fd6250fd6269fd3cafd3ce0fd6399fd63a90fd63b0fd63c0dd9fd6392091989dd089fd63a,0x2299fd4ca0fd63dfd62a55fd63b221b6229fd63efd63f09fd640898fd64109fd62bfd63c168fd6429fd1609e1fd62c282800fd1609fd160c09c0fd160fd1600e,0x202fd4cbfd12c0095959fd630902911098129268fd63efd6422182212437fd6438f3828fd64488fd645fd6463fd647fd6480fd6492fd644822f382011fd161f,0x91221fd1629001004ba4b104030bf0e090344044fd645bfbf10fd1620fd64afd1610bfe004400ba44500c50e0ba5c550e055055c5c500ba05900fd64b5fd64c0,0x15fd64ddd90fd6120e010ba0b10f37030bf0e0fd612bc0e0fd6430fd647bfbf00fd64e0fd64ffd64c0bfe00e2bafd6500]) c l6 n6
  have l7_10:=lSF2 rd7_10 1343 rx6 (dH rP 1284 27 [0xfd64821ba224fd64b5fd650fd6511fd161fd64c90e025fd6512132272437fd6528fd65383fd6543fd64800fd6552884fd65603e30e5303530e05ae5008877aaf,0xd657fd6585533fd163fd659fd163fd163fd65afd163fd65bb1a33b1a0b1f370e2b1f370f37b1fd65cf37fd65bb103bf03e10a33a0aa3aa30a030e2fd6520fd65,0x603303a3a0fd65d0fd65e0fd65f221322bd24fd65753fd65dfd6608fd66183fd66230fd6636886fd658fd65efd664b3b328b312b368b3b3fd164b3fd65b00b3c,0xb3c0b3e302020e2120822855fd659b3fd660fd664fd613fd643041fd6654140212e0727242e37242e17b4b470280228571822848847e1225957e01711221011,0x7e0118671681e0b99fd646020f3805fd6661ca0f9120251fd162fd6143b9fd615fd647410fd667cafd668fd6694fd66a070701b90fd6170fd648228228188177,0x17710221ba51fd669221101228117e112201fd66611fd66a101e1fd66b1881070701090fd649118118711ca11071701e00501fd66b112fd56822fd624fd65214,0xfd569fd66c4110202dc2e0072724202e37242e1b99fd654090fd653051cafd66d0cd03cd3051fd1620707011881090fd65522822871071702211ca110502fd66,0xe21fd564b9fd625fd65614fd66fcafd670fd6690402fd56502822722fd66d2e4fd66e7242e1402022020fd16522bafd165242e4ba22fd671ba2242e202e0fd67,0x2220e922042240220bae1fd165fd16522fd165ba4fd16522040202e6ba22fd67142024fd67322022fd6749250fd675fd6760fd6770fd678fd671fd6790ba0e29,0xfd62600babafd1660fd16600fd67bfd6750bae2110e0ba04fd67340bafd679fd167fd16700fd67cfd6750e0fd1670e1900fd167e2220502fd6722001fd385033,0x221e0003133113221193010303ba030fd168010cd0322122112211fd168fd16811011051fd67d11030fd1690e19fd628003a4e0504044505fd16255fd169044,0x5105044550c201fd62730fd67d0302332024151525ba335ba550e15e0baba55ba5505f5b0e0c50e2ba005c550e055055c5c500ba05525521525242e0520224,0x2e4112e2bafd67e2e2ba2e1325e024225242255f5c545ba33595e0ba54450e144ba55ba0ba5522fd6770fd67ffd38dbac291baba33fd61899ba0e0bae011ba00,0x44baba00fd680fd67fbaba55fd16a55fd67f00151525fd16a5f12595e0fd16a522500225fd16a7b47b417711218313020ba51e0fd681821182281881e03e0133,0x821e0887717713221ba2fd68211fd683221e08817337313973118118711011771731e0ba511fd682fd6841fd68101fd6293f15fd6830ba1af382420fd686fd4c,0xc202fd6871fd162a82024f38fd688fd16be0b4fd16bb4fd16be0f38fd4ccfd12b02020108f38fd6890122fd68a22fd68b82284f38818fd68c46f38fd68d21939,0xa044fd689fd68e1ca40fd68ffd62afd6572fd68af6320fd690f632fd619fd64b22fd6872e0fd16c2fd16c242e212ba2e142202e3fd691fd62bfd6586fd68b20f,0xd69292e050fd693292e005fd694]) c l6 n6
  have l7_11:=lSF2 rd7_11 1343 rx6 (dH rP 1569 30 [0x151225fd16d5ce595522445fd16d522500225e0fd16dfd16d55fd68f5511ca9fd659022fd68d2051fd68e19fd65afd68622fd6882fd693fd6942ca2cacafd16e,0x11cae0f15fd16ed4d4fd16ef64c7b3fd61a9fd62c9fd64cb3fd65b221221fd16ee1f6422fd076fd675fd67ffd6902fd6912fd692022f91fd695dd822321fd16f,0xb4b4fd16f022010082e0fd69611082284884fd16fe0f9133babaf91fd69722f91fd698f91220fd699dd12fd6952fd699221fd62e3fd17033fd1703e0fd61b9fd,0x62f9fd64d3a2212214224fd170e1fd162fd1703223baba102e1f15cafd68454fd69740144fd62d31ca2fd69820221fd630b31227b4b471281027082118228188,0x1771771e1fd69a51e07e01b99722887717710221fd67651fd69b52fd69c21e07e0197821e0887717717221001fd69d22117e21797b31881e0811871771771e1c,0xafd67851151fd69e1e0fd69a019a0cafd69b0fd69d0fd69ffd679fd6a07171811712fd69c2122151e1fd69e7e0171ba51fd6a0004fd61cb1fd6a11010e0b1b10,0xe1b1cab1cab1b4b4b10110e0119b13a41ca01441b1e10b10b4b4b10e19bc103a441441b1b10e1b1ca0b1e040c7fd632b1fd6a211b16fd633b141060f8c0fd6a3,0x4fd6a1ca4fd171fd171f8cc7fd61d9fd6349fd64e41ca66cafd171fd6a2ca0e1fd6a4cafd171e1fd6a511fd6a60ba4e10fd172004409fd63500cafd172ca0e0f,0xd6a7ca0fd172e0110ba04fd6a8404b1b14fd636b14b0044fd6a9fd6a4fd6a7ca44fd173b4b4fd173fd4d0fd13fb1fd61efd631fd637fd3e3fd64fb1fd65c221f,0xd665262fd6681b0fd6aa22fd6abfd173e3fd4d022fd077fd66cfd670fd67bfd680fd68efd69f102e1caca1441fd638b141f1544fd63bfd65d4b0114d0fd690f8,0xd0fd6acfd6adfd6ae4f8d4fd620fd65014fd66a1e0fd6694d04fd174224242fd69144fd1744fd1744e11144fd6a0ba4fd6af4e1114e0fd175114ba440400114f,0xd1752e1fd17541641fd63cfd65e61fd6b0cafd6b104fd692010c60fd1760fd63d0fd65f2212211221e101fd176fd17611fd6ac22118cd1330101fd1625fd6ad8,0xfd6b21910fd6ae2121fd17755fd6902121e00c0c0fd1770e0fd63e0fd6602212250750fd177500fd4d222005055011820282088202b9727242e57fd6b32242e3,0xfd6b452e012e01212e1124221242e3fd6b5b6fd6b32124224fd6b633fd6b7bae62e1ba202bae122ba4baba4fd6affd178fd6b8bd12ba24fd6b9882112e072181,0x221882121122172e61221fd6b82e1112112fd177121fd1772e21fd6ba2fd69112e107070fd4d2c30fd6230fd65111225b00220fd1777fd1777fd177fd17722fd,0x177702022fd6b42e0fd6b5fd6b622fd6b90011005ba5baba02e305220ba0521272e0522fd14a882112e00288120701b9fd63f02288177101051fd6b1119fd662,0x92fd6bb051ca2cd03fd64030211fd1625070701090fd6631e0881811807711701e0051ca1e281811711fd69281180707010fd6420fd6641e071e00fd14a0701,0xe0055b35fd17951595b31881e08118fd1791fd17951fd1791151e0ca1fd67c51e351fd6ba11331e143fd6bc93e0b43b433110101e00e033014410139123227fd,0x6bd91e191282811fd17a9fd17ac09c01fd17a221212e00e05508228fd6bd1141413131e0313101e14321220114101e0011221322f3f24013fd6befd6bfb31281,0x12b3681e0b31e0b3c0b3c0b31b3b31b311212b31220550822821b321100fd6bf15121228fd6c020218221245fd6c126121122122121126121212212211221fd1,0x7bb8fd17bb80b8b801122611212112112212e010fd6c0fd6c10122112c32113e0b43b41331221212e00022121230e18228188101e02e20fd17c2124212002e04,0x202e34fd17d2e31e001e04144141e0]) c l6 n6
  have l7_12:=lSF2 rd7_12 1343 rx6 (dH rP 1369 101 [0x1e0b911fd17ee11fd17efd17e1221e0fd6c2551e0fd6c3fd6c41e10b915b950c651c6c61055fd6c51fd6c6221e54fd17f2242fd6c721e061e0b91e2fd17ffd6c,0x211fd6c61e24412e0022b92c6fd6c42e4c62422412fd59ffd6c052043434e0343404e5044334404e0044212212fd59b20f12fd6c15fd1802fd180b42b41242e3,0xfd3fb22128202528228228182262422fd59e0224ce2e2fd1812e012e0d42fd1812e092b32c72e062e0b0fd1812122fc12e0fd0762e012b4b432e212823208228,0x2882124221242e03232e0323232e5321242232e032e0122114b11e1404e0b4b4b1411411434b1401441b14b144b14e01432204221b4b431e0313101e061e0b00,0x114101100c7c72b4b4fd1822e0fd6bc2b12fd13f2e5fd182212fd18222fd3fd2e0fd0772e1fd6c72e01212e0f3f72029fd6be42e212212e3c02b82e0fd6bd2fd,0x6bf20c322fd14d02b82202e00221220e024fd55c0db4fd183221121426422fd183b44b4b04e1141fd55d411001104fd6c841441fd184b42b4524202e002e10e0,0x2240282282882e1010024fd55e0220fd6c95b4b4fd185052120e11180022822840818546055fd185fd1850e0fd55f0e050e0fd6c82244052fd18621122122fd1,0x8622bfb02e4fd560212002202fd6c92e23b43b43e0002020030101080e032e182284884054fd187224e1220b44b4b04404e161414e004401e24413b43b43e000,0x202e00e03100882284884054e232e14b4b43411443431e044134e0119009282805fd1887575fd18802020050e15822820818526577fd189052120e2508228db0,0xdb05055fd1890e05004bf42fd6ca212214bf1e041e0fd07d112b4b432e20282028822828823242002422fd6cb91414015b42b45242e112e10fd5612e1028282,0x282282281822600242204404554e004040404424fd6cc42464404e281220144110b1dbfd5624b14b1422411224b1401221b1b44b4b14414144119404fd6cd41,0x4410220b1fd18a22fd18ab1e20b1fd18a01b022fd18a12e102020202e0fd6ca22b0121b1bc202fd6ce2e062620fd6cbb1012211221b161414fd5630120322724,0x57b4b47028032130210081202848847707e10e1fd6cf0e07fd18b39fd3a3096119fd6d0fd18cfd6d141011fd6cf3fd6d00fd6d202e0fd18dfd18d00fd6d3099,0xfd18de30220502620e1fd6d20fd6d4122102270fd6d4235fd6d531190320313b43b43e1020877331020331323e08228438183467e0b4b470280797582284884,0x7e195597e02270322fd6d62433523fd6d7370fd6d80507e13737088073fb9370fd6d90e670e132272fd6d772405fd6d672fd18efd6da0057e0b47b47e1070208,0x7e00201fd18efd6db1527fd6dc782284884774fd6d82344fd6da35fd6ddfd399171905fd0a301fd6d9311fd6dbfd6de3fd6df]) c l6 n6
  have l7_13:=lSF2 rd7_13 1343 rx6 (dH rP 1430 102 [0x202fd6dc24010171602e0553e02120e030220303e10e1530030e2fd6e02e10511255fd18f522500225e0fd18f00595e0fd18ffd18f55fd6df5512277227fd6e0,0x57e400808070fd18b970fd6e10e47007e0b47b47e00020819270fd18b0fd6e2021082284884071fd6e141011fd6e2fd6e339272102273732273b43b43e270202,0x3310203e1822848845571281127681b3117c07c077171218221122057082282261027e022377071fd1905fd190b45b45fd190fd190577050202515902015fd6e,0x477822848845e0076149119b4b4fd1910110110fd6e49014419fd1911196fd6e599fd1919fd191611fd6d09446fd6e6fd192fd1922e1006344fd192e066c9227,0x766c961e271e061177181100117e01e1fd6e628287119117c0c071281220570822877172e161f0122f01e66f01226e0f012266f352fd3fe2fd5672fd66c2262e,0x62b06fd6d1fd6d5fd6defd6e3122662626fd6e56226622626226216fd6e71e0fd1931e04116fd1931161fd1931e1fd6e60133114b10fd6e8406060660b43b40,0x3e00101e00b90330031e004640104404b1b14fd194b4b4fd194011039931e04416fd194116e1fd194e0611fd6d2fd6df4437232272420322724373b43b43e000,0x2020030e131010203008228408183460971881628112068110c07c007171218228809b300fd6e0228026218102621027721202202102202437e03501fd1959fd,0x195b49b4fd195fd1959fd19502027795959e002911082284884fd1969937026116528287116117c0c071281797b322181202877172211fd6d4552621100199fd,0x19711411911fd197b41b4161e341001101fd6e91e25b4b4fd19811212010e0201182281881051fd198fd1981e0501fd6e91e13b43b4133112120300201311822,0x81881e06fd199114110110b41b4161e5011041e43b43b413311212001e03002082281881e0331e0b141e1b43b4131e6331141e3241412121122101fd6ea32121,0x244fd6ea4340241410102121122012fd5755fd6eb119900f0a1fd6ecb619fd576500db9fd19b1e349699b0fd6ed99fd19b9fd19bb49b4b0fd19b110101fd577,0xfd6c21e109fd6ee01441fd6efb0fd5785fd6eb119900fd6f0fd19cb45b45fd19c95e005202519595595582284884551fd6ec019fd579595fd6f15b4b4fd19d05,0x2250e018055822845818546fd19d55fd19dfd19d5fd56a5e195fd6ee559fd19e1e39b0fd6ed99fd19e9fd19e99fd19eb0fd19e11f8e191fd57afd6c31e1fd6f0,0x9fd6f191441fd6f2b0fd19fe4b02e1fd56bfd57bfd66dfd6c4fd1a0fd6f322fd6f4fd6f5b0fd6ef0e14b0fd6f246113b43b43e102023310803e1822848845521,0x210b910fd1a155fd0aafd1a155c61fd1a1fd1a11fd6f655fd6f7fd6f855fd6f91fd6fa221221122112211221e007fd1a20fd1a2e1b6fd1a2fd1a2002020e0fd6,0xf6050bd802dc20814081804fd6fb990fd6fc0b6fd1a37575fd1a3fd1a35e005fd6fd202513535005fd6fe13158538228488455]) c l6 n6
  have l7_14:=lSF2 rd7_14 1343 rx6 (dH rP 2173 110 [0x577fd1a4052250fd6ff0085e11182284581854fd700fd1a455fd1a4fd1a450505e0955fd70155070fd1a50220050b682284884fd1a5fd1a5bdfd1a5fd1a500fd,0x6f7330fd7020bdfd57efd6f801809011fd7035e03fd70401803fd57ffd57cfd6f95e1fd7059b4b4fd1a6022055091189082284884fd1a69bdfd1a69bdfd57cfd,0x6c595959bd9e1fd706bd9d0d0114fd7074fd7084b14b1b0b0d0e2b4d0b4d0d0fd56cfd57dfd5801fd6691fd6c60fd57d101fd6fa6fd6fcfd6fefd701fd7023fd,0x704a939fd705fd7061e0441144121212121e0b92e5fd1a1fd0aafd1a1fd0aafd1a155fd0aa1122fd1a111fd1a12211fd70955fd70a122112121fd70b12211221,0x221221fd1a77fd1a77fd1a7e1b6fd1a7fd1a7b602023fd57ebafd70955fd70cbd8fd70d2dc2b6814b6818fd70e4fd70ffd71055fd70cb6e1fd711b6fd712b6b6,0xfd1a87575fd1a8fd1a85e005fd6fd20251fd7105e0bd55fd71355822848845e077fd1a90521250fd6ff5b65582284581854fd714fd1a955fd1a9fd1a9535e2fd,0x71555fd71655fd1a677fd1a6022055fd70cb682284884fd1a6fd1a6bdfd1a6fd1a6bdfd57ffd70afd70c5fd7155bde1fd717bdfd718bdbd4d0d04d0d041141e0,0x4fd7194fd71a14b04b01d011d0e61d044d01f0d1fd4001fd56cfd5801fd6691fd70b1e1fd711fd712fd713fd716fd717fd718144114413b43b43e0002020e130,0x30110308822848840e053e4003030e02020e0382284884053e20032120e282284081834fd71b03e10e030e1305334b140114fd71c40b0b00b43b40330330110,0x3031e004401b001010330104fd71d4010e22203e1b2b222b234b222040220e21e042240202202e0fd71e2e1322fd71f42024fd71d2e13e40e13030e02020e03,0x82284884053e20032120e282284081834fd72003e10e130e23054fd1aa34fd1aafd1aa4fd7214041141e14b04b01033001103e11b044fd1aa10110030314fd71,0xd41b00101e3441f0ab607fd1ab0fd1abfd1ab0fd1abb6fd1ab02020048014068b6f0a0e05008026208190e295fd1ac7575fd1ac0202594848059050e05e18228,0x577fd1ad0521250fd7224581854600558228db5fd1ad55fd1adfd56d55db05059055070fd1ae022048840500802620819bdfd1ae9bdfd1ae990e190e12204622,0xb04fd1afe105506fd1af22662e102020fd56e20fd66e2262e0642b04624242e2055062261e0fd1b0e0b4fd1b0b40fd1b0b6fd1b0fd1b00020200fd5810e13138,0xfd72300fd7240b611800802020840818fd725460e0b6232fd1b12e0fd6eb23220dc22002e202e06fd1b124220fd5822e2428224e004464408122434fd1b24e09,0x43440fd6fb440044b6404e30fd723093090fd1b3b1f0a5fd7261fd724103b6fd6fc0fd583413b43b43e1022010083113e08822848843e3557e009770fd6fd0e2,0x7e1082e00e050fd7270e07fd7289fd729fd6fe31913fd72715b4b4fd1b4052250e018085e111822845818546fd1b455fd1b4fd1b45fd56f5fd5845e2fd1b35fd,0x72a5e17337703fd6ec73070fd6ff0e870fd72207e1082e00fd72b0e07434fd1b54e0943445fd700440fd71b4e0fd72c4e064e055454e2814542fd72d2401fd72,0xa311fd72bb1dbfd72efd7013fd586fd1b6b4b4fd1b6022085910bd1180082284884fd1b6fd1b6bdfd1b6fd1b60e0bd00fd1b30fd72f0bd2fd1b72292e1002e36,0xfd1b724202e14281fd72f0141fd7309fd73139fd7020114b14b14114114b14b114414b4b4b1411411434b1401441b144fd1b8b14b1fd1b841141e04bcb14b14b,0x1146461fd1b811b1e2fd1b8b1fd1b8b11b044fd1b81b11fd4011fd5701fd66f1e2b1fd728b1fd73014411441b16fd732fd707fd71c1b11fd733fd588fd734141,0xb16fd7351fd73610fd7080fd58941424e0624b4b4f924224224fd7324fd735114f924494e2f924fd58a4e1fd7372b0b4b4b0f922662b0fd6ed2b0b02b0b02b0b,0x2b0fd738f92b42b4f92b4f92b4f92b4f92b4f92f92b42f92b4f572fd4022fd572fd58b2fd6702fd6c72e1fd726fd729fd72efd731122b0fd73922fd73a4e164,0xfd1ba224e0fd1ba44fd6ef4e10fd71d44fd1ba44fd58c4e1fd07d4e1112e0fd1bbfd6f32e10fd71e2202e162e00220fd1bb242241202fd6f436fd0a824420fd6,0xf5fd71f6fd1bc44a1422411422100b41b41401e1011011010f901101e2a022fd6530fd73b0fd73c4b1010b4b4bf0e11003a01001441bfbfb10e0fd73dfd73c30,0xbfbf0bfe00e0300282877fd73efd73c0e0c0c070e021b302108228707707e00b30e155b8b80e1b8b850501500b8e00e5b8b800990e0b80e110900b8e10900b63,0x3b2022032b63020e140202b646b2b20b2b23b23b20e1101a0e031380a010800818fd73f0fd740b620e12b68b8b82b60fd7412060b3b30e2b8b80b8b80b8e0020,0x20e0b30e0b61b30e2b60e02fd73fb6b8b8b601b6b30e0b8b80b8b80b8e002020e0b30e12620b6fd74090e24604004e200460404044046404403e10e16b244630,0x404004004e20e134460440b8b8fd7420fd741b3b30e0b8b80b8b80b8e002020e0b30e0fd73ffd740b30e253fd1bd0322b632280fd74309]) c l6 n6
  have l7_15:=lSF2 rd7_15 1343 rx6 (dH rP 1762 124 [0xb633a0220220dcb60334b6202b646ae066b6fd58dfd6715532324b664618b6626b82b6fd1be2e2b6fd74426b62b620221026210220b3b8b3b80b8b806fd1be22,0x6b802020fd58e20fd6722e20fd743b30b322b602c32b61232fd1bf2e0fd6eb23220dc22002e202e0602fd1bf2422020fd58f2e642122303e40e12020030e0350,0x3030fd1bd322b642240fd7454634b1a4e10e04b14044646404403e103306a446304040fd59040fd6734e20330364466044626b826fd1c02e26fd74426b326202,0xe0220b3b8b3b80b8b806fd1c0226b802020fd59120fd6742e20fd745b30b322602626f1e02203e10e16b222634622040202002002e60e1322b6420246022042,0x2422022607b80b8e10b8e001010040818046050080464081b6b30e190e240e1b646b633b2044034b63040e1b20810e2b6fd7400b63b230e13a3b60e3b8b80801,0xb60fd7408b6b3b8b8b6060e07b80b8b80b801010e0500b30e0b8b8b6060e27b80b8e10b801010e18180b6fd7400500b6b3b30e5fd740b6b233b2b20e13ab630e,0x2b20e710a0e63e10ed3353508583053e2001010030e130308801b1b0e01b1a33b1a01101e00b1fd1c101a31aa1e2a131b01001103e103300101010103300220b,0x1e10e1b6fd1c2226b60fd1c2220e02020202e60e1b622b602120bc0220022026030e030e04040093e304040030e13344b64b60e0b646b633a0440440fd746b60,0x339a81b6e0634346b640e1b646b633b2044039b63440060810e0b6f1eb66006b60404fd1c35fd747500fd7483350b10e0fd749fd74803e20e23fd1c40e030fd7,0x4a3b60fd74bfd1c3593fd74c9309fd1c5fd1bdfd747fd74afd74d0fd74e25fd74f24595fd748f3afd743550fd74cfd74d9b3b39e000b39b39b3b30055b39f3ab,0x3b300b8b80e2b8e20e05f3a0e05002fd65320fd75000f0a2fd73bfd592212481202435fd7515b4b4a022002808251581232845818546a55aa5fd593559335a5e,0x2fd752240fd753fd754516fd747fd755100f0a96556512b60b3215fd756b6b102b0fd751b6b3b3f0ab3fd757b6b6b1b1b3d4b3d4b3e42fd73c2fb8b3fd594fd6,0x75b3b3991b3262b31b09fd748b39b6b6fd753fd75527fd67602720fd7582124fd759ae0b4ab4b6aab6fd595fd677020299020833b6a0128dcb68a202384b6818,0xfd75a46b6b60fd75b99dc11fd74650fd75cb37b37b3e0b6b3b3b6b37171fd596fd678554b6818b346998b3464b681b6b3955900fd75db6b60e0b6b6afd759b6b,0x6afd75cb633aa55b1b6fd75eb6b6aab6afd597fd67999a464b6fd75fb6dcfd75dbd16fd75fb1b4b1b4b1e62fd73d2fd395b1fd599fd67bfd6d1fd726b1e0f931,0xb1262b11b01b1262b1b1b0b1fd749b1b1b6b1b1b6fd75eb600b10b1b1b3b15fd7530fd7614b0fd762fd75f3fd763b1f0afd7643b65fd75561fd74ab6021fd765,0x24fd7662fd76720fd6f600c6c60c6c60c6e1005001026201140212046fd74b0e1fd7610fd76881200fd7650fd769b2b4b4b202208291028008120284884b2b2b,0xdb2b20e2fd752bd0fd7620e1bd0fd76a1056bdbd99fd763120fd7681221bdb6b8b8210b02061fd76bfd753b60e1c0b8c0b8b80b8e002020e0fd766050e0fd769,0xfd76afd74c0e1b6b2e0b4b2b4b6b2b2002020e1312800fd754b60fd7640280802020840818fd76c460e1b60fd76d55dc119900f0a07b80b8b80b8e201010e050,0x408180468046408190e0b6f0a0e1b8b80801b60f1e8b6fd7550b6b8b8b60fd76db6007b80b8b80b801010e0500fd74d0e1b8b80b8e10b8e001010e0b6605008,0xb6fd7410081b6b30e1b30e2b3e4b6b3b3b6b3b31fd73e1fd59afd67c55b3b6fd76e998b3b6fd744b6b681b3b69559b6b600fd76bb603232280930034040093e,0x304040030e1334473e201205fd76f0e2305fd39c77053030e130303e10e030e03005030fd7701240fd771fd77259250fd7701221240fd7730fd7720fd774]) c l6 n6
  have l7_16:=lSF2 rd7_16 1343 rx6 (dH rP 1273 77 [0x3341014060e0fd7750fd776fd7740b43b403e00e03010e01144130e1fd72703772801206850fd777fd7740e0c07c007e00019021002822890e170fd7700e03fd,0x76f03030011003e00030551212280251441432e11b4b431e031013101e131141313110030202502023e6532023030e03e1122142245503e50e630e1303503537,0xe253e504043030030053e04043553445e095595e29551b355b3fd7705955323228990e13c43390e0fd77893e10e0339b8b80e25100b8e105003232023b4b430,0x22020081328822848843e75533034848053e41713e58448258009fd77323002320fd779313fd747010fd77a3e20e130e03030e122440935503250155fd1c755f,0xd1c795fd77259559323244559fd1c8559921299d7fd1c8d49d4fd1c8fd1c8fd7742929fd7489e1b39fd779fd77a1221320532023b43b43e102023380203e1012,0x882284884bdbd3e62923e303e012214224d7959bd521270272fd1ca55fd1ca95e07705359559101833838553e20e13030e2388053b43b43e000202e000220310,0x8822848840e0595fd1cb7575fd1cb71715995e095484805e284483533183e12233553e1b124019104143303b19091439b1b1955334343b19b19b1b1fd77593b,0x139e0b13c443e093004043b193e10e0303e200b1b1424b193149fd1ccb4fd1ccb4fd1cce1fd7762fd3e32fd6d5fd729b1fd749b1fd778f93fd7789909b1b1122,0x1fd77c22d799d71414fd779fd77dfd77e39343441fd77f9931413fd77afd74a133b4b43022010282008822848843e00e130e0530034848053e301010030e1300,0x8448fd1cd7575fd1cdfd1cd002820e350e1fd77d05822848840552583fd59c02025fd59c252fd780fd1ce55c65fd1cefd1ce5fd74b050e05fd77e55122142245,0x53e3003e5224455059002901fd1cf55fd1cf95e032324455f4855fd779552121055f48f48c05c0f485fd59d5020255fd74c050e05e42213b43b43e00e12020e0,0x128038020e082284081834605203272fd1d055fd1d0951190501018059553838553e311003e588553b43b43e102023310803e12e1822848845595fd1d17575fd,0x1d10101905059005548480584483533110018353e122553e100fd1d255fd77a58585fd1d25e18585fd1d27570101fd74d050e05532322033034848053e41713e,0x784483e355353e0535fd78133fd1d37575fd1d39002020e150e190572274224052580fd771252]) c l6 n6
  have l7_17:=lSF2 rd7_17 1343 rx6 (dH rP 2094 68 [0x252fd771fd1d455fd1d45fd1d49595e095595512214224552121212121212e5fd1d499fd1d4fd1d455fd1d4112261162211fd74e559122112121612211221221,0x2219b4b4f05022022018082284884f059bd69bd552249946695b4b4ce0220018022822845818546ce55665ce5595622445535fd7813e15353553e1270272fd1d,0x5757955fd1d5717195e09559554884844805fd1d65fd1d655b35fd1d6f429fd7771519595e095e385805e2855803a0a3a30ae100302130110e02122142240e4f,0xd7820f5b07fd6d7fd78370e2a0e0a0fd784a443a4434aa4e034a443fd5a84454e6340440445f5c4e600212252fd782024530212832fd7832124fd7851252fd78,0x40fd5a95f1255fd78552522342e655323221242512252e412e0fd786a443e64a35a45a44a334a43fd5a845fd7874e63a3e0d945134a34454534344544fd7884f,0xd78645e0ba5ba5fd782f5b5ba12214521254fd7875ba335ba5e0baba55ba55fd6d7fd6d624352121fd7832124fd789215125fd7861b355b35e0b35b35fd784d1,0x5b3551221b355b3fd5a955fd78955b35e04a411441142e1a113ab41b4141131f21113fd5aa11fd67d1e231011011c2c21e20012a22342e6afd1c312e01224210,0x2252e412e0fd78a4a34b1a41141e04b14314fd78b4fd78a1a113e61a44a131f2113fd5aa1fd3c9fd3cd1e23a3e0fd1c41441144112fd1d722342e4b92e112132,0x2fd78c2412e012e4fd78d2e23232e2323212e31242e142212e1fd1d812112e2112fd78a1212121e0221b3e1fd1d855b31122fd1d811212112112212212b355f3,0xa122112fd78d2112258225fd5ab50fd6d7050fd78e03a003a00ae20e04030e04450404450a030e250f090fd6d80500fd78ffd78e20278227240050fd790fd78e,0x20fd7845f125fd5ac5a55a53a3a5fd5ab5fd79150fd6d7055a330a075a550505335e10e055fd7927e03737e10707e00a07335a05075733770e075fd7937703a0,0x3e10a33a0b1a35a35a3aa30a030e250f090fd794050330e13b1a3a3505050505e0fd7955fd792505f5b0c50e0ba5c550e055055c5c500ba052fd79173fd6d737,0xfd7940505e0fd79655fd7925b355b300577b35fd784100557557b355b3fd5ac505b305521022fd5050fb90fd7970fd798bfbf4b1100b1f090e0fd799fd7980b,0x4bfb403bf00bfe00e01030e0114410a030e2fd6d90fd72b77282805f090fd79afd7980e0c07c0077007e00e021b3100282280fd3a10b30e27070e07e137370e1,0x707fd79b73fb9370fd79c0e970e17337703fd6ec73070fd79d0e870fd79e07e10810700fd79f70fd7a00e37ae23a3aafd79bfd79f0fb90fd7a13737e0aafd7a2,0xfd7a3050533fd1d9fd7a4f09fd1d90e0fd7a5f09fd7a6733707707a057033770e075fd7a77e537375a57e0b1a33b1a0b1f090e2b1f090f09b1fd7a8f09fd7a6b,0x103bf03e10a33a0aa3aa30a030e2fd79c0fd7a003303a3a0fd7a90fd7aa055fd1dafd1da353fd1da0e81150fd7a25353fd7ab0fd7a90e07070e150fd7ac0e173,0x370e13fd7ad7370e570fd7ae07e10e0fd7a370fd7aa070e170fd7aff09fd1db775fd1db05f090b35fd7b0f09fd7a650550e2770b37b370fd1db75fd1db07fd1d,0xb77fd1db70fd3a10b30e270705507fd7a4b3705fd7ac07fd7af551b355b35e0b35b3552fd78625fd78efd7925b35e0225b355b3fd5ad5e095e1fd1dc3322335e,0x6651e0856815e1f1ea223e65a22634622a432a23fd5ae25fd67e2e63e22625a42a2463225422422622612213e511226116221e0212112112e63e11221121216,0x1221122122122153a3a55a040455043581330545e0455d105463355fd7b155270227240545818546577b3751e057fd7935b6558448b355b305b355b3fd5af5e0,0x95e1b15b1552fd78825fd78ffd7955b15e126255fd7b15021255d1b155b1b15fd5b05fd6dd5e0b15b150b15e233a0440440550455d10546339556558134345e1,0xfd7b25503303e104040330814e005d100460504405e033fd1dd044039534e055c9554600655665816504045e1f1efd1de22b1e2fd1de55b15fd1de2265b1fd1d,0xe226b1b12fd4032fd5a0252e0622fd72d2e1b155fd1df52625fd7b2b1212b1bc522552252668210243b6fd7b32fd505022fd79724500dbfd5b12fd7a2dc12243,0xfd7b4121fd7a3b6163fd0affd7b51250b32fd7a412b6fd7b65b102fd7a5b32fd7b3]) c l6 n6
  have l7_18:=lSF2 rd7_18 1343 rx6 (dH rP 1439 21 [0xdbb3fd76eb3b355b1b1b3d4d4b3e02fd78a2b3fd798fd7a6b3b3991221b3e1fd5b2fd67fb399fd0b0fd7b4fd7b527022724505577b3751e057fd7a75b6458185,0x46558448b35b355b3fd5b355b3559505e0b1b4b4b1e02fd78b2b1fd799fd7a8b1e0d71b1262b11b010202b1b1b0b1e3fd5b4fd680fd6defd72eb1e0fd0b1b1b1,0xb1e0b3b104fd7a94b0144b0fd7b4fd7b7fd7b83fd7b9164101fd7aa61b1dbfd7ba3fd7b5408183463e1031e00e230844830030503e00e030e1577fd1e0852cd,0x20e250822840808546055fd1e0fd1e00e550e0fd7b705058fd7bb3202202450fd5a125fd7bcfd7bd55215c65fd1e100551221452125465fd5a1fd1e155fd1e1f,0xd1e1505fd0b205fd7b855fd74ffd78cfd7abbd9055fd7b95fd7be5fd1e25e12245546005fd1e2fd1e25e0215b02561fd1e355fd7b455055c0c0fd1e3052fd78d,0x250fd7ac00551225fd1e35fd1e35fd5a25e005fd0b305e1203227245051fd7adb61955fd7ba00db5fd1e451e055b655885e0fd1e4fd1e45005fd7bf5e077fd1e,0x5051e050fd7ae0055458185468448fd1e55db55fd1e5fd5a3505905db05585155f1e800fd1e655fd7b5558558577fd1e6051e050fd7af005e0fd1e65e1fd1e65,0xfd5a4505fd0b405565b35b3551e05fd790fd7965b6558558b355b305b355b3fd5b55e0b35e1b35b3551e05fd79afd7b05b655fd757558558b35b355b3b3fd404,0xfd5b75b35e095e005e04fd1e74141142e1010b41b4141e0001e001010101e291221900fd7c00fd7c12cd20cd00fd7c2ddbfbf41400900fd7c30fd7c4fd7c10b4,0xbfb40bfe20e19bc00101001441090e1fd6e100ba77282809fd7c5fd7c10e0c07c007e20019020210822890e0700f3a0e041993902bd82920b8b8990e0b80b802,0x20090e0bd1b8e10090e09fd1e82e1003349946fd1e869bd81991826b826fd1e92e29fd7c626926202212210220fd1e9b89b80b8b806fd1e9226b802020202e20,0x9f3a0622902c3261410f93993994884070b8011005008448b8b89900b8e100900898b8b8990e070b80110050bd600b8e10090e0270227fd7c848843e21173e18,0x448330e13e5183e14433f933b13bdbd3e1fd7c83e198fd7ca0292210912fd75400fd7cbfd75280fd0af0fd7ccfd74f0095fd7cd900fd1ea99fd1eb9fd7c05522,0x44fd1ebfd1eb9fd1ea99fd1ea929219fd1ec9e2f939d4d4fd1ec922fd7c19e0b31926291b0fd1ec9fd1ecfd1ec9f139e0fd0b0bd9fd7cbfd7cc2cd022cd0fd0e,0x63e222fd7c23e1122142243e393e3900f939095bd2127022721fd7ceb60fd7cf50fd7d09fd1ed77559b688bdfd1ed9bdfd7d1fd7d20099bd9977fd1ee7117554,0x8849b689464981fd1ee99bdbdfd1ee9e059500fd7d3bd99649189b6944990e099fd1effd7ce99fd7d099339fd1ef9e0bdfd7d499bdfd1effd7d5bd12b60fd7d3,0x5fd7d514011fd7d6b190e1f0a0e09b10e04049b19fd7c39e0b19b1b190e1b19b19b1b19b1003b1b194004030e1c44003e090e0b193e10e2300394b124041fd7d,0x7b1b19930fd1f0b4b4fd1f0fbb22fd7c4fd778d7b1b11221f9322fd7d8fd1f0e3fd3a8f85fd6e3fd731b1fd778b1fd0b1bd99bdfd7d4bd00f930991441f93309,0x4fd764fd7cb0fd7d9fd7d539fd762fd7da93910fd7ccbd0fd7db8210240fd7dc12fd7db0fd7dd2fd7de020c60c6050012214224fd6f70c6e20e0fd0b200fd7d,0x90fd7df1221b60fd7dfbd]) c l6 n6
  have l7_19:=lSF2 rd7_19 1343 rx6 (dH rP 1908 117 [0x2121b8b8fd7e0fd7cbbd0e1c0c0b80220050e0fd7dcfd76db8e00b8b80e0fd7dd00fd0b300bd070b80110050048848448b8e30090990e2868b8b8bdfd7ccbd0f,0xd76ab8b8bd0070b801100500b8b800fd0b409b39fd1f1911fd7c55598899b6896fd7c69981fd1f19fd1f19bdfd1f19e05959bd9900fd7e0bd4a142241142213a,0xb41b41431e031e03110afd7c801fd7e11e27b4b471121831300322822818817717713221ba51fd7e1221141010b4b41e041010101e2bfbf101e201bf0101e03e,0x6fd6823e021133113fd7e23fd7e3b0fd7e43311b134b143b0b03e0b43b43e0fd68301013e363403e01e24414b1040b4b43011043031e04413311b10b0b030330,0xe031e09fd7e5fd7e6aa2211fd7e7fd7e311b09a3939afd7e5191e099393fd7e8991b0199fd7e9fd0baa33aafd0ba11fd7ea39113fd7ebfd0ba391b019fd7eca1,0x13e69a11a3319131fd6841e23e21a19a31191fd7e319fd7e2fd7e8fd7ed9b39b3fd7ee1e2b3e09fd7e6922fd7e4b3b39fd7e9119fd7ed1161fd7ef0220202422,0x56fd5c32fd1f22212e0122fd1f222d4fd1f22fd1f22e0b3212fd5ba2fd6862e39fd5c42e0fd7e622fd7ef4bf11214264e02e10b44b404bf4e004110404144140,0x4e021282122682212e0022c00212e01282020282282002e012212a92fd7f05f382201fd7f121022f2e20fd7f21fd7f32f3820fd7f00062fd7f4fd5c521242f2,0xe022fd7f51245fd7f256fd5c62e002fd1f32e0122fd7f62d42fd1f32e092b32fd7f12fd7f32e1fd1f321229fd5c72e11fd1f45fd1f4b45b41fd1f4fd1f415221,0x1521211fd750505091fd7f72e182281881e141041614fd1f5412242fd7f6211b4b4fd1f51e09101fd7f7101e1fd1f511419fd5c91e0412fd1f622b02e1002e36,0xfd1f62fd1f62422fd4052fd5ca2e44123e61353322363166fd1f722b1b199b1fd1f7b1fd1f7b1b1fd1f7226b16fd1f7226b1b1292fd5cc2fd68e2e4622fd7f6b,0x19b19b1622969b0662266226262262b0b1fd7f8b16b0fd1f83344336fd1f81e166f00fd1f861e10033001b10d1406044660b43b403e001010e0331303b644104,0x640104401fd7f900b1646fd1f9b4b4fd1f9011039104414416fd1f9554466fd1f9e06fd5cdfd68f994426d426fd1fa2e166f03266266226226fd1fa22d4fd1fa,0xd4fd1fad4fd1fad4fd1fad46fd1fa226d4f172fd4072fd5cefd5cf2fd690fd6912262e06fd753fd779fd7b4fd7cb66226e0f0063e41e03e02113e1662216600f,0xd7fa223016fd7fb6b0fd7fc6d31e2d3d3b3b322b06d366d3fd7ef161e0fd7fa66fd7fbf00f00b06f00f006f00d3611f001e06f006f001d3d31d3d31e2b01b06e,0xd311d3e6f2b1f361fd5d01fd6921fd755fd77afd7b5fd7cc1a022f380fd7f420fd7fd220062656e0fd1fbb6b66fd7fefd0d12266fd1fbd4fd1fbd4fd1fbe06f,0xd5ba2fd7fd2fd5d1fd693b39b3199b6b62216262fd7fa1f00622fd7fab8b8b6628012068220e0c0b8c00b8e002020e0158902280262081022021022f2e0fd7f5,0x20fd7ff6fd80006fd1fc552266fd1fcd4d4fd1fcfd68622fd7ffb391b322fd7fb1f002621fd1fce06fd5d2fd69499fd7ed66262fd7fb520245ce52050fd801ce,0x265e08019529565fd1fd5fd1fd544fd801595f0a445515445fd1fd56556fd5d3559564e155285125686556225e0c0c0fd1fe02205180225812528fd1fe556fd5,0xd45595652625323532022fd80202f9120fd80323a2231242e03232e2329223fd80422fd805fd8062e712e032323202e212e212e0fd804124221242212242e0f9,0x120252fd8031fd8052dd332fd696252ba2ba2e212e212e0fd80623fd807ba1242e01224220e112213e11122b211b2221e02210e112021e0212101212e6122112,0x121fd8082212215b4b4fd1ff112123130032282281881fd1ff55ba1fd1fffd1ff113fd5da2121ba55fd0e61fd80912211221e05ba5fd1ff12121fd5da5fd80a5,0xba122112211221bae11122fd1ff11fd1ff221e0212e6122112121fd80b2212214a1441142e113ab41b414113131e0310110fd80811fd809fd80b1e222020202a,0x22323a242e0129232fd6992e63232e34224bf4411442e10b44b440bf4e01104040414410404e021282812e0022c02012e08212020282280202e11]) c l6 n6
  have l7_20:=lSF2 rd7_20 1343 rx6 (dH rP 1904 22 [0x3e62fd69923e113e22e3122142246633535353553e3183e353b134143663b43b43301013e110334e114416556282855fd200c05c056020256b35158065225262,0x585225813e62fd80c213e360022122142242e1662f9120fd8020220fd80cdd133004b141b10660b43b43301011330033644144144b8b8bd628280e0c0b8c0b8b,0x8020285100b3228026208102207b4b4712810970228228188177177122fd75851fd80d22114fd20141142242fd80e21fd2011fd201b41b4141e091fd69b11019,0x101fd80d1e2fd759fd7ce41fd2022fd2022fd202242e1fd40b2e05fd69c2e06202e4412bfbf41101e10b41b4011bf1101410101e30101e082dc11fd80f77101f,0xd2035fd2037575fd203fd2035781e0fd81055fd8115fd7d1050fd8125fd8138e20085885e00e1b77b770e1b708b977b780b7880e58180e08008080e38b9b9808,0x80fd8148008088088088b91e050fd2045fd20455fd0be1fd204fd20415fd7d2fd75b25fd8151fd8161e22211221e0212121212112112e5fd204fd0befd204fd,0xbefd20455fd0be1122fd20411fd2042211fd75b55fd7cf122112121fd81712211221221221980fd812fd815525fd818fd205fd205114b140b0b0fd205e0b4fd,0x205b4b0fd205fd5defd69d0fd813fd814101fd816fd817fd75c99fd7d00fd75c439fd81861e2441334b14011b0b00b43b403e001010e03431e004401a301001f,0x811f08e24611f084f0855f086f084466f551f5f1e2fd5dffd5e015fd69e146141641f03146fd75d55fd7d3644641414141e1041410b1b161b11fd819b19b61b,0x11061fd81a10b1b6861914919469b14e19b19b19b1911b1119b19b111b1e091134b1fd81b1b0b11b0fd20611fd80e1b019661b01b0e0fd81cfd20611b1b199b1,0xfd206b1fd206b1b1fd206b1b1fd206b1b1191fd5e21fd69f1fd81d1b11b1fd75e9b19fd7d411b19fd81eb1b1fd81f4b0646b0fd2074e100336fd20711b1b1fd2,0x76fd5e3fd6a066fd75ffd7d536a36113e32235e0023e101e044112e1418167715fd2082e1005545546fd208565781156fd82055688221fd2092210151e161e0,0x5fd209561fd82151611226fd820fd821165362236360401b11144141c41240221e001011b1e76b1e0fd5ecfd6a20b10b10b1b10b10b1b1fd11400b16b1b12144,0x22b12b1b42b412b12e1b12e3b12b12fd8222fd8232e362e0b02e21212fd82422b14b1ca11334b10fd11440011b10e0fd822c7030b43b403e00101301103031e0,0x441034e00e0b1b1114b104fd20ab4b4fd20a0110e29fd8253a1e0441cafd20a11b1b1fd823cafd20ae111b1b144b1b44b4b14b14b14e0b1422b14b141426241b,0x112244b04b14e01144b1104e0fd20b4e004e014e10b44b4fd20b4e114104100414414e0143404e2b4b434114134340144104344044b141410f00610303e20e1,0x30e1b1c406fd8260030e1b1b16b1e0b4b1b4b1e1fd5edfd6a4fd8272b126fd732b1fd828b1e02b1e10b1440b10b1b112b1261b1b1b020216b1b16b1c7416fd82,0x9fd6a5b10bfbf4b10fd114100b10e2fd827c70b4bfb40bf0bfe00e010300411046401b0fd3b60e1fd73460b16c70fd6a61b114414fd20c142e11b4b4fd20c1e0,0x1311661101e1fd20c1141fc31e0fd6a311b164b161416f0016b16b14b11b1b4b1b4b1e42fd82a2fd5eefd6a76fd735b1b12b1441b1262b111b122b1b1b0b1e1,0xb1b1fd82bb16b14fd20d142241140422100b41b41401e101101101061101e24b1010b4b4bf0e111003a41001441bfbfb10e0fd82aca300bfe0030033b10fd8,0x26004040b16033003e004040e03034406f0030364634b1fd20e4e10e04b1fd82646044646404403e103306fd20e446304040fd5ef40fd6a84e20330364466044,0x6b16b1f004160b1f0033b10e2b103360603300301010e031300301b1b06f001b1f0033b1fd20f01101e00b1601b031b0fd20f1e2b013161001103e1033001010,0x1010330b164f00614bf442b012142242e10b44b440bf4e01104040414464410404e2141b04114fd210114122fd8284221b4b4fd2101e001311fd82cfd82d110f,0xd82e1e2b114b11fd5f11e0]) c l6 n6
  have l7_21:=lSF2 rd7_21 1343 rx6 (dH rP 2619 56 [0x33004b10b0401b10e0660b43b43301011330034414414e0fd82fb1b0164fd211b4b4fd211011010934414416fd211fd8246556b1b1fd82b6e1f00fd21166fd73,0x7b1b16fd81b44fd212b42b42b1fd2122fd2122e012f192fd5f32fd6aa2e162e0b022b12fd5f72e062e4fd81d202e0b4b4fd2102e0f192b122fd832fd83322fd8,0x34fd83522b02e062e1b112fd2102b12fd5f82e062e41212fd83622fd213b4fd213b4fd2136fd2136fd5f32fd83726fd7391d7b1f93b1b16fd81e00221221fd83,0xa622622fd83a66fd211b4b4fd211fd6aa22fd83b1f93d7b1221221fd83a6fd2116fd21166fd73a6fd836b1b16fd81f5fd21422fd83a26266f00b133b10110110,0xb1601e0b161b1b4b1b4b1b10101e0390b144144101103e10330b1fd2153b1fd21531b036fd2151010101010101e203301e03b1bc16310b10616011b16e014fd2,0x161422411422100b41b4140101e20110011041e241010b4b41e001014101e2bfbf101e201bf0101e2331e34363b093b43b4330101001e10343e0144133114040,0x603e0440630364406fd217114bf442fd83e4264e22e10b44b40440bf4e00404041e044644104040404e4fd07d46646fd21844fd83f4640e046404464640440fd,0x218bffd218bf0bffd2180b9fd218446b904040404e0644fd07d0fd77dfd7b70b944b9044b914414da41142e11b4b4da1e091311d0d01101e1da11da14faa1fc4,0x11fd5f9fd5fb11fd6ac1e344146646da1e046461464611da1da1fd8401fd8411fd6fafd70b1fd5f9fd5fb1e1dae51da4461fd761fd77efd7b8fd7d9144114414,0x634b1a4e1b16a4b143446464a443e6b6a446334a43fd5fc4fd6adfd6af4e23e2464b6a344b649149b4b4f050110440b01014419f059969f0599f05f056fa6494,0xfd7639fd7b9964494969149f059f05944fd8429fd8189fd763944646646f054e2646446464f0544f05e26f054466fd5fa4fd6ae4e264464fd21941142e10b41b,0x4141e001e1010110b01101e2414bf4e12e10b44b4bf4e004041104144104e033004143693b43b4330101440044033114413311b1e1611b1116b16b1b11b1b16f,0x1b1b4b4b1011011934460b11f004b141b1b16b0b1e0fd21ab1e0fd21afd84311b11e0b1bcb16b1fd82fb11b0b166f0061fd21a11b1e2fd21ab1fd21ab11b0b,0x16fd21a1b11fd4141fd5fd1fd6b01e0fd6e711b0b1fd77fb1fd7da16fd7f8b11b016614fd21b41142e1fd21b1fd21bb41b4141e0fd4151fd6b11131910161e2b,0xfbf41101e10b41b4011bf1101010141e4b010101e39fd21c1e34969b09fd21c9fd21cb49b4b0fd21c110101e09fd7ba11046014413e20220fd84400113fd8450,0x302113dc40346331e3b093e30101001e10343e014414614101e14104614141414101103e10e16b24463010101014014160e134461e022101c6c6561fd8441162,0x215fd21d1e161e0dcfd8456fd21e6272fd21f2e0fd8462fd847220b98202802e0828820220124202022112212e162e312e06212412e4fd8480202e033b660202,0xfd602fd6b3fd0a822424fd84902200220226bd9fd1bc42fd2202e0b02262e2fd84a2e2022c00220fd2202e0020220c322112e0020220fd603220fd6b42e3fd84,0x8fd84921220b7b42b4b7242202e102e10202002421122028228228182262e0128212268282812e0022c0022012e00202128282262280202020282e18b91221fd,0x2217fd2217fd221e066c90202e0fd60286fd0a8c9622058086202fd82084c9808646556262fd8204c9646886e1fd84bfd22277fd222022022058082284884fd2,0x22e066c9226fd1bcc9655224c9646e026525fd22022fd84c26225fd84d26525b920b922022b90220fd220fd0c1fd220fd0c105506fd220226602020fd60320b9,0x22fd848605506fd84b22665b9b920b7227b7242202e102e2020024200220fd84e28228228082262e072b72e00202082282280822602b7242e102e100242e0602,0x20020026020202202620220b77b770e17b7226702020202e00220e27227022026828b928b926828b9268282880e0220fd2207fd220707508b9226802020282,0x82628b905508b9226882628b92fd604fd8461fd84f9120220fd850221022024fd84713fd851fd8522020fd84f3b630202fd6052244200202209fd851bdfd6064,0x2e212e112e3c02f0f2e0fd8502fd852225b0220c322f0f22f0ff0f2f782fd41922fd5fefd607225fd6b52e0fd8482e0121f88f889f88b49b41f8891922119212,0x11fd5ff12219055082281881e0fd604fd846fd853fd85412fc6220fd855fd84721022f7724fd856fd857fd858252e1b912fd22322fd0aa4221fd85922fd85a24,0x12e012e4fd85b2e2fc620fd853fd856fd859fd605fd224c6fd224c6fd224e066c922011016262fd82114c921264655622fd8214c9646e02f7702fd225c6c6fd2,0x2522011012214224fd854fd857fd85afd606fd225e066c955224c9646e02e26121f0f21fd85c2612112112212212f0f2f0f2fd8552fd85825fd85b2fd5fefd60,0x72fd8486f0fe255f0f6f0f2266fd76655fd7dd62261e0f881212fd85d1fd85d1e0fd5fff88e0c6f88c61f88f881221fd840055012211221e1fd2261fd85d2fd8,0x5d21e0fd226c6fd226c6fd226fd2261fd226fd22612205501221e0212fd85e161fd841112e261211211261212121121212121211211221221f0fe255f0f11226,0x1fd76855fd7df122112621122326bd966fd85f6fd22721fd860b026612fd861266b6e1fd227c0fd227c0fd227e060202fd608fd6b6fd8496fd84b66220510fd8,0x5f655622fd85fb6b6b3b628b612b3682b62b36b6b6b3c0b3c0b3b3b6b30202fd609fd6b8b662201808b3262b6855b322b66b621216fd2282fd86226e3fd228c0,0xc0fd2280220220510fd85f6fd228e06fd60afd6b96655fd85f262bd6]) c l6 n6
  have l7_22:=lSF2 rd7_22 1343 rx6 (dH rP 345 114 [0x9204209fd84228289bd29296969c0c0fd22802202201808926298fd2289bd65592926bd3e20220e052200350301314405f0311f03e411f03e055f03e055f03f0,0x3fd34f1fd41a1e2fd600fd60c15fd6ba1fd84afd84d151fd85c6e0fd76b55fd7e0fd86155fd86251515151e1b7b42b4b7242e4020224202211282282882e1128,0x2812e0022c012e002028212822802e119559282800fd229c05c0560202e000221558822855b35285125685b3005c0b3c05b30202fd60d522855182280022557b,0x4b4712812205708228188177177122191e12191101fd8639fd22a1e3b09fd22a9fd22a99fd22ab0fd22a11fd863191e09fd7bf11f0a4691441]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 (LNa l7_6 l7_7)) (LNa l7_8 (LNa l7_9 l7_10)))) (LNa (LNa (LNa l7_11 (LNa l7_12 l7_13)) (LNa l7_14 (LNa l7_15 l7_16))) (LNa (LNa l7_17 (LNa l7_18 l7_19)) (LNa l7_20 (LNa l7_21 l7_22)))))
  have n7:1420=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1420 rx7 (dH rP 4879 49 [0xe2b70e0bc00a0ebb70e03b733b730e17b737b730b70e3cd0ef2039370e2a0eaf1621121b7110bc21121212e312210e11022110e11122b711b7221e0010e1122,0x11212101212e6122112212212210e0bb0c10b20f280e3b203b233b230e1b207b237b230b20e6a0e11006cb0e11b00e11bc010e0be00a0ef103a370e2a0eaf290,0xe13e10e4bb0fd22c005fd22c3fd22cfd22c30fd22c0ee10e010e9a0e1d201003fd328350e2f530e91060e010e01010e4fa70e0bb0e0b70e0f3900a0e11060e01,0xe11bc010e0be0e13e10e1b707b737b730b70ef603a370e2a0eaf2a0e0bb0e0b20e01010e010d20e0a0e11060e010e01010e3b203b233b230e1b2b23b2b230b2,0xe3f3f0ef30a03fd32e3f400e2fa80eafa9077007e337370e0220e2100201e1402c920462a020e01013e0a110a0e670010170f540220a7a707fd22d01fd22d22,0x617fd22d2bb267bb4622c9402020202202202202120212e10f33a01a22617a2621e042c924612621f740026207fa5422420022622626261bc21266be13171061,0xe2a1310101e201e0fd33607700177177101e00e118110101181801f751101e131a01e00b70e4bc0e5a0e6f540e1b70b70e3b703b733b730e17b737b730e2a0e8,0x60e0f7500a0ed3a370e16be060fd22e0e160bc6d60e260f766be00b7b70ab7ab70b7fd22e0fd22efd22e66fd22eb70f410a0e260f340f35a0a66f11060fd33d0,0xc2b700110b77b77b71131b7b71012201cd0e11221e021201f4110021e10101e6010e11221e0212a1f0d100110f571e80e110221e0b722110e11122b711b7221e,0x1101cd0e1122112121021e0212e6112112e61221122122122103c230c23a33a3aa11a303301a3aa19a11a31e0cde10a0e0f3f1a0101a10a0e1330193131a19,0xa0fd3401fd341f421e7f1701011011fd22f11f2b077001771771137101220e1122101f55112120162102101e331171f560101101e631710f431e0faa13110fa6,0x11001e201e0fd34a0d8700177177101220e182281181801f34210201e5f7701e0033003e70e130e23fd34c0f33050e0d70e0f35030e01010030e13031fd34d31,0x1100f78abbabbae43a3aa9922afd328afd32e1221e14a2b02a46299201013131e0aafd34ffd3500fd34d0fd35133fd230fd352fd230fd230101f79fd230f7a1,0x31717cb1e2a1fd355101e201e0f7b7e2177177171e0757f4081181181871f111171e0311afd3571e0b1a33b1ab1ccacc0b1f8e0e2b1f8e0f8eb1fd358f8ef7ab,0x10a3c43a0c40a3bfa03a33a30330aa3aa30af693aa0a0f530a0fa80aa606ab0af0da0a3a0e2f560f7703303a3a0f580fd35a0bbfd23300fd233e33fd2333fd23,0x30e0220e11026201b00e1260200fd35bfd35c402b020462f17020e4101fd35dfd35efd34ffd3573fd34d3fd35f0f580101e00e1fd3600fd3610110131781e00f,0xd36281e0001e2fd36313101e201e0fd36407700177177101e00e1801f741181e081801fd33d1101e0fd35011fd35a1101e2f7cf4af4a171f4a0611fd366b0fd2,0x356f54be1e3b31fd367fd235f7a101fd235110e0f4a7c37f4a0c30f4a11f4a0b3f4a7b3f4a707f4a01f4a77f4a10f16f691e00f290fa70f2a0fa91176061e1f2,0xb0f16110101e20f78b301fd352b311fd360fd36101f7c0c20b701a0e11221122110b7797b71171b79110021e1cd010e11221e021291f44100110fd3691e80e11,0x1101bc0e1122112211212101b722110e11122b711b7221121e0021212e5112112e61221122122122121c221e1a211bc21121fac2e312213e11a22113e11122a,0x11a221e0cd13e1122112121a112112e6122112212212210c20d5b70fd36b00110b71130b71b7b7101090a01fd36c22102fad21e221201fae101001e021021e70,0x10fd36f1fd370100110fd3711e6221103c2f14d53fd3720c23e1f14f1411f1430f1433f1401f143f14f141b7f1411f1430a303afd373fd374faf1e1fd376f7d0,0x1fd37801fd23610fb00e1f4533fb101f7e3131fd2361fd236fd37d0f7f1fb2fb3fd381fb4f5a11b91e0b91e2fd384fd3850f801011011fd23611fb50c20b701f,0x14090a01fd389221221122110b71170b71b7b71101e10221010fd38a1fd38b100110fb71e6221121c221121e0211a21212211f1a11f142e53e11fd2382211033,0x1122fd23811fd238221e0010330122112121fd38e1121e0fd38f2212e012e112211221221221300c2a0ae03a30ae10e0a202010e030300f450e0a0fd390fd39,0x100102fd39220114021204fb80090e0fd394a00a0fd3950e1fd3960fd3970b6fd398fd399b60e2fd39a33fd239393fd23999c2fd239fd2399fd2390303e203fd,0x39b20231009090e09e00fd39c595f81093f4b2510e020159fb959009a912214224fd23b9ac2c2a0a212a0fd3a00e29912214a212a4fd3a133a3a3ae30303e0fd,0x36f3fb1fd38a30e0990aaf5c0d95fd3a35f8205fd3a5fd3a65fd0e100fd0e1fd0e1fd3a70c20fd23c0021200fd3a8090e12102109bc001221422430fd23c9fd2,0x3c393fd23cfd23c90e13030e3909fd3aa0090fd3ab0e190fd3ac0bd9fd3ad90e292afd23d22bb12fd23d22c242292e1f7e2e0fd3ae2e1192fd394912e012242f,0xd3affd3b022fd3b1fd3b22e0b02e062e0b02212202212e21022fd3b32e412e0fd3b42c22a2e2122cb2fd3b5202e212e0fd3b623a2231242232e132a2afd3aa22,0x122423fd3b722fd3b8fd3b92e84f6ac24f6af6a41fd3ba14fd3bb1e0461bc164cc4fd3bc4fd3bd14fd3be4fd3b41f6a1c21c2c2a99c2f6af6a1c41f6ac2c4f6a,0xc2f6ac21f6a44f6a1af0da9f441a1aafd370fd37d1fd38b1fd38e1e19f69f44afd3959a9fd3ab1441fd3bffd3c0fd3c1fd3c21fd3c3fd3c4fd3c5fd3c6fd3c71,0xfd3c81b016161b01441100c2d50d51130d5d501d5d51101e00f142121e20f7f2121109a00109f5c01fd3bf01cf22102fd3ca21e221201fd3cb21e00fd3cc21e8,0x2211221e12121d5d599d50d5d501d521211b21122d511d5221e1fd34011211f7f21212112e509f5c0101122112121fd3c01fd3cc1cf12fd3ce21e02121fd3cf2,0x12121212121212122122101103e10e0bb0b20e2b20b2001b23b2b210b2110e0101001100110011001e70e0f4b0c10e2fd39c0d9001fd3af3101010fd3c11e200,0x6fd3d000101b000101bc110e0be110fd3d10011001e10011011fba0110d5b2d5b20b2b201d5b2d5d51d5d511d5b201010101e60fd3d3d901fd3b0fd3b71fd240,0x1fd2401fd240fd3c21fd3d4fd3d501fd3d601fd24010fd3d711fd24011fd3d81221fd24199fd0ed05501fd24121211bb1122fd24111fd241221e02121fb22121,0x2112e50550101122112121fd3c31cf1cf122112212121212121212121221221cfc2c2cf11212fb31f14a90e01022122112211c2cf11c2cfc2cfc21cfcf11fd34,0x11e2fb3fd3812121101fd3969fd3a391fd3c410fd3cc21121e82211221e0cfc2c2cf12121fd381fd3a399fd3961fd3cc1d51221122112121c2cf99c21cf21211,0xc21122cf11cf221e1f4211212112e51fd3691122112121fd3c521212121212121212212215cfc2bb5bbcfcf001fd3da1f1a110fb405c1fd3dbbc0e11e2565611,0x561e1560110cfc2cfc20cf5c25cf0c21cfc2cfcf1cfcf11cfc201010fd371fb4f5a110fb711fd38f1e50fd3975f815f820fd3ac1fd3b1fd3b81f941f941f94fd,0x3c6115fd3dc0fd3dd110f941e10f9411f9411fbbcfc2c2cffb71fbc1fd371f5af82fd3e0fd3e1fd3971fd3e2fd3e31f9411f94cf11c2cfc2cfc21cfc2cfcf1cf,0xcf11cfc2f571fd3691e7fd3b2fd3b91f941f941f94fd3c711f9411fd3e4211bb211b221e1f4c110d5212121212121212112213e10e11122b211b2221e0212121,0x2e60e1122112121fd3c8122112212212211221fd24499fd0f8fd244fd0f8fd244fd0f81122611fd24421211bb16221e02121212e3112e1fd3989fd3a5912211f,0xc112121612621e001fd3e721211fd3e81fd3e912212112212212121212126112bb11212121212611201120112611211212121211221fd246fd0f9fd246fd0f9,0xfd246fd0f9fd246fd0f911226116221e02121212e012212e1fd399fb9fd3a6fd3ad12621e0212161221122121212211fd3ea2f8ff8f22bb12f8f22c2422f172e,0x2fd384fd3852e3fd3eb2e110221a2292420fd3d1225fd3dc2e162e0b022fd3ec2212262212e112e012e4fd3ed2e2c22fd2472e292a22022122122fd3ee212e40,0xfd2472231242202e20f80220224200220fd3dd2e812e1fd24812112e2112fd3b4121212121212121e02121fd0e0fd24899fd0e01fd24821211c3fd248fd0e0fd,0x248fd0e01122fd2481e0f2b112121e0fb521212e11f691fd39a9fd3a791221e0fbafd3d821e0fbbfd3e421211b021211fd3ea2112fd3ed2110e1bbc10e1b2fd3,0xef0e2f4b0e11006cb0e11b00e11bc010e0be0e13b233b230e17b237b230b20ef60d9039370e2f830eaf840e1fd249b7fd249b70e1fd2490e1bb0fd249005fd24,0x9b7fd249fd24950fd2490ef10f39010e010e8f5d0e310c1005fd3f3fbe50e2fbf0e91060e010e01010e4fc00e0bb0e0b70e2bc0e11060e010e01010e3b77970e,0x17b777b770b70ef80f46079fd3f870e2f5e0eafd3fa0e13b233b230e0bb0b20e3b20b2b23b2b230b20e810e010eef4c0c10100fd3fb0e03fc13fd3fd0e2fd3fe,0xe11060e010e01010ecfd3ff070700220e2100201e14224707e60022cd0e21019711a70fd4000e9701100220fd24a7fd24a707fd24a01fd24a22617fd24a2bb2,0x67bb4622c9402020202202202202120212e10fd401fd402012621fd4031121267f0c42c924612621fd4040026207fd40542242002260fd24b202626212126070,0x701e00160e11811010188110771771177101e401e19a1911fd40610101e201e0fd40701e00110e2b70e1f390e3f140eab90e3b70fd2490e13b733b730e1b707b,0x737b730b70e8a0ef10fd40803f36370e2fd40a00fd40b0e9fd40c0e5fd24c1e00e3110011011010b710010010cd0e01e53fd24c33fd24c30e11fd24c3fd24cfd,0x24c10fd24c110e31f5f3101010fd40e1001011011011fc2070701220e1122101f431221107717711771022101e471171fc30101101e501f550d80701220e1822,0x8188117171e091cd110fd41111001e201e0fc410771771022101e3f4701e0030fd24d0e090e0f5d0e0fd3fb0e01510e13f4c0fd401050e130fd24d9fd24d797f,0xd24dfd24d90e130e21013fd4140090e190919fd4151011009]) c l7 n7
  have l8_1:=lSF2 rd8_1 1420 rx7 (dH rP 5397 83 [0xa0fd391a77a0a1cd10e2901fc6a100101a0fc7030a0e0a00d90e0f4600fd402050e130aa0ae10e1300fd4080e090e0a0fc873373171cb1135738118188113177,0x1771771e231e0311a1fd419101e201e0fd41a91e1a119bbbbfd24e9a229fd3f39fc11926291b01e12102099b04224aafd24e9fd24ee07979fd24e9229f36f5f0,0x901019fd41b9191e099fd41cfd41d090fd41ea9fd24f9e010199fd41f1e0a77a0110110fc9a09e0a101a9fd421a33a33223fbefd3f831221422433ae33223e01,0x991aaf19fd42218171f0c0101817e21e0757fd3fd871fd4031181188117171e0fd4231e00191fca101e201e0fd42517e0177171e071e09119f131e0069cc0bc9,0x60f95bfc40c4bff950aa9f44f6a0f830fbf0f5e0fd3fe0b0fd400606fd406b09f95bf9f95f950f85fcb90fcc0e1f86909fd42bfd42c9fd41ffd42d0bfabf0aaf,0x9599f95bf0bff950f95f95bff95f95bf0a9f44f21e00fd40a0e0fd40e0fc30f4709a0a9a90fcd0fd42f0bb0fd25100220e11026201b00e1260200fd430fd4314,0x224fd1040fd251e27fd2517fd2510022fd0ce00fd40b0e4101fd432fd433fd41cf13a9a90fcd0101e00e1fd4340f87011081e00fd43681e00017171e0fd4371e,0x191a101e201e0fd438070701e00e1801fd404118118811077177101e001e0fd41d11fd42f1101e2fd439061196119fd252171fd2521e191fd43a9fd41f1019,0x110e0fd2527c30c37fd2520f16f4a1e00f840fc00fd3fa0fd3ff1176061101fd0fe10fd0fefd252fd25279fd252707fd25201fd25277fd25210f161e1fd0cf0f,0xd40c101fc21e109fc8019fd42211fd434f8701fd439211bb211b221e1a11021211fd43b21211b021211bc21211be1022113e10e11122b211b2221e0211021121,0x12e60e1122112121a1221122122122113131e0021121101001e4fd2531e0fd43c313e31331e132212123e100132e112211221e001103e10fd25433fd25403fd2,0x543bb3fd2543bb1fd2543fd254fd2541fd253fd25411fd253301010110110011001e70a33a03a3d20e11fd43d3131fd2531fd253fd43e1e15fd43f0fd4401011,0x11563611361e15611fd25311fd441211bb211a211f1a11011fd2532121212121211bc21211be12213e103301122a11a221e0212112112e60330122112121a12,0x211221221221131311fac10fd25310211021e601e0fd44301033003133112121e002203032212211221031322110011b20e1bb0b2003e10e1b201b23b2b210b2,0x110e111001101fac00101101e70e0d20e0a1e2060011001e10e3a01fd4443101010fce10fd446001011011011fd4471221ae1fd255afd255a112261e02bb261e,0x6221e02121212e01221212121212e1afd448afd449112261e026201e02121612621e126201e022121122122121211bc21211be211bb211a21e1a211fd44a211,0x21121211bc21211be12213e511226116221e02121212e63e1122112121612211221221221211a211a211211bc11a211fd43c211fd443212121211a221e0a221,0x13e51122a12e11121e0cd1212e21211a21212e012123e112211221fd25611a6be11fd2566ae1fd256afd256a1fd25666fd2561e2a1cd1fd44b1fd44c1e261bc6,0xd616161e0fd44d1be1afd44eafd44f16611661131310fd38911f1410211021101e401e0fd44b030a30fd45000103133101030322102fd45121e221201fd4521e,0x2102110313221101fd36c030b7010cd032212211221171b71e00211021101e401e0fd44c010b71b7b71e100221e20ba1fd45322113e290e0330e13fd448353,0x30d7039fd44e3e7030302023030e03e112214224fd257fcf03fd34c030302200300122142243e20e43fd4493bd0e230fd44f03e30030e130fd45530030fd4560,0xfd4572bb2a2e0a2fd43d2fd4442e3cb2e0b02e06a212a22342e192e1afd45512e0122421022fd4582e412e0fd4594fd258afd2584a34b1a41141e04b14314fd4,0x5a4fd45911a3c41c43a1af6a3aa1a3fd43e1a3fce1a16161b0aa11a3e61a44a13a1af21e031fd4531e23a3e0fd456144114412bb2fd2592e00225fd43f220fd4,0x462e062e0b022122622122fd45b2e0b02e06fd259212fd25922342e1fd0ce2e3fd45c2e1121322fd45d2412e012e4fd45e2e3122fd45f22022123232e2323212,0xe43232e00220fd44022002e402e06021242e102e042212e11211b0211be212fd25a12112e2112fd45912121211211c3211fd25a21e1f4a211fd441211fd44721,0x2121211fd25a2211b3e1fd25ab3fd25ab31122fd25a1e021e0fd0cf1212e2b3fcfb3fd457122112fd45e2110c10c10e1b203e10e1b207b237b230b20e7fd4600,0xe0fd4610e4fd462fd4630e1fd464fd4650e2fd25b0e2fd46600fd3720ecfd4670e5fd46803fd469370e2fd46a00fd46b0e9fd46c0c1b70fd46db2fd46eb20c1b,0x20fd46ffd470b2fd471fd472b2b7fd47300fd25bb20fd36b0fd4500e2fd4740fd4750e2fd476fd477fd478fd4790fd47afd47bfd47cfd47dfd25b0fd25b0fd25,0xbfd47e0fd47f0fd4800e1fd25b0fd25b0fd25bfd4810e2b20e0bc00fd4820e8b90e73e10e1b207b237b230b20ef90f6003f61370e2f8900fd4860e9f8a030f4b,0x30fd460003e203e10e6303a0e1fd488fd48900fd48afd48b0e0fd25c0e0fd48c030e113f140e010e2fd48d0e230030e130c111fd48f310010130fd490fd49100,0xfd49203b703e2f4b3bb3f4b3bb0330f4bf4b3f4bf4b39f4b00f4b3009003009100310e2fd4930fd4940e5fd495033d900393930fd25c09fd4960fd3d30d53d23,0xd9c10131963691360fd25c1bc019fd4976be0fd4980fd4990e190fd25c09fd49a3e20f4b031f1410e311030c101fd49b310010130fd49c030a30fd46100303e1,0xe330e4fd49dfd49e00fd49ffd4a00e0fd1140e0fd4a1030e5fd4a20e03003f6200fd4a43a3bb3bb3a00aa1310a0f390e113d23c10031a636a1360a1bc01b1a6,0xbe0a3b7a03e10a33a0aa3aa3b1a00a300aa00a30e2fd4a50fd4a60e333003a3a30a0b1a0fd4a70fd4a80e1fd1140fd1140fd114fd4a921121b2110bc21121121,0xfd4aa221212e20e31022113e11122b211b2221e0010e112021e021210121102212e012e1122112121fd4ab221221070f6b70fd462007077373737370e1fd4880,0xfd49d2201002001f8b1e0402c92046fd376020020e37fd1320e01017b90fd4ad3fd4ae373fd48f370fd4af002fd4b0020e12f1012110e470fd4b20010170fd4b,0x30e0b20f6b0b20fd4630e3b203e10e1b207b237b230b20e7fd4890e0fd49e0e2f8bb00e2fd25e0e2fd4b400f7d0ecfd1320e5fd4b503fd4b6370e2fd4b700fd4,0xb00e9fd4b80220f6b7f6b707b201f6b26261b27f6b2bb267bb4622c940202020220b926202cbb9cb206cb212021b92e10fd4b9fd4ba01fd4bb26261fd4bc7a26,0x267fd4bd42c92461026201dc002621e0422420026260fd25e20266fd4be26261bc21266be0b2b70f6bb2f6bb20b2b20f6bf6b66f6bb26f6b00f6b60fad0fd451,0xe2cb60cbcb0e2fd4bffd4c00fd4c166fd4c260fd25e06fd4c3060dc0e160fd25e06fd4c41317106810181b911fd4c513110f1011001e201e0fd4c6070fd25f7,0xfd46400107137171010fd48a0fd49f1e08101f8b0101181801fd4c71011011801e08b90fd4c81fd4c9311fd4ca101fd4cb0101e101e0fd4cc1b2317b20f8b0c,0xb1011b911f631310fd4cb10011011f640e0b20fd25f0b20fd4650e111b203e10e1b200b2110e5fd48b0e0fd4a01e000101b0110e0f8c01fd378001e00e01e30e,0x1fd4d0001010f8d01101b0b21b0fd25f1e2b01b01b0b010b011b011b00110fd25fb2fd25fb20b2b20b7fd25f11b0b201010101e20fd4d2fd4d30b01b01b0fd4d,0x401100b20e4bc0e5fd4900e6fd4b30e1b20fd2600b20fd4660e3b203e10e1b207b237b230e3fd48c0e0fd4a10e46fd4b40e1fd4c7f8c00fb00ecf650e1fd4d60,0x3fd4d73700fd4d80e06be060fd2600e160fd4d96be0e260fd4da6be00b2b70fd260b2fd260b20b2b20fd260fd26066fd260b20fae0fd4520e260fd4db0fd4dcf,0xd4dd0fd4de66fd4df060fd4e00e3102211b77b7710221e122b711b7221e0010e1101fd26112021e02121012122112e510221e022112121fd4e1221212e412210,0xe33e10e1b20e011b201b23b2b210b2110e31e00e0fd26110e01001010e41fb21001fd4e23101010fd4e30e010010110101e0b91e3011fd4e40e380e0b78b77b7,0x70e1b708b977b780b7880080e0cb0080e21e0800b9008008080080fd4e580080e080e080b9880880e2fd4e608b9b9808080fd4e780b9008088088088b9070f0c,0x70fd4740010717711371010fd4930fd4a522102621e001fd4e8112120161021021e3b90fd4e931171fd4ea02fd4eb21012112101e631710fd4ec1e0fd4ed1311,0xfd4ee11001e201e0fd4ef0d80f1870fd47500110071771010fd4940fd4a622802cb2181e081801fd4db010121021e0801e18810fd4f01fd4f102fd4f221e08b,0x9d887f187b9fd4f38b9fd4f48b9b985b9fd4f5fd4f68b90b980088b988b90d8f187fd4670f18d8f18d80f18d85f1808b9d87f188b9f1888b9d80fd48d0fd4a21,0xe087fd132b9cb0b98b908b980f650fd4f755fd4f808b9b98b98b98b9fd4f985fd4fab90b98b9088088b988b90e2b20fd4760e2b20e2b203b233b23b2b23b2b23,0xb20e8d50e010e0fd4950ef0010e1100f450e5fd4f70e3c10e0fd4fbfd4fc0e73fd4fd3fd4fe0e2fd4ff0e2fd500030d230fd47700303e50e13030e03fd50100,0xfd4b9fd4bf005fd4d20e0d70e0fd4dc30e313fb20e01050030e1303c1fd50201fd5033101100fd5043e20fd505031fd50610e2301fd507310010130fd508030c,0x130fd47800303303e00e13030e1fd4bafd4c0005fd4d30e0d10e0fd4dd30e2f600050e030e030fd5090fd50a0e2fd50b3c13e0c13fd50cfd50d0fd50efd50f1f,0xd510310fd5110e03fd512fd5133fd514fd51530fd1340fd134fd5160c13c13c1fd468fd47900c13c5c103e1c1c13c1c13c1c100c130f60fd16603d90d930fd4a,0xdfd4b50fd4c8fd4d000fd13400fd4d60fd36ffb10fd40830fd4e6fd4e90fd4f0fd4f80e13fd5183fd51930fd1340fd134fd51afd1340fd1340fd134fd51b3e0a,0x33fd47a33113313313313118131fd51c0101813e111831fd4bb1181e081831fd4de1e0fd51d11011311318813113fd51e11001e201e0fd51f3e01e131e1f25bb,0xf25f04f25fd469fd47bbbf25e43f253f25f25f61f4da99a221fd4ae262fd4c91b00fd5210fd48f26020fd522fd523fd5244fd2642b02fd4d746f7ef362fd4e2f,0x612b9b90fd5250101fd526fd527fd4fdfd5183131e0fd264fd528fd5292fd52a2fd52b0fd52c0fd5030fd52dfd52efd52f33fd264fd530fd119fd264101fd531,0xfd119fd5323e120033fd53323630e031fd534130011200323fd51403f25331013fd119fd5363e0a33fd47c3e7f153e1221326231b0432f192346332332b9b933,0x13313322fd13ffd538131781e07fd53981e000810181b911f2511fd53afd53b11001e201e0fd53c7e0f0b77fd47d77177177171797a11871fd4bc1181e081871,0xfd4df17117188fd4fefd51911311fd53dfd53e1fd53f1e1c7f2f33f2ff2f06fd540fd541fd542fd543c76fd490be0fd5440fd545c70e2fd546fd547c70fd548c,0x7fd549fd54ac7fd532fd54b0f2f3c4f2fd63f2ffd46afd47e0c40f2f3bff2f03e10f2f33f2f0f2ff2f3f2ff2f30f89f6c0a3fd4960f833a0fd4abfd2670b0fd4,0xaffd4b76fd4c306fd4caf8db0fd4d40fd370fd37d0fd40a30fd4e1fd4e30f890fd4ab0fd4e7fd4ea0fd4f1fd4f90fd4ff33fd51a03fd5283fd53d0fd54cfd54d,0xfd54efd54f0bb0f8fb20fd47f00b20bbb20b2e03b23b20e1fd4980fd4a7221026201b01e0402b02046fd384020e0fd48620e05fd4fa0e0101fd550fd5510fd5,0x2fd5090fd529fd53e3fd5033fd5520fd54c010201e042240e1fd5530fd55401100bbf107fd46b00f1022f100f10bbf10bb1f1022f101f10f1022f10bb4f1022,0xf1040fd486f1f0fd4910f62112fd4b021fd4cb1b01e042fd26824fd4d802fd3850fd40b22b92fd4eb22fd4f2b92fd55621221fd557fd5582e112fd52a21fd53f,0xfd559fd55a22fd514fd55b42fd26824fd54d2002fd2682fd26822fd55cfd268fd55d2e20020b220e0b021e02201212020020fd55e20f102e10e522b203e11b22,0x2b214b222040e41120210142024002f80002202e0b92e1122142024fd54e22022fd55f131710cb810181b911fd5601310f101e201e0fd561070d670fd4800010,0x71771010fd4990fd4a811801dc1181e081801fd4e01011018118b90fd50afd52b11fd54f1101e2fd562]) c l7 n7
  have l8_2:=lSF2 rd8_2 1420 rx7 (dH rP 5445 89 [0xfd118f3b1c31f3b0611fd563b0fd1186fd4b3be1e1b911b9fd1181fd564fd118fd532101fd118110e0f3bc3c3f3bf047f3bfd46cfd4810c30f3b11f3b0f3bc3f,0x3bc30f3bc3b8f3b01f3bc37f3b10f8af6c0f29fd492fd49a0f84fd4a4fd4a91e27fd4b26fd4be061fd4cc1b001fb50fd40c1e0fd4e40f8a1e0b91e0b90fd500f,0xd504fd50bfd51b01fd530fd53811fd553fd554fd55cfd55d0fd55f1fd5620e11010e1101bc122112211221b77b7710221e122b711b7221e02122112e510221e0,0x22112121fd565221212e4122121212121e00211bc2e53e10e110221e122b211b222110e1121210122112121fd56610112211221212e012e312210350fd26a55b,0x25fd26afd26a0e7202310050e1530e3fd5670e050e02510e023105050e112214224055b25fd26b052120e250e15213210e012214021254fd5680503505fd26bf,0xd26b0e550e2530e1fd56900fd16605050e250110e1bb0a003a33a30e11a3aa10a110e1110011011011001001e90e51106001100101bc110e0be0e31a3101010a,0x1001011011011fd56a0e0bb0e0fd26c001e1001e00e511060011001e10e0110fd26cfd26c99fd26cfd1510e11fd26cfd151fd26cfd26c10fd26c110e01101100,0x10101e50e319fd56b101010fd56c1001011011011fd56dfd26d22bb12fd26d22b2422fd4e22e5a22912e01224f4d22102252e302212202212e812e0fd56e2b22,0xfd26e2e2125202202212212202e212e0fd56ffd26e2231242232e1322fd56b221224f152e84f96fd1514f96f9641141e04fd57040461fd571164fd57214fd573,0x4fd56e10110f96fd151f96fd1510fd151f9600f961c41f960c41f9644f96101010fd4e1fd4e30fd5651fd5661fd267fd5661e10fd567fd56900a1fd3c31a0fd5,0x6c14410f6cfd56514411b016161b0022012fd27022b242202e502e11022021fd57422fd5752402f1f12e012e002e002e002212202212e7fd5762e11221fd271f,0xd157fd271fd15705501122611fd27121211bb16221e0212112112e311df2e1055012211a21211fd57812121612211f3c11221211221221212121212011201121,0x2121212011201120112011211212121211221fd274e10e111226116221e0212112112e012212e10e1122112121612021e02212212212fd27512112e2112fd56e,0x121212121212121e0221fd275fd152fd275fd15205501fd27521211c31122fd2751121211fd4e411212112e105501fd56a21211fd56d12211f6c112fd5762112,0x12121210b70b700fd4820e3fd57a0fd57aa0e0fd57b0fd57c0e1b7e07b770b7e10e11010e5fd57d0fd57efd57ffd58000fd5810fd5820e01fd5830fb701fd584,0xfd58510110fd58600fd5870b7b70f97f9799f97b7f97f979bb9f97b7bb0b7f970f97f97b7f97f97b79f9700bc900900cd009100cd10fd4820e0fd2610fd5880f,0xd5890e5fd58a9fd58bfd58cfd58dfd58e0fd58f9fd590fd591fd59299bc0bc09fd593bcfd5940fd58a091fd3dbfd3e0cfcf00fd595196fd596691960101960fd,0x5970fd5980e190bc09fd599030b70e0fd57abc0e0fd57a0e3fd59a0fd59b0e1b77b77b7b70b7e1001010e9ba1101fd59cfd59d100101fd59e0fd59f00ba0fd5a,0xfd5a1fd5a200fd5a30fd5a4fd5a500fd5a603b703a3bb3a3bb3a33a30a33a0aa3aa3b1a00a300a1003100a0030e2fd5a70fd5a80e63fd253310031a636a1360,0xa1bc01b1a6be03fd5a93a03afd5aa3aa3a0a0b1afd277fd5ab0fd5ac0fd5ad0e1fd2770fd2770fd277fd5ae07070e0fd57b0fd59a220100201e1422407e50022,0xe1101057fd584fd59d70fd5af02fd5b0201121020e2701100220fd2787fd278707501fd27822617fd2782bb267bb4622c9402020202202202202120212e1055,0x12217a26267fd5b142c924612621fd5b21121207f3c422420022622626212126070701b90fd57c0fd59b1101618110101881071771177101e6051fd5b3fd5b4,0x11fd5b5101fd5b6010101fd5b71e401e0fd5b8110707010fd5880fd5a7221e02020101fd4ec1221100717711771010221e40fd5b971171fd5ba02fd5bb210121,0x12101e501fd4e80d80701b90fd5890fd5a82218120208188117171e0fd5bc1fd5bd110fd5b611001e201e0fd5be0717710221e2051fd5bf02fd5c021e00e2fd2,0x790e5fd58a0ef10fd2790bafd279babafd279bafd279fd279bafd279fd279ba0fd2790e310010ebfd1660e0fd5c1fd5c20e7bafd5c3bafd5c40e2fd5c50e2fd5,0xc6030fd27a0e19fd58b003fd5a90e21510e13fd25305050e25fd27a7575fd27afd27a0e51013fd5c70050e1fd5c805fd1665015510110050e15cf0e0131030f9,0x80e1fd58cfd58e003a0e05050e1577f98051fd5c910e25015510010150fd5ca05505f98f980e0f600e350e0fd5cb05050e2505fb7f82cf0f46510f98c50c5f98,0xf60c10fd57dfd57efd58d0f46bafd5a005050e15f98c55baf980fd5ccfd5cd1510fd5ce0e055fd5cf5fd5d0550fd16605fd5d10c5c50bac5bac55f98c5f98f9,0x85fd051f9800fd166c50fd38a0ba0fd5b9050e15fd5d2ba5ba0fd1660fd166fd5d350fd16605fd5d473373118171fd5d50101813fd58f7311811818811771771,0x771e231e1f15115fd5d611001e201e0fd5d7ba5fd5d81e1fd5d91e1f4dbbbbf4df61f25afd57f9fd5909fd5a1afd5aa2212210fd5da0fd58426020fd5dbfd5dc,0xfd5dd4224f4de27f4d7f4df4df6122fd12b0101fd5c3fd5d2fd5d81fd5de1e0fd27cfd5dffd5e02fd5e12fd5e20fd5e30505fd5e4fd5e5f15fd5defd27cfd5e6,0xfd162fd27c101fd5e7fd162fd5e8200fd5e9fd5eafd5eb2fd59d6fd5ec00fd27d77fd27d011011200525fd5d00fd5def4df15f15101fd5edf15fd5eefd27d33f,0xd27d3e0fd580fd591fd592fd3f8fd5a23a2212214224fd27de2f153223baba1fd5defd5ef1f15fd5f022f15fd5f118171fd5f20101817e21797a118118188117,0x171e0fd5f31e001f4d115fd5f411001e201e0fd5f577177171e0fd5c4511fd5ef11fd5f651fd5f71e106fd5f8fd5f90fd5faca60f4ebfc40c4bff4e0f89f2f0a,0xfd581fd582fd593fd5940f5efd5a3fd5a4afd5ab0fd565f960b0fd5af606fd5b5b0caf4ebfbff4ef4e0fd5fbca0e2fd5fcfd5fdca0fd5fecafd5fffd600cafd5,0xe8fd6010bfbf0f4ebff4ebf0f4ebff4ef4e0f4ef4ebff4ef4ebf0fd38b0fd4530f890fd5650fd12afd12a0fd5ba0fd5bf0fd5c5fd5c8fd5cbfd5d30fd5d9fd5d,0xffd5f0fd5f60fd602fd6030fd604fd6050bb0f1f0e0fd5970fd5ac221026201b01e12102005b0422407505f1ff1f757f1f0e0fd486220e31015fd6060550fd5e,0x5fd60755fd6080fd602010201e042240e150fd609011007070fd486f100fd5860fd5a5112fd5b021fd5b71e02125fd5b6b0b042240220f1f7f1f71f1f22f1f1,0xf1ff1f22f1f74f1f22f1f40202e0fd5bb22fd5c02fd60a21221fd60b2e112fd5e121fd5f7fd60cfd60d22fd5d0fd60e42fd14a24fd6032002fd14a2fd14a22fd,0x60ffd14afd6102e11e020020fd27f22121220020fd61120f1f2e10e811221142240220fd27f7fd27f71fd27f22fd27f14fd27f22040202e6122142024fd60422,0x22fd61218101f3c0101810707010fd5980fd5ad11801fd5b21181188117171e0fd6131e001fd6141fd61510f1f1e201e0fd61607177101e205fd5e211fd6051,0x101e2fd61706115611fd161fd280171fd2801e1fd1611fd618fd161fd5e81015110e0fd2807c30c37fd2800f8af3b0f2afd587fd5990fd3fafd5a6fd5ae1e276,0x6110110fd2807fd28070fd28075fd28001fd28077fd280101010f8a1e1fd12c1e10fd5c655fd5d401fd5e6fd5f1115fd609fd60ffd6100fd6121fd617131311,0x211211313a101e5013e3133121102121e00021e00112200130e112211221e001103f4c33f4c33f4c3bb3f4c3bb03301f4c3f4cf4c19f4c11f4c3011011001100,0x110101e9003300193131fd28119fd619003d23c10011963611361e1961fd61a01011011fd28111fd61b131313f4c11211321e00fd4aa1e53e101331331e02120,0x10220e11221e021231fd61c211021e00110013113a3bb3a3bb0a11a03a33a303301a3aa1b1a11a3001a1f1a110cd01e0003d23c10011a63611361a1bc11b1a6b,0xe011a0cd110fd4aa10fd2611e60033001a3131a1b1a1fd61d01011011fd28211fd61e1221fd283b2fd283b20b2b20112261e02bb261e06221e02121121122121,0x22112112121211df2e10fd61ffd620012621e126261e021216112201e026201e022121121212211fd62121212121211bb211b2211211fd622211a11021121212,0x12112213e10e111226116221e0212112112212e012e10e1122112121612021e022122122121212112121e00221212e21122fd2841fd284b7fd284b70e11122fd,0x28411fd284221e02fd6231121201122112212210e1122112121fd624122112212212212211df212121212121e0b9221121212e21121fd28521fd625211211fd6,0x2621e0211221221fd285c6fd285c605501122fd28511fd28522110550122112121fd62712fd62821e022122122103030e03030e03fd5050fd61f050e23e5030e,0x32310e02050030e1303122142240fd62930fd5013e1032120e23012214021234fd62a03030e030300c10fd620050e2303e1030e35030e030fd62b2bb2fd2862e,0x92a2f252e062e0b022122622122fd62c2e1fd286212fd286223422f5f2e0fd12b2e102e1112e0122421022fd62d2e412e0fd62e22122fd62f22622123232e01,0x2e002123202e212e0fd63023232e0323232e5321242232e032e1122422164fd631461fd6324fd28734fd287fd28741141e04fd6334014fd6344fd62e11fd2873,0xc41c43fd2871fd566f961a3fd6191fd3c83a0fd4abf2f1b016161b00fd28711fd28703e103301fd28744fd287101fd38e0fd40e10fd4ab1fd5660fd12afd12a1,0xfd6241e0fd6270330144114412bb2b22e0fd61a2fd61d20f102202e002e0cb2e10212b222342202e002e1fd6282202e1121322fd6352412e012e4fd6362e2121,0x21212fd28812112212212112fd62e12121211211c3211fd288211211fd61b211fd61e11f3b21211fd62121211b01fd2882211fd288b8fd288b80b8b801122fd2,0x8811211fc221121e0fd12c212e010fd629fd62b0122112fd6362110220fd28999b7fd289fd2892bb2fd289b7bb0b7fd28901b022fd28914fd28922b040020022,0x2120210fd4e5202fd6232e51e0009fd6370011221142b024fd638002fd639fd63afd63b2021262621262b01bc212fd63c6be1221422422b022b02a3bb2bb3a2,0x2121201e0203fd63d2a0021262621262a1bc212a6be02203e103301a22a14a22a40020020202e600330011221142a24a1221422422b022b00220fd28ab7fd28,0xab70e32bb2fd28a001b022fd28a14fd28a220402020e020020200cb21202102202202e10e32fd6392a00122142024fd63e1e2221142242126202120212120220,0x22b0200bb200b220212120200fd63f200a1e0212620212021212002203e10e11b222b214b222040202002002e60e1122142024fd640112211422422022b06be1,0x61b01e161b06be10101e0bc1b010110fd28bb7fd28bb70b7fd28b01b066fd28b101010101e20fd641fd642016611601e022b711221b77b770e11b7221e0b7221,0x121e0212120112211cb221221121212122112e10e1122112121fd643122112212e103fd28c0fd28c7575fd28cfd28c0e19030e180125fd63980123fd644050e0,0xd70e0fd6410e220251050e150e1fd645058228488405577fd28d08152fd64632a081052120e25082284081854fd64703fd28d0055fd28dfd28d0e1fd637030e2,0x50e0d10e0fd64200fd4e60e050e050e0fd648054fd28ebf4fd28efd28e164fd649b0fd64a46b0be1b041141e04fd64b4014b04b011b04c44fd28e1c40110fd28,0xebffd28ebf0bffd28e01b044fd28e11661a4fd6381b04a1b04fd63e1b04fd6401b0b001010fd4e7101fd6241fd6436161b00fd645fd64801441144107fd28f0f,0xd28ffd28f0fd28fe13fd28f3fd28f002020e2b60b60fd18c00102620110e12102107fd64d40212046fd64e0e03fd3983fd64f0fd6500e5fd651fd6520e0fd653,0xe1f997f997f99e03f993f99f9902020505e0fd64e0fd6540e03939fd291fd655fd18cfd654fd656fd6570505122137fd65852132157fd659422400fd291fd65,0xa9009fd29277fd2920fd65b212fd65c0fd65d00fd654f99122137afd65f21321fd6607fd6614fd18c212fd66246fd292e23fd2923fd292fd18cfd4e9fd5b9050,0x5e00fd654fd18b03fd3a53fd663fd18cfd664fd665fd6660fd667fd668505fd669fd66a00fd18cfd66bdb00db]) c l7 n7
  have l8_3:=lSF2 rd8_3 1420 rx7 (dH rP 4856 38 [0x70fd2930021200fd66c0f9900102620110e12102107fd66d4224fd293e23fd2933fd2930e1bd0bd00fd18b039390fd66e0e6fd66f0e17e3177113711212e01e,0x3220fd67070122171f0c11212716221211217166131171e571133a3bb3a3bb3a33a3e21a37a1b1a11a3301170113117113171e9303fd6713a3011763011361a1,0xbc11b1a6be3e116636131a1b1a1631311611fd29411fd6727e11221220fd67370122171a12217717711771221e3227121121166171171e57f0c7bb7bb7f0c701,0xe1701e070fd674fd6757fd659fd676011767011761e1967117f0cf0c79f0c7f0c7f0c71f0c77f0c19f0c11f0c77117117171e6fd64f9fd6639196e0191fd2951,0x9fd67716fd67861fd679911911fd29511fd67a46646fd29641141e046461466fd67b461646161646fd29611f01fd296f01fd296f01fd296f01fd296f011fd296,0x44616fd2961c4166c4f561fc31fd4ea1fd5ba11fd643616161b06fd650fd655fd664fd66e14416a16166fd67714641fd67c6fd67d16166fd67e1660220fd297f,0xd192fd297fd1920fd192fd29706fd297226e0fd29722664622c9402020fd4eb20fd5bb22b06206220262e10fd656fd665062626fd678622642c9246006220661,0xe04224266cb22020262e062e11e2fd2981e961eafd2987fd298707fd29801fd2981e2fd2981ef100fd657fd66601e2fd6791e2fd67c101eb0770071771137112,0x12e01e3b90fd67ffd68000fd66731171622102621e001f3c112120160262112112101e501103e10e0bb0b20e3b201b237b210b2110e01010011001101101e001,0xe0b91e10e0fd6810a0e3fd6680163101010fd67d1e2006cb0010100101bc110e0be10060010011011011fd6827e112217fd6837fd684221e0202010101221771,0x7711771221e3fd651fd669711716626210121121e67f3c7bb7bb7f3c001e1007afd685fd6867fd659fd687a1e2760011761e1560110f3c7f3c70f3c75f3c01f3,0xc77f3c16f3c11f3c7010101101e70fd65255fd66a0166161fd29916fd67e156061011011fd29911fd6882612112212212112612121211212121211221fd29a7f,0xd29a7fd29a7fd29a71122611fd29a21211c3121212122112121211fd653fd65afd66bfd66f12211fd67221211fd67a12621e0fd68221211fd68821e3fd29b99b,0x71fd29b1e2bb0b7fd29b01e1fd29b11fd29b1efd00109fd68901e8fd68a101e0fd68b1ef51bb1a113e103301e1a11a1efe001e0fd68c1e001eabc1e2be03301e,0x8a1ef00fd29cb7fd29cb70e1101e201e1fd29c11fd29c1efe00e1101e201e6fd68d101ef313e11e0bb1b2110e11e1b211b21ef11fd68e1a110e11e6fd68f1101,0xefe0030fd29d0e09030e12001512001310f990e1fd29d7fd29d7fd29de0002020e0500fd6900e1fd6910fd690122142240fd6922001fd6931200131030fd29e0,0xe0fd689030e2fd18c0e1fd29e77fd29e0fd6942120e2fd6900122140212fd695460fd29ee10e350fd6900e0fd6960fd69746164616461c44c41fd29f16b0461f,0xd68a461a461fd68d461fd68f16646646fd29f41141e046401464610110fd29fbffd29fbf0bffd29f01fd29f44610101010116161fd07d60fd691fd6960144114,0x412121212126112c3112112611261126112611211261211221221211261212121e0221fd2a07fd2a0707fd2a001122611212121221212110fd692fd697011226,0x1126211f2311f23e099f23e19bb9f23f23bbf23e11b0e0f2319f2311b09faa11911faa0119011fd4edfd4f41fd5bc1fd6251e8fd6989fd6999119b01191b019f,0xd69afd69b09fd69cfd69dfd69e901196b0611961b01bc119fd69f6be1b0fd6a0b01b0911911b011b03a3bb3a3bba1133a33a3e21a3aa1b1a11a3301e1cd01e03,0x3fd6a13a3011a63611361a1bc11b1a6be311cd1131fd5bd1e63e111a31131a1b1a1b031311b011b011b00110f30d0f30d00f305d05f300d0f30f305bb5f30d0,0xbb1b0d0b0f301b0f3011b0d001010fd4eefd4f5fd4f6110fd5b611fd62600fd4f5110011fd6a2df1e50fd6a35fd6a45fd6a50fd6a6fd6a7a5fd69c5afd6a8fd6,0xa91b0b01b01b01b0fd6aa1e25b00b0110b01e10b011560011561e15611b011b0f3011d0f30d0f30d0f30d0f30d01b0d0b0f301b0f3011b0d0fa61fd4111fd4ee,0xfd4f61fd5b61fd6ab1e5fd6acfd6adfd6aefd6af1b0b01b01b01b0fd6b01b0b01b011b011b011b00e0bb0b20e01103e10e0b20b2001b23b2b210b2110e11e10e,0x2fd6b10e0a1e200600101b0001e10e01010011001e70e0fd6b20fd6b3001b03101010fd6b41100b0fd6b500101001e10011011b00b2b200110fd2a2b2fd2a2b2,0x1b0b2b0fd2a21b0fd2a211b0b201100fd6b60fd6b71b0fd6b501b001100101e7b0b01b01b01b0fd6b811b011b0f6611f666f6611b06f66e51b066f661e2fd34a,0x1fc41fd4ef1fd5be1e261b06be16161e0bc1b01fd6b9fd6bafd6bbfd6bc166116fd6bd61b0b633fd2a3b60801b60fd6be8010e03fd698b630b60fd6a30e8b60f,0xd6b90d8fd2a30fd2a3fd2a30fd2a3b6fd2a3fd2a30020200fd4f70e0b60e0500802fd6bf20814081804fd6c0fd6c10e1fd6c20e0b6533fd2a45f993953055fd6,0xa4550fd6b283155fd69c85153fd6c300550d7055fd6bafd2a4d85d85fd2a4fd2a45e005fd6c4202510505fd6c1050e05fd6c55e1822848845538155fd6c635a5,0x815d8d8fd2a50521250fd6c7005582284581854fd6c8533fd2a55fd18c3fd69953055fd6a5550fd6b300550d1055fd6bbfd2a555fd2a5fd2a55fd4f05fd4f855,0x50505fd1b305fd6c95e10810bdfd6ca0e1810d80fd2a602200500802fd6cb20814884bd33fd2a6bd039930bd0fd6a60e8bd0fd6bcfd2a6fd2a6bdfd2a6fd2a6,0xe1bd0e1fd1b300fd6cc0e0bd164fd6cdb0fd6ce46b0be1b04fd2a7f2d4fd2a7fd2a741141e04fd6cf4fd6d014fd6d1b0fd6d24b01b01b0f2dc41c4b0fd2a716,0x61ab0fd69a1b0b0a1b0e0fd6aafd6b01b0e0fd6b4fd6b81b0b0fd2a711f2dfd2a7f2dfd2a7f2dfd2a7f2dfd2a7f2d1b044fd2a71f771f471fd4f1fd4f91fd5bf,0x1fd6271b0161fd07d6fd6c2fd6c5fd6c9fd6cc144114fd6d341b02b0b02b0fd2a82662b0fd6a02b0b0205b020b00fd6b5200262b022b06fd6bd0220fd2a8fd19,0xffd2a8fd19f0550fd2a8fd2a822fd2a8fd19f4fd2a822b0402020fd4f2fd4fa20fd5c02fd62820fd1a0cb2202fd6d42e10550fd6d522fd6d642b024fd6d31e04,0x2242e1121210ab2ab210212110e21122fd2a911fd2a9221e00212121e10211212e510212110e2122112121fd6d7110d521e00212121212121212121122112212,0x212210e0bb0e0b70e310e0a0e010e21060e010e01010e1b20e0b7b77b7b770e1b707b777b770b70e6a0ef007fd6d8a70e2fd6d90eafd6da3b23e0b200a0e1c10,0xbc0a035350e2a0e9b205b23b2b230b20ef02fd6db0e2b20e6bc00a0ed3b233b23b2b23b2b230b20ef40a0e939390e2a0e2fd6dc0b2b20b2b20b2b23b23b23b23,0xb2002020e8a0e3200b6fd6dd0b61402c92046a0e03a3a3a3b60a0ecfd6de0fd6df0e2fd6e00fd6e10e4b20b2003b233b230e1b20b2b23b2b230b20efe0a0e2fd,0x6ddb00e2fd2aa0e2fd6e20a0e23a3a0e2a0eafd6e30220ab2ab20b2b20b6fd2ab2626b6b26fd2ab2bb266bb4622c9402020fd4fb20fd5c122026202fd6bf2021,0x20212e10fd6e4a0b6a2626b6fd6e56a2626b6142c9246002620b6dc002620b61422420026260fd2aa20266fd6e626261bc21266be0b2fd2ab0ab2ab20b2b20fd,0x2abfd2ab66fd2abb26fd2ab00fd2aa60fd3920a0fd4fc00fd5c20060fd6e70e2fd6e8a0a66fd6e560fd2aa06fd6e9060dc0e160fd2aa06fd6ea200bb200b2202,0x12120e0a0e0206fd2aa20201bc21200be02203e10e1b6b222634622040202002002e60e1322b642024602204224220226b633b20e1b6063ab630e8b60fd6ec07,0xb20b2b20b2b63b23b2001010e450e0810b6fd6dd0e281800fd6eda0e03a3b60a0e6b60fd6eeb6b233b2b20e2fd6dd0fd2aa3ab630e6fd6ef0e4b20b2003b233b,0x230e1b200b20e410e010eda0e41b0010e0fd6f00a0e7a0e11b0b21b0fd2ac1e2b01a1b01011b011b00110ab2ab20b2b20b0fd2ac11b0b201010101e20fd6f1a0,0xa1b01b0fd6f201100b20e8bc0e1a0e6fd6e10e5b20b2003b233b230e1b20b2b23b2b230ef60a0e46fd6e20e1fd6edfd6f00a0e23a3a0e16be060fd2ad0e160bc,0x6d60e260fd6f36be00b2fd2ad0ab2ab20b2b20fd2adfd2ad66fd2adb20fb80a0e260fd6c00fd6f4a0a66fd6f5060fd6f603303e103303e40ef0030e03d900fd6,0xe4fd6e8005fd6f10e0d70e0fd6f430a0e23fd6f7350e230fd6f8030fd6f90fd6fa0e13fd6fb3b60e2fd6fc03a003303a33a33a33a3aa3aa39a00a30e29030090,0x30fd64e0fd6c10e13aa3ad9d90aa0aa00a00a0e0393930a09a3939300990fd2ae09fd6fd0e9b203b233b235b23b2b230b20efb0d9d90eba0e535350e6fd6fea,0xbbabbae43a3ae02fd6d82fd394afd4fdfd5c30fd3980fd6ffaa991a262a1b0afd700fd7014a2b02a469fd6f7a93b63b6e0aafd702fd7030fd6fb0fd70433fd2a,0xffd705f0afd2af0e0fd706f0afd707b633a0fd708b60b6afd709b6a0fd70ab6033b6b60e0b6b6fd70ba7a7ae1b6aab67171fd4fefd5c455998ab6fd6e5b6b681,0xb6b6818ab6fd6f595593b63b6e0ab6fd70cfd70db6e0b1a33b1a0b1f0a0b1f1baf1b0e1b1f0a0f0ab1fd70ef0afd707b103a00a3c43a0c43a33a30a33a0aa3aa,0x30a0fd6d70fd6d90a0afd39503a0fd4ff00fd5c500fd6500fd6c23aa0af4f0ae06fd6e906aab0fd6f23afd6f83a0a3aa3afd70c0fd70f0fd7100bbb20b2b20b2,0xe13b23b2002020e7fd711fd71205001026201b00fd713fd714402b02046fd6f90e0fd702fd70d3fd6fb3fd7150fd70f0e0b60b60e1fd7160fd7170e1b633b20e,0x1b60fd7183fd719b63b60e5b60fd71a07b20b2b20b2b6b2b2001010e250080b6dc00810081800fd6f6fd6fa0e0fd703b60fd7100b60e3b60fd71bf0af50b8b8b,0x6f500b6f0a006b61fd71cb0f0a6fd6e1be01b3b6fd71df0afd707b60b6f0a0e2b8f5000f50b8c3b8f500c3b3f50b8b3f50b80f50b8b8f500b6f50b8f50f50b80,0xf29010fd6da010fd39a0b30fd50000fd5c600fd6530b6b3fd6dbf1b0fd6dcf4f01fd6defd6df6fd6e606b6fd6ee1b0fd6fcfd6fdfd6feb3fd6db0fd6dcb6fd70,0x5b3b60fd716fd7170b6fd71b033003e50e13030e2310fd71e050e0d70e0fd71f30e13fd7200e250030e1303fd7213fd722370e2fd7230e0bb0b70e3b703e10e1,0x7b737b730b70e7f4b0e010e4101060e010e11bc010e0be00fd39b0ebfd6c40e5fd72103fd724370e2fd7250eafd726fd2b355fd0edfd2b33535fd2b3953303fd,0x7200231339050e3595e1f810e0122142245e2005e0030fd2b40e09fd58b00f5d05105050e1fd2b47575fd2b490e53fd7270050e1905f4675570e253e25330e03,0x30e13fd7283530093eb023103fd727553030e03e112214224fd2b5fd729211bb211fd2b6211211f4c2110211fd253211021212121212121211fd2b622113e103,0x301122fd2b611fd2b6221e0211fd41421211fd5c72212e012e10330122112121fd72a122112212212213e103fd72bfd72c330fd72d0e03535330d7035fd72e3e,0xa553050330a30d90e03e0535353535353005e0]) c l7 n7
  have l8_4:=lSF2 rd8_4 1420 rx7 (dH rP 5022 21 [0x3e2aa3aa3aa3c1d2bc353535a35aa3a3e3a33a35a3aa39a35a339933fd72155f4635fd654fd690595593ad9393535a39a35353535e0fd2b755fd72f03030e3a0,0xfd730050e13e80e930d939350e230fd73103a39390e290ead2bc0ed3b233b235b23b2b230b20ef40d90e535350e6fd7323e90fd73303317133033033fd734353,0x30d7035fd7353e453e385383885e0fd2b8bb9bbfd2b8e03939fd2b8fd724292090fd7369fd6f79e13535e099a9fd737fd73809fd7395059fd73a31b02326139b,0x526020511422433fd2b99e00d7099fd73b3e10fd73c3033033033fd73d39330d7039fd73e3e62fd3f823e653e112214224d7fd73f533fd2ba0fd7405059055f,0xd741550fd74280155685153f9a33550d7055fd744fd2ba7575fd2ba95717195e0953535595e1381535fd74585885e09f6d33f6df6d9fd7469fd7479d7d73fd74,0x8fd74993fd74a369bc963cc9fd74bfd74c9fd73bfd74df6d3f6d3e7f6d3c43f6d3c4f6df6d3f6df6d339933fd567fd5c833fd7259fd3c39f5e3fd72afd645fd6,0x55fd691fd6c53afd6f83a3fd7313f4ffd73139393aa3fd74e3fd74f3b096369b003303e40e31010330e030e130e03fd750050e0d70e0fd751030500853808800,0x55f48fd2bdbb5bb5fd2bdfd2bd353fd2bd5fd50250202fd656505fd75250fd7535fd754fd6f9050e0fd737535fd7555395fd7565fd74e550505e031b02326135,0xb05263265114224005e1fd757500503030e23030e03fd758050e1303e40e12020030e13030e051221422405533fd2be0fd75950359fd75a553fd75b558315568,0x5153fd21400550d7055fd75dfd2be7575fd2befd2be50101fd6575fd6fa050e0fd73855fd74f550505381535fd75e85885e2fd75f3e90fd7600331713e403e30,0x303e4635330d7035fd76135fd76233813885e0d255d25d2d235395fd72225205fd76350fd7645fd76595e09595fd756595e1fd73a35fd7623265e014224335e0,0x5d222d2d299d2d255d25d222656d22bb266bb4622d24fd34d292fd503252e306cb2120216fd7662e1fd6fb55952259f06642c924652255f076422426622622,0x6262121263e10530330303303313530053e62523ed2635fd769422455263bb2bb3fd2c120212120263f9a2031203fd214263126626212126fd2c1223e65fd2c1,0x22634622c9432fd41523252e63e22625fd74542c924632625fd75e4224226226533fd2c20fd76a5059fd75a55fd74155633550d7055fd76bfd2c27575fd2c295,0x717195e0955955381535fd7695885e09f51595f51959595fd76c9fd73b5e365156515d7d7f51f48f51f48f5199f48f5155f48f51f515c35f51f48c35f51f48f5,0x1f515f7899fcffd50455fd629fd723fd726515fd3fafd72915fd65afd6925fd6fcfd6fdfd6fe5fd72f9fd7329f4ffd73259fd73f55f1bfd72f55fd75755fd75f,0x51565651ae130a321a0fd76d0e2afd72b12214a212a4fd76ea3a3a3a3ae33e0aa3fd50e3fd50f5fd5cc5fd5cd35fd65bfd6945f6e55f6e3a00fd50e0c15fd76f,0x5f8205fd65ffd7705db00db0aa0aaf6efd7713a3a3a3ae0fd76df393aa3afd72c315fd7723a513a5a1f6e315af6efd773a3a3e3a33a35a3aa3b1a35a33aa33fd,0x50f55fd77435fd775fd7765f6e55f6e3a3a3ad93a3535a3b1a35353535e0f6e55fd7771f1a21211a1f1a21211bbae10af1a01122f1a11f1a221121e0a211cd21,0xe0fd506fd51021e0fd5c92121212121212121211a211021e0021e0cfcf2121212121212121210fd72ba0122112121fd77812211221221221f1a11ae2f1aaf1aa,0x1f1aaf1af1a1f1af1a11f1aaa1cd1fd506fd5101fd3dafbc1e6afd72cad91fd779a1a1f6e1f6efd77a1fd77bfd77c1f6e11f6e11f6e11fd77da77aa010e0a0fd,0x76d30a00a07fd77ea70e2a0fd77f03a003a00ae10e1a0300c10e0f4600fd780050e2a0300fd5110e0fd5ce00fd65c050e2a0e0a0fd7813a3b73b73ae0fd76df1,0xa0e03afd72d3a5fd7823a5fd7833a0a0d1005ad1fd78403a03e10a33a05a3aa3b1a00a30a030fd51100fd78500fd786050e33a0a03a3530a0b1a05050e150d10,0x5fd7870e0bb0b70e2b70b700b77b770e1b707b777b770b70e710e0a0e4101060e010e01010e2fd3a00e0a0e8fd65d0e0fd6c70e97fd788a70e2fd7890eafd78a,0xb7b70ab7ab70f39b7f39f390f39f39b7f39f39b7b7f3900f39b70fd3a00a0e2fd78b0fd78c0e2fd72da0afd78dafd78ea0d10d1fd78f0fd7900fd7910e1d10d,0x10d1fd7925a5a552fd77225fd77efd7825a5535a3265e01452c92546a55a53a3a5fd51250fd65f05e0a53e0a055a550505335e10d1055fd793fd2c522ae2fd2c,0x555a5fd2c522655fd2c52bb265bb4622c94a2fc62fd507fd51325fd5cf2e302120212e1a55d95a22655a26205142c924652625fd7945126205f0742242662262,0x2626261bc21266be2636bbc12bb36afd79520261fd79621260cb36a36fd21426626261bc21266bea223e65a22634622a432a23fd51425fd5d02e63e22625a42a,0x24632254224226226577a751e057fd7835b65e16381535a5581855fd797a553a35aa5fd51550fd79805e0a50a35335a0505e033550d1055fd799553a3a3a3a3a,0xe0fd76efd7733ae0fd77ffd7843aa3afd72e5ad1bc3a56365fd797a3a3e3a33a3b1a35a35a3aa33aa33fd51655fd5d13db55db5fd662fd69553a3a3ad935a3b1,0xa3a3535353535e0fd79a5fd7935fd2c6afd2c6ae2fd2c6afd2c6a6beabefd2c66fd2c6fd2c666fd2c6aafd3a1fc7afd508fd568fd5cafd62a6bebe6fd64766fd,0x6c8afd72ead96d1bca6d6a66fd79b6bed16fd79c66fd79d66fd79e6be6abbbbae02fd7792afd788fd78daa9931a23261afd79ffd7094a2b02a46ae23a3aafd51,0x8fd5d20fd3a50fd7a0a99fd1c33535e0aafd7a1fd7a2050533fd2c7fd7a3dbfd2c70d10fd7a4dbfd7a555fd701577a751e057fd78e5b655381535a85581855fd,0x79b533a0fd7a6505a055033550d1055fd7a7a55aa5fd5195e09535355a5e1b1af9bf9b3a3c43c43a3ae0fd778fd77a3ae0fd789fd78f3aa3af6d3aa636ab0b1a,0x33b1adbb1dbb1b1d1a3b1db3dbb1fd7a8dbfd7a5b1a3a3e3a33a3aa3aa33aa33fd51afd569fd5cbfd5d33fd648fd664fd696fd6c93a3a3afd1c43a3a3fd7a93f,0xd7aa3e1031e00e230fd7583085380081830fd79c033003e10e5330030e030e050e0d10e0fd7ab050e255bbbbfd2c9052fd77b250fd79000551526251b0311526,0x32655b0452b02546fd2c955fd2c9fd2c9353fd2c95fd5095fd665505fd7ac50fd7ad5fd7ae05fd1c30fd7a1535a53fd7af5fd7b05fd7a90505e0005e1fd7b150,0x503fd75003030e23030e050e13e1032fd77c20e23012214020234603e10e130e030e050538155f07356581577fd2ca051e050fd7910055855fd794558155818,0x55fd79d533fd2ca0fd7b25035fd7b3fd7b4553a5500550d1055fd7b5fd2ca55fd2cafd2ca5fd50a5fd666505fd1c50fd7a255fd7aa0505e4fd7b65651fd7b7b0,0x56fd793be51dbf9c5b35f9cdb5db5b35fd7b8dbfd7a55e3d1d15f9cb3c35c3b3f9c5f2afd771fd7771fd77d51fd781fd787fd78afd792b3fd6dbf505fd72ff51,0x51565651f9cb3f9cb3e2f9cf9c55f9cb35f9cb3f9cf9c5b3fd3a7fc8b3fd50bfd51b55fd5d4fd62b5fd66bfd6975b3fd6db5fd72ff3ae05fd7a3b35e0fd7b155,0xfd7b610221e00212110fd2ccb2fd2ccb20e11122fd2cc11fd2cc221121e021102102121221212212e01102110211021102121212121212121210e1122112121f,0xd7b9122112212212210e0bb0b70e3b70b7b77b7b770e17b777b770b70e7bc0e010e010e21060e010e01010e1fd3a80e8fd66c0ead907fd7bafd7bb70e2fd7bc0,0xeafd7bd0b20b202200fd7300e320bd0bd14224b2e23b23b20e6d909939390fd7be0e7fd7bf0fd7c00e2220fd2cdb2fd2cdb20b2b206fd2cd226e0fd2cd2bb266,0xbb4622c9402020202e0622fd6cb202120212e10fd730d9062626fd7c16126266f0642c924600220600262061422420026262266fd7c226212126200bb200b220,0x212120e0f9a0e02062021212002203e10e16b2226346220402020202e60e132294202460202004224220226070b20110050bd60e081bd0e1880b2b2bd3b23bdb,0x2b20e4393900d90990fd7c30e8bd0fd7c40e1bd0fd7c53e211733fd73d3e1863838863e70fd7c603e0033039330e039fd7c73e2bd3e2bdfd7c8bdbd9bbbbfd2c,0xe922fd7ba9e0a1926291b001192602099b04224fd2ce9fd2cee03939fd2ce9fd455090fd7c99e0fd1c33bd39e2fd7cafd7cb09090fd7cc9fd7cd33fd2cf9e00e,0x99fd7ce33fd7343e10fd7cf3033033039330e039fd7d03e222fd7bb3e1122142243e3fd3aa3e5bd33f93fd7d108199f06090981977fd2d07117559b6896fd7c,0x199819889933fd2d00fd7d2909909fd7d3fd7d4990033990e099fd7d5fd2d09bdfd2d09bd9595393bd9e1fd7d6fd7d7bdbd9069cc0bc960f9d3c40c43f9d0f83,0xfd7b90fd3c80fd7bc3fd731f6d0aa0b0fd7be606fd7c3b09f9d33f9df9d0fd7d890e2fd7d9fd7da90fd7db9fd7dcfd7dd9fd7cefd7de03f9d03f9d33f9d3033,0xf9df9d3f9df9d309fd3ab03fd4560e2fd66e0fd6cc0a3fd7313afd1c43fd7c8939fd7d60fd7df0fd7e00bb0b20220050e010202010fd7e1fd7184224b2e00b2,0xe03b23b20e8fd7e2fd7e300fd1c30fd7cafd7d739390fd7df0e0bd0bd0e1fd7e40fd7e50e1bd0fd714bd33b20e13993bd0e5bd0fd7e6070b20110050e08160e0,0x80880b2b2bdb2b20e2fd1c50fd7cbbd0fd7e00bd0e1bd0fd7e7069196019fd2d2b8b8bdfd2d20bd9099fd7e89fd7ce90bd90e2fd2d2b8c30c3b8fd2d20f84010,0x10fd7bd9fd732f510fd6dcf5001fd7bffd7c06fd7c206bdfd7c51b00b8fd2d20fd2d2fd2d2b89fd2d2b80b8b80bdfd2d2b8fd2d2fd2d2b8090fd4570e2fd66f0,0xbd0fd6dc9fd732f3ae0bd9fd7d190fd7e4fd7e50bdfd7e712121aa7a71fd2d321211bbfd2d37fd2d371122fd2d311fd2d3221e0a212121e0fd51d2121212e012,0xe11a212110afd733afd7c6122112121fd7e910211fd7ea21212121212121212112211221221221101e001e301e001e001e001ef500b77b770e11e1b711b71e20,0x1e201eb0e11e6fd7eb1ebfd2d4113e4a33a3fd2d43bb3fd2d43bb1b03b0fd2d41b0fd2d411b0331fd41913fd51e15fd5d613011501e73a33a33a3d236301b0fd,0x7ec31b031b01b0fd7ed1e25311311511563011361e15611b011b00e0bb0e0b2001e10e2d20e0a1e2060011001e10e01103e100b20e01b23b2b210b2110e01010,0x1001e60e1a01b03101010fd7ee110011011011011b06be161b01e161bc6d616161e0bc1b01fd2d511ae2fd2d5afd2d5a1b066fd2d51a1fd41a1fd51f1fd5d71,0xe2afd735afd7c716611661a1131a33a13e5aa39a39a11a31e1319131fd5d81fd7ef191e236613fd7ec1a3aafd7f0fd7f111a11a3e11e031a19a393fd7f231199,0x1b019fd7f3b1a33b1a611b1b1f9eaf9e1e03b1631b1b06b01a1131a3c43a1c43e51a36a11a1fd7e91fd7eb1a31a131fd5d91e23661a3fd7ed1a3fd7ee1ab03a3,0xe0fd7c86a6361a1631fd2d722bbfd2d72fd2d72fd2d722742e0a212fd5212fd5da2e412e0b02e0629fd5252e262202e0fd7ef2e012242fd7f4022fd7f52e402e,0xfd7f6002bb2b70e122b70b77b770e11b722b714b7220420e12b011210020e0202126202120201bc21200be02fd3ae002002020226202202e00e2122142024fd,0x7f71221422422022fd7f8]) c l7 n7
  have l8_5:=lSF2 rd8_5 1420 rx7 (dH rP 5942 48 [0x2bb2fd2d82e092a2fd7f92fd7fa2e302e0b02e06fd2d8212fd2d822fd1014229fd5262e312262212e0122421fd7fb22fd7fc2e412e0fd7fd211bb211fd2d8211,0x211b02110211fd7fe21102121212121211bc21211be1fd2d82211fd2d8fd101fd2d8fd101fd2d8fd101fd2d8fd1011122fd2d811fd2d8221e0211fd41b21fd52,0x72121221212212e01fd6fffd736fd7a0fd7c9122112121fd7ff12fd80021e022122122126323a2e136a23fd801263266bc226226a223e66a22634622a4329232,0xfd5de2e63e19a642a2463226422422622646646fd2d94e196b046464466fd802464646466bc466be46fd2d944aa99afd2d9afd2d9a6fd2d9446e0fd2d94c4466,0xc4a494fd5284fd5df4e3fd7f746464fd7ffa9a96a646969b0664646fd8036fd80446466fd805466fd2da22bbfd2dabbfd2dabbfd2dabbfd2dabb6fd2da226bb6,0xfd2da226bb4622c94fd34f2fd41c2fd529fd52a2fd5e0fd5e12e0622fd800262e062e1fd702fd737fd7a1fd7ca6b066a6226e042c92466062206e0b064224266,0xfd2aa2262026262266fd8062e11b0d31b0fd2db1e2ab01b0a6e0b0b0fd80711b011b0fd2db11d3fd2dbd3fd2dbd3fd2dbd3fd2dbd3fd2dbfd2db66fd2dbd36fd,0x2db11b06fd3501fd41d1fd52b1fd5e21fd7f41161e3fd703fd738fd7a2fd7cb1e061b016fd803fd8080660fd80961166b01b016fd80ab0fd80bfd2dcbbfd2dcb,0xbfd2dce06fd2dc3636c9fd5212fd80c2fd52cfd5e3060fd7fba9a1993b63b6e0c962216262fd8081b0fd80d6f074c92b026466262fd808626020fd80d44336e1,0xe066fd80e0e13e10e0bb0b20e3b20b6b236b230b20e810e010eeb00c10100fd7390e0363b60e2fd8040e11006fd2aa0e110e11bc010e0be0e060ecfd80ff07b,0xbbbf07fd5da22fd810a91a22fd8091b026261fd80d604c92b02646f07e06f0766ce6c9fd52efd5e4fd7f566fd7fc99fd7f2565e0c966262fd809fd80d5266264,0x46e35fd2dd566fd8115f07cebb5bbf07f0750fd812151fd81305c1fd814b051fd704056651565651565fd2dd1bc515fd8156bef07cef07cef07cef07cef07f07,0x55f07ce5f0766f0756f0755f076fd351fd3b3fd41efd458fd52dfd52f55fd5e5fd62d56656556fd7045fd73a5fd7ccfd7cd566565fd2dd56fd805556565565e0,0x655fd2dd55fd81626121b02e211b0b02611212126626216bc266be21f0422f04f0499f04e21b022616f042c3266c3fd352292fd5302fd5e62e3fd7f8212621fd,0x7059fd7a391b01261e32621b06fd80f26266fd81626626626f312e196b0b02626266fd802266bcf3122d3f3199d3f31d3f31d36f31226e0f3126266d3f79292f,0xd5312fd5e72e3fd7f626262fd7fdfd7069fd7a496fd7f3626969b0662626fd80a6fd80e26266fd81126e0bed36bef316be6beb0e06be6be6bef9ef31d3f31d3f,0x31d3f31d3f31d3f31d3b0f3166f31d3f7afd3b4fd41ffd459fd532fd56efd5e8fd62eb066b0fd707fd73bfd7a5fd7ceb066b0b06fd8066b0fd80b2a2a2262212,0xe00212fd8172fd8182e212e0fd81923a2231242e03232e032a223fd81a22fd81bfd81c2e812242212121a1fd2df21211bbae1fd2dfafd2dfa1122fd2df11fd2d,0xf221121e0a21211fd5342121221212e21a211021e00fd81d21e0fd81efd81f212121212121212121afd73cafd7cf122112121fd82012211221221221272a2212,0x202e06212fd821202e202e0fd822a22323a242e012a232fd5ec2e63232e2a22422002bb2b70e02b7200b77b770e11b722b714b722042001121002a0020e02021,0x26202120212120e0202a002020226202e20e1122142024fd8231221422422022fd8243e2fd8173fd821332362363e0036fd801335fd214336fd8253e62fd5ec2,0x3e113e15332e11221422466fd2e03fd2e03e7fd2e03bb3fd2e03bb5fd2e036fd2e036fd2e035fd21433fd3b5fc93355330515031566565563a33a33a3d231303,0x6fd80135fd82635fd21436fd8273663563653535315636513651315655fd21455fd8283e10fd818303e1fd214200323636330e036fd8293e62fd82a213e56332,0x21221422422660e13e10e0bb0b20e3bdb236b230b20e810e010ea10d20a0e3a0363bd0e2fd82b0e11060e010e01010e160e9fd82c263a263a262fd819262fd82,0x236a263fd825263fd829266266bca223e66a22634622a432a232fd5ed2e63e26266a642a24632264224226226fd2e1afd2e1ae2fd2e1afd2e1ab0fd2e166fd2e,0x1a6beac9fd2e16afd3b6fd421afd536fd56ffd5eefd630b066b06c9c96afd73eafd7d0a66b06f19bca6d6b066b06c9c96e0f9e66befd0baab0fd7f13a3e0a311,0xa1e033fd8263a331a19a1a31aa1e19661b01311b011b0a113e69a11a3319131fd5ef1e23e21a19a3119466b0463c44c43a464fd820464fd82336a463fd827463,0xfd82b4664634b1a4e1b16a4b143446464a443e66a446334a434fd5f04e23e26466a6344626261b021266be26b3c32c3b3fd2e22621212fd8241e0266fd828266,0xfd82c26626121b02e211b0b026112121266fd2e222b3e2fd2e2b3fd2e2b31b02261b32fd4222fd5382fd5f122b02262b3fd73fb3fd7d111261b0112621b01fd2,0xe3221e0fd2e321211bbfd2e37fd2e37fd2e37fd2e371122fd2e311fd2e3221121e0211fd42321211fd5f32212e012e110211f0c2110211fd82d2121212121212,0x12121fd708fd740fd7a6fd7d2122112121fd82e12fd82f21e0221221221101e20101e1b77b770e11e1b711b71e501e001e001e001ef4001e201e80e11e6fd830,0x1ebf0b11f0be455f0be15bb5f0bf0bbb1b0e0f0b1b0f0b11b0b0fd3551fca1fd53afd53b15fd5f41fd8310fd832fd833115011fd834fd8351e5fd70a5fd7415f,0xd7d3fd7d4fd70a0565c1fd836f061b0b01b01b01b0fd8371e25511511511565011561e15611b011b00110e1bb0b2003e10e1b201b23b2b210b2110e111001101,0x1001001e60e0f9a0e0c11e200600101b0001e10e1fd7420e01b03101010fd838110e0101011011011b0fd2e411f08fd2e4f08fd2e4f086be11b06fd2e4f08fd,0x2e4f081b066fd2e41f7b1fd4251e2fd53c1fd5f51e261b016befd70bfd744fd7a7fd7d516616161e0bc1b0116fd83961b0169b0cccc1bc9b06be1b0ac41c4b0f,0xd2e51b01fd82e1b01fd8309661b0b0fd8371b0b0fd8381aa9fd2e5a9fd2e5fd2e5911fd83a1e09fd83b9fd83c16fd83db0fd83e9b01b0fd2e511aa99afd2e5af,0xd2e5a1b066fd2e51a191fd53d1fd5f61e2afd70c9a9fd7d61a966a616fd83f61b01b0f081b0fd2e611fd82f1b016e01051505b0fd840161b011b06fd839fd2e6,0x11f08fd2e6f08fd2e6f08fd2e655f08fd2e6fd2e655fd2e6f086fd2e611b06fd3571f131fd53efd53f15fd5f71fd841fd842151fd8431e1fd70d55fd7d7fd844,0xa55afd84561b016fd83f1e0511551154beb14b1fd2e746be164fd8464befd8461e04b1fd8474beb114fd8484be1fd2e7fd2e711fd2e7b1b1fd2e71c41fd2e7b1,0xc4b1e1fd2e7b1fd2e7b11fd2e744fd2e71166b11fd3baf85fcb1fd5451fd5fb1e2b1a1bcb1cc1afd849fd84a1fd571fd84bfd84c1fd6321b016161b0b1fd746b,0x1fd7d8144114414beb14b1fd2e84befd846464fd84646be0e04b14044fd84d4be40fd2e84c44fd2e80c40fd2e844fd2e80b1e10b1fd2e80fd2e8fd2e844fd2e8,0xb14660a4cc0bc4a0fd5444fd84e0fd5fa4fd84f4b046464b004fd3bb0fcc40404e20fd747b10b144fd83a044fd850b1beb1e0f9f6b1fd8476beb1b1d1d166be6,0x6b1fd851b1befd8516b1fd8526beb1f9fb1f9fb1e2f9ff9fb1f9ff9fb1b1f9fb1c4b1f9fb1c4f9ff9fb16f9fb1b1fd3bcf86b1fd546fd547fd570fd5fcfd5fdf,0xd633fd853fd854b1fd571b1fd5fafd855fd856fd64b66fd6cfb1fd748fd749b1fd7d9fd7dab1ab1bcb1ab1ccb16b1fd83b6e0fd85766fd858fd859b0b16e0b1b,0xb1be33b1fd2ea0b160b1befd8510e16b1fd85166be6b1fd85a6beb103fd2ea00fd2ea3c43fd2ea0c43e10fd2ea33fd2ea0fd2eafd2ea36fd2ea30fd5440fd85,0xb0fd85c0fd6320fd3bd030fd54800fd5fe0060fd6d00a3cc0bc3a0660b06fd85d6fd85e06fd85ffd860b0fd86103fd74a30fd7db363fd83c060fd86246b1f014,0x6b1f26464fd848464fd84db16f1946b1fd85246b1fd85a466466be46466f2644b1e2f26b1f26b16f26446b1b1f264c446b1c4b14fd42b4fd5494fd5ff4e0644f,0xd6d14fd86346464fd864b1fd74bb1fd7dcb14646fd83db1a4646b1cc64466fd86546466fd866466f26f01f26f01f26f01f26f01f26f01f26f01b0f2666f26f01,0xf26f2666f26f01fd358fd3befd42cfd45afd54afd573fd600fd634b06fd67b6b0fd6d2fd86766fd868fd70efd74cfd7a8fd7ddb06fd8026b0fd83eb06bc6f9ec,0xcb066b0fd86966fd86a6bebe46b14b1fd2ec4114466f9e1e04b14b11646466fd2ec11b11b04c4461c4b1e1fd2ecb1fd2ecb11b044611b016161b0b11fd42d1fd,0x54b1fd6011e0611b01a461bc461b0461b046166b1fd74db1fd7de14641b014416fd2ed33fd2edfd2ed01101e16b0fd86bb0fd86c66b0be1b00fd8576016b06b0,0x101103e11b03c43fd2ed1c403301b036fd2ed101011b01fd86d1fd86e1b00101e3a3fd86f3a1b0033016310661b0b06fd8706061b046c446fd2ee4e166b04646,0x4646466fd806446464646fd2ee44c4fd2eec4fd2eec4fd2eec4fd2eec46fd2ee446c46fd2ee4c446c4c4f584fcd4fd54cfd54d4fd602fd6034e0644fd6d34fd8,0x716fd87246464fd8736fd874fd70ffd74efd7a9fd7df64646fd83f6a6fd87546466fd8766fd8776fd870646e1b0646646464646463c44c43fd2ef464fd878464,0xfd879463fd87a463a06b046646346fd2ef4e10e0464044646404403e103306fd2ef446304040fd54e40fd6044e20330344606466fd217616b0b0fd87bfd87c1b,0x6b06be1b0b0c41c4b0d61b01fd87d1b01fd87e1ab0fd87f1b0b0a6e01b0b06d6d66d6d6611fd8501e06fd8586fd8621f006b06f00b0fd80b1d611d6e61b066d,0x61fd35a1fd42f1fd54f1fd6051e0fd67c11b0fd710fd74ffd7aafd7e016fd80361b01b06e0fd2176121210fd2f07fd2f070e1102121101122fd2f011fd2f0221,0xe002121102121211212e012e10e110212110122112121fd86d1021211012021e02212121212121212121221221101e001e301e001e001e001ef500b77b770e11,0xe1b711b71e201e201eb0e11e6fd86e1ed01103e103303fd2f13bb3fd2f13bb1b03b0fd2f119fd2f111b03010101010011001e70033001e2931131b019fd86f00,0x3d2003c11b0fd88001b0011011963611361b01bc119fd8816be11b011b03a3bb3bb3a001e1001e0003d23c10011a63611361a1bc11b1a6be01103e103301a3aa,0x1b1a11a301010101e600330011a31131a1b1a1b001011011b011b06be161b01e161b06be10101e0bc1b010110fd2f2b2fd2f2b20b2b201b066fd2f2101010101,0xe20fd751fd7ab0166116fd88201b001103e110e0b210e1b2b235b230b2110e0101e00110010100101fd8831e20fd880010e2353fd88401010fd8700e2dcdc101,0x1100fd8821e00110011002200220f6f2f6f22742e0020220f1022112e162e0b02212e0b02e06020220fd556220fd60a2e162e0fd1a022622022fd8852e2fd84,0x1fd88622fd8872402e012e4fd8882e1002bb2b70e12b72b700b77b770e11b722b714b7220420e12fd889002a0020112121206cb2020120201bc21200be002fd3,0xeb002fd45c0020e020202062020b9cb20202020e2122142024fd8711221422422022fd88a0220f6ffd1cdf6ffd1cd05505f6f22656f6f26266b74622c9402020,0xfd55620b92e0622fd1a02fd8856df22c9226055052625fd8426fd88b26266fd88c42c924600b9205b95b9b9422420026262266fd88d262020260b7b70f6fb7f6,0xfb70b7f6f0b9f6f66f6fb96f6f00f6f60fd88e0fd88f0e26cb0b9cb00fd2f400fd8900fd752fd7ac0b966b960fd2f406fd872060b90e1b90fd2f40b9fd8912bb,0x2df2e0fd8922fd893225b0220f1022b02e002e002e1df22da12df22da42fd35d2fd43222fd550fd557225fd60b2e162e0fd6d422fd8852212262e21fd89422fd,0x8952412e012e4fd8962e211bb211df211211fd897211a21e0b0b021e0021212121212121211df21211dadfdadfda0dadf01122df11df221e0fd35e211fd43321,0xe0fd551fd55821e0fd6062121212121212121210fd753fd7ad0122112121fd873122112212212212da2df2fd8982fd89925fd89a2fd550fd5572fd6d422622fd,0x8856cb2e1dfdadfdadf55da1df22616df26266da4622c94fd71155fd7e212621fd8436fd89b26266fd89c42c92461fd8831261e2422426626262266fd89d2621,0x21261da1df1fd89e1fd89f1fd6a2fd6ab1fd551fd5581e5dfdadfdadfdadfda1df66df16df11df6fd712fd754fd7aefd7e3166161fd2f516fd8741661611611f,0xd2f511fd8a0fd2f6bbfd2f6bbfd2f6e06fd2f63636c90202fd559fd60c6fd6d5fd8866fd88b66fd8946fd89b22051016262fd8441b0fd8a16f064c92b0264655,0x6262fd844626326fd8a14c96463b63b6e0336e1fd8a26b6b66a3a33a3bb3a3bb3a33a3e2b6a36a3b1a3b6a330a1a0313aa33fd55afd574fd607fd60d3b666b66,0xb6b66366303b03130316a6fd2aa30b6a136b6a1bc31b1a6be33fd7553a336a636b6a36b6a3b1a6fd875363b63b636b6b6fd2f7b6b6fd8a3f06bbbbf060220220,0x510fd8451b026201fd8a16a4224f06e06f0666f056c9fd55bfd60e6fd6d6fd8876fd88c66fd8956fd89c556262fd845fd8a19266264c9646fd8846e0bd6e4fd8,0xa496699f06f05bb9bbf06f0690fd8a5191fd8a6096690fd836b091fd7150916690bd196919196f06f05f06f05f06f0699f06f05f06f05f06f05bdf0666f06bd9,0xf06bdbdf069fd35f99fd45dfd552fd575fd608fd635bd66bd9bdbd9fd7159fd756fd7affd7b09bd96e09969fd2f899fd8766fd877bd66bd9bdbd996fd2f869fd,0x8a720020b222020220fd8a820e2206bc202e0002203e10e16b222634622040202002002202e062e10e1322642024600642242e26121b02e21b02612112112662,0x6212621f2022c3f20c3f20c3f20c35c31b02c3261c36f202c326c3c3fd3602fd4342fd553fd55c25fd60f22b026262b02fd88a6fd8912126216fd8a0fd71655f,0xd7e41b026261b06fd8a326266fd8a71b01261b01b01e0266]) c l7 n7
  have l8_6:=lSF2 rd8_6 1420 rx7 (dH rP 1264 77 [0x6f20c3c3b0f206b06b06b0fd8a96fd806b06b0b06b0b066bc66b0f20c3f20c3f20c3f20c3f20c3f20c3f20f20c36f20c3fd361fd3edf87fd45efd554fd55dfd5,0x76fd609fd610fd636fd888fd88d66fd896fd89dfd717fd757fd7b1fd7e5fd8a266fd8a4b0e0122110212110fd2fab2fd2fab20e11122fd2fa11fd2fa221121e0,0x21211021121221212e210211021e00b021e002121212121212121210e1122112121fd87812021e0221221221002bb2b70e0220b77b770e11b722b714b7220420,0xe12fd8aa002a1121002021262021202121200202002020226202e20e1122142024fd8791221422422022fd8ab03030e1200200303a0e05fd8a80e13e40020200,0x220022030e01122142240e050503f9a03e2f9a3bb3f9a3bb03305f9a36f9a39f9a00f9a30903005100310e26050e6330039636530fd2fb09fd87a003d23c1013,0x15636513601015605fd8a805dc0e150fd2fb05fd8ac03030e23f9a200320e250e13e400202002210e01221402023460022030e050503a03a3bb3a3bb3e103305,0xa36a3b1a00a300a100310a030fd55e00fd611006050e513d23c10031563651360a1bc015a6be00330036636530a0b1a05050e150fd2fc05fd8ad2621212626b8,0xc32c3b8fd2fd2621212fd8ab265fd8ac265fd8ad1e0266f2026121b02e21b026121121120e0220fd2fdb8fd2fdb80b8b801b0226102020fd55f20fd6122e2055,0x1221e0261b011fd2fe221e0fd2fe21211bbfd2fe7fd2fe707fd2fe01122fd2fe11fd2fe221121e0211fd43721211fd6132212e012e11a211fd8ae2110211f3c,0x2121212121212121210fd759fd7b20122112121fd87d12211221221221101e20101e1b77b770e11e1b711b71e501e001e001e001e9b01e901e201ea0e11e6fd8,0x7e1edf2411f24e099f24e19bb9f24f24bbf24e11b0e0f2419f2411b09fd36311911fd8af0119011fd5601fd6141e9fd7199fd75afd7b3fd7b49119b01191b019,0xfd87ffd719096fd814f07901196b0611961b01bc119fd8b06be1b0b01911911b011b0a1133a3bb3a3bb3a33a3e21a3aa1b1a11a33011a011311a1131fd6151e9,0x303fd214363011aa6361a1b0361a1bc11b1a6be33fd75b3a311aa31a131a1b1a1b031311b011b011b0f6711f67e66f6711b061b066f671fd3641fd4381fd5611,0xfd6161e6fd71afd75dfd7b5fd7e661b016be166161161661e0bc1b011b0b0f1ef681f1e1b01e1f1e1b0f1efd80b1f1e1f1e11b0b01b0f681e2b01b0e0f20f681,0x1f68e6f7c1fd4391fd5621fd6171fd71bfd75ffd7b6fd7e7fd2ff11f03fd2fff03fd2fff03b0fd2ff11b0f03fd2fff03fd2fff031b0f03b0fd2ff1fd3671fd43,0xa1e2fd5641fd6181e2b0beb0fd71dfd76cfd7b8fd7e81b0e11b01b01e0bc1b011b0fd8a9b01b0]) c l7 n7
  have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa (LNa l8_3 l8_4) (LNa l8_5 l8_6)))
  have n8:399=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 399 rx8 (dH rP 2784 72 [0xf0eb7c1b7f0e0c10f0eb7b7f0e0af0eb7af0eb70b7f0e0f0ef0eb7f0ef0eb7b7f0e00fd258b70f16f69af28cc0f290fd3280f530fa70b0fd32bf2a0cbf3fb00,0xbe0fd258bccc0bc0fd32ebef40fa8fa9f540f16af280e2f330f740e2fa5a0afd336af75a0fd2580fd258f760f410f340e1fd2580fd2580fd258f35f321d51d5d,0x5f32d5f32d5f32f321c11f32d5c1f32d5f32d51f32d5f32f321f32f3211f32d5fa8fa9f54f11fd33d1f0d1ccf0df57fd3401fd3411f421e5f11f69fd33df17f2,0xbf55f561f43faa1fd3021fd3021fd302fa6fd34af77fd34cfd34d1f78fd34ffd350fd351fd3521f791b01f7a1fd3551b01be1bc1bc1be1f7bfd3571fd30211fd,0x30211fd30211fd3580fa0b7c10c1b7fa00f16fd258f11fd33df320f580fd35a0fd35b0fd35c0b0fd35dfd35e0cbfd35fb00be0bc0bc0be0b7fd249b70fd249fa,0xfa0b7fa0fa0b70b7fa00fa0fa0b7fa0fa0b7b7fa000f69b70f16f11fd33dcde00fd3600e0fd3610fd3620fd3630e2fd364f7c0fd366fd367f44fd369f690f69,0xf69fac0fd36b0fd36c0e1f690f690f69fad1fd304ac11c1afd3041f0df32af28fd2581faefd36ffd3701fd371fd372fd3731b01fd3741faf1b01be1ccbccc1b,0xc1fd376bef7dfd304fd30411fd304ae2fd304afd304a1fd304afd304fd3041ccfd30411ccaaf281f0dcde0fd3781fb01e6af45afb11f7ea1a1cc1ccfd37d1f7f,0xfb21cc11cc11cc11fb30f27c1c1f27f0eb2f27fd381fb40c10f27c1b7f270f27c1f27c10f27c1b2f270f27f27c1f27f27c1b7f2700f27c10f5af6c0f29fd384f,0xd3850f58f80fb50fb6fd2670b0fd389fd38afd38bfb70cbfd38dfd38eb0fd38f0be0fd306bccc0bc0fd390befd3910f57fd3400fd360fd3780fd392fb80f5a0f,0xb60fd394fd3950fd396fd3970e2fd398fd399fd39afd39b0fd39cf81f5bfb9fd3060fd3060fd306fd3a00fd3a1f5c0fd3a3f820e1fd3060fd3060fd306fd3a50,0x110f70fd26af70fd26a0fd26af7000f701c11f700c11f70fd26af70f701f70f7011f70fd26a01010fd392fb80fd3a61fd3a71fd267fd3a71e50fd3a8fd3a900f,0xd3aa1f781fd3710fd3ab1fd3acfd3ad1fd3081fd3081fd308fd3ae0f6cfd3a61fd3af0101101b01fd3b01fd3b11b01be1bc1bc1be11fd30811fd3b20fa1b7c10,0xc1b7fa10f5af270f53fd3b3fd3b40fd35bfd3b5fd3b60fd3a6f700b0fd3b7fd3b80cbfd3b9b00be0bc0bc0be0b7b70fa1b7fa1b70fa1b7fa1fa10fa1fa1b7fa1,0xfa1b7b7fa100f6cb70fd3410fb00f5a0fd3a60fd261fd2610fd3ba0fd3bb0e2fd3bcfd3bdfd3befd3bf0fd3c0fd3c1fd3c2fd3c3f6c0f6c0f6cfd3c40fd3c5fd,0x3c60fd3c7fd3c80e1f6c0f6c0f6cfd3c91fd30ab2c11c1b2fd30a1fd3a7f701faefd3cafd3cb1f79fd3ccfd3cd0fb6f271b01fd3ce1fd3cf1b01be1bc1bc1be0,0xfd30a11fd30a0fd30ab2fd30ab20b2b201fd30ab2fd30afd30a1fd267fd30a11fd267b201f420fd36110fb61fd3a70fd261fd2611fd3d01e0fd3d11e10fbafd3,0xd301fd3d4fd3d51fd2671fd2671fd267fd3d61fd3d701011011fd26711fd3d81b0b7c1b7fd30b1c10110fd30bb7fd30bb70b7fd30b01b0b7b0fd30b1b7fd30b1,0x1b0b71b0cb1b0b0fd3d91b0b0fd3da1b00fd3db1b00fd3dc1b0b01b01b0bccc1bc1b0b0fd3dd01010fd394101fd3d01fbbb01b01b01e10fbcfd3e001b0b01b01,0xb01b0fd3e11b001011011b011b0f5211f0cf52f0cf52f0cf52f0cf52f0c1f5266f521f52f521c11f52f0cc16f5211f526f331fd3621fd3951fd3ba11fbbb01cb,0x1b01b0b01e1fd3e2fd3e3fd3e4fbd1661fd3e6fd3e71f7a1faffd3e8fd3e961fd30d16fd3ea16fd3eb61fd3ecfd3edfd3ee1fd3b01fd3cffd3eff8361161cbcb,0x11fd30d11f841be1bc1bc1be0cb1c10c11fd30e1b0b00cb1f5d0cb1fd3f30cb1fbe0cb1fbf1cbf521cb1bc1bc1be0110fd30eb7fd30eb70b7fd30e01fd30e66f,0xd30e16fd30e11fd30e6010101011b01cb1cbb01e10fc0f460166161fd30f16fd3f81601011011fd30f11f5e1b0f18c11c1b0fd3101b0f521b0b0fd3fa1b0b0fd,0x3fb1b0e0fc1fd3fd1b0e0fd3fefd3ff1b0b01b01b0bccc1bc1b0b0fd400fd31011f18fd310f18fd310f18fd310f18fd310f181b0f18b0fd3101b0fd31011b0f1,0x8f741fd3631fd396fd3971fd3bb1fd3d11b01b01cbb01e1fd401fd402fd403fd4041b0b01b01b01b0fd4051b0fd406b01b0b011b011b011b00b2fa200fa2b2c1,0xb2fa20c1afa2b2afa2b20fa2b2b2fa20fa2fa2b2fa2fa2b2f9bfa200f9bb20f290fd4070fd4080fae0f170a0fd39800fd3bc00fd3e20fd4010e1af36f1b0fd40,0xaf4f0b0fd40bfd40cf5ffd40e0fc2fc3fd411b0fc40be0f9bbccc0bc0f47befd414fd415fc6fc7af360fd40aafc8afd419a0f9b0f9bfd41a0fd41b0fd41c0e1f,0x9b0f9b0f9bfd41df1cd2f1cd2f1cd2f1cd2f1cd2f1cd2f1cf1cd2c1f1cf1cd2c1f1cf1cd2f1cf1cd2f1cf1cd2d7f1cd2fa5f2bfd364f45fd399fd3a8fd3bdfba,0xfd41efd41ffc9f78fd421fd35bfd422fd423fbcfd3e3fc0fd402fa3d7d7fa3fd415fc6fc7fcafd425f13f85f13f4ff85fcbfccf86fd42bfa3d7fa3d7fa3fd42c,0xfcaf1bfd425fd42dfcdfd42ffd430fa3d7d7fa3fd431b0fd432fd433fd434f87fd436b0fa3bed7bcd7bcfa3befa3d7fa3d7fa3fd437af71c1e1af71af53fd438,0xfd439fd43afd43bafd371fd43cfd43dfd43efd43faf36f9bfcafd425f1cab0fd440fd441afd442fd443b0abed1f1bbcccabcf1bfd444befcef71c1f71c1ac1ac,0x1f71f71c1f71f71c1f71f71c1f71f71c1f1bf71c1d1f1bc1af55f7cafd39afd39bfd3a9fd3befd3bffd3d3fd3e0fd3e4f46fd403f1bd1d1f1baf36fcafd425d9,0xe0afd446afd447ad1f1baf1bfd448fd449fd44afd44bfd44cf1bd1d1f1bf1bd1f1bd1f1bfd44d0fa4b2c10c1b2fa40f580fd44e0f790fd44ff13f85f1c0fd40a,0xf9b0b0fd450fd4510fd452fd453b00be0bc0bc0be0b2fa40fa4fa4b2fa4fa4b20b2b20fa4fa4b2fa4fa4b2f4ffa400f4fb20f560fb10e2fbd0fd4040e2fd40af,0x13f85d9e0fcffd455fd456fd457f4f0f4f0f4ffd4580fd4590fd45a0e1f4f0f4f0f4ffd45bfd31611a1b0ac1afd3161c1ae1fd316afd316a1b0ab0fd3161b0fd,0x31611b0a1b01fd45c1fd45d1b0a1fd3661fd39c1fd3c01e6ab0f9e1b0b0fd45e1b0b0fd45f1b0b01b01b0bccc1bc1b0b0fd460afcbafcfb0fd461b0ab01b0a1b,0x1b0fd4621b0b01b011b011b011b0f3df04f3df04f3df04f3df04f3df04f3df04b0f3d66f3db0f3df3d6c16f3df04c16f3db0b0f3d6fd336f43fd367f7ef81fd,0x3acfd3c1fd3d4b066b0fd463fd4646f7a6cbfd465fd4666b0b06fc8fccfd446fd455b0fd461b06fd467b0e26b0fd318b06fd468b06fd4696b0fd46afd46bfd46,0xc6fd4336fd452fd46dfd46e6b0b066f9efd46766fd31866fd46f6be6fd318bccc6bc6fd470befd4716fd319ac16c1afd3196cbfd472fd4736faffd474fd475ab,0xb06fc2fd476fd4776fd442fd478fd4796fd467f3d6be6f9ebccc6bc6fd47abefd47bfd319afd319ae2fd319afd319ab0fd31966fd319a6fd319af19f9e6afaa,0xf44af5bfd3adfd3c2fd3d5b066b06f19f196af86afd456ab06fd467b0fd47cb06f19f9ea6fd47db066b06f19f196e0f9e66fd47e1b0b0c11c1b0fd31a1b01fd4,0x7f1b01fd480b0b0f3d1b0b0fd4811b0b0fd4821b0b01b01b0bccc1bc1b0b0f60fd31a11f0bfd31af0bfd31af0bfd31af0bfd31af0b1b0e0fd31a1b0fd31a11b0,0xb0f751fd3691fb91fd3c31e6fd419fd42bfd447fd4571b0e1fd47cb0b01b01b0f611b0f89b01b0b011b011b011b0bef72d6d6f72f72befd486bef8acce0befd4,0x88befd489befd48afd48bbefd471fd48cf72d6f72d6f72d6f72d6f72d6f72d6f72f72d6f72f72d6f76fa6facfd37dfd3a0fd3aefd3c4fd3d6fd3e1fd3eafd3f8,0xfd405fd41afd42cfd448fd458fd462fd468fd47df61fd48dfd48efd48ffd4900110fd31cb2fd31cb21b0b2c1b2fd31c1c10b2b201b0b2b0fd31c1b0fd31c11b0,0xb201011b01fd4911fd4921b00101e7b0b0fd493b0fd4941b00fd42dfd44901b0b01b01b01b0fd48d0b0fd31d1b0b01b01b0bccc1bc1b0b0fd495b0fd496b00b0,0x1b0011011b011b0f3ef8ff3ef8ff3ef8ff3ef8ff3ef8ff3ef8fb0f3e66f3eb0f3ef3e6c16f3ef8fc16f3eb0b0f3e6f41f7bfd36bf7ffd3a1f5cfd3affd3c5fd3,0xc6fd3d7b06fd3eb6b0fd406fd497fd498fd499fd49a6fd3b06cbfd49bfd49cfd49dfd49e6b0b06fd41bfcdfd44afd459b06fd4696b0f89fd49ffd4a06fd4336f,0xd442fd4a1fd4a26b0fd31fb06fd48eb0fd496b06f62b0e26b0b066fd31df626fd31f6fd31f66fd4a4fd31ffd4a56be6bc6bc6be0fd320b2c10c1b2fd3200cb0f,0xd4a60fd3cf0fd4a70fc2fd4a8fd4a90fd452fd4aafd4ab0b0b06f62f3e0be0bc0bc0be0b2fd3200fd320b2fd320b20b2b20b0fd32066fd320b26fd32000fd31d,0x60fd3570fb20fd3a300fd3c70060b00e2fd42ffd44b0b066b060fd31d06fd48f0b06f62b0dcb00e160fd31d06f8b1b0b0c11c1b0fd3211b01fd4ad1b01fd4ae1,0xb0b0fd4af1b0b0fd4b0b0b0f3e1b0b01b01b0bccc1bc1b0b0fd4b1fd32111d6fd321d6fd321d6fd321d6fd321d61b0e0fd3211b0fd32111b0b0f341fd36c1f82,0x1fd3c81e0fd3ec11b01e1fd41cfd430fd44cfd45a1b0fd46ab01b0b01b01b0fd4901b0e1dcb0b011b01b01b011b0b0fd4b2befd322b0f04b0fd322beb0beb0be,0xb0fd4b3befd471b0beb0beb0b0ccccfd322f04fd322f04fd322f04fd322f04fd322f04fd322f04b0fd322f04fd322fd322b0f35fd358fadfb3fd3a5fd3b2fd3c,0x9fd3d8b0f84f5eb0fd41dfd437fd44dfd45bb0fd46ffd47eb0b0fd4a4fd4a5f8bb0fd4b2]) c l8 n8
  have n9:26=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 26 rx9 (dH rP 68 96 [0xf73f0ef73f0ef73f0ef73f0ef73f0ef73f0ef73f73f0ef73f73f0ef73f73ccccf73f0ef16f28f29fd328f53fa7fd32bf2af3ffd32ef40fa8fd324ccccfd324fa,0x9f54f33f74fa5fd336f75f76fd324ccfd324ccfd324f41f34f35f11fd33dfd324ccccfd324fd324ccfd324ccfd324f0d]) c l9 n9
  exact lSr2 rB l10

def T_raw:=16188437396929961984
def wit:Circuit:=⟨[⟨.or,[3,4]⟩,⟨.and,[2,6]⟩,⟨.and,[1,3]⟩,⟨.not,[8]⟩,⟨.or,[0,8]⟩,⟨.or,[2,4]⟩,⟨.not,[11]⟩,⟨.and,[12,5]⟩,⟨.and,[1,6]⟩,⟨.or,[13,14]⟩,⟨.and,[9,15]⟩,⟨.or,[16,7]⟩,⟨.and,[17,10]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=33) (p1:=49) (p2:=51) (p3:=59) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_127198__k13
theorem PEqualNP.Outside.V_meta_127198__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16188437396929961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16188437396929961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127198__k13.upper, PEqualNP.Outside.V_meta_127198__k13.lower⟩
