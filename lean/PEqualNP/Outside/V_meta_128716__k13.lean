import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128716__k13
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


def WD:=[[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000,0xffffffffffff0000,0x5050505050505050,0xffff00000000,0xfafafafafafafafa,0xc0c0c0c0c0c0c0c,0xfa00fa00fa00fa,0xaa00aa00aa00aa,0xffaaffaaffaaffaa,0x8888888888888888,0xa0a0a0a0a0a0a0a0],[0xf000f000f000f0,0xcccc0000cccc,0xfff0fff0fff0fff0,0xf0f00000f0f0000,0xffffccccffffcccc,0xcc00cc00cc00cc,0xaaaa0000aaaa0000,0xa0a0a0a0a0a0a0a,0xfffff0f0fffff0f0,0xcc0ccc0ccc0ccc0c,0xafafafafafaf0000,0xc0c0c0c0c0c0c0c0,0xffffff00ffffff00,0xffccffccffccffcc,0xcccc0000cccc0000,0xf3f30000f3f30000],[0x5500550055005500,0xff0cff0cff0cff0c,0xaaaa0000aaaa,0xf0f00000f0f00000,0xc0ccccc0c0ccccc,0x3300330033003300,0xff000000ff0000,0xaa00aa00aa00aa00,0xf0f0fafaf0f0fafa,0xfcfcfcfcfcfcfcfc,0xf8f8f8f8f8f8f8f8,0x3030303030303030,0xeeeeeeeeeeeeeeee,0xcc44cc44cc44cc44,0xff88ff88ff88ff88,0xf800f800f800f8],[0xfafaf0f0fafaf0f0,0xcc00cc00cc00cc00,0xa2a2a2a2a2a2a2a2,0xc0c0ccccc0c0cccc,0xa0a0aaaaa0a0aaaa,0xf000f000f000f000,0x4c4c4c4c4c4c4c4c,0xff0fff00ff0fff00,0x2222222222222222,0xf000f000f000f00,0xffff0c0cffff0c0c,0xff00cc00ff00cc,0xffaaff00ffaaff00,0x5555000055550000,0xfafa0000fafa,0x5050ffff50505050],[0xf0faf0faf0faf0fa,0x3333000033330000,0x808080808080808,0xfafa0000fafa0000,0xf0f0fcfcf0f0fcfc,0x3322332233223322,0x5f5f50505f5f5050,0xf0c0f0c0f0c0f0c,0x50f050f050f050f0,0xffffaaaaffffaaaa,0xfc00fc00fc00fc,0xafafafaf00000000,0xffa0ffa0ffa0ffa0,0x88008800880088,0xf050f050f050f050,0x5550555055505550],[0xafaf0000afaf0000,0xffffffffaaaa0000,0xffffffff50505050,0xc8c8c8c8c8c8c8c8,0xffffafafffff0000,0x5050f0f05050f0f0,0xcc88cc88cc88cc88,0x5544554455445544,0x44cc44cc44cc44cc,0xc000c000c000c,0xf0a0f0a0f0a0f0a,0xa000a000a000a,0x8c8c8c8c8c8c8c8c,0xaaa0aaa0aaa0aaa,0x4444cccc4444cccc,0xffffcc0cffffcc0c],[0xffaa0000ffaa0000,0x5555ffff00000000,0x3232323232323232,0xf0a0f0a0f0a0f0a0,0xf0f05050f0f05050,0xffffffff0f0f0000,0xf0f0ffff00000000,0x5454545454545454,0x7070707070707070,0xf000fa00f000fa,0xf0f0c0c0f0f0c0c,0x3f3f00003f3f0000,0xf0f00000f0f0,0x30f030f030f030f0,0xffff5050ffff5050,0xaaaaa0a0aaaaa0a0],[0xfa000000fa0000,0x33bb000033bb0000,0xaeaeaeaeaeaeaeae,0xccc0ccc0ccc0ccc,0x3330333033303330,0xffaa0000ffaa,0xff0f0000ff0f0000,0xf3f3f0f0f3f3f0f0,0xc0c00000c0c0000,0x5c5c5c5c5c5c5c5c,0xff00ffaaff00ffaa,0x4444444444444444,0x22aa22aa22aa22aa,0xa0aaaaa0a0aaaaa,0xfa000000fa,0xf0f0f000f0f0f00],[0xff50ff50ff50ff50,0xfa00fa00fa00fa00,0xffffcc04ffffcc04,0xfcfc0000fcfc,0x33f3000033f30000,0x5f5f00005f5f0000,0xaaaa2222aaaa2222,0xafafaaaaafafaaaa,0xdcdcdcdcdcdcdcdc,0xeecceecceecceecc,0xaafaaafaaafaaafa,0x22a222a222a222a2,0xffa2ffa2ffa2ffa2,0x5858585858585858,0xd8d8d8d8d8d8d8d8,0xffcc0000ffcc],[0xffa0ffaaffa0ffaa,0xfa00f000fa00f0,0xccfcccfcccfcccfc,0xffc0ffc0ffc0ffc0,0x8808880888088808,0xffffcc44ffffcc44,0xe0e0e0e0e0e0e0e0,0xf0f0f000f0f0f000,0xd800d800d800d8,0xcc04cc04cc04cc04,0xf0f0f0faf0f0f0fa,0xaa000000aa0000,0xecececececececec,0x55aa55aa55aa55aa,0xffff3030ffff3030,0xff0aff0aff0aff0a],[0xbabababababababa,0xffffa0a0ffffa0a0,0xcc44ffffcc44cc44,0x5a5a5a5a5a5a5a5a,0xf0f0fffff0f00000,0xff08ff08ff08ff08,0xfafa5050fafa5050,0x2222aaaa2222aaaa,0xff00f000ff00f0,0xaaaaaa00aaaaaa00,0xfcfcf0f0fcfcf0f0,0xeeaaeeaaeeaaeeaa,0xa0f0a0f0a0f0a0f0,0xc0f0c0f0c0f0c0f0,0x8a8a8a8a8a8a8a8a,0xaaa0aaa0aaa0aaa0],[0xccc0ccc0ccc0ccc0,0xfcfc0000fcfc0000,0xffcc0000ffcc0000,0xfff0ff00fff0ff00,0x7777000077770000,0xf5f5f0f0f5f5f0f0,0xfcfcccccfcfccccc,0x88cc88cc88cc88cc,0xf5f0f5f0f5f0f5f0,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xaa0aaa0aaa0aaa0a,0x8080808080808080,0xf0f0ccccf0f0cccc,0xcccccc04cccccc04,0xdc00dc00dc00dc],[0xffff00005050,0xfff3ff00fff3ff00,0xa0a0f0f0a0a0f0f0,0xffffc0c0ffffc0c0,0xfafaaaaafafaaaaa,0x8888000088880000,0x5555505055555050,0xfcf0fcf0fcf0fcf0,0x2a2a2a2a2a2a2a2a,0xe0e0e0e0e0e0e0e,0x5f005f005f005f00,0xf0c0f0c0f0c0f0c0,0xc4c4c4c4c4c4c4c4,0xccccccfeccccccfe,0x5d5d0c0c5d5d0c0c,0xffccff00ffccff00],[0x5050fafa5050fafa,0xc800c800c800c8,0xffffffff00ff0000,0xff00ffff00000000,730144440490,0xf0a0ffaaf0a0ffaa,0xaafa00f0aafa00f0,0x4400440044004400,0x32003200320032,0xaa88aa88aa88aa88,0xddccddccddccddcc,0xff4cff4cff4cff4c,0xfffafffafffafffa,0xd858d858d858d858,0xf0ccfc00f0ccfc,0xff000c00ff000c],[0xfcf4fcf4fcf4fcf4,0x33fb000033fb0000,0x808aaaa0808aaaa,0x5555cccc5555cccc,0xff00ffccff00ffcc,0xf2f2fafaf2f2fafa,0x3c3c3c3c3c3c3c3c,0xff0c0000ff0c0000,0xaf00af00af00af00,0x88aa88aa88aa88aa,0xc8c0c8c0c8c0c8c,0xfaf0faf0faf0faf0,0xcccccc00cccccc00,0xf0f0a0a0f0f0a0a,0xff05cc04ff05cc04,0x5a5a50505a5a5050],[0xff050000ff050000,0x5050dcdc5050dcdc,0xcccccc44cccccc44,0xf000fc00f000fc,0x33bb33bb33bb0000,0xc8c8c0c0c8c8c0c0,0x4c4c44444c4c4444,0xfaf0fafafaf0fafa,0xffff4c4cffff4c4c,0xfafac8c8fafac8c8,0xff0aff00ff0aff00,0xff0cff00ff0cff00,0xf3f3c0c0f3f3c0c0,0xf0fffff0f0f0000,0xf3a2f3a2f3a2f3a2,0xfffafff0fffafff0],[0x5555ffff55550000,0xff55ff00ff55ff00,0xa0a00000a0a0000,0xf0000000f0000,0xccccc0c0ccccc0c0,0xeaeaeaeaeaeaeaea,0x4c0c4c0c4c0c4c0c,0xb0b0b0b0b0b0b0b0,0xafaaafaaafaaafaa,0xd0d0d0d0d0d0d0d0,0xaaffa0f0aaffa0f0,0xcfcccfcccfcccfcc,0x50fa50fa50fa50fa,0xbbaabbaabbaabbaa,0xa000a000a000a0,0x33cc33cc33cc33cc],[0xff00ff00ff00ff0,0x7700770077007700,0xa000a000a000a000,0xff000000ff00,0xaeae0c0caeae0c0c,0x5d5d00005d5d0000,0xff07cc04ff07cc04,0xf8f80000f8f80000,0xf8f80000f8f8,0xfa00c800fa00c8,0x808fafa0808fafa,0x3333ffff33330000,0xf0fa0000f0fa0000,0xf0fa0000f0fa,0x8c8c00008c8c0000,0x4040cccc4040cccc],[0xdc5cdc5cdc5cdc5c,0xf3f3ccccf3f3cccc,0xfffffffff3f30000,0x808888808088888,0x88f888f888f888f8,0xc8c8fafac8c8fafa,0x5f4c5f4c5f4c5f4c,0x5f5f4c4c5f5f4c4c,0xf3f3f300f3f3f300,0xfac8fac8fac8fac8,0xccfeccfeccfeccfe,0xff0cffccff0cffcc,0xaa00aaaaaa00aaaa,0xffff00faffff00fa,0xaa08aa08aa08aa08,0xaf8caf8caf8caf8c],[0xffaa3322ffaa3322,0x8c8c0c0c8c8c0c0c,0xff00aa00ff00aa,0xcc0ccc04cc0ccc04,0xfafaf2f2fafaf2f2,0xfafafaf0fafafaf0,0xcc00cccccc00cccc,0xcccc4444cccc4444,0xffffffffcccc0000,0x3333ffff00000000,0xff550000ff550000,0xf0f03030f0f03030,0xaaaafafaaaaafafa,0xfffffffff0f00000,0xf0fffff00000000,0x5555550055555500],[0xf4f4f4f4f4f4f4f4,0xf2f2f2f2f2f2f2f2,0xa8a8a8a8a8a8a8a8,0xff8aff8aff8aff8a,0xcceecceecceeccee,0xff30ff30ff30ff30,0xcf00cf00cf00cf00,0xceeeceeeceeeceee,0xee00ee00ee00ee00,0xee00ee00ee00ee,0x2020202020202020,0xcececececececece,0x1100110011001100,0x500050005000500,0xc000c000c000c0,0x300030003000300],[0x55ff000055ff0000,0xf3f3a2a2f3f3a2a2,0xc0c00000c0c,0xf8000000f80000,0xffff4040ffffcccc,0xefefefefefefcccc,0x404040404040cccc,0xf0fff000f0fff00,0xffcdccccffcdcccc,0xc8cccc00c8cccc,0xfff5f0f0fff5f0f0,0xdcdc0000dcdc0000,0xdcdc0000dcdc,0x50fa505050fa5050,0xffafffafffafff00,0xf3f3fffff3f30000],[0xccfcccfeccfcccfe,0xf800f800f800f800,0xf080f080f080f08,0x4c004c004c004c,0xffffffff5f5f5050,0xa0a0afaf00000000,0xa2a2aaaaa2a2aaaa,0xf0c0ffccf0c0ffcc,0xccccc000ccccc,0xffc0ffccffc0ffcc,0xfffaff00fffaff00,0xfafafa00fafafa00,0xffc4ffc4ffc4ffc4,0xcc08cc08cc08cc08,0xccc4ccc4ccc4ccc4,0xffffffffffff5050],[0xafaf00000000,0xfff0fffafff0fffa,0xafaf8c8cafaf8c8c,0x7373505073735050,0xa0a0a8a8a0a0a8a8,0xffffffffcc44cc44,0x33bb33bb00000000,0xc0c8c0c8c0c8c0c8,0xf0faf0f0f0faf0f0,0xc0eac0eac0eac0ea,0xcae0cae0cae0cae,0x5504550455045504,0xff50fff0ff50fff0,0xeaeac0c0eaeac0c0,0x4c4c0c0c4c4c0c0c,0xa200a200a200a2],[0xff0c0000ff0c,0xf3000000f30000,0xc0cffff00000000,0x444c444c444c444c,0xcc0c0000cc0c0000,0xfc00cc00fc00cc,0xffff8888ffff8888,0xff00fff0ff00fff0,0xcfcfcccccfcfcccc,0xffff00aaffff00aa,0x88cccc0088cccc,0xeeeecccceeeecccc,0xffff00f0ffff00f0,0xf0f0a0a0f0f0a0a0,0xddddccccddddcccc,0xfff30000fff30000],[0x5555444455554444,0xf0f0c0c0f0f0c0c0,0xbbbbaaaabbbbaaaa,0xc0c0f0f0c0c0f0f0,0xaaaa0a0aaaaa0a0a,0xa0a0a0aaa0a0a0aa,0xaaeeaaeeaaeeaaee,0x5450545054505450,0x404040404040404,0xc8fac8fac8fac8fa,0x7500750075007500,0x3222322232223222,0xf500f500f500f500,0xcf8acf8acf8acf8a,0x3020302030203020,0x1010101010101010],[0xa0aaa0aaa0aaa0aa,0x30b030b030b030b0,0xd0c0d0c0d0c0d0c,0x3130313031303130,0x50d050d050d050d0,0xa8a0a8a0a8a0a8a,0xb0a0b0a0b0a0b0a,0x5150515051505150,0x44c444c444c444c4,0x2322232223222322,0x4544454445444544,0x70f070f070f070f0,0xf080f080f080f080,0x4ccc4ccc4ccc4ccc,0xaa22aa22aa22aa22,0xf030f030f030f030],[0xf3f0f3f0f3f0f3f0,0x8800880088008800,0x7030703070307030,0x5000500050005000,0x7755000077550000,0x8888aaaa8888aaaa,0x3300000033000000,0x5800fa005800fa,0xffffffffffffcc04,57153129807872,0x5858fafa5858fafa,0xb3b3bbbbb3b30000,0x808f8f80808f8f8,0xfc04fc04fc04fc04,0xc0cfefe0c0cfefe,0xfa0afa00fa0afa00],[0xffffff00ff0000,0x33fb33fb33fb0000,0xcc04ffffcc04cc04,0xffff0032ffff0032,0xffcd0000ffcd0000,0xf0f0ffff50505050,0xafafafaf0f0f0000,0xc08ffaa0c08ffaa,0x505050fa505050fa,0xf7f70404f7f70404,0xf7f7c4c4f7f7c4c4,0xff08ffaaff08ffaa,0xffff0000cc44,0xffff33bbffff0000,0xf0fa5050f0fa5050,0xc0c00000c0ccccc],[0x77f7000077f70000,0xdd5d0000dd5d0000,0x33f3ffff33f30000,0xfff8fff8fff8fff8,0xf0f0f8f8f0f0f8f8,0xf0f07070f0f07070,0x44cccc0044cccc,0xff880000ff880000,0xff880000ff88,0xf0f8f0f8f0f8f0f8,0xf8f8f0f0f8f8f0f0,0xf7f7f0f0f7f7f0f0,0xff77ff00ff77ff00,0x7272727272727272,0xff08ff88ff08ff88,0xb3b30000b3b30000],[0xff5fff00ff5fff00,0x5f5f5f005f5f5f00,0x505a505a505a505a,0x5c5c50505c5c5050,0x5000fa005000fa,0xfa005000fa0050,0xff3fff00ff3fff00,0x3f3f3f003f3f3f00,0xf0cffcc0f0cffcc,0xff00fffaff00fffa,0xfa00fafafa00fafa,0xfffffffffafa0000,0x505ffff00000000,0x8c008c008c008c,0xf4f4fcfcf4f4fcfc,0xf0a0f000f0a0f00],[0xf0f0fffcf0f0fffc,0xf0c0f000f0c0f00,0xf0fcccc0f0fcccc,0xfff0fffcfff0fffc,0xfcf0fcfcfcf0fcfc,0xc0caeae0c0caeae,0xffaaf0a0ffaaf0a0,0xa8a8a0a0a8a8a0a0,0xc4c0c4c0c4c0c4c,0xc040c040c040c04,0xff004400ff0044,0xfc00f000fc00f0,0xcc4ccc44cc4ccc44,0x4040c0c04040c0c,0x5550fff05550fff0,0xaaaaf0f0aaaaf0f0],[0xf0f0aaaaf0f0aaaa,0xff0cff04ff0cff04,0xffc0ffc8ffc0ffc8,0xf0aafa00f0aafa,0x8080c0c08080c0c,0xfff5fff0fff5fff0,0xabababababab0000,0x5454ffff54545454,0xff0c3300ff0c3300,0xffaeffaeffaeffae,0xc0cccc00c0cccc,0xffffff0cffffff0c,0xf200fa00f200fa,0xffaaff22ffaaff22,0xfffa0000fffa0000,0xffa2ff22ffa2ff22],[0x888800008888,0xff88ff00ff88ff00,0x4c4ccccc4c4ccccc,0xfff00000fff00000,0x808cccc0808cccc,0xcc000000cc0000,0xa000aa00a000aa,0xc0c04040c0c0404,0xc0c0c8c8c0c0c8c8,0xc0c8c8c0c0c8c8c,0xc0cfcfc0c0cfcfc,0xaaa2aaa2aaa2aaa2,0xc00cc000c00cc,0xaaffaaaaaaffaaaa,0xf000f0f0f000f0f0,0xaaa0aaaaaaa0aaaa],[0xa2a22222a2a22222,0xffaaffa0ffaaffa0,0xafafafaaafafafaa,0xfffffff0fffffff0,0x4040404040404040,0x44004400440044,0xc0ccc0ccc0ccc0cc,0xeee0eee0eee0eee,0xeee0eee0eee0eee0,0xee0eee0eee0eee0e,0xe0eee0eee0eee0ee,0x5f0a5f0a5f0a5f0a,0xb3a0b3a0b3a0b3a0,0x3200320032003200,0x3b0a3b0a3b0a3b0a,0x7350735073507350],[0xdcfcdcfcdcfcdcfc,0x54fc54fc54fc54fc,0xba30ba30ba30ba30,0xfca8fca8fca8fca8,0x302030203020302,0xfcecfcecfcecfcec,0xfcdcfcdcfcdcfcdc,0xfc54fc54fc54fc54,0x30ba30ba30ba30ba,0xecfcecfcecfcecfc,0xa8fca8fca8fca8fc,0x7530753075307530,0xeeeceeeceeeceeec,0xeeceeeceeeceeece,0xeceeeceeeceeecee,0xff70ff70ff70ff70],[0x8f008f008f008f00,0xff0eff0eff0eff0e,0xf100f100f100f100,0xfef0fef0fef0fef0,0xf0e0f0e0f0e0f0e,0xb300b300b300b300,0xcc80cc80cc80cc80,0xff32ff32ff32ff32,0xcd00cd00cd00cd00,0xfeccfeccfeccfecc,0x3332333233323332,0x55cc55cc55cc55cc,0x55f055f055f055f0,0x33aa33aa33aa33aa,0xfaa0faa0faa0faa,0xff2aff2aff2aff2a],[0xd500d500d500d500,0x2aaa2aaa2aaa2aaa,0xaa80aa80aa80aa80,0xff54ff54ff54ff54,0xab00ab00ab00ab00,0xfeaafeaafeaafeaa,0x5554555455545554,0x33f033f033f033f0,0xfcc0fcc0fcc0fcc,0xfefefefefefefefe,0xffeeffeeffeeffee,0xc000c000c000c000,0x3f003f003f003f00,0xfc00fc00fc00fc00,0xfffcfffcfffcfffc,0x40f040f040f040f0],[0xffffbb00ffffbb00,0x40cc40cc40cc40cc,0xffffaf00ffffaf00,0xffff5500ffff5500,0xe0a0e0a0e0a0e0a0,0xeeaa0000eeaa,0xc888c888c888c888,0xfaaa0000faaa,0xbb00bb00bb00bb00,0x2222000022220000,0xcc00ff00cc00ff00,0xc0c08080c0c0808,0x7755330077553300,0xffffa2a2ffffa2a2,0xaaaa0808aaaa0808,0x5555040455550404],[0xcccc8888cccc8888,0x8888cccc8888cccc,0x2f002f002f002f00,0x20f020f020f020f0,0xa888a888a888a888,0x2200220022002200,0xdd00dd00dd00dd00,0x3000300030003000,0x33ff000033ff0000,0xff000000ff000000,0x3320332033203320,0xc0d0c0d0c0d0c0d0,0x30003000300030,0x58005800580058,0xf3f3afaff3f30000,0xccfc0000ccfc],[0xffffffff5a5a5050,0xa5a5afaf00000000,0x32ccfe0032ccfe,0xffffffff33fb0000,0xcc04ffff00000000,0xff0500faff0500fa,0xff05ffffff050000,0xfaffff00fa0000,0x7373ffff73735050,0x8c8cafaf8c8c0000,0x5c005c005c005c,0xf3f3f3f3f3f3f0f0,0xff23ff23ff23ff00,0xc0c0f0f0c0c0c0c,0xdc00ff00dc00dc,0xf3fbf3fbf3fb0000],[0x55a655a655a655a6,0xf3ff0c00f3ff0c,0xcc0cffffcc0c0000,0x4c4cffff4c4c4444,0x7878787878787878,0xf8000000f8,0xf08ff880f08ff88,0xff88f080ff88f080,0xff880f08ff880f08,0xf080ff88f080ff88,0x7777cccc7777cccc,0xf800f000f800f0,0xd8d85050d8d85050,0x88f800f088f800f0,0xf700f000f700f0,0x7f7f0c0c7f7f0c0c],[0x77f700f077f700f0,0xff88ff80ff88ff80,0xff88ff08ff88ff08,0xff80ff88ff80ff88,0x5f5f0c0c5f5f0c0c,0xfa50fafafa50fafa,0xff50fffaff50fffa,0xfffaff50fffaff50,0xfffffffffafa5050,0x505afaf00000000,0xf200f200f200f2,0x3200fa003200fa,0xfa003200fa0032,0xccfe0000ccfe0000,0xccfe0000ccfe,0xffffffff00fa0000],[0xff05ffff00000000,0xd0d0dcdcd0d0dcdc,0xf3f35050f3f35050,0xafaf0c0cafaf0c0c,0xf0f0f0f0f0f0000,0xefefafafcccc0000,0x50dc505050dc5050,0xafafafaf8c8c0000,0x7373ffff50505050,0x5f5f5f505f5f5f50,0xafafafaf00af0000,0xff50ffff50505050,0x8c8c8c8c8c8c0000,0x2323232323230000,0xaf00af00af0000,0xdcdcffffdcdcdcdc],[0x8c8c00008c8c8c8c,0xf0a0faaaf0a0faaa,0x5d085d085d085d08,0xf3a2ffaaf3a2ffaa,0xffae0c0cffae0c0c,0xc080c080c080c08,0xfca8f0a0fca8f0a0,0xf0a0fca8f0a0fca8,0xffffffffffffcc44,56878251900928,0xffffffff33bb0000,0xcc44ffff00000000,0xf050f0faf050f0fa,0xff5d0c0cff5d0c0c,0xf050fa50f050fa50,0xff04ff0cff04ff0c],[0xffc8ffc0ffc8ffc0,0xfac8f0c0fac8f0c0,0xffeaffc0ffeaffc0,0xffaeff0cffaeff0c,0xcc8ccc0ccc8ccc0c,0x5504ff0c5504ff0c,0xafae0f0cafae0f0c,0x888800008888cccc,0xff55ffffff55ff00,0xfff3ffa2fff3ffa2,0xf0fafaf0f0f0000,0xf0f0fffff0f05050,0xffc0ffeaffc0ffea,0xff0cffaeff0cffae,0xff0c5504ff0c5504,0xff5dff0cff5dff0c],[0x5d000c005d000c,0xaa08ff0caa08ff0c,0x555d000c555d000c,0x5f5d0f0c5f5d0f0c,0xaaaaff00aaaaff00,0xff80ffaaff80ffaa,0x5c5c54545c5c5454,0x5d5d50505d5d5050,0xffa2ffaaffa2ffaa,0x5f4c55445f4c5544,0xfaf2fafafaf2fafa,0x22f2aafa22f2aafa,0xffa8ffa0ffa8ffa0,0xfa00f200fa00f2,0xaafa22f2aafa22f2,0xffa0ffa8ffa0ffa8],[0xffffffff33f30000,0xcc0cffff00000000,0xc0c00000c0c0cccc,0xff0fffffff0fff00,0xff44ff4cff44ff4c,0xff4cff44ff4cff44,0xff80ff80ff80ff80,0x8000800080008,0xf0f08080f0f0808,0xff00ff88ff00ff88,0xf8f88888f8f88888,0x8888808088888080,0x7777707077777070,0x8888f8f88888f8f8,0x8888080888880808,0x8f8f88888f8f8888],[0x8080888880808888,0x8888880088888800,0x7777770077777700,0xf0f0fefef0f0fefe,0xe0e0eeeee0e0eeee,0x8080cccc8080cccc,0xa0a0ececa0a0ecec,0xb3b3a0a0b3b3a0a0,0xfafa3232fafa3232,0xff00fa00ff00fa,0xc4c4ccccc4c4cccc,0xff00ff0aff00ff0a,0xfff5ff00fff5ff00,0xa0a02020a0a0202,0xa0a0a000a0a0a00,0xcccc4040cccc4040],[0xffffffffafaf0000,0x5050ffff00000000,0xffafff00ffafff00,0xdcdc5050dcdc5050,0xafafa0a0afafa0a0,0xafafaf00afafaf00,0xcc880000cc880000,0x3322ffaa3322ffaa,0xffffffffffaa0000,0x55ffff00000000,0xfffaf0f0fffaf0f0,0xcccc0044cccc0044,0xf0f0fffaf0f0fffa,0xcc4ccc4ccc4ccc4c,0xcc44cccccc44cccc,0xf0f000a0f0f000a],[0xf0f0f050f0f0f050,0x2a002a002a002a,0xaaccee00aaccee,0xaa002200aa0022,0xf0fa00aaf0fa00aa,0xa00aa000a00aa,0xaa00a000aa00a0,0xff55f050ff55f050,0xaaf0fa00aaf0fa,0xaa000a00aa000a,0xfaf00aa0faf00aa,0xff44ffccff44ffcc,0x4400cc004400cc,0xcc88cc00cc88cc00,0x5000f0005000f0,0x5454fcfc5454fcfc],[0xbaba3030baba3030,0x5544ffcc5544ffcc,0xf000a000f000a,0xcc004400cc0044,0xfffffffff0f05050,0xf0fafaf00000000,0xc0c0eaeac0c0eaea,0xf050f000f050f00,0xa8a8fcfca8a8fcfc,0xaa88ffccaa88ffcc,0xffffffff3f3f0000,0xc0c0ffff00000000,0x8080aaaa8080aaaa,0x3f3f30303f3f3030,0xabab0000abab0000,0xffffffff54545454],[0xabababab00000000,0xf7f70000f7f70000,0xffff000cffff000c,0xff00ff0cff00ff0c,0xc0c0c000c0c0c00,0xcff0c0c0cff0c0c,0xafaeafaeafaeafae,0xa0a2a0a2a0a2a0a2,0xf0f30000f0f30000,0xaa22aaaaaa22aaaa,0xf0fcf0f0f0fcf0f0,0xcc00c000cc00c0,0xcc000c00cc000c,0xc000cc00c000cc,0xd0d05050d0d05050,0xff22ffaaff22ffaa],[0xaa88aa00aa88aa00,0xafafaeaeafafaeae,0xa0a0a2a2a0a0a2a2,0x5050d0d05050d0d0,0x5050545450505454,0xa2a2a0a0a2a2a0a0,0x5151505051515050,0x222a222a222a222a,0xaaaaa000aaaaa,0xaaaaaaa0aaaaaaa0,0xccc0ccccccc0cccc,0xcc0c0000cc0c,0xa0aaaa00a0aaaa,0xfa00aa00fa00aa,0x44444c4c44444c4c,0xff55ff50ff55ff50],[0xaa00fa00aa00fa,0xaf00aa00af00aa,0x2a2a22222a2a2222,0xaa0aaa00aa0aaa00,0xffafffaaffafffaa,0xcc0ccc00cc0ccc00,0x444444cc444444cc,0x505050f0505050f0,0xf5f5f5f0f5f5f5f0,0xfafafaaafafafaaa,0xa0a0aaa0a0a0aaa,0xc0c0ccc0c0c0ccc,0xc0c0c0ccc0c0c0cc,0x44cc444444cc4444,0x50f0505050f05050,0x22aa222222aa2222],[0xa0aaa0a0a0aaa0a0,0xc0ccc0c0c0ccc0c0,0xccc0c0c0ccc0c0c,0xeeee0000eeee0000,0xeeee0000eeee,0xa0a00000a0a00000,0xfffffafafffffafa,0xffff0a0affff0a0a,0xa0a00000a0a,0xf5f50000f5f50000,88304527626320,0xffffffaaffffffaa,0xc0c00000c0c00000,0xcfcf0000cfcf0000,0x3030f0f03030f0f0,0xfff00000fff0],[0xcccc0c0ccccc0c0c,0xf0fff0f0f0fff0f0]]
def WP:=[[16,17,19,18,0,20,23,22,6,21,24,5,7,4,26,25],[3,27,28,2,30,31,32,8,33,35,37,29,34,36,38,39],[41,42,43,40,44,46,48,50,47,45,51,52,53,54,49,55],[57,59,61,63,56,60,58,65,64,70,66,67,69,72,73,68],[75,78,71,77,74,79,81,76,82,83,85,87,62,86,84,88],[90,93,80,91,95,99,101,96,102,103,94,105,92,104,106,89],[107,108,109,110,111,112,113,115,117,118,114,119,121,122,123,124],[125,120,127,128,129,116,97,130,131,132,133,134,136,139,140,141],[142,143,145,147,148,149,137,138,150,126,153,154,155,157,159,135],[161,151,152,162,163,146,164,156,158,98,160,166,167,168,169,171],[179,180,170,165,182,183,184,185,188,172,189,175,176,144,191,192],[100,178,193,194,195,196,186,197,187,201,173,174,202,203,190,204],[205,207,208,209,181,210,212,213,214,199,200,215,216,217,177,218],[219,220,206,223,224,225,226,227,228,198,231,232,233,234,236,237],[238,221,239,240,241,242,243,222,244,229,230,211,246,247,248,249],[250,235,251,252,253,254,255,256,258,259,260,261,262,264,265,266],[267,268,269,245,271,272,273,274,275,276,277]]
def s0T:=0xacacacacacacacac
def s0R:=[0,1,2]
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:List (List Nat):=[]
def s0d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 3:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s0C1 s0K1
  have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
  exact lSr2 s0B l2

def s1T:=0xeac8eac8eac8eac8
def s1R:=[0,1,2,3]
def s1E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:List (List Nat):=[]
def s1d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s1C1 s1K1
  have l3:=lSF2 s1d3 0 [] (dH s1P 0 0 []) c (LN0 true s1T 2)
  exact lSr2 s1B l3

def s2T:=0x2e2e2e2e2e2e2e2e
def s2R:=[0,1,2]
def s2E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:List (List Nat):=[]
def s2d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 3:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s2C1 s2K1
  have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
  exact lSr2 s2B l2

def s3T:=0xaefcaefcaefcaefc
def s3R:=[0,1,2,3]
def s3E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,2,3,1]]
def s3d3:=mD WD WP 9 12 [0xcb123402d5b2]
def s3x3:=t16 s3d3
def s3d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 5:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zS 0 s3B s2B s2L (zS 0 s3B s0B s0L (zN))
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s3C1 s3K1
  have l3:=lSF2 s3d3 0 [] (dH s3P 0 0 []) c (LN0 true s3T 2)
  have n3:2=s3d3.length:=by decide +kernel
  have l4:=lSF2 s3d4 2 s3x3 (dH s3P 4 4 [291]) c l3 n3
  exact lSr2 s3B l4

def s4T:=0x606060606060606
def s4R:=[0,1,2]
def s4E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:=[[0,1,2,3]]
def s4d1:=mD WD WP 6 10 [776672660276]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 16 20 [0x12b44c412402d54b3024]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 4:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s4C1 s4K1
  have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
  have n1:2=s4d1.length:=by decide +kernel
  have l2:=lSF2 s4d2 2 s4x1 (dH s4P 4 4 [257]) c l1 n1
  have n2:4=s4d2.length:=by decide +kernel
  have l3:=lSF2 s4d3 4 s4x2 (dH s4P 4 4 [291]) c l2 n2
  exact lSr2 s4B l3

def s5T:=0x2c2c2c2c2c2c2c2c
def s5R:=[0,1,2]
def s5E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 10 [134759798564]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 11 18 [0x1da24f021b5bab86b8]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 4:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s5C1 s5K1
  have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
  have n1:2=s5d1.length:=by decide +kernel
  have l2:=lSF2 s5d2 2 s5x1 (dH s5P 2 2 [1]) c l1 n1
  have n2:4=s5d2.length:=by decide +kernel
  have l3:=lSF2 s5d3 4 s5x2 (dH s5P 4 4 [291]) c l2 n2
  exact lSr2 s5B l3

def s6T:=0xa8eca8eca8eca8ec
def s6R:=[0,1,2,3]
def s6E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:List SD:=[]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:List (List Nat):=[]
def s6d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 4:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zN
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s6C1 s6K1
  have l3:=lSF2 s6d3 0 [] (dH s6P 0 0 []) c (LN0 true s6T 2)
  exact lSr2 s6B l3

def s7T:=0x8282828282828282
def s7R:=[0,1,2]
def s7E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:List SD:=[]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,1,2,3]]
def s7d1:=mD WD WP 6 11 [0xc4b94f02ba4]
def s7x1:=t16 s7d1
def s7d2:=mD WD WP 12 19 [0xb9024f02b8ba014c4b8]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 4:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zN
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s7C1 s7K1
  have l1:=lSF2 s7d1 0 [] (dH s7P 0 0 []) c (LN0 true s7T 0)
  have n1:2=s7d1.length:=by decide +kernel
  have l2:=lSF2 s7d2 2 s7x1 (dH s7P 4 4 [272]) c l1 n1
  have n2:4=s7d2.length:=by decide +kernel
  have l3:=lSF2 s7d3 4 s7x2 (dH s7P 4 4 [291]) c l2 n2
  exact lSr2 s7B l3

def s8T:=0x9898989898989898
def s8R:=[0,1,2]
def s8E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0,1,2,3]]
def s8d1:=mD WD WP 6 10 [0xf2f04f3014]
def s8x1:=t16 s8d1
def s8d2:=mD WD WP 16 19 [0x1b44601401d54d6014]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 4:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s8C1 s8K1
  have l1:=lSF2 s8d1 0 [] (dH s8P 0 0 []) c (LN0 true s8T 0)
  have n1:2=s8d1.length:=by decide +kernel
  have l2:=lSF2 s8d2 2 s8x1 (dH s8P 2 2 [1]) c l1 n1
  have n2:4=s8d2.length:=by decide +kernel
  have l3:=lSF2 s8d3 4 s8x2 (dH s8P 4 4 [291]) c l2 n2
  exact lSr2 s8B l3

def s9T:=0x99b099b099b099b0
def s9R:=[0,1,2,3]
def s9E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:=[(13107,3,[2,3,0],false),(61680,4,[3,1,0],true),(3855,4,[3,0,1],false),(43605,4,[0,1,2],false),(43690,3,[1,2,3],false)]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(0,2,0)]),(3,[]),(4,[]),(1,[(1,1,0)]),(1,[(3,1,0)])]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[1,0,2,4,5,3,6,7,8,9,10,11]]
def s9d4:=mD WD WP 20 26 [0xf0201234d4b80123ce4d101234]
def s9x4:=t16 s9d4
def s9d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 6:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zS 0 s9B s2B s2L (zS 4 s9B s5B s5L (zS 0 s9B s7B s7L (zE 0 3 s9B s8B s8L (zS 1 s9B s0B s0L (zN)))))
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,128,256,2048,4096,32768] [1,2,4,8,64,512,1024,8192,16384] s9C1 s9K1
  have l4:=lSF2 s9d4 0 [] (dH s9P 10 10 [69343666215]) c (LN0 true s9T 3)
  have n4:4=s9d4.length:=by decide +kernel
  have l5:=lSF2 s9d5 4 s9x4 (dH s9P 22 25 [0x14810e1943310101a1b00e120]) c l4 n4
  exact lSr2 s9B l5

def s10T:=0xe8e8e8e8e8e8e8e8
def s10R:=[0,1,2]
def s10E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:List SD:=[]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:List (List Nat):=[]
def s10d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 4:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zN
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s10C1 s10K1
  have l3:=lSF2 s10d3 0 [] (dH s10P 0 0 []) c (LN0 true s10T 2)
  exact lSr2 s10B l3

def s11T:=0xe8ace8ace8ace8ac
def s11R:=[0,1,2,3]
def s11E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(52428,4,[2,3,0],true),(21845,4,[1,2,3],false),(255,3,[0,1,2],false),(65280,4,[0,1,2],false)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,0),(3,2,1)]),(1,[(2,0,1),(0,0,2)]),(0,[(1,2,0),(1,2,1)]),(1,[(3,2,0),(0,0,1)]),(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,2,1)]),(1,[(2,0,2)]),(1,[(0,0,2)]),(0,[(3,2,1)]),(0,[(3,2,0)]),(1,[(2,0,1)]),(0,[(1,2,0)]),(1,[(0,0,1)])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[2,3,5,7,11,13,14,15],[0,1,4,6,8,9,10,12])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[5,4,6,7,8,9,10,16,11,25,17,18,21,0,1,23],[24,28,12,13,19,20,22,26,27,30,31,32,33,47,14,15],[34,35,29,44,45,49,50,2,3,36,37,38,39,40,41,42],[43,46,48,51,52,53,54,55,56,57,58,59,60,61,62]]
def s11d3:=mD WD WP 94 39 [0xf9f6124b3f9f0b2bf0f1ab21f7d2b44f260dc246f8e1b26cb1f8f46cbf6d146fd1a61241fcf2c04b30f1d24fd1160234f8e0c724fd116cb0b2cbf3c1b2b30f7d,0xb2b30dcf904b3f350dc4fd1a71234fd1a7dc124]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 217 99 [0xfd23401234012fd150b0fd1a8012b00fd117b5f9ff420124f9fb5fd235f42b8f4261234b3f420b2612b4b00f1a12b00dc12b44bf0b5f26012346cbb56cb12460,0xdcb5bf60b20c712c04b30b50f1d124f8e01234012f8fb0f6d012b0cbf8e0124b8cb012f8f4cbf6d0124cb0c7b2b3cb0b201fcf234b30c7b20f3c1b2b30dcb2b3,0xdc2401f7d234012f90b0f35012b00dc1f7d240b50dc12f904f350dc1240fd1a6b2012f7e34f3d012b00fd118b50fd236b5]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 62 83 [0xf4201234012b4b06012b0012c04cb01234cb01240c71234b30b50dcb50dc124bf0b501f01234f0301b2]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 7:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 2 s11B s4B s4L (zS 0 s11B s7B s7L (zS 0 s11B s0B s0L (zS 8 s11B s10B s10L (zN))))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,128,2048,8192,16384,32768] [1,2,16,64,256,512,1024,4096] s11C1 s11K1
  have l3:=lSF2 s11d3 0 [] (dH s11P 8 16 [0xb2b3ccb2b2cdb3b3]) c (LN0 true s11T 2)
  have n3:20=s11d3.length:=by decide +kernel
  have l4:=lSF2 s11d4 20 s11x3 (dH s11P 158 74 [0x1023202450405678a08617b73ab813b0b9c3b013ba2e1337b1bbb4b2b21ba7b7b593bc4046224bc1002001bd0e022005e0b1b680bb320328c7b4b6c4be3ab891,0x1be12e111bfab3b3c0c10123c50121004400b96224bf6c60c012120c122585b55002100210]) c l3 n3
  have n4:47=s11d4.length:=by decide +kernel
  have l5:=lSF2 s11d5 47 s11x4 (dH s11P 281 122 [0x11317ab0b9ba0b12bb22031e03b4331b5113e093933c3c3bc1b01bdb633022093711c73302203b4393e2bebfb7b7c0c13e5232c54c642ce2e502011cf0d00d10,0x3be020220022002202e00b180d2d30d40d53e6bfc88c983d637c4c4c5c8c21e0022011c21e03d7b03c21e002201b5b8b8c6c9c21e1cacb110d8300220010d90,0xda1e0ca1e002102200dbdc60b11e16bd6c01210dd0de1e1cb122df2e01212e11e15b65c11e10f00302001f01102020020e1f0203011f03020020020020]) c l4 n4
  have n5:13=s11d5.length:=by decide +kernel
  have l6:=lSF2 s11d6 13 s11x5 (dH s11P 28 38 [0x31173a3b032b92bab1bb1b41b5912bc1bd22b6]) c l5 n5
  exact lSr2 s11B l6

def s12T:=0x1818181818181818
def s12R:=[0,1,2]
def s12E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s12d2:=mD WD WP 52 96 [0xb9da2401fd151401fd119401fd15040fd117140f6e24de0b50f1ab5f2f0b5c46141fcf24f911b5fd152b8f30b8b3d604]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 44 64 [0xb9012401dab2f0201b2f42b8bab8012b44c401246b80c7b5012d54b30124d6b8]
def s12x3:=t16 s12d3
def s12d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 5:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s12C1 s12K1
  have l2:=lSF2 s12d2 0 [] (dH s12P 0 0 []) c (LN0 true s12T 1)
  have n2:15=s12d2.length:=by decide +kernel
  have l3:=lSF2 s12d3 15 s12x2 (dH s12P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s12d3.length:=by decide +kernel
  have l4:=lSF2 s12d4 12 s12x3 (dH s12P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s12B l4

def s13T:=0x1a1a1a1a1a1a1a1a
def s13R:=[0,1,2]
def s13E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:List SD:=[]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,1,2,3]]
def s13d1:=mD WD WP 6 12 [0xfd1174fcf24]
def s13x1:=t16 s13d1
def s13d2:=mD WD WP 13 21 [0xda24f420b50c7b5d60b5]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 4:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zN
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s13C1 s13K1
  have l1:=lSF2 s13d1 0 [] (dH s13P 0 0 []) c (LN0 true s13T 0)
  have n1:2=s13d1.length:=by decide +kernel
  have l2:=lSF2 s13d2 2 s13x1 (dH s13P 2 2 [1]) c l1 n1
  have n2:4=s13d2.length:=by decide +kernel
  have l3:=lSF2 s13d3 4 s13x2 (dH s13P 4 4 [291]) c l2 n2
  exact lSr2 s13B l3

def s14T:=0x24a024a024a024a
def s14R:=[0,1,2,3]
def s14E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(52428,4,[0,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,3,1],false),(255,4,[1,0,2],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,1,2)]),(2,[]),(1,[(2,1,2)]),(3,[])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,1,5,7,6,2,3,4,8,9]]
def s14d3:=mD WD WP 9 12 [0xde0234c461b2]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 18 24 [0xba01234012b4b0c4012b06b8]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 6:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 2 s14B s4B s4L (zE 0 3 s14B s12B s12L (zE 1 2 s14B s13B s13L (zS 0 s14B s5B s5L (zN))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 6 4095 4 12 4096 68736258049 0xffffffffffff [2,8,64,512] [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  have n3:2=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 2 s14x3 (dH s14P 10 10 [17538488115]) c l3 n3
  have n4:4=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 4 s14x4 (dH s14P 12 16 [0xe143891e10e72e1]) c l4 n4
  exact lSr2 s14B l5

def s15T:=0x88fa88fa88fa88fa
def s15R:=[0,1,2,3]
def s15E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:List SD:=[]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:List (List Nat):=[]
def s15d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 4:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zN
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384] s15C1 s15K1
  have l3:=lSF2 s15d3 0 [] (dH s15P 0 0 []) c (LN0 true s15T 2)
  exact lSr2 s15B l3

def s16T:=0xaad8aad8aad8aad8
def s16R:=[0,1,2,3]
def s16E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(13107,4,[0,3,2],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0]]
def s16d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 5:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 0 s16B s8B s8L (zN)
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,64,128,512,2048,8192,32768] [1,2,4,32,256,1024,4096,16384] s16C1 s16K1
  have l4:=lSF2 s16d4 0 [] (dH s16P 2 3 [229]) c (LN0 true s16T 3)
  exact lSr2 s16B l4

def s17T:=0xeef8eef8eef8eef8
def s17R:=[0,1,2,3]
def s17E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0,3,2,1,5,4,6,8,9,7]]
def s17d2:=mD WD WP 7 13 [0xf0f0c14f1e1b5]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 28 40 [0xf0f023401c0c14cb01b2f1e123401cec14d101b2]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 35 41 [0x1da2340123c04cb012340123ce4d101234013c14]
def s17x4:=t16 s17d4
def s17d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 6:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 0 s17B s0B s0L (zS 0 s17B s0B s0L (zE 2 3 s17B s10B s10L (zS 0 s17B s10B s10L (zN))))
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s17C1 s17K1
  have l2:=lSF2 s17d2 0 [] (dH s17P 0 0 []) c (LN0 true s17T 1)
  have n2:2=s17d2.length:=by decide +kernel
  have l3:=lSF2 s17d3 2 s17x2 (dH s17P 4 4 [21828]) c l2 n2
  have n3:6=s17d3.length:=by decide +kernel
  have l4:=lSF2 s17d4 6 s17x3 (dH s17P 19 19 [0x354216097218467822]) c l3 n3
  have n4:6=s17d4.length:=by decide +kernel
  have l5:=lSF2 s17d5 6 s17x4 (dH s17P 25 26 [0x50301010406313139371182e0]) c l4 n4
  exact lSr2 s17B l5

def s18T:=0xeadfe8d8eadfe8d8
def s18R:=[0,1,2,3,4]
def s18E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,0,16)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:=[(61680,4,[0,3,1],true),(572662306,3,[3,4,2],false),(858980352,4,[2,3,0],true),(252645135,4,[0,4,1,3],false),(858993459,6,[0,3,4,2],false),(4042260480,4,[0,3,1],true),(65535,7,[1,2,0,3],false),(4042264335,7,[1,2,0,3],false),(65280,4,[0,1,2],false),(16711935,5,[1,4,2,0],false),(4294901760,6,[3,2,0,1],true),(1431655765,4,[2,1,4,3],false),(2779096485,5,[0,1,4,3],false),(4027576335,6,[0,1,4,2],false),(3342387,3,[4,2,0],false)]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,1)]),(0,[(1,2,1)]),(1,[]),(2,[(0,2,0)]),(0,[(1,0,2)]),(3,[]),(4,[(2,0,3)]),(5,[(2,0,2)]),(0,[(2,0,2)]),(4,[(2,2,3)]),(6,[(1,2,3),(3,0,4)]),(7,[(1,2,3),(3,0,4)]),(8,[]),(9,[(2,3,0)]),(10,[(0,2,0),(3,4,1)]),(9,[(1,2,1)]),(11,[]),(10,[(1,2,0),(3,3,4)]),(10,[(1,2,0),(0,1,4)]),(9,[(2,1,2)]),(10,[(3,2,0)]),(6,[(3,0,1),(3,4,2),(3,5,3)]),(4,[(3,1,3),(1,3,2)]),(10,[(3,3,0),(3,4,1)]),(6,[(0,1,3),(1,2,4),(3,0,5)]),(6,[(1,2,0),(2,2,0)]),(7,[(1,2,0)]),(4,[(0,0,3)]),(4,[(2,0,1)]),(4,[(0,0,1)]),(0,[]),(4,[(1,3,2)]),(10,[(1,2,3)]),(6,[(2,2,0),(3,0,1)]),(6,[(2,2,0),(3,0,3)]),(7,[(2,2,0)]),(9,[]),(10,[(2,2,3)]),(6,[(0,2,1),(1,4,0)]),(6,[(0,2,1),(3,4,3)]),(12,[]),(7,[(1,2,3)]),(13,[]),(10,[(0,2,1)]),(14,[]),(7,[(1,0,3)]),(7,[(3,0,3)]),(6,[(2,1,2)]),(5,[]),(4,[(2,0,3),(1,4,1)]),(6,[(3,2,1),(1,4,0)]),(6,[(3,2,1),(3,4,3)]),(7,[(0,2,3)]),(7,[(2,2,3)]),(6,[(0,2,1)]),(6,[(0,2,3),(1,4,0)]),(10,[(0,2,0)]),(10,[(1,2,0)]),(10,[(2,2,0)]),(6,[(3,2,3),(1,4,0)]),(6,[(3,0,1),(1,4,2)]),(6,[(3,0,1),(3,4,2)]),(6,[(3,0,1),(3,4,3)]),(10,[(1,3,0)]),(6,[(3,0,3),(1,4,2)]),(6,[(3,0,3),(3,4,2)]),(4,[(2,3,1)]),(4,[(1,3,1)]),(10,[(3,3,0)]),(6,[(0,1,3),(1,2,4)]),(6,[(0,1,3),(2,2,4)]),(6,[(0,1,3),(1,0,4)]),(4,[(1,3,1),(0,0,4)]),(6,[(0,1,3)]),(4,[]),(7,[]),(10,[]),(6,[(3,2,3)]),(6,[(3,0,1)])]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[3,4,6,7,11,13,14,15,16,17,18,19,20,22,23,25,27,29,30,31],[0,1,2,5,8,9,10,12,21,24,26,28])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[2,12,0,5,30,6,13,3,16,10,36,7,20,15,74,1],[4,47,25,27,48,31,44,76,79,29,80,26,32,37,81,82],[83,84,85,9,89,28,75,86,87,88,91,94,95,96,97,110],[43,68,90,100,102,103,54,140,56,149,162,171,66,14,92,93],[99,101,34,35,104,105,106,107,42,114,46,116,117,118,119,120],[126,130,52,131,133,138,139,142,144,147,148,150,153,155,158,161],[169,173,181,184,186,67,191,11,23,98,108,109,111,40,112,113],[115,121,122,124,125,127,128,129,132,134,136,137,141,143,151,152],[154,156,157,159,163,164,165,166,167,168,170,172,175,176,177,180],[182,183,185,187,189,190,192,194,195,196,197,22,33,38,41,45],[123,53,55,135,145,146,57,160,58,174,60,61,178,179,63,188],[193,73,198,78,202,8,17,18,19,21,24,39,49,50,51,59],[62,64,65,69,70,71,72,77,199,200,201,203,204,205]]
def s18d4:=mD WD WP 72 8 [0xf020f603c84f02fd1a92354c4f02f6fb2f020f6f3c84f1401c0b0f7f012b00f6f1c0b0b70fd11a1240fd11a12ce4bb0fd11a124012fd153f804fd1aa012b0fd1,2869050500]
def s18x4:=t16 s18d4
def s18d5_0:=mD WD WP 346 91 [0xf020f602354f020da23c8401da2f705401da2fd1ac801f60da3c8401f603c15401f603c84f9201dab2f271da23540da2f81b0fd237012b001fd238b2f821dab2,0x1fd239b201fd23ab2f02d6b4b0f02d12b5c4f02d12b0f02d6f71b2f02d6f83b2f02d6023f804f02d6023c84f020f6f2354f02d102c18f02d1023c84f02f3e02,0x354f020f58b2f020fd11bb201f6e23f9340f6e23ce5401f6e23c840123f21f934f9401238fd23b012354f0fba0b2f1eba1b20fd23cb5fd11c0b5f2fd40b2b7f2,0xfb5f2f023ce8f2fd10238fd23df2fb5fa0b80fd1a91b2c4f0f0b2fd23e01b2c40f6f1b0d10f572b001f5723c840123f72f4e40fb312386fa112354fd23f0b50f,0x4f2d5b001f4f23c8401fd2402354f14012c08f1401d538f14013c84f7f01254d4012c0c84fd241012354f30d4b5]
def s18d5_1:=mD WD WP 328 31 [0xfd24212354f0f02d5b0012fd243b001fd1ad2b0d6f0f0b20f6f12c08d1012c0c84f0f01238fd1aef0f02354fd244b8f0f023c84012f81c05401f012c0c84012,0xfd24535401f2c3c8401fd1542b2cb01f1f254012fd2463801f1fd5b0b7cb012c84012fd247354fd248012b0d60fa2b201fa223c8401fd2492354fd24a01b2cbf,0xd152b5fd24b0b5cb012cec84cb01f58254bbcb012c840fd11a12340f71123f8040f71123c84f830123f804d6012fd15354d6fd1aa0128f830123c840123fd155,0xf80401fd156238fa10123c84f1eb80fd11db5fb40b50f6f1b0fd1ab02354012f7e3c8401fd1572354f270123c84012f81b001fd24c23540f50123c8401fd24d2,0x354f820123c8401f58b201fd24e2354]
def s18d5:=(s18d5_0++s18d5_1)
def s18x5:=t16 s18d5
def s18d6_0:=mD WD WP 348 26 [0xf020da2354ba01b51da2b48c401da2b0c4b5d40b8b7b801f60b201f60b0f9201dab2fd1af01b001fd158dab2fd15901b201daf01b001da23c1b1bb01da23b1f0,0x3b801da23c84fd15a01235401fd119b2f0212b4b0c4f0212b0f02d60b2f02d1b5f0201f01b2f020123c1b1bbf020123b1f03b8f020123c84ba01f6e2354b86ba,0x1b0ba0123f218f94ba0123b1ba0123f934ba01b4354ba0123c08cbba0123b1ba0123ceb1d1ba0123b1ba0123c84d4012b4354b7b8d601b0f2f012b0f2f0b201,0x2b43ceb0d1012b43b101fd15b28012f708012fd1acb0c40123c0b0c4cb0123b1c40123ceb1c4d10123b101f57b060123f72860fb3123b160123f4e46d4012354,0xb76b5601d58d6601b060123ce8]
def s18d6_1:=mD WD WP 344 128 [0xd1601235460123c8401f4f2354f1401b2d4012c08d4012d538d6d40128d40123c84012d53c054d6012b0d10128f0f01238f0f0b201f012c0b001f2c2380123c0,0xc8401fd154235401f1fb2b7cb0128b7012d538b7d60128b70123c8401fa22354f6d01b2cb012d5b0d6cb0128cb012ceb1bbcb0128cb0123c84fd152012354f30,0xb8d60f71b5b8d6f830b5b8d60123fd1558d601fd15623b1d60123f804d60123c84fa1012354f1eb8f03012ce801f952380123cec840fd11d12354fb40b50f6fb,0x5d1012c18d10123c84012f7e354f27012b0012f81b001f0123c84f73012354f19b8f3eb80f50b5f820b501f58b2bb0123c840fd11812354fd1b00b501fd11bb2]
def s18d6:=(s18d6_0++s18d6_1)
def s18x6:=t16 s18d6
def s18d7:=mD WD WP 87 119 [0x1da2354f0201b2bab8012b4b0c4012b06b8d4b80123c08b701238cbb8012d5b0d6012b00123ce8d10123801f01b20123c18bb01238f03b80123c84]
def s18x7:=t16 s18d7
def s18d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 9:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zS 4 s18B s4B s4L (zS 1 s18B s0B s0L (zS 16 s18B s5B s5L (zS 0 s18B s6B s6L (zS 0 s18B s9B s9L (zS 20 s18B s4B s4L (zS 0 s18B s11B s11L (zE 2 4 s18B s11B s11L (zS 8 s18B s10B s10L (zS 0 s18B s3B s3L (zS 16 s18B s14B s14L (zS 0 s18B s15B s15L (zE 0 2 s18B s16B s16L (zE 2 3 s18B s17B s17L (zS 0 s18B s2B s2L (zN)))))))))))))))
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 79 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,16,64,128,2048,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,32,256,512,1024,4096,2097152,16777216,67108864,268435456] s18C1 s18K1
  have l4:=lSF2 s18d4 0 [] (dH s18P 2 3 [692]) c (LN0 true s18T 3)
  have n4:13=s18d4.length:=by decide +kernel
  have l5_0:=lSF2 s18d5_0 13 s18x4 (dH s18P 70 104 [0xbd2bdbd27bd7b537e130050b0f7abfc300b0b022c8b00c30c49c4202372f2c922bf221626c3031c53f02c5b2f02f0208c61c5c6]) c l4 n4
  have l5_1:=lSF2 s18d5_1 13 s18x4 (dH s18P 97 17 [0x6072012f2c982c7c772f2c91699f7b11231f7c13261c6cc202672cd28f7dceb2cc22b2b1cdb2b2ceb027c9d7c91d7f7e71b223797b2f60c4c7b2233f2db2f2d,0xcff7f7cf32b223213]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:120=s18d5.length:=by decide +kernel
  have l6_0:=lSF2 s18d6_0 120 s18x5 (dH s18P 887 84 [0xe150e08bd060bfb7b55c0b70e7b50e1500b50b5b5b8c3c480e0b5b800b5b558b5e1cabe0b50bd2c0b700c5b8bd30352b500b5b500b823b83003136237b17329,0xc6337c773b503020cc0e230106207b100290e0b533610060e0cdce030c90c0b7c62d72200cf300f03c0b734202f04ba7bf7e0b5b5babfc53c72cc243b211b2c1,0x22c1c8b7c1c1353b8003136237b17329033033020e050e130020e130106207b10029330e030e4b0d00050e0d150b0b0505030b050e0b0b08b530035b05d2b0b0,0x4420550220b0b0d300f2e0066f05f610b0d0b00d8f610191055011060066f0600d1d200d96daf076f073080160806f08b78220d90f09300808f0a0f08b71a20,0x28f0b0677bfc03223b211b2c222c27bfba7b0b0bad8badabac2c8b7c2c2b53300f0cf628e00200b5b503e1f2fb8322061162772f30f620350e130e03e16d4113,0x3f31f803b07f0c373e0d43f3134983e2220080f32880e381f33f639b8f34f0dd5461b11f2f51a313bbf6418f0e3f35634316f0f1227f30373e013b234b642237,0x73434e0f100bef11f0d0caf1230e02250b940e1d00e1500b00e2223220601020720e22240f130f142b002440e14220f360f37020b024220f110f12020b024242,0xe042242b0b025f13b4b4bb212622f65d15f1422585030e02e1b05022361162772448c38f8182241e12b0b0242241e12b0b021212e042212b0b028c48bb82246a,0x862b0b0242246aa62b0b026242e042242b0ab0241af0d85f38f3316b0281a212bb2f3926162f15d20e020e0b00e030f3a022301062702f3bf82006f3c1100f16,0xf830e430f3c0f160490e030033f0df171f10f661220e0b80e233050e13030330e7b901a010bbf641f180]) c l5 n5
  have l6_1:=lSF2 s18d6_1 120 s18x5 (dH s18P 1433 9 [0xf3d60f3a516f0f1227f3b373e013b234db3242434334e0881010e066f19be66f67be322365002772f3ef6732010f6830330236237b1732938f3faf403363f02,0xf1a3310e08f3f80f1b080e1dc1f1952f40622f418f1c3f4236f17143117f3eb273b2242b23f1ab2e022dddc11b211b2dd5f1da1f69202a1300f6af6395f1e001,0xaf1fca0e450022de1220e33220501020720e2f1d0f1e01010909f2090e1f430f44010109090f340f380101090901e199f219e48861f45a1e1a1a122f2212230,0x20e1f4603003132237b173291331f4733dc1e0b211de71ba17f201f21f22131f47232149911f6b1f6b2218e0060e01e1322300152772f2313280381f480f6c03,0xf243e1102237b1732913e11e00f1b10e01f480e4801df12f24122f493f4a1343f6611b27f231732231e022f6d11df1e0f6d10e6f4b06022305062702f4cf8430,0x20f4d30e03236237b173290e13633022f4eb02f250610f4f3061b11f4b5b940e1b4b401b400b410e01bb1f0011a18f501161e12e0a121f261e07f4cb273223b,0x2e12b12b2b1f6eb21df1f00b2b2f2611b2b1220b83038252006116287b17829b8802208f2522b84e0220e2223010627020022f1c02244305f51f6fd30540e530,0xe020040322060102072f52f6f033f53f705203f71f72f2e3e00520e022535681e086a2772553003f54f70336f271133f55f853f513f533b0773f273f5534c8ba,0xf05b937373b0b033b9b93f523f542277313b234c8bad8437272e03434e0110be60322311550e02772be88f18011011f5610e42230501270200f0e001f2810b4b,0x40b4e01b4b421b4e130801bb0a23bb3e2550b42237b17329b413b433b4b41f00f5611f287171b21b4b43232c8177f731f732210e360e390322050102072f57f8,0x666011032230e018552772ca86006af29f873080f01f063f15f1fa0132330223355237b17329f01332263f2df5833221b422a2f2ad92002e4b2f57b2f29113b2,0x242b23f5877b222d6badadeb2717122c81b2d60030e060e050e1f743202f59f8860122072330f5a80322328018642772cd8336886af2bf89cebb8080f45a3e16,0x63232b4b4f5bf8a65022772b4b43f59f2b334f22b27f5b7343e022311213231b24220f75803220113027728f8b2211b0b041220e22230101207b100290022010,0xb0004141800822322051302772f2af092211b0b0410e130010e1322012102072f5c1330f5d8032231e12802772cf8331e18f5e1f01f0a80801f503e111322302,0x152772e0f5f1223f5c3f5e7f5f37332234f76431f263f60322131412e160e2322060102072004e1220f7780322030162772e06644bbf0b80802e166b0b002236,21527753284]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:127=s18d6.length:=by decide +kernel
  have l7:=lSF2 s18d7 127 s18x6 (dH s18P 1363 95 [0xb350bd05055bf0c3c4c50c60c70b70c100b3bd0b30b30b30b30c10b7cccd04ce40c9d7a01cf10ab790b1c1b109f03f04d0d1b7c1d2c0b7c0b7c1c1b70550bdb,0x38d304840f2e8a01810a890b18b109050bd0b3580f058d80808080800b3b30b3f060b3b30b3d90c20b7daf09f0af0bb7c2f0cf08b7f08b7c2c2b784435f2ff30,0x3d3b853d4b63af31131f33a39d5f34b1cb3b14db9b68bf8b84f0e4843d48f358f108d58434b83b8f11b8f12b8d5b84343434f1334db4d5d5400c30f0504f0e42,0x4040b64f140f36020b0202424f37054b324250f654f380f390f152b00224e0242e042244a214124292b12b1292b0b0284db254f3a245524424e01f3b2144af3c,0x292b12b1295c4c58d8584244f3248f168f182b0b0252245f3d5f192b0524242e042242b0b02044050f3e0c9053d4db0af68101f3fa09b6f40b1cb0b14b69b60e,0x13d4044f324f1a0f1b040b6004dc03f410f1c0f420b604343434f1d34b64b6b641e065af696abe56aa464af6a6aa19ab16b1198c68be8f148f1a1f1e1e06a1dd,0x81bef1fbede61161ddbe161161ddf20f171f171e10e1f350f1601f1e1e0010a190100f430f4401101f21051b301050f451f2201091f461e2f4701011491f2319,0x1e19119e001e00911a151f481e051e041e0f6c1e191e298c78ca8f368f1b1e2f241e2cadfcaf491ebf4a1e4011050f4b0a050aa404af4c6aa09b1ab1bc0b11a9,0xb60e1f100f1806a011f24110b100f4d0f4e01f2506a0b1016a11f4f61b1f00b11f8c1e15b3b3542424dc4f5024244f26f1ff43dff4d2b0b02554254e0b345b35,0xb32b0522554242e042244a214124292b12b1292b0b023d3f6ef513c9f52f534e03553af71131f72a39b9f54b1cb3b14f789b65b3e0f06534f3743f41def44f49,0xf4e4b9b9435445545b35b35b9b95b94343434f2734f784b9b945b3b35f11f39f3df1c1e2f251f551e2f561e15b35b3551551e0a15151e3f281f571e2411f291e,0x5e01e491e296aaf586aaf741e06aa464af595e019ab16b1195b3e0d95f12f15f19f4261f2116a1d6d615b35b355115515d65161f5a16a1d6f2bf0f1f0f1f071,0xe0f07bbf03dabb3aaf5baf753a344361f4616a1b9b9135af5ca53a344361161b9bb131164439aab1cb3b11a9b6141316434f5d31f76141e04f2af04f09f2a422,0x41e2f5e21211f5f2b0b0242241e2f5a1521251f772b0b02141e021241224221e12b0b0229212129311f8d311f8e351f8f311531a1e0391e0cb31e09b6f01d0f0,0xaf0134431e2f4f1e134431e531e14131f7931e5244f90244f91254f92244521164a292b12b129bbd1f0bbb422461162b0b02422461f2816a2b0b026421141224,0x2242b0b02bad2f0cbaf1344f1df20f23f4af00bcb1b1bcba44f27baf29baf2bbab1b1bcf5d4f794c0e0bcbcb1b1bcbc]) c l6 n6
  have n7:19=s18d7.length:=by decide +kernel
  have l8:=lSF2 s18d8 19 s18x7 (dH s18P 42 86 [0xb3bdbfb3c3c4c5c6c7cccdceb6bcbcb6b3c9b3d7b3cfb3f03b6bcb3b6f04d0d1d2b6bcd3cbb6cbb6bcbcb6]) c l7 n7
  exact lSr2 s18B l8

def s19T:=0x180018001800180
def s19R:=[0,1,2,3]
def s19E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:=[(39321,5,[0,2,3],false),(42405,5,[0,1,3],false),(50115,5,[0,1,3],false)]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,1),(1,3,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(2,0,2),(3,0,2)]),(0,[(2,0,1),(3,3,2)]),(0,[(0,0,2),(1,3,1)]),(1,[(3,0,1),(1,3,2)]),(1,[(1,0,2),(0,1,3)]),(1,[(2,0,2),(3,0,2)]),(1,[(3,1,0),(3,3,2)]),(1,[(0,0,2),(1,1,3)]),(2,[(2,0,1),(1,3,2)]),(2,[(1,1,2),(0,0,3)]),(2,[(2,1,2),(3,1,2)]),(2,[(3,0,1),(3,3,2)]),(2,[(0,1,2),(1,0,3)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(2,[(0,0,1)]),(0,[(3,0,1)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(1,[(3,0,2)]),(2,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(0,[(3,0,2)]),(1,[(0,0,1),(1,1,0)]),(0,[(2,0,1)]),(1,[(1,0,1)]),(0,[(0,0,2)]),(2,[(1,0,1)]),(1,[(2,0,2)]),(1,[(3,0,1)]),(1,[(1,0,2)]),(0,[(0,0,1),(1,0,1)]),(1,[(0,0,2)]),(1,[(2,0,1)]),(2,[(2,0,1)]),(2,[(2,1,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(1,[]),(0,[]),(2,[])]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[7,8],[0,1,2,3,4,5,6,9,10,11,12,13,14,15])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[15,16,17,42,43,19,21,24,30,44,37,39,2,7,12,0],[5,49,166,55,56,10,66,50,51,52,53,54,68,70,74,77],[45,47,65,71,20,23,27,28,29,32,34,89,99,38,41,155],[177,213,57,58,59,60,61,62,63,67,69,72,88,107,108,146],[153,160,176,205,207,219,220,3,46,48,83,86,102,104,105,106],[109,139,141,147,148,149,154,167,168,185,187,189,209,223,64,73],[78,79,80,81,82,84,90,100,101,103,110,115,116,119,121,122],[124,126,130,131,134,135,152,161,162,169,170,171,178,179,182,188],[190,192,206,208,210,211,222,225,227,8,18,26,75,76,85,87],[91,92,93,94,95,96,97,98,111,112,113,114,117,118,120,123],[125,127,128,129,132,133,136,137,138,140,143,144,145,150,151,158],[159,163,164,165,172,173,174,175,180,181,183,184,186,191,194,195],[196,197,198,199,200,203,204,212,214,215,216,217,218,221,224,226],[22,25,31,33,35,142,156,157,193,201,202,228,229,230,231,1],[4,6,9,11,13,14,36,40,232,233]]
def s19d2:=mD WD WP 112 116 [0xf10f2204f23b8f22f1924f3ef1404f0fb8f14f1e14f23f43b5f35f0f04f27f0f24f3df2304fd1b1cb14fb5cb24b7fd1b214b7fd1b324f10f4314f43f3e24f35f,0x1914f35f1eb5f3df1e24f27f1014d1fd1b404fd1b5d124bffd1b604bffd1b724f27f3eb5f3df19b5f03fd1b804f03f5114bbfd1b904bbfd1ba14]
def s19x2:=t16 s19d2
def s19d3_0:=mD WD WP 298 30 [0x12fd24f4fd2500124fd1bb013401fd1bcb2f16cb124f16d10b2d1b9d4b2cbb9dcb2bfda2c04b7da2ce4b7fd15c124bffd15c0b2012fd2514012fd252401fd25,0x334fd25401b2012fb640fd255124fd1bd02340fd256b5fd11ecb124fd11ef03014f03bad4b2cbba1f014bb1b4c04b71b4c14b7fd15d124012fd257401fd25824,0xbbfd15d01402fd25934fd25a02b2b7cb1240f4ffb734f140f4fb2f220fb7b2f22f140b2f22cb024f2202ce4d1f22024f2202c04f2202c14f03f22024f14cb014,0xf1401c14f03f14014f1401c04f1401ce4d1f14014f7f0124f0fd40b2f23d4014f7f1234fd25b0124f1ed4b5f10d4014fd25c0124f19d4b5f3ed40b2b7f0fb5b7,0xf23014f4312c04f3501b2fd25d0124]
def s19d3_1:=mD WD WP 296 24 [0xf0f0dc24f230dc14bff0f024bff230140f1df2c34f230f1db2f0f0f2cb2f23f0f0b2f0f0f0124bbf0f0b2f2712c04f3d0b5fd25e0124f2301f014bbf23014cbd,0x7124fd1b10134cb1f1f24fb50234b7f7f124cbb8b71fa2b2b712f8f4b7f1e124b7f10014b7f19124b7f3e0b2fd1b20134fd1b302b2f43cb124f35cb014f27cb1,0x24f3dcb0b2012fd25f401fd26024fd2611234fd262b8fd15ed1024fd15ef03014f030c7dc4d10c7f014012fd26340fd264124bb0d5ce4bf0d5c14bffd15f024b,0xbfd15f01412fd26534fd26612b21f7df90b2f351f7db2f431f90b2f43f351b2f43d1124f4312ce4f4312c14f03f43124bfd10b2f35d1014f3501c14f03f35014,0xf3501ce4f1edc124fd11f0b5]
def s19d3_2:=mD WD WP 266 5 [0xf100dc14fd11f0234f19dc124fd2670b5f3e0dcb2fa11f9534f10fa11b2f1e1f95b2f10f1e1b2bff1e124f1e1f01b2bbf1e1b2bff10014f2712ce4f3d0b5fd26,0x80124f1001f014bbf10014fd1b40134d1fd1be024fd1b51234d10fd1bf24bffd11f0b2d1b8bf0fd11db2bf02fd1c04bff19124bff3e0b2fd1b60134fd1b712b2,0xf27d1124f3dd10b22f7ef8134f3d2f7eb2f272f81b2f27f3d2b2f27f03124f2712c14f3df03024f3d02c14bbf03014f191f0124f3e0b5fd12001b2fd1200134f,0x73f742b2f3ef73b5f19f74b5f3ef19b5bbf19124bbf3e0b2fd1b80234f03f82014f511234f030c514bbfd1200b2f03b8bb0fd118b2bb01fd11b4fd1b90234fd1,762293]
def s19d3:=(s19d3_0++(s19d3_1++s19d3_2))
def s19x3:=t16 s19d3
def s19d4_0:=mD WD WP 299 101 [0xf8401234f36b8fd1c1b80123f114f1601234fd121b8b912b4b0b9d412b0cbb9b5b902d5b0b90dc2b0d1b90b2ba1dab21da23c04b71da2340c7b50da23ce4bf0d,0xa234012fd269b0f92012b001fd158b20123fd26a4fd15901234fd15cb8deb8fd122b80123f214fd11e01234f94b8bad4b5cbbab5ba01d5b0ba01f01b0f03ba01,0xb012b43c04b712b4340c71b2f2f012b001b43c14bb01b434012f47b00123fa34b601234fd15db8b7d4b5b70b5d40f4fb2f22d40b2f2201b2f220b2d401fb7b2f,0x14d401b0f14012b0f1401b0cbd40124cb01234d4012c04d4123b0d4012ce4d1d40124d4012c14f03d40124b7012c04cb123b0]
def s19d4_1:=mD WD WP 323 115 [0xdc12c04bf0b50f1d23b0f0f01234f0f023c04f0f023401f012c04bb01b201f2c3b0f2301234f23013c04f230134d4012b20d7b501f1fb20123c04b7cb0124b7,0xcb1234b7cb124b7012ce4b7d10124b7012c14b7f03012401fa2234012f8fb0cb0dc124bfcb0b2cb01f01b0bbcb01b0f91012340fd26bb50123f594fd15e01234,0xfd26cb80c7dcb2d10c7b20c71f01b0f030c71b0f30012b002d53ce4bf02d53401d53c14bb01d534012fd26db00123fd26e4f1501234fd15fb8dc1f7db2f4301b,0x2f43dcb5f43b5bf0dcb5bf01b20dc1f90b0f350dc1b0f35012b0f3501b0d10dc124d1012340dc12ce40dc23b00dc12c14f030dc124fa1123ce4]
def s19d4_2:=mD WD WP 297 78 [0xf1e01234f1e123ce4f1e1234bf012ce4d1023b001f012b0bb01b201f953b0f1001234f10013ce4f100134fd1be012b20dcb501fd1bfb20123ce4bfd10124bfd1,0x234bfd1024bf012c14bff0301240fd11d1234012fd1c0b0d101f0124bbd101b01f012f7e34f27012b0f271f01b2f271b20f012f81b2f3d012b0f3d0f01b2f3d,0xb2bb01f01b2bb012b0f0301f0124f030123401f012c1401f013b0f7312b2f1901234f19123c14f1912340f7423c14f3e01234f3e023c14f3e0234bb012c14f0,0x3013b0f82012340c5b501f01b20123c14bbf030124bbf030134bbf030140fd118123401fd11bb2]
def s19d4:=(s19d4_0++(s19d4_1++s19d4_2))
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 83 114 [0xb90123401dab2ba01b2012b4b0d4012b00123c04b701234cbb80c7b5012d5b00dc12b00123ce4bf01234d1b801f01b20123c14bb01234f03b8]
def s19x5:=t16 s19d5
def s19d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 7:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zE 0 1 s19B s12B s12L (zE 0 2 s19B s12B s12L (zE 1 2 s19B s12B s12L (zN)))
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 45 16383 2 14 16384 16385 268435455 [128,256] [1,2,4,8,16,32,64,512,1024,2048,4096,8192,16384,32768] s19C1 s19K1
  have l2:=lSF2 s19d2 0 [] (dH s19P 0 0 []) c (LN0 true s19T 1)
  have n2:30=s19d2.length:=by decide +kernel
  have l3_0:=lSF2 s19d3_0 30 s19x2 (dH s19P 41 93 [0xb4fa4b1e1f0cfa5b5fa6b2e0f4eb2fa7b1c5b4f0db4c6b2f0eb5b6b5bcb4b6b5f0db1bcb5c5c6b2b4f0eb1bdf4ebe]) c l2 n2
  have l3_1:=lSF2 s19d3_1 30 s19x2 (dH s19P 46 98 [0xb1bef4ebdf0cbfbfb2f0cc0b2c0b4b8b8b5b9b9b1b2b1b2b4d7b5d8d7d8bafa8b3b3fa9b3b3faab4d9b4dadbb3badcb4dc]) c l2 n2
  have l3_2:=lSF2 s19d3_2 30 s19x2 (dH s19P 54 116 [0xbad9b4dbdab3f0cddf0cf23ddb3f23b3c7b4c7bbbabbb1b3b1b3b4debac1dec1b5dfbac2b5c2badfc8b5c8f00baf00b2b3b2b3b5f24bac3f24c3]) c l2 n2
  have l3:=(LNa l3_0 (LNa l3_1 l3_2))
  have n3:189=s19d3.length:=by decide +kernel
  have l4_0:=lSF2 s19d4_0 189 s19x3 (dH s19P 242 74 [0x1200c5f0df4f551c6c900f0e65b6bc1f4ff95ca001bdc97b6be2f4ff96ca00be2c97bcbd0f50f95cbbf00cb5ccc0b80f96f50cdc000cd5ccbfb9cacbcd00d7d,0x8f50cc00d98771da7b8b900dbdcf9780dd8ce1f23718c7bb101dece6c7c12f97f98cb11c12ce6bbdecadf118cfc2c81f98f99cd10f00f24f99c21cd18cfdfc3c,0xf1f515160f5266c8c3058c4c455f25f260f27f28f290f0ff2af0f5f53f29f10f548f25f2781f26f28f011d0f2bd08f55f01f56f570c4f29f01c4f53f55f58f59,0xf5ac9cef5bcccff0ff56f5cd1f2c0f2af57bdf10d0f2df11f2e1f54f2bde0c4f12f13076c4]) c l3 n3
  have l4_1:=lSF2 s19d4_1 189 s19x3 (dH s19P 256 51 [0xf14f02f03f15f2f0bff5df5e77f5ff600f15f5d0f30f31f127f15f59f12f61f62f32f63f61f33f341dff62f646f5ff3061f34f641f60f31f136f34f5af13f2ff,0x5e05185f352f6508f362f6610716f58f5bf67f68b6f35c7f36f37b8f38c80c0f69f6af03bcb8b11c2f39f3af33bbc8b27f371f6b06f380f6c10f6dbef16f5cb6,0xb9b11f6ec1f17f2dc7c3b200f9af6ffab0f70aaf716d222af04f18022f19d2b0f04f1a122f1ad2b0f18f1910f72f73faccaf3b22ad3f05f1bcbf0522ad3f3bd4,0xf9b5d3220f9cb0e0f1bd455f74f750f14f6d0f06f3cf3df145f76f3df77f7805ab7b7f74f06aa2f75f3cf1c2f1df3ef1daf02f16f3ff1c0f3db7f1cb7f76f40f,0x3ff79f7ac9ccd2f7bd3f77f7cf1df07d52f78f3ef1977f41f42]) c l3 n3
  have l4_2:=lSF2 s19d4_2 189 s19x3 (dH s19P 239 27 [0xd1f690f7df7ef437d1f40f43f7ff800f43b7f1e07b0b7f81f7ff1ff44f202f80f3bf45f41f7db0b02f20f452f42f7ef1eb0f20f2cf6af7af1e51f820f46052a,0x1f9daf832072b0f79f7bf84f85bcf46f04f83f86b9f87f1b2f88f05f89f44f18f1bb371f9e0f860f9fb0f8722f8af8bf1af07f04d4b3f08f47881f32f6e1f09f,0x48f21f328f81f8af49f21f08f09aa2f1ff8b2f47f48f4af1faf63f17f8cf4a08ad6d60f21f4ad6d6f49f8df8cf8ef8fcecfd2d3f906f91f0a61f11f391f0bf92,0xf4b6f11f7cf88f8df4bf91f0bb0b02d5f892f0af92f22b0d5f2ef3af8ef220f4bf22d606b0d60f9381f4c0f94a2f4d182a162b0f8ff90fa0fa1bbf4cf18f4dfa,0x2c3fa3d40fad61fa20faeb02fa3]) c l3 n3
  have l4:=(LNa l4_0 (LNa l4_1 l4_2))
  have n4:185=s19d4.length:=by decide +kernel
  have l5:=lSF2 s19d5 185 s19x4 (dH s19P 476 69 [0xe1c531f0dc6f0eb6bc4e000bd1bebfc02b8b94e00e1d7cbd8d900dacddbdc3ddf231c7bbdec111c540df11c2c8f00f24d703e011c3f51f522c4f25bdca3e01e,0x1f26f27f28cd4dd0f2911f0ff2af53f10f54f01d0f2bc6f55440f56f57f58c2f59331f5af5bf5cd1f2cbeccc3cff2df11d0d1f2ef12f13f14d8c9f26cef2df11,0xf02f03f2cf03f15f2f4f5d4bb0f5ef5ff60f30f313f613f101f62f32f63f2bf02d0f33b640f34f0031f64f02f35d95f278d0f02f65f36f66f67f68f37f38f03f,0x350f69c141f6af013d1f33bf7f516d1f03f65f36f66f39f3af6bf6cc53f6d0da0f2812e1f16f6ef17f9a9e022f6ff70f71f04c0caf52cb3dd0f189e02e1f19f1,0xa22f72f73f3bf05f1bd4c64f9b4f9cf74f750b8ccf15f39f06f3cf16f3d992f76f77f78b7f1cf6fd3f1df3ef06b7f3ff40dbc9f2ef674f794bb0f7af7bf7cf19,0xd2f1df3ef07d5f1cd5f41f429f7d9f052f7ef43f7ff3cf07b640f80f06f1ef1792f81f07f1fdc5f2ff3af1aaf06f07f44f20f45f82f460f9dc14d5f1f2f83d49,0xb7f1eb97f12f68f70b0b7d5f44f20f45f84f85c23f863f87f88f891c4cff30f6bf169f9e9f9ff8af8b2f71d3f41f84f08f47f09f48f21f49f08f09f0fcef13f3,0x73f4a3f101f8cd6f8df72d2f3ff829f8e9f052f8ff90f91f21f49f0af0bf48f0bf47f0af0031f92f1792f4bf08f22f0af93f2a8f31f6cf73af42f85f08f0af4c,0xf94f4d1fa0f0132fa1d49f0bf93f09f22f256f14f38f04b0f40f46f09f0bf4cf94f4d]) c l4 n4
  have n5:18=s19d5.length:=by decide +kernel
  have l6:=lSF2 s19d6 18 s19x5 (dH s19P 24 44 [0xc5f0d44c6f0e33b6bcbdbebfc099b8b9d7d8d9dadbdc]) c l5 n5
  exact lSr2 s19B l6

def s20T:=634048842186922
def s20R:=[0,1,2,3,4]
def s20E:=[(0,0,1),(1,12,14),(2,10,14),(3,1,9),(4,3,19)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(3425946675,6,[0,2,1,4],false),(4027576335,6,[0,1,2,4],false),(2863289685,7,[1,2,3,0],false),(3233857728,4,[0,3,4],false),(52428,4,[2,0,3],false),(61680,4,[1,0,3],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2),(2,0,2)]),(1,[(3,0,2),(2,0,2)]),(2,[(2,3,2),(3,3,2)]),(2,[(2,3,2),(1,2,3)]),(3,[]),(0,[(3,0,2)]),(4,[]),(1,[(3,0,2)]),(2,[(0,3,2),(1,4,0)]),(2,[(0,3,2),(3,4,0)]),(2,[(0,3,2),(1,4,1)]),(5,[]),(2,[(0,3,2),(3,4,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)]),(2,[(1,3,2),(0,0,4)]),(2,[(1,3,2),(0,1,4)]),(5,[(0,0,2)]),(4,[(0,0,2)]),(0,[]),(1,[]),(2,[(3,2,3)]),(2,[(2,2,3)]),(2,[(0,3,2)]),(2,[(1,3,2)]),(2,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[1,3,5,7,14,17],[0,2,4,6,8,9,10,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[4,6,2,11,5,7,28,23,26,3,33,21,22,24,29,31],[36,52,61,32,39,41,42,45,48,70,34,35,37,38,40,43],[44,47,50,51,15,16,63,64,67,68,76,69,91,30,49,53],[54,13,14,56,58,59,60,62,65,66,25,0,1,55,71,72],[73,74,75,46,77,78,79,80,81,82,8,9,10,12,17,18],[19,20,57,83,84,85,86,87,88,89,90,27]]
def s20d3:=mD WD WP 9 20 [0xb7fd1c2154b7fd1162b2]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 249 67 [0xf3613c054b7f3613b0fd1bb0b5b7fd12112b0b7b9dcb2b7f9f1b2fd26f013b00123fd2704de23c054b7de23b0fd1bd0b5b7f9412b0b7ba1f01b0b7fd1c312b0f,0xd271023b00123fd2724b7f222354b7f141b2b7cb12b0f140f4f3b0f220fb7b2f22f140b2f22fd1600234f2223c054f14fd1600134f1413c054f7f012b0f3fd40,0x124f7f12354f3fb701240f1df2c354f230f1db2f3f0f1d234f0f0f2c354f3ff0f0234f3f01f2cb0f3ff2301b0b7f7f1254cbb8b7f8eb5b7f6db5b7125fd2734f,0xd1c201354fd11602b201fd274b2fd275012340fd2762354fd277012340fb8f61354]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 314 126 [0xf42b902354f36b901b0f36b5fd1c1012b2fd121b8b9123c08b7b91238b90dcb2f9f01b20fd278b5f42123c08b7f421238deba0b2deb56ba01b2fd122012b0f94,0xb8ba123c08b7ba1238ba01f01b0fd1c3012b00fb3b56123c08b761238b7d4b5d40f4fb2f22d40b2f2201b2f220b2d401fb7b2f14d401b0f14012b0f1401b0cbd,0x4012b0fd160d401234d4012c054d4123b0d40dc128d401f01b0d40125c94fd123d401254b7012c08cb123b00f1db5f0f0b501f2cb2f2301b2f3f0123c04b7cb0,0x1254b7cb1238b7cb128b70dcb5b701f01b0b70125c94fd123b701254f8e01238f6db801f7db2f4301b2012f7eb0f27012b00fb8235c9401f61b2fd12301238]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 50 73 [0xb9012354f42b8bab86b8d4b80123c08b701238cbb80dcb501f01b201235c94fd123012354]
def s20x6:=t16 s20d6
def s20d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 8:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zE 1 3 s20B s14B s14L (zE 2 3 s20B s14B s14L (zE 0 4 s20B s19B s19L (zS 6 s20B s4B s4L (zS 2 s20B s5B s5L (zS 4 s20B s5B s5L (zN))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 28 67108863 6 26 67108864 (oL [4503599694479361,17592186306560,1024]) (oL [0xfffffffffffffff,0xfffffffffffffff,68719476735]) [2,8,32,128,16384,131072] [1,4,16,64,256,512,1024,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s20C1 s20K1
  have l3:=lSF2 s20d3 0 [] (dH s20P 0 0 []) c (LN0 true s20T 2)
  have n3:2=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 2 s20x3 (dH s20P 9 15 [0xf00f0126b3996b3]) c l3 n3
  have n4:49=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 49 s20x4 (dH s20P 197 58 [0x2006b340d2210b4600b3b4b840b8a040bfc020af000b5c1200c25210b9b500c1b9c305c3ba00bb5c420baf012c5bc2240c6f0f10c5bdd3f10c7c8c50bd5f1130,0xbcc6d3f12b6d4bc2e01c73b6d5d6d7f02c8d4d8900139d6d721322c9ca2e00d9dac9f13db4b701dcd9b70caf14cb5da03cc2dbdccbcc2d5d8dddeacdbace92ab,0x8bac3292c9ca220becd0f03ce4f04002f05f060502f070cff15cff1602]) c l4 n4
  have n5:64=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 64 s20x5 (dH s20P 329 2 [0x60e3b30d2b4b04b811210e06abf00c00010060e2b5b04c121e060e0c2b90e0410e5c30babb0c4b15c513210e0bbbcf0800c60030e3bb0bdb15d32331bb0e0c,0x7c80e0530b67b4d40e0d5f02d8c4f170e0d9dadbb7b21df772dc11cbccb6b7ddd6ded7cdceac2bcc7cbccd0beb2be89b0f03b0040f040b1f05b1050f0607d081,0x18f07b2b22b6df400b0500b1d081721bfb9f08c8b6d0cff09f0a72f0bc9f0ccaf0df0ebe8b500f18bd00f19b7df28b21b7becff09f0ab4f1af1bb5c00ddf0b40,0xe41e10e14010c4f1cf1dbdc60def0c0e350e01331005030cdf0d89782b21e2f1eb00401033133f1fb10503011d11e1d128b271001300311d11cef0e1211331d1,17]) c l5 n5
  have n6:12=s20d6.length:=by decide +kernel
  have l7:=lSF2 s20d7 12 s20x6 (dH s20P 38 53 [0x600b3d200b4b8abfc01f20710e1b50b001010c10b1010301c2b91]) c l6 n6
  exact lSr2 s20B l7

def s21T:=0x7e7e7e7e7e7e7e7e
def s21R:=[0,1,2]
def s21E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:List SD:=[]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s21d2:=mD WD WP 51 96 [0xb9da2401fd151401fd119401fd15040fd11714ba1b440fd15b240f96b50f57b5f260b50c7d54f3c124dfb8f71b8f83b8]
def s21x2:=t16 s21d2
def s21d3:=mD WD WP 44 64 [0xb9012401dab2f0201b2f42b8bab8012b44c401246b80c7b5012d54b30124d6b8]
def s21x3:=t16 s21d3
def s21d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 5:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zN
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s21C1 s21K1
  have l2:=lSF2 s21d2 0 [] (dH s21P 0 0 []) c (LN0 true s21T 1)
  have n2:15=s21d2.length:=by decide +kernel
  have l3:=lSF2 s21d3 15 s21x2 (dH s21P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s21d3.length:=by decide +kernel
  have l4:=lSF2 s21d4 12 s21x3 (dH s21P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s21B l4

def s22T:=0x2efe2efe2efe2efe
def s22R:=[0,1,2,3]
def s22E:=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(43605,5,[0,1,2],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0]]
def s22d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 5:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zE 0 3 s22B s21B s21L (zN)
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 1 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,4,8,16,32,64,128,512,1024,2048,8192] [1,256,4096,16384,32768] s22C1 s22K1
  have l4:=lSF2 s22d4 0 [] (dH s22P 2 3 [225]) c (LN0 true s22T 3)
  exact lSr2 s22B l4

def s23T:=0xead8ead8ead8ead8
def s23R:=[0,1,2,3]
def s23E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(61680,4,[0,3,1],true),(13107,4,[0,3,2],false),(61455,4,[0,1,2],false),(255,3,[1,2,0],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[]),(1,[]),(3,[])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[0,1,3,5,4,2,6,7]]
def s23d3:=mD WD WP 5 7 [252641844]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 17 19 [0x601340123c04b701234]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 6:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 4 s23B s4B s4L (zS 0 s23B s8B s8L (zE 2 3 s23B s10B s10L (zS 0 s23B s0B s0L (zN))))
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,64,128,512,2048,8192,16384,32768] [1,2,4,32,256,1024,4096] s23C1 s23K1
  have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
  have n3:1=s23d3.length:=by decide +kernel
  have l4:=lSF2 s23d4 1 s23x3 (dH s23P 7 8 [1966853]) c l3 n3
  have n4:3=s23d4.length:=by decide +kernel
  have l5:=lSF2 s23d5 3 s23x4 (dH s23P 21 24 [0x12210e2346740e11221220e1]) c l4 n4
  exact lSr2 s23B l5

def s24T:=0xeeeefbf0eeeefbf0
def s24R:=[0,1,2,3,4]
def s24E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,1,17)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(252645135,6,[4,0,3,1],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[4,5,6,7,8,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,10,16,20,24,28])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0]]
def s24d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 7:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 0 s24B s23B s23L (zN)
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [16,32,64,128,256,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,8,1024,65536,1048576,16777216,268435456] s24C1 s24K1
  have l6:=lSF2 s24d6 0 [] (dH s24P 2 5 [61409]) c (LN0 true s24T 5)
  exact lSr2 s24B l6

def s25T:=0x6e6e6e6e6e6e6e6e
def s25R:=[0,1,2]
def s25E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:List SD:=[]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0,1,2,3]]
def s25d1:=mD WD WP 6 9 [4184137492]
def s25x1:=t16 s25d1
def s25d2:=mD WD WP 12 19 [0xba014c4b80c7b5b30b5]
def s25x2:=t16 s25d2
def s25d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 4:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zN
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s25C1 s25K1
  have l1:=lSF2 s25d1 0 [] (dH s25P 0 0 []) c (LN0 true s25T 0)
  have n1:2=s25d1.length:=by decide +kernel
  have l2:=lSF2 s25d2 2 s25x1 (dH s25P 2 2 [1]) c l1 n1
  have n2:4=s25d2.length:=by decide +kernel
  have l3:=lSF2 s25d3 4 s25x2 (dH s25P 4 4 [291]) c l2 n2
  exact lSr2 s25B l3

def s26T:=0x838a838a838a838a
def s26R:=[0,1,2,3]
def s26E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(43690,4,[3,2,1],true),(65280,4,[1,2,0],true),(3855,3,[0,3,1],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,0)]),(1,[]),(2,[]),(0,[])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[1,3,7,8,9,15],[0,2,4,5,6,10,11,12,13,14])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[1,0,2,4,3,5,6]]
def s26d3:=mD WD WP 10 19 [0xf0301d54f03fd1b0124]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 16 21 [0x12d534b3012b0f030124]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 6:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 1 s26B s5B s5L (zS 8 s26B s25B s25L (zS 0 s26B s2B s2L (zN)))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,128,256,512,32768] [1,4,16,32,64,1024,2048,4096,8192,16384] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
  have n3:2=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 2 s26x3 (dH s26P 9 9 [13237227826]) c l3 n3
  have n4:3=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 3 s26x4 (dH s26P 19 20 [0x41412141010123520e66]) c l4 n4
  exact lSr2 s26B l5

def s27T:=0x1bf01bf01bf01bf0
def s27R:=[0,1,2,3]
def s27E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(52428,4,[0,2,3],false),(13107,4,[2,3,0],false),(21845,3,[2,3,1],false),(42405,4,[0,1,3],false),(65280,3,[2,1,0],true)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,0,2),(1,3,1)]),(1,[(3,2,1),(3,3,0)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(1,[(0,2,1)]),(2,[]),(0,[(3,0,2)]),(3,[]),(1,[(3,2,1)]),(0,[]),(1,[]),(4,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[4,2,5,6,3,8,11,0,12,7,13,14,9,10,1,15],[16,17]]
def s27d3:=mD WD WP 11 19 [0x1f8f34cbb8cbf6d1b2]
def s27x3:=t16 s27d3
def s27d4:=mD WD WP 23 36 [0x12b434d412b0cb0b8cbb501f01b5f0301b2]
def s27x4:=t16 s27d4
def s27d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 6:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 2 s27B s5B s5L (zS 0 s27B s25B s25L (zS 0 s27B s2B s2L (zE 0 2 s27B s13B s13L (zS 8 s27B s0B s0L (zN)))))
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [16,32,64,128,256,512,2048,4096] [1,2,4,8,1024,8192,16384,32768] s27C1 s27K1
  have l3:=lSF2 s27d3 0 [] (dH s27P 3 4 [30643]) c (LN0 true s27T 2)
  have n3:3=s27d3.length:=by decide +kernel
  have l4:=lSF2 s27d4 3 s27x3 (dH s27P 22 23 [0x1402304018935253ab02453]) c l3 n3
  have n4:6=s27d4.length:=by decide +kernel
  have l5:=lSF2 s27d5 6 s27x4 (dH s27P 30 38 [0x1b110b228292a62b0b401010b2101b1b566b6]) c l4 n4
  exact lSr2 s27B l5

def s28T:=0x9a9a9a9a9a9a9a9a
def s28R:=[0,1,2]
def s28E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:List SD:=[]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0,1,2,3,4]]
def s28d1:=mD WD WP 3 4 [54788]
def s28x1:=t16 s28d1
def s28d2:=mD WD WP 19 24 [0xc72401d54d6014d6024d604]
def s28x2:=t16 s28d2
def s28d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 4:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zN
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s28C1 s28K1
  have l1:=lSF2 s28d1 0 [] (dH s28P 0 0 []) c (LN0 true s28T 0)
  have n1:1=s28d1.length:=by decide +kernel
  have l2:=lSF2 s28d2 1 s28x1 (dH s28P 2 2 [0]) c l1 n1
  have n2:5=s28d2.length:=by decide +kernel
  have l3:=lSF2 s28d3 5 s28x2 (dH s28P 5 5 [4660]) c l2 n2
  exact lSr2 s28B l3

def s29T:=0x3e3e3e3e3e3e3e3e
def s29R:=[0,1,2]
def s29E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:List SD:=[]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,2,3]]
def s29d1:=mD WD WP 6 14 [8955871439706916]
def s29x1:=t16 s29d1
def s29d2:=mD WD WP 15 21 [0x1da24f021b512b44c4124]
def s29x2:=t16 s29d2
def s29d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 4:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zN
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s29C1 s29K1
  have l1:=lSF2 s29d1 0 [] (dH s29P 0 0 []) c (LN0 true s29T 0)
  have n1:2=s29d1.length:=by decide +kernel
  have l2:=lSF2 s29d2 2 s29x1 (dH s29P 2 2 [1]) c l1 n1
  have n2:4=s29d2.length:=by decide +kernel
  have l3:=lSF2 s29d3 4 s29x2 (dH s29P 4 4 [291]) c l2 n2
  exact lSr2 s29B l3

def s30T:=0x99ba99ba99ba99ba
def s30R:=[0,1,2,3]
def s30E:=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(61680,4,[3,1,0],true),(3855,4,[0,1,3],false),(13107,4,[2,0,3],false),(43605,4,[0,1,2],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,2,0)]),(2,[]),(3,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,3,4,5,7,8,11,12,15],[0,2,6,9,10,13,14])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,3,1,4,2,5,6]]
def s30d4:=mD WD WP 12 14 [0xd4012340123c04]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 6:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 4 s30B s5B s5L (zS 0 s30B s28B s28L (zS 0 s30B s29B s29L (zE 0 3 s30B s8B s8L (zN))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,128,256,2048,4096,32768] [1,4,64,512,1024,8192,16384] s30C1 s30K1
  have l4:=lSF2 s30d4 0 [] (dH s30P 5 5 [9218]) c (LN0 true s30T 3)
  have n4:2=s30d4.length:=by decide +kernel
  have l5:=lSF2 s30d5 2 s30x4 (dH s30P 18 23 [0x1e10e2256330e221e30e120]) c l4 n4
  exact lSr2 s30B l5

def s31T:=0x99b1bbb099b1bbb0
def s31R:=[0,1,2,3,4]
def s31E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(251662080,4,[4,1,0],true),(858993459,5,[2,3,4,0],false),(4042260480,4,[3,1,0],true),(252645135,6,[3,0,1,4],false),(572662306,3,[2,3,4],false),(16711680,3,[1,0,2],true),(4294901760,6,[3,2,1,0],true),(2857740885,6,[0,1,2,4],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,2,3)]),(2,[(1,0,1)]),(3,[(3,2,3),(3,4,0)]),(4,[]),(2,[]),(3,[(1,1,2),(3,2,3)]),(5,[]),(1,[(1,0,1)]),(6,[(1,3,2)]),(6,[(1,0,2)]),(0,[(3,1,0)]),(3,[(1,1,2)]),(6,[(2,3,2)]),(3,[(2,1,2)]),(1,[]),(3,[(3,2,3)]),(7,[]),(6,[]),(3,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[4,5,7,8,9,11,12,13,15,16,20,21,23,24,27,28,31],[0,1,2,3,6,10,14,17,18,19,22,25,26,29,30])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0,5,4,7,1,2,3,20,15,21,8,22,25,11,23,18],[24,28,26,27,9,33,6,10,12,13,14,29,30,31,32,16],[17,19]]
def s31d3:=mD WD WP 9 19 [0xf0b0f4fc14fd1c401b2]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 54 93 [0xd10dac154f0bfd1c5da234f0b0da3c14f0b0f4f23401f4fc154f0bd401c14fd1c401234fb401c154fd1c6f0b01c14]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 77 1 [0xd10da2354f0b0da23401da3c154f0201b201f4f238f0bd401234d401c154fb40123b0d101c18fd279f0b01234f0bfd1c5b5fd1c6f0bb5f0b0fd27ab2f0b013c1,4]
def s31x5:=t16 s31d5
def s31d6:=mD WD WP 27 38 [0x1da2354f0201b2d4b8d1b8f0b01234013c154]
def s31x6:=t16 s31d6
def s31d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 8:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 8 s31B s5B s5L (zS 0 s31B s22B s22L (zS 20 s31B s5B s5L (zS 0 s31B s26B s26L (zS 1 s31B s2B s2L (zS 16 s31B s2B s2L (zS 16 s31B s27B s27L (zE 0 3 s31B s30B s30L (zN))))))))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 20 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,128,256,512,2048,4096,8192,32768,65536,1048576,2097152,8388608,16777216,134217728,268435456,2147483648] [1,2,4,8,64,1024,16384,131072,262144,524288,4194304,33554432,67108864,536870912,1073741824] s31C1 s31K1
  have l3:=lSF2 s31d3 0 [] (dH s31P 0 0 []) c (LN0 true s31T 2)
  have n3:2=s31d3.length:=by decide +kernel
  have l4:=lSF2 s31d4 2 s31x3 (dH s31P 9 10 [19294390614]) c l3 n3
  have n4:9=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 9 s31x4 (dH s31P 74 95 [0x7295144b0bb7b03030b3b5b3416b100b53303e0b105b7b83b80030337a3ab94149bc16b616655b6b2b0ab1b2aa1166]) c l4 n4
  have n5:14=s31d5.length:=by decide +kernel
  have l6:=lSF2 s31d6 14 s31x5 (dH s31P 182 97 [0x2424e02e072e0b9905503002b9552b0bd442205503002be552422422b3bf004b53403010e12035530e02033b100b70e03322b80e03010e1403553783040e0380,0xb600c022c11e06116c2b2b2c34292486216b12b2241464b24861ba6c41ab0b3a0b70e515510e2b60e115151ba0e110e5]) c l5 n5
  have n6:6=s31d6.length:=by decide +kernel
  have l7:=lSF2 s31d7 6 s31x6 (dH s31P 44 55 [0x87980110b000c5b411b40110800b381b41b4b500b10c600101b4010]) c l6 n6
  exact lSr2 s31B l7

def s32T:=0xacf4acf4acf4acf4
def s32R:=[0,1,2,3]
def s32E:=[(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(52428,5,[2,3,0],true)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[0]]
def s32d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 6:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 2 s32B s12B s12L (zN)
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,16,32,64,128,1024,2048,8192,32768] [1,2,8,256,512,4096,16384] s32C1 s32K1
  have l5:=lSF2 s32d5 0 [] (dH s32P 2 5 [61312]) c (LN0 true s32T 4)
  exact lSr2 s32B l5

def s33T:=0xeac8f7c4eac8f7c4
def s33R:=[0,1,2,3,4]
def s33E:=[(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,2,18)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(13369548,4,[0,4,2],true),(1431655765,4,[1,2,3,4],false),(252645135,6,[0,4,3,1],false),(4042264335,6,[2,3,1,0],false),(4278255360,6,[4,1,0,2],true),(168430090,3,[4,3,1],false),(4294901760,4,[0,1,2,3],false),(43690,3,[2,3,1],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(2,2,0)]),(4,[]),(4,[(0,2,0),(3,4,1)]),(3,[(3,2,1)]),(2,[(3,3,2)]),(4,[(1,2,0),(0,1,4)]),(5,[]),(6,[]),(4,[(1,2,0),(3,3,4)]),(7,[]),(4,[(2,2,0),(3,2,0)]),(4,[(2,1,3)]),(2,[(0,0,3)]),(2,[(0,1,3)]),(2,[(0,0,1)]),(3,[]),(4,[(0,2,0)]),(4,[(1,2,0)]),(2,[(2,0,1)]),(4,[(2,2,0)]),(4,[(3,2,0)]),(2,[(2,3,1)])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[2,6,7,8,9,10,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,3,4,5,11,16,17,18,20,21,24,26,28])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,1,9,2,4,10,12,7,29,30,3,26,28,14,25,6],[27,33,34,31,32,35,15,16,17,37,38,39,5,8,11,13],[18,19,20,21,22,36,23,40,41,42,43,44,45,46,24]]
def s33d4:=mD WD WP 57 108 [0xfd1241354fd27b0b501fd161b2fb9d101b0ccb3f08134ccd1f08124fd27c01254b3013fd27d4b3fd1250134b3fd27e1354b3fd27fb5]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 124 67 [0xf08b912354f280b5b3c301b0d1c30128b30135f244d1012b00fd28012354fb901b0ccf081234ccb301354ccd10128fd28101238b3f0801b0d1f080128bdf0801,0x234f0db301354b30f3cb2fd1a8b30b2b3dfb5b30135f094fd162b301354b301cdb0]
def s33x5:=t16 s33d5
def s33d6:=mD WD WP 45 65 [0xb9012354f42b8c3b801235f244cc012354f08b8b301b0d1012b00ca123b0bd0b5]
def s33x6:=t16 s33d6
def s33d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 8:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 2 s33B s4B s4L (zS 0 s33B s15B s15L (zS 0 s33B s9B s9L (zE 2 4 s33B s32B s32L (zS 8 s33B s14B s14L (zS 1 s33B s0B s0L (zS 16 s33B s1B s1L (zS 1 s33B s0B s0L (zN))))))))
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 25 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,64,128,256,512,1024,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,8,16,32,2048,65536,131072,262144,1048576,2097152,16777216,67108864,268435456] s33C1 s33K1
  have l4:=lSF2 s33d4 0 [] (dH s33P 0 0 []) c (LN0 true s33T 3)
  have n4:11=s33d4.length:=by decide +kernel
  have l5:=lSF2 s33d5 11 s33x4 (dH s33P 63 88 [0x13a40c1b3ab47b0b5b4b13b040c2b0252c3b11216212e08c4989402b208b809102b20bbb20b9b6b7babcb20]) c l4 n4
  have n5:22=s33d5.length:=by decide +kernel
  have l6:=lSF2 s33d6 22 s33x5 (dH s33P 245 58 [0x101bb1301040e115160e01001b30e310322302040e1252610e2620e11e000b011bdc5113304101216611511bdb5c6b11512e18c7965b8020223232322b9040,0x41e200616130410121e05b6c8b7c9ba2e000ca32a3024e020011b32e01215b62becbbf6c022cccdcecf030e0b20e0ad0d1d20e5b58b7be0ef117e1b19babf0e7,0x77b4b4121266503bca306040e950e01221503d35305040e35c00e150e2]) c l5 n5
  have n6:10=s33d6.length:=by decide +kernel
  have l7:=lSF2 s33d7 10 s33x6 (dH s33P 39 50 [0xb300b03e10440b5b1893303b80e0400b9b60b7003303e10404]) c l6 n6
  exact lSr2 s33B l7

def s34T:=0xbcbcbcbcbcbcbcbc
def s34R:=[0,1,2]
def s34E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:List SD:=[]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,1,2,3]]
def s34d1:=mD WD WP 6 9 [65331846692]
def s34x1:=t16 s34d1
def s34d2:=mD WD WP 10 17 [0xb9124f42b8bab86b8]
def s34x2:=t16 s34d2
def s34d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 4:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zN
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s34C1 s34K1
  have l1:=lSF2 s34d1 0 [] (dH s34P 0 0 []) c (LN0 true s34T 0)
  have n1:2=s34d1.length:=by decide +kernel
  have l2:=lSF2 s34d2 2 s34x1 (dH s34P 2 2 [1]) c l1 n1
  have n2:4=s34d2.length:=by decide +kernel
  have l3:=lSF2 s34d3 4 s34x2 (dH s34P 4 4 [291]) c l2 n2
  exact lSr2 s34B l3

def s35T:=0x9bb09bb09bb09bb0
def s35R:=[0,1,2,3]
def s35E:=[(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(43690,4,[1,2,3],false),(61680,4,[3,1,0],true),(65280,4,[2,1,0],true),(13107,4,[2,3,0],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(1,[(2,2,0),(1,3,1)]),(1,[(1,1,0),(0,2,3)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,2)]),(0,[(0,0,2)]),(1,[]),(2,[(0,2,0)]),(2,[(3,1,0)]),(1,[(3,1,0)]),(3,[]),(1,[(2,2,0)]),(1,[(1,1,0)]),(3,[(0,2,0)]),(0,[]),(3,[(0,2,1)]),(1,[(0,2,0)])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[4,5,7,8,9,11,12,15],[0,1,2,3,6,10,13,14])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[6,9,4,13,17,20,22,7,11,25,21,10,23,33,12,24],[16,27,28,31,35,0,1,2,3,5,8,14,15,26,29,30],[18,19,32,34,36,37,38,39]]
def s35d3:=mD WD WP 17 35 [0xfd2820124fd28301340fd1572b2fd2841b5]
def s35x3:=t16 s35d3
def s35d4:=mD WD WP 82 25 [0xfd15a0123401fd119b2fd28501b201fd286b201f6eb2fd12201b2f94b8bad4b5d6ba01b001f4f2b0f1401b2d1d40124f8301234fd287b801fd156b2d6d10b2fb,0x401b20f6fb5f270b5012f81b0]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 18 31 [0xf0201234bab8d4b8d6b8d1b801f01b2]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 7:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 1 s35B s34B s34L (zS 4 s35B s5B s5L (zS 8 s35B s5B s5L (zS 0 s35B s25B s25L (zN))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 20 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [16,32,128,256,512,2048,4096,32768] [1,2,4,8,64,1024,8192,16384] s35C1 s35K1
  have l3:=lSF2 s35d3 0 [] (dH s35P 4 8 [3132865725]) c (LN0 true s35T 2)
  have n3:4=s35d3.length:=by decide +kernel
  have l4:=lSF2 s35d4 4 s35x3 (dH s35P 32 40 [0x2be057bf1a1b020b0220227288080b363c0b12c1]) c l3 n3
  have n4:20=s35d4.length:=by decide +kernel
  have l5:=lSF2 s35d5 20 s35x4 (dH s35P 124 27 [0x3322511a600b132233113b45322900c2b5b52112b641b71b0003c363911c422c54b6420020b80c6522c71131b200c822b7131e03b918622c900b211ca3077b80,0x3b930e1b392cb23cc3b20010e21]) c l4 n4
  have n5:6=s35d5.length:=by decide +kernel
  have l6:=lSF2 s35d6 6 s35x5 (dH s35P 24 26 [0x3453a1146004311b1300b49001]) c l5 n5
  exact lSr2 s35B l6

def s36T:=0xebefef00ebefef00
def s36R:=[0,1,2,3,4]
def s36E:=[(0,12,13),(1,12,14),(2,8,12),(3,0,8),(4,0,16)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(1145324612,4,[2,3,4],false),(1431655765,7,[1,2,3,4],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,27,29,30,31],[0,1,2,3,4,5,6,7,12,20,26,28])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[1,0]]
def s36d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 8:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 2 s36B s34B s34L (zS 0 s36B s35B s35L (zN))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 2 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [256,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608,16777216,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,8,16,32,64,128,4096,1048576,67108864,268435456] s36C1 s36K1
  have l7:=lSF2 s36d7 0 [] (dH s36P 34 35 [0x110110100100101010100101010101010e9]) c (LN0 true s36T 6)
  exact lSr2 s36B l7

def s37T:=0xeadaeadaeadaeada
def s37R:=[0,1,2,3]
def s37E:=[(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(13107,4,[0,3,2],false),(61680,4,[0,3,1],true),(255,4,[1,0,2],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,3,4,6,7,9,11,13,14,15],[0,2,5,8,10,12])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[0,1,2]]
def s37d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 6:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zS 0 s37B s28B s28L (zS 4 s37B s4B s4L (zS 0 s37B s34B s34L (zN)))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 3 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,64,128,512,2048,8192,16384,32768] [1,4,32,256,1024,4096] s37C1 s37K1
  have l5:=lSF2 s37d5 0 [] (dH s37P 13 19 [0xe11e12e10e210e31e3]) c (LN0 true s37T 4)
  exact lSr2 s37B l5

def s38T:=0xeaafc8cceaafc8cc
def s38R:=[0,1,2,3,4]
def s38E:=[(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(3435921408,4,[2,3,0],true),(15728880,3,[0,1,4],false),(3425946675,6,[1,0,4,2],false),(1431655765,6,[1,2,3,4],false),(4278255360,4,[0,1,2,4],false),(4042264335,7,[0,1,2,3],false),(3284386755,6,[1,0,4,3],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(3,0,2)]),(3,[(0,0,2),(3,4,3)]),(3,[(1,1,2)]),(4,[]),(2,[(3,3,0)]),(3,[(0,0,1)]),(3,[(0,0,2)]),(3,[(0,1,2)]),(5,[(2,2,3)]),(5,[(0,2,3)]),(2,[]),(3,[(2,1,2)]),(3,[(3,1,2)]),(6,[]),(5,[(3,2,3)]),(3,[(0,2,3)]),(3,[(3,2,3)]),(3,[]),(5,[])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[2,3,6,7,11,14,15,16,17,18,19,21,23,25,27,29,30,31],[0,1,4,5,8,9,10,12,13,20,22,24,26,28])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[1,0,5,3,4,19,7,21,18,10,2,22,8,9,12,14],[26,17,6,23,24,11,25,15,13,16,20,27,28]]
def s38d4:=mD WD WP 6 9 [64856986452]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 34 51 [0xc713c154bb0c7138fd28801234f3d012354f19b5d2f03012b0]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 38 56 [0xc7123540dcb501f01b20123c18bb01238f03b8012fd289b0d2012b0]
def s38x6:=t16 s38d6
def s38d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 8:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 18 s38B s4B s4L (zS 4 s38B s0B s0L (zE 1 3 s38B s23B s23L (zS 0 s38B s26B s26L (zS 8 s38B s1B s1L (zE 2 4 s38B s11B s11L (zE 1 2 s38B s37B s37L (zN)))))))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 21 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,64,128,2048,16384,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,16,32,256,512,1024,4096,8192,1048576,4194304,16777216,67108864,268435456] s38C1 s38K1
  have l4:=lSF2 s38d4 0 [] (dH s38P 0 0 []) c (LN0 true s38T 3)
  have n4:1=s38d4.length:=by decide +kernel
  have l5:=lSF2 s38d5 1 s38x4 (dH s38P 22 25 [0x7101a0330e0400270020e22b7]) c l4 n4
  have n5:6=s38d5.length:=by decide +kernel
  have l6:=lSF2 s38d6 6 s38x5 (dH s38P 186 105 [0x3636e201e002a01e301e07b0110b1300b1b10010e11e401b81101e000110b2300b2b2001b910e21190e1ba004403040040bb7002b31010e6291103020a110e22,0x1100bd20b00e3b403011bc0e21190b4b400b70e1be00b50b60b630b601e30e31101e1038231e221b3200ba1101882881e22b501e0]) c l5 n5
  have n6:8=s38d6.length:=by decide +kernel
  have l7:=lSF2 s38d7 8 s38x6 (dH s38P 41 52 [0x4115455455455455411571bc1b01b31e2b8b9bbb5bf119c011c1]) c l6 n6
  exact lSr2 s38B l7

def s39T:=0xeeeafff0eeeafff0
def s39R:=[0,1,2,3,4]
def s39E:=[(0,16,17),(1,20,22),(2,0,4),(3,0,8),(4,1,17)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(50529027,3,[0,3,4],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,16,18,20,24,28])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[0]]
def s39d4:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 5:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 0 s39B s0B s0L (zN)
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 1 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,8,65536,262144,1048576,16777216,268435456] s39C1 s39K1
  have l4:=lSF2 s39d4 0 [] (dH s39P 1 1 [0]) c (LN0 true s39T 3)
  exact lSr2 s39B l4

def s40T:=0x8e8e8e8e8e8e8e8e
def s40R:=[0,1,2]
def s40E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:List SD:=[]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:List (List Nat):=[]
def s40d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 4:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zN
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s40C1 s40K1
  have l3:=lSF2 s40d3 0 [] (dH s40P 0 0 []) c (LN0 true s40T 2)
  exact lSr2 s40B l3

def s41T:=0xa8aea8aea8aea8ae
def s41R:=[0,1,2,3]
def s41E:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:=[(3855,4,[0,1,3],false)]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[1,2,3,5,7,11,13,15],[0,4,6,8,9,10,12,14])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,15,13,14]]
def s41d3:=mD WD WP 65 109 [0x1db34012f114fd1210124f92013401fd15824fd15901b20fd1542340d7b501f17b20fa22b2f8e0b501f8fb201f90b2f1001b2bfd1024]
def s41x3:=t16 s41d3
def s41d4:=mD WD WP 49 70 [0xb90123401dab2f0201b2f42b8d4b80123c04b701234cbb80dcb50123ce4bf01234d1b8]
def s41x4:=t16 s41d4
def s41d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 6:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zS 0 s41B s40B s40L (zN)
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,32,128,2048,8192,32768] [1,16,64,256,512,1024,4096,16384] s41C1 s41K1
  have l3:=lSF2 s41d3 0 [] (dH s41P 0 0 []) c (LN0 true s41T 2)
  have n3:15=s41d3.length:=by decide +kernel
  have l4:=lSF2 s41d4 15 s41x3 (dH s41P 22 28 [0x102304567890ab0b10b300b4b2b2]) c l3 n3
  have n4:12=s41d4.length:=by decide +kernel
  have l5:=lSF2 s41d5 12 s41x4 (dH s41P 18 23 [0x12340e156780e39ab0b10e3]) c l4 n4
  exact lSr2 s41B l5

def s42T:=0xeac0eaeeeac0eaee
def s42R:=[0,1,2,3,4]
def s42E:=[(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:=[(202116108,3,[4,3,0],true),(2779096485,6,[0,1,3,4],false)]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,22,23,25,27,29,30,31],[0,4,8,10,12,16,17,18,19,20,21,24,26,28])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:=[[0,1]]
def s42d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 6:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zS 2 s42B s2B s2L (zE 0 2 s42B s41B s41L (zN))
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 2 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,4,8,32,64,128,512,2048,8192,16384,32768,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,16,256,1024,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456] s42C1 s42K1
  have l5:=lSF2 s42d5 0 [] (dH s42P 4 4 [17]) c (LN0 true s42T 4)
  exact lSr2 s42B l5

def s43T:=0xeadfeadaeadfeada
def s43R:=[0,1,2,3,4]
def s43E:=[(0,0,1),(1,5,7),(2,0,4),(3,4,12),(4,0,16)]
theorem s43B:bOK s43T s43R s43E=true:=by decide +kernel
def s43Z:=[(61680,4,[0,3,1],true),(858993459,6,[0,3,4,2],false),(4294901760,6,[3,2,0,1],true),(2779096485,5,[0,1,4,3],false),(1431655765,4,[2,1,4,3],false),(65535,6,[0,1,2,3],false),(3342387,4,[4,0,2],false)]
def s43C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,0)]),(1,[]),(2,[]),(3,[(3,1,0)]),(2,[(3,2,1),(3,3,1)]),(0,[]),(4,[]),(2,[(1,2,0),(3,3,4)]),(5,[(1,0,3),(3,1,4)]),(1,[(1,0,1),(2,3,1)]),(2,[(1,2,0),(0,1,4)]),(1,[(3,0,3)]),(1,[(0,0,3)]),(6,[]),(5,[(3,1,2),(2,4,3)]),(2,[(0,2,1)]),(3,[]),(2,[(3,2,1)]),(2,[(1,2,0)]),(5,[(1,0,3)]),(2,[(2,2,0)]),(5,[(2,0,3)]),(2,[(3,3,1)]),(2,[(2,1,0)]),(5,[])]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[1,3,4,6,7,9,11,13,14,15,16,17,18,19,20,22,23,25,27,29,30,31],[0,2,5,8,10,12,21,24,26,28])
def s43C1:=t16 s43t.cuts
def s43K1:=t16 (s43t.kws.map mK)
def s43P:=[[0,5,13,1,2,6,4,3,27,7,8,26,28,29,30,11],[16,25,9,18,19,22,24,12,31,17,32,35,23,10,14,15],[33,34,20,21,36,37,38,39,40,41,42]]
def s43d4:=mD WD WP 29 62 [0xfd28a02354d66f83b2fd1ae02b20fd1adb50fd28bb5d60f1fb2d602fd153b0]
def s43x4:=t16 s43d4
def s43d5:=mD WD WP 85 14 [0x123f21540123f728d66038bb601b2d6023c08f0fb8f0f0238bb012c0b001f2c23801f1fb2b7d60b2fd15ab8d60f71b2fd1afd60b2d6f83b5d6023fd1558fd28,0xcd602380f501b2]
def s43x5:=t16 s43d5
def s43d6:=mD WD WP 28 36 [0xba0123546b80123c08b701238d60b2bb01b5]
def s43x6:=t16 s43d6
def s43d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43L:Lw true s43R s43T 8:=by
  have z:∀ s∈s43Z,SP true s43R s43T s:=zS 4 s43B s4B s4L (zS 0 s43B s30B s30L (zS 16 s43B s14B s14L (zE 0 2 s43B s16B s16L (zS 0 s43B s15B s15L (zS 0 s43B s37B s37L (zS 0 s43B s29B s29L (zN)))))))
  have tp:TP true s43R s43T s43t:=mTP2 z
  have c:=mDC2 s43B tp 25 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [2,8,16,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,4,32,256,1024,4096,2097152,16777216,67108864,268435456] s43C1 s43K1
  have l4:=lSF2 s43d4 0 [] (dH s43P 1 1 [0]) c (LN0 true s43T 3)
  have n4:7=s43d4.length:=by decide +kernel
  have l5:=lSF2 s43d5 7 s43x4 (dH s43P 85 99 [0x3b64040337b06100776161518b16039a8b29a9a9a9a50b703840c2b3400b360b460070360bc60703bd260b0260260b7c340]) c l4 n4
  have n5:18=s43d5.length:=by decide +kernel
  have l6:=lSF2 s43d6 18 s43x5 (dH s43P 217 20 [0x3bc53515b652054e0101100551e2c41003b4b43512b0b520b54e01015070be1e0b4181b111be15252e0b8b92b222323232b3bd2bfc50b50b8b955220b84e0b,0x901553253500c652054e05015e02552c0c7c822c9cacbcc3e02cdce206ba6011010182b2c0206ba6011010e0100106ba6015cfb553223210e0c14e01011b1bf2,0xc11b712112001e002101]) c l5 n5
  have n6:6=s43d6.length:=by decide +kernel
  have l7:=lSF2 s43d7 6 s43x6 (dH s43P 28 42 [0x3e1b611b028b124e2bb3e2b23e521b314e2bb4e2bb]) c l6 n6
  exact lSr2 s43B l7

def s44T:=0xaefcfff4aefcfff4
def s44R:=[0,1,2,3,4]
def s44E:=[(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,3,19)]
theorem s44B:bOK s44T s44R s44E=true:=by decide +kernel
def s44Z:=[(3435973836,7,[2,3,4,0],true)]
def s44C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[2,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,29,31],[0,1,3,16,17,24,28,30])
def s44C1:=t16 s44t.cuts
def s44K1:=t16 (s44t.kws.map mK)
def s44P:=[[0]]
def s44d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s44L:Lw true s44R s44T 8:=by
  have z:∀ s∈s44Z,SP true s44R s44T s:=zS 2 s44B s19B s19L (zN)
  have tp:TP true s44R s44T s44t:=mTP2 z
  have c:=mDC2 s44B tp 1 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,2147483648] [1,2,8,65536,131072,16777216,268435456,1073741824] s44C1 s44K1
  have l7:=lSF2 s44d7 0 [] (dH s44P 2 5 [61313]) c (LN0 true s44T 6)
  exact lSr2 s44B l7

def s45T:=0x9bba9bba9bba9bba
def s45R:=[0,1,2,3]
def s45E:=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem s45B:bOK s45T s45R s45E=true:=by decide +kernel
def s45Z:=[(61680,4,[3,1,0],true),(65280,4,[2,1,0],true),(13107,5,[0,2,3],false),(42405,4,[0,1,3],false),(43605,4,[0,1,2],false)]
def s45C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,2,0),(1,3,1)]),(0,[(0,2,0)]),(1,[(0,2,0)]),(2,[(3,0,1),(3,3,2)]),(2,[(3,0,2),(3,3,1)]),(0,[(2,2,0)]),(2,[(0,0,1)]),(3,[]),(0,[]),(2,[(3,0,1)]),(1,[]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[1,3,4,5,7,8,9,11,12,15],[0,2,6,10,13,14])
def s45C1:=t16 s45t.cuts
def s45K1:=t16 (s45t.kws.map mK)
def s45P:=[[1,2,3,10,6,7,8,15,12,16,11,9,13,14,4,20],[17,18,19,24,0,5,21,22,23,25,26]]
def s45d3:=mD WD WP 5 9 [4246041140]
def s45x3:=t16 s45d3
def s45d4:=mD WD WP 50 81 [0xfd12201234f94b80fb3b50fb3124601f0134f14012b0f6db8f6d01b0cb01f0124012f7e34f27012b0]
def s45x4:=t16 s45d4
def s45d5:=mD WD WP 16 25 [0xba012346b8d4b8cbb801f01b2]
def s45x5:=t16 s45d5
def s45d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s45L:Lw true s45R s45T 7:=by
  have z:∀ s∈s45Z,SP true s45R s45T s:=zS 4 s45B s5B s5L (zS 8 s45B s5B s5L (zS 0 s45B s21B s21L (zE 0 2 s45B s28B s28L (zE 0 3 s45B s28B s28L (zN)))))
  have tp:TP true s45R s45T s45t:=mTP2 z
  have c:=mDC2 s45B tp 16 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,128,256,512,2048,4096,32768] [1,4,64,1024,8192,16384] s45C1 s45K1
  have l3:=lSF2 s45d3 0 [] (dH s45P 1 2 [185]) c (LN0 true s45T 2)
  have n3:1=s45d3.length:=by decide +kernel
  have l4:=lSF2 s45d4 1 s45x3 (dH s45P 20 24 [0x12202110b3b31b3009210ba]) c l3 n3
  have n4:11=s45d4.length:=by decide +kernel
  have l5:=lSF2 s45d5 11 s45x4 (dH s45P 117 14 [0x244255911b560054e111002b05254551315b6b750506b0e0b46112aa2900bb833118aa3a00112b182580608bcbd838131b1b13b1b839bebf56b43b82b22b26,0xb23b2110e01610]) c l4 n4
  have n5:5=s45d5.length:=by decide +kernel
  have l6:=lSF2 s45d6 5 s45x5 (dH s45P 28 32 [0x4774966b5b633b7467477437477b4636]) c l5 n5
  exact lSr2 s45B l6

def s46T:=0xebefefccebefefcc
def s46R:=[0,1,2,3,4]
def s46E:=[(0,12,13),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
theorem s46B:bOK s46T s46R s46E=true:=by decide +kernel
def s46Z:=[(84215045,5,[1,3,4],false),(1431655765,7,[1,2,3,4],false)]
def s46C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,27,29,30,31],[0,1,4,5,12,20,26,28])
def s46C1:=t16 s46t.cuts
def s46K1:=t16 (s46t.kws.map mK)
def s46P:=[[0,1]]
def s46d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s46L:Lw true s46R s46T 8:=by
  have z:∀ s∈s46Z,SP true s46R s46T s:=zS 0 s46B s21B s21L (zS 0 s46B s45B s45L (zN))
  have tp:TP true s46R s46T s46t:=mTP2 z
  have c:=mDC2 s46B tp 2 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,64,128,256,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608,16777216,33554432,134217728,536870912,1073741824,2147483648] [1,2,16,32,4096,1048576,67108864,268435456] s46C1 s46K1
  have l7:=lSF2 s46d7 0 [] (dH s46P 8 14 [0xef401e50e51e1]) c (LN0 true s46T 6)
  exact lSr2 s46B l7

def rT:=0xffa7efafffa7cc04
def rR:=[0,1,2,3,4,5]
def rE:=[(0,2,3),(1,0,2),(2,2,6),(3,3,11),(4,0,16),(5,0,32)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0x88008800880088,3,[2,5,4],false),(0x3030303030303030,4,[0,4,3,5],false),(0xa0a0a0a0a0a0a0a,5,[3,5,4,1],false),(4042322160,4,[3,4,0,1],false),(0x9999999999999999,9,[0,3,4,2,5],false),(0xffffffff00000000,8,[2,1,4,0,3],true),(0xa000a000a000a,3,[5,4,1],false),(0xf000f000f000f,5,[5,4,1,0],false),(16711680,4,[1,2,0],true),(3435921408,4,[0,2,3],true),(0xf0f00f0ff0f00f0f,7,[3,0,5,1,2],false),(93823560602965,4,[1,3,5,2],false),(0xff00ff00ff00ff,8,[0,2,5,4,1],false),(876173328588,3,[2,0,5],true),(0xcccc3333cccc3333,8,[0,1,3,5,2],false),(0xcccccccc33333333,8,[3,0,2,1,4],false),(0x1111111111111111,4,[4,3,5,2],false),(168430090,3,[3,4,1],false),(0xcc00cc00cc00cc,6,[4,5,2,0],true),(0xcccc000000000000,4,[0,2,3],true),(4294967295,8,[3,4,0,2,1],false),(983055,3,[4,1,0],false),(0xc3c3c3c3c3c3c3c3,5,[3,0,4,5,1],false),(0xffff0000ffff,6,[5,1,3,0,2],false),(0xaaaa5555aaaa5555,8,[0,3,1,2,5],false),(0xf00ff00ff00ff00f,8,[2,5,4,1,0],false),(0xff000000000000,4,[1,2,0],true),(0xaaaaaaaa55555555,8,[3,0,2,1,4],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,2,1)]),(3,[]),(4,[(3,0,3),(2,0,3),(1,2,4),(3,5,7)]),(2,[(3,2,1)]),(5,[(1,3,0),(3,3,0),(2,5,4)]),(6,[]),(7,[(0,3,2)]),(8,[]),(9,[(2,1,2)]),(10,[(3,1,4),(1,4,2)]),(7,[(1,1,0)]),(11,[]),(9,[(2,0,2),(2,1,2)]),(2,[(2,3,0)]),(12,[(0,0,3),(1,5,1),(2,4,1),(1,3,2)]),(12,[(2,4,1),(0,5,3),(1,3,2),(3,6,7)]),(12,[(3,1,3),(3,5,0),(3,6,4),(1,3,2)]),(8,[(2,0,1)]),(5,[(0,3,1),(3,3,0)]),(5,[(0,3,1),(1,5,0),(2,6,4)]),(4,[(1,0,3),(0,5,1),(1,2,4)]),(13,[]),(4,[(1,0,3),(2,5,1),(1,2,4)]),(8,[(0,2,0)]),(5,[(2,0,4),(3,5,1)]),(4,[(1,0,3),(2,0,2)]),(4,[(1,0,3),(3,2,4)]),(7,[(3,1,0)]),(5,[(0,3,0),(3,5,0),(3,5,2)]),(5,[(3,3,0),(2,1,0)]),(5,[(0,3,0),(3,5,2),(1,3,0)]),(5,[(0,3,0),(1,3,0),(3,5,6)]),(5,[(0,3,0),(1,3,0),(2,6,4)]),(2,[]),(4,[(2,0,3),(3,0,3),(1,2,4)]),(5,[(1,3,0),(3,3,0)]),(4,[(3,0,3),(1,2,4),(3,5,6)]),(5,[(1,3,0),(0,1,0),(3,6,2)]),(4,[(1,0,3),(2,5,2),(1,2,4)]),(12,[(1,0,1),(2,4,1),(3,6,0)]),(12,[(1,0,1),(2,4,1),(1,3,2)]),(12,[(1,0,1),(2,4,1),(3,3,2)]),(14,[(1,0,4),(2,5,2)]),(15,[(1,1,2),(2,5,0)]),(12,[(1,0,1),(3,1,3),(1,3,2)]),(12,[(1,0,1),(1,3,2)]),(16,[]),(5,[(1,3,0),(2,0,4),(3,6,1)]),(17,[]),(18,[(1,0,1)]),(18,[(3,0,1)]),(7,[]),(5,[(1,3,0),(2,5,4),(0,5,2)]),(5,[(1,3,0),(2,5,4),(2,5,2)]),(12,[(1,0,1),(3,3,2)]),(5,[(2,3,0),(3,3,0)]),(19,[]),(20,[(3,2,3),(2,4,3),(3,6,1)]),(4,[(2,0,3),(3,0,3),(3,2,4)]),(5,[(3,3,0),(2,3,4),(2,0,4)]),(4,[(3,0,3),(3,2,4),(1,6,5)]),(4,[(3,0,3),(2,0,3),(3,6,2)]),(4,[(3,0,3),(2,0,3),(3,6,2),(3,2,4)]),(4,[(3,0,3),(1,3,1),(1,2,4),(3,5,7)]),(5,[(3,3,0),(2,0,4),(3,6,1)]),(5,[(3,4,2),(3,5,3),(1,6,0)]),(20,[(3,2,3),(3,5,1)]),(21,[]),(20,[(3,2,3),(2,4,3)]),(12,[(2,4,1),(0,0,3),(1,3,2)]),(5,[(1,3,4),(2,1,4),(0,5,2)]),(5,[(2,3,4),(3,5,1),(3,6,2)]),(20,[(2,2,0),(3,5,4),(3,6,1)]),(20,[(2,2,0),(3,5,4)]),(5,[(2,3,4),(3,5,1)]),(12,[(3,0,4),(1,3,2),(3,5,6)]),(12,[(3,0,4),(3,3,2),(1,6,5)]),(12,[(0,0,3),(1,5,1),(2,4,1)]),(12,[(0,0,3),(1,5,1),(1,3,2)]),(22,[(1,2,3)]),(18,[(1,0,1),(0,3,4)]),(18,[(3,0,1),(3,4,3)]),(18,[(0,3,2)]),(12,[(2,4,1),(3,5,3),(3,3,2)]),(12,[(2,4,1),(0,5,3),(1,3,2)]),(5,[(2,1,4),(2,0,4),(3,6,2)]),(12,[(3,1,3),(3,5,0),(3,6,4)]),(12,[(3,1,3),(3,5,0),(1,3,2)]),(20,[(2,3,0),(3,5,4),(3,6,1)]),(18,[(2,3,2)]),(4,[(3,0,3),(2,0,3)]),(5,[(0,3,0),(3,5,1)]),(23,[]),(5,[(0,3,1),(0,5,0)]),(20,[(0,2,3),(3,5,4)]),(20,[(0,2,4),(3,2,3)]),(24,[(3,0,3)]),(5,[(0,3,1),(1,5,0)]),(10,[]),(4,[(1,0,3),(2,5,1)]),(4,[(1,0,3),(1,2,4)]),(5,[(0,3,1),(2,5,0)]),(5,[(0,3,1),(3,5,0)]),(4,[(1,0,1),(2,0,2)]),(5,[(0,3,1),(1,5,4)]),(20,[(0,2,4),(1,5,0)]),(18,[]),(5,[(0,3,1),(2,5,4)]),(20,[(0,2,4),(2,5,0)]),(24,[(2,0,2)]),(9,[]),(18,[(2,3,0)]),(5,[(1,3,4)]),(5,[(1,0,4)]),(5,[(0,3,1),(0,3,0)]),(20,[(0,2,4),(0,2,3)]),(4,[(3,0,3),(1,2,4)]),(4,[(3,0,3),(3,2,4)]),(5,[(0,3,0),(3,5,3)]),(5,[(0,3,0),(3,5,0)]),(5,[(0,3,0),(1,5,4),(1,3,0)]),(5,[(0,3,0),(1,5,4)]),(12,[(3,1,3),(3,5,0)]),(5,[(0,3,0),(1,5,2)]),(5,[(0,3,0),(3,5,2)]),(5,[(0,3,0),(1,3,0)]),(4,[(0,0,3),(1,0,2)]),(4,[(0,0,3),(1,2,4)]),(4,[(0,0,3),(3,2,4)]),(9,[(1,0,2)]),(5,[(0,3,0),(1,3,4)]),(5,[(0,3,0),(2,3,4)]),(14,[(3,0,4)]),(24,[(1,0,3),(2,5,1)]),(20,[(1,2,3),(2,2,0),(2,5,0)]),(5,[(1,3,0),(1,0,4)]),(5,[(1,3,0),(2,5,4)]),(20,[(1,2,3),(2,5,0)]),(20,[(1,2,3),(0,2,1),(2,5,0)]),(5,[(1,3,0),(2,1,0)]),(5,[(1,3,0),(0,1,0)]),(4,[(1,0,3),(2,5,2)]),(4,[(2,0,3),(1,5,2)]),(4,[(2,0,3),(1,2,4)]),(12,[(1,0,1),(2,4,1)]),(5,[(1,3,0),(0,1,5)]),(20,[(1,2,3),(0,4,5)]),(4,[(2,0,1),(1,2,4)]),(4,[(2,0,1),(3,2,4)]),(5,[(1,3,0),(2,0,4)]),(15,[(1,1,2)]),(12,[(1,0,1),(3,1,3)]),(4,[(1,0,2),(1,2,4)]),(4,[(1,0,2),(3,2,4)]),(4,[(1,0,3),(2,0,2),(2,5,1)]),(4,[(2,0,2),(1,2,4)]),(4,[(2,0,2),(3,2,4)]),(12,[(1,0,1)]),(5,[(1,3,0),(2,0,4),(3,6,2)]),(5,[(1,3,0),(0,0,2),(2,1,6)]),(5,[(1,3,0),(0,0,2)]),(12,[(0,0,3),(1,5,1)]),(5,[(1,3,0),(3,0,2)]),(5,[(1,3,0),(0,5,4)]),(5,[(1,3,0),(0,5,4),(0,5,2)]),(5,[(1,3,0),(1,5,4)]),(4,[(1,0,3),(2,5,1),(3,2,4)]),(5,[(1,3,0),(0,5,2)]),(5,[(1,3,0),(2,5,2)]),(5,[(2,3,0),(3,5,1)]),(5,[(2,3,0),(1,5,4)]),(12,[(2,0,1),(1,3,2)]),(12,[(2,0,1),(3,3,2)]),(5,[(2,3,0),(2,5,4)]),(5,[(2,3,0),(3,5,2),(2,1,6)]),(5,[(3,3,0),(3,5,1)]),(20,[(3,2,3),(3,5,4)]),(5,[(3,3,0),(1,5,4)]),(5,[(3,3,0),(3,5,2)]),(5,[(3,3,0),(3,0,2)]),(20,[(3,2,3),(3,3,1)]),(20,[(3,2,3)]),(5,[(3,3,0)]),(20,[(1,2,0),(2,4,0)]),(5,[(3,3,0),(1,3,4)]),(5,[(2,3,4),(0,5,2)]),(5,[(3,3,0),(2,3,4)]),(5,[(2,3,4),(2,3,2)]),(9,[(2,0,2)]),(20,[(2,2,0),(2,3,0)]),(5,[(0,3,2),(1,5,4)]),(20,[(0,2,1)]),(5,[(0,3,2)]),(5,[(3,3,0),(1,0,4)]),(5,[(3,3,0),(0,1,0),(3,6,2)]),(5,[(3,3,0),(0,1,0)]),(4,[(3,0,3),(2,0,2)]),(25,[(2,3,0),(2,3,2)]),(20,[(2,4,0),(2,3,0)]),(25,[(2,3,0),(1,2,1)]),(25,[(2,3,0),(3,2,1)]),(9,[(1,1,2)]),(5,[(3,3,0),(2,0,4)]),(15,[(3,1,2)]),(25,[(2,3,2),(1,5,0)]),(4,[(3,0,3),(1,3,1),(1,2,4)]),(4,[(3,0,3),(1,3,1),(3,2,4)]),(5,[(3,3,0),(2,0,4),(3,6,2)]),(5,[(3,3,0),(0,0,2),(2,3,6)]),(5,[(3,3,0),(0,0,2),(2,1,6)]),(5,[(3,3,0),(0,0,2)]),(5,[(3,0,2)]),(4,[(3,0,3),(3,3,2),(1,6,1)]),(4,[(3,0,3),(3,3,2),(1,2,4)]),(4,[(3,0,3),(3,3,2),(3,2,4)]),(24,[(1,0,3)]),(5,[(3,4,2),(3,5,3)]),(12,[(0,0,3),(2,4,1)]),(18,[(0,3,0)]),(12,[(2,4,1),(1,3,2)]),(12,[(2,4,1),(3,3,2)]),(4,[(2,0,3),(3,2,4)]),(5,[(1,3,4),(2,1,4)]),(5,[(1,3,4),(0,1,5)]),(20,[(1,2,0),(0,4,5)]),(5,[(1,3,4),(0,0,5)]),(5,[(1,3,4),(3,0,5)]),(5,[(1,3,4),(0,5,2)]),(12,[(0,0,3),(1,3,2)]),(12,[(3,0,4),(1,5,2)]),(14,[(2,1,4)]),(25,[(1,0,4)]),(5,[(2,3,4),(1,5,0)]),(20,[(2,2,0),(1,5,3),(2,3,0)]),(5,[(2,3,4),(3,5,0)]),(24,[(0,0,1)]),(5,[(2,3,4),(2,0,4)]),(12,[(0,0,3)]),(4,[(2,0,3),(1,5,1)]),(20,[(2,2,0),(2,4,3),(1,6,0)]),(5,[(0,3,2),(1,5,0)]),(5,[(0,3,2),(1,5,0),(0,1,6)]),(5,[(0,3,2),(1,5,0),(2,6,4)]),(5,[(0,3,2),(3,5,0)]),(26,[]),(24,[(1,0,1)]),(24,[(1,0,4)]),(24,[(3,0,4)]),(5,[(0,1,0),(1,5,4)]),(5,[(2,1,0),(1,5,4)]),(20,[(2,4,3),(1,5,0)]),(27,[(2,3,2)]),(5,[(2,1,4),(2,0,4)]),(27,[(1,2,0)]),(20,[(2,3,0),(3,5,4)]),(20,[(3,3,1)]),(4,[(2,0,3),(1,0,2)]),(5,[(3,3,2),(1,5,0)]),(5,[(3,3,2),(3,5,0)]),(5,[(2,1,0),(2,5,4)]),(4,[(1,0,2),(3,1,5)]),(4,[(1,3,1),(1,2,4)]),(4,[(1,3,1),(3,2,4)]),(5,[(0,1,0),(3,5,1)]),(5,[(0,1,0),(3,5,2)]),(22,[]),(18,[(2,3,1)]),(18,[(0,3,1)]),(4,[(0,3,2),(2,0,5)]),(4,[(3,3,2),(3,5,0)]),(4,[(2,0,3),(3,5,2)]),(12,[(2,4,1),(0,5,0)]),(5,[(2,1,0),(1,5,3)]),(12,[(2,4,1),(3,5,0)]),(5,[(2,1,0),(3,5,3),(1,6,4)]),(5,[(2,1,0),(3,5,3)]),(20,[(2,4,3),(3,5,2)]),(12,[(2,4,1),(3,5,3)]),(12,[(2,4,1),(0,5,3)]),(14,[(0,1,4)]),(18,[(1,2,0)]),(20,[(2,4,3),(3,5,1)]),(4,[(2,0,3),(3,5,2),(3,2,4)]),(18,[(2,3,0),(1,4,2)]),(25,[(0,3,2),(1,5,0)]),(8,[(1,0,1)]),(5,[(1,0,4),(3,3,5)]),(5,[(2,0,4),(1,5,3)]),(12,[(3,1,3),(1,3,2)]),(5,[(1,0,4),(0,3,5)]),(4,[(1,3,1),(0,0,5),(1,2,4)]),(4,[(1,3,1),(0,0,5),(3,2,4)]),(5,[(1,0,4),(0,1,5)]),(5,[(2,0,4),(3,5,2)]),(20,[(0,3,1),(2,4,5)]),(5,[(0,0,2),(2,1,5)]),(10,[(1,4,2)]),(10,[(3,4,2)]),(20,[(3,3,1),(3,5,2)]),(5,[(3,0,2),(3,5,3),(3,6,1)]),(5,[(3,0,2),(3,5,3),(1,6,4)]),(5,[(3,0,2),(3,5,3)]),(4,[(3,3,2),(3,5,0),(1,2,4)]),(4,[(3,3,2),(3,5,0),(3,2,4)]),(4,[(2,0,3)]),(4,[(3,0,3)]),(4,[(1,0,3)]),(4,[(0,0,3)]),(4,[(0,0,1)]),(4,[(2,0,2)]),(5,[(0,3,1)]),(20,[(0,2,4)]),(14,[(0,0,1)]),(24,[]),(4,[(0,0,2)]),(14,[(3,0,1)]),(20,[(0,2,4),(1,2,0)]),(4,[(3,0,2)]),(20,[(0,2,4),(1,3,0)]),(20,[(0,2,4),(2,3,0)]),(4,[(1,1,2)]),(4,[(1,2,4)]),(4,[(3,2,4)]),(12,[(2,0,1)]),(5,[(2,3,0)]),(20,[(2,2,3)]),(25,[]),(5,[(0,3,0)]),(20,[(0,2,3)]),(20,[(0,2,3),(3,5,1)]),(24,[(2,0,3)]),(4,[(0,0,3),(1,1,2)]),(4,[(0,0,3),(3,1,2)]),(25,[(1,2,1)]),(25,[(3,2,1)]),(5,[(1,3,0),(2,3,0)]),(20,[(1,2,3),(2,2,0)]),(5,[(1,3,0)]),(20,[(1,2,3)]),(20,[(1,2,3),(0,2,1)]),(4,[(2,0,1)]),(4,[(1,0,2)]),(12,[(3,1,3)]),(20,[(1,2,3),(0,5,1)]),(4,[(3,1,2)]),(12,[(1,3,2)]),(12,[(3,3,2)]),(5,[(2,3,0),(0,5,2)]),(5,[(2,3,0),(3,5,2)]),(20,[(1,2,0)]),(5,[(2,3,4)]),(20,[(2,2,0)]),(5,[(3,3,0),(0,3,2)]),(5,[(2,1,0)]),(20,[(2,4,3)]),(25,[(2,3,0)]),(5,[(2,1,4)]),(20,[(2,4,0)]),(25,[(0,3,2)]),(25,[(2,3,2)]),(20,[(1,3,0)]),(4,[(3,0,3),(1,3,1)]),(20,[(2,3,0)]),(4,[(3,0,3),(3,3,2)]),(4,[(3,0,3),(1,1,2)]),(4,[(3,0,3),(3,1,2)]),(20,[(1,2,0),(2,2,0)]),(5,[(1,3,4),(2,3,4)]),(20,[(1,2,0),(2,4,3)]),(12,[(2,4,1)]),(24,[(2,2,1)]),(14,[]),(20,[(2,2,0),(1,5,3)]),(12,[(3,0,3)]),(20,[(2,2,0),(2,4,3)]),(4,[(0,0,2),(1,5,3)]),(4,[(0,0,2),(1,5,1)]),(5,[(0,1,0)]),(20,[(0,4,3)]),(5,[(2,0,4)]),(4,[(0,0,2),(1,2,4)]),(27,[]),(4,[(0,0,2),(3,2,4)]),(4,[(2,0,2),(1,5,3)]),(4,[(2,0,2),(1,5,1)]),(4,[(1,0,1)]),(4,[(1,3,1)]),(4,[(1,3,2)]),(5,[(3,3,2)]),(20,[(3,2,1)]),(5,[(0,1,0),(2,3,5)]),(4,[(0,3,2)]),(4,[(3,3,2)]),(20,[(2,4,3),(2,3,0)]),(18,[(2,2,0)]),(15,[]),(4,[(1,3,1),(0,0,5)]),(25,[(1,0,2)]),(5,[(2,0,4),(3,5,3)]),(5,[(0,0,2),(1,3,5)]),(5,[(0,0,2),(2,3,5)]),(20,[(0,3,1)]),(5,[(0,0,2)]),(4,[(1,3,2),(0,0,5)]),(4,[(1,3,2),(3,1,5)]),(5,[(3,0,2),(1,5,3)]),(4,[(3,3,2),(1,5,1)]),(4,[(3,3,2),(1,2,4)]),(4,[(3,3,2),(3,2,4)]),(4,[(1,1,2),(0,0,5)]),(4,[(3,1,2),(1,5,4)]),(4,[(3,1,2),(3,5,4)]),(4,[(3,1,2),(1,2,4)]),(4,[(3,1,2),(3,2,4)]),(4,[]),(12,[]),(5,[]),(20,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[2,10,11,14,15,16,17,18,21,23,24,25,26,27,28,29,30,31,32,33,34,35,37,39,40,41,42,43,45,46,47,48,49,50,53,55,56,57,58,59,60,61,62,63],[0,1,3,4,5,6,7,8,9,12,13,19,20,22,36,38,44,51,52,54])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[9,0,1,2,13,35,3,23,7,5,58,10,51,53,94,108],[48,19,50,12,6,52,20,15,84,27,29,8,114,183,31,112],[91,306,315,25,159,69,26,138,28,220,239,47,417,93,139,325],[97,37,134,344,348,115,184,355,57,113,339,56,98,102,347,76],[312,246,326,352,70,328,329,353,418,193,356,309,311,313,379,340],[419,256,330,21,124,163,327,335,373,153,213,251,100,181,194,362],[106,336,380,416,654,182,252,358,141,323,324,351,371,433,656,68],[75,99,105,107,131,222,307,359,364,425,450,451,510,689,96,923],[924,232,429,434,652,687,101,257,279,342,381,421,424,431,440,463],[464,465,515,517,591,653,709,169,185,221,357,375,438,447,448,514],[605,655,688,690,691,145,200,201,234,296,297,426,435,437,441,443],[444,445,449,452,33,480,491,493,511,513,518,560,599,607,615,627],[628,646,672,681,684,696,697,85,707,135,137,745,217,282,308,403],[420,430,432,442,457,466,467,472,483,486,489,490,38,509,512,516],[521,537,546,558,559,561,563,564,565,585,587,593,597,598,602,604],[606,618,629,634,645,679,680,692,706,126,742,744,775,180,229,242],[300,316,422,14,446,468,469,475,485,506,44]]
def rd3:=mD WD WP 10 20 [0xafa43f294fd1c7f18154]
def rx3:=t16 rd3
def rd4:=mD WD WP 212 121 [0xba2fd126594d8c6125402fd126574a02fd12654fd16302f5a94d802f5a74ad802f5a4d802f5afd1c84fd1c9d802f5a4f16bbc6154f62f121594f626f00b2f62c,0x612546b9f003f754b9c6c5354b9c623fd1644b6b3c6154b6beb5f25b6b5b3c6f1a3b00ca2fba74fa435f2994fd28dc5fa45b0c5fa43574ac5fa4354af51b43f2,0x94601fd28e34fd1caf181354b3c6d7b2bbc6d71b0bb6f76b2b7c61d3b0fd1c761594b30c63fd1644a6f5b3f294f5bc6c53540fd1cb23c24a02f5cf294]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 405 108 [0xb9c612354f52235c294f52123574d8ba25c294d8ba12574d86b5c612db35402fd126594d8025c274ad8025c24fa50db3594bdd802574bdad802540c5db3574a0,0xc5db354d8fd1cc01594d8012574d8012fd1278fd128d80128fd28fd802594d80f582574ad80f58254fd1630f632594d8025f5a8d802b0d80f632574ad80f6325,0x4f0dc612386f003f11594c6123f1154f16bb61574af16bb6154f16c61238bdf6202594f62012574af6201254bdf6262594f62be61b0f62612574af6261254f12,0x1f5d35946f00b5c61f5d23546b9f0035f5e4bd6b923f754be6b91b06b9f18f00354b9c6c71b0b3b9c6b2b9c6235c24bdb9c62354b9c613c186b9c53574a6b9c5,0x354bbb9c61b0b9c6fd1652b0fd166b9c6b2b30c61b0f05f6512594fd129bab5b6bafa6b2baf7612354fbb0135fd2904fbbfd29101354]
def rd5_1:=mD WD WP 412 6 [0xfd12a613594b661cdb0b6b361574b3c61b4354f31b661594b6be61574bec61b4354f25b661574b6c61254b601d9574012fd1cdb0b6012f778f48b60128b6df25,0xc294b6df12574f5213d3594f52135f098b3f5235c28b3f5213574b6fd12a01594f06b601cd8b36f1a3574b6fd1ce01594f06b6b30174c6f1a12354b6012f7874,0xf53b60128bf01b4f4080ca2fba594b60ca2c274fd292b602594b6fd12b01254f05d00b4594ad00b43c2401f66b201f85b4374fd12901258afd12901254012fba,0x574a012fba54b601f13574b601f54b0f06b601c18c5fa43594f51b435f29b0f51c5b43574af51c5b4354fa70c5b4594a0c5b43f294af490c5b434fd16701b437,0x4b6f371258b6f04b5b601fd1cf594f06b6be0174f06f25b6b2f06b601d98b6fd1d001254fd1d1012380fd1d2b5b6012fd1d374b6012fd1d48f38012f5a94b601,16418164]
def rd5_2:=mD WD WP 397 25 [0xb6012f5a74ab6012f5a4b6012f5afd1c84fd1c9b6012f5a4b6fa901274ab6fa90124b6fa9012fd2934b6fa90fd294124b6fd1d101254b60fd1d2b2b6012fd12c,0x74fd12db60128f380f972594012fd295b0b6012fd29654b6fd2970128b60fa6f67594b60fa6f61b0b60fa62574ab60fa6254b60f97f615940f972fbcb0b60f97,0x2574ab60f97254b601f67574b602fd168b0ab602fd16854fd169b602574afd169b60254b601fd16a574c4b3c61354c4c6135c84f8660f00594f860c61254f86f,0xa0b20c61fd16b234fd16c0c61b0fd12e0123f754bdf260b2fd12f01b2b3f52135f5e4faa6b5f87601cd34f1201fd1d5354f416013f754bdb360b0fd101012b0,0x601f13b0bef1201b060f00b2faa6f181354f120fd1d6b261c0f88594fd1d7613b0a61cd3c04b3c613c054bfc612b0b7f3161594b36d73574ab36d7354bb6d715,0x74abb6d7154c6d712386f76b5]
def rd5_3:=mD WD WP 394 128 [0xb7bbfd16d1594b7bbfd1d8b2b7bb6fbdb0b761d3574ab761d354b7b3c6138b7fbe61594b7bbfd11c1574b7bbc6154b7c612fd16eb00c61d938f0a0b5f150c612,0x8f15f0a0b20c612f7734f480c6128f0a0123f094f0a012cd3461fd1d93594b36fd1dab2f0db3c613540c613d38f200c61386fd1ca13594613fd1dbb06f0a01cd,0x34b30c635c24bdb30c6354b30c6fd165b0b3fd1660c6b0f100c61b00c6123f784f530c61234bf601f4074bfbb0c61540c6ca23c24fd298012354f05f4461594a,0xf44613c24f05d060594ad0603c24601f66b0601f85374f320c61354f050c6128f05f0a0b2fd299012380c61f54b0f0a0b50c61fd16ec180c6c5138fd29a0c5fd,0x1305940c5fd1303574a0c5fd1303546f5b35f29946f5bc53574a6f5bc5354fa760c5594a60c53f294af4960c5340c6c5354f120c61b2f0af120b20c61fd29bb0]
def rd5_4:=mD WD WP 292 116 [0xc612fd29c540c6123fd1644fd29df0a01354fd29ef0a01280f7612c08bf0f1d2f2a74bb01fa858012fd29f354fbf0123f6840f76b5fd1dcf3901234f390123f,0xd1dd4f39fbf01234f390f76b2bb0f761254b7bb1fd1de594b30dd3c2740fc02b20c5dd358a0c5dd354ab3f1b03c24b3fab02374bdfacb5fd2a0123594fd2a101,0x238b302fd131374b302fd16f3c24b302fd1313fd1324b302f663c24b30f852374fd1df02f663c24fc1023c274afd1e00c5234af5b023f29402f5c5f29940c52f,0x5c574a0c52f5c540c5fd1e12374af51023f294fd1e20c523540c5fd2a2b2af490c5234f49fd1e2b50fd1cb12354fd2a30b5f310fd170fd107594]
def rd5:=((rd5_0++rd5_1)++(rd5_2++(rd5_3++rd5_4)))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 435 92 [0xfd2a4013594de6b9b2de0123574ade012354f52b913594d8b9012574ad8b9012546b9123574a6b912354f52013594f5212b2ba2db35c28d8ba125b1ba12db357,0x4d8612594612db3574d8c3012594ccd8b50c71db3574a0c71db354b301db3574d8025c29402db35c274a02db35c24bdbb0db3594bdd802b0bdd8028bd02db357,0x4bda02db35401db3c15740c5db3594bb01db3574abb01db354d00db3594fd1cc01b501db3f79801cffd171db8d801cfb0f041db3801db3f07b0d80128012fd17,0x1db5740123fd1e38d8012fd127594fd128d80128d8012db574d80125c994d8d20125b1d80123574ad8012354d80f582594d80f63b2fd163d801b2fd2a5b8d801,0x2574ad801254012fd127db374fd128012b0df123f89594bd0b50123f89574a0123f8954f0d6235c294f0d6123574]
def rd6_1:=mD WD WP 413 3 [0x12db3574b3f3601b0ab3f3601354f28023f1159401fd1e4b201fd1e5b2bdba2b2ba123f11574aba123f1154bd623f11594be61b26123f11574a6123f115401d,0x93f1159401f3ab2fd1720123574d0023f11594012f11f798fd2a601238f37123f1180123fd2a780123fd2a88f04123f1180f00b501fd2a9238fd1e6023f11801,0x23fd1e7f1174fd1e801238f16023f6894012fd1e93574f16bb61594f166123574af16612354f16bb012574af16bb01254fd2aab902394bb01fd1ea358fd2ab01,0x2b001fd2acb2fd2ad01b2bb01fd1ebb0fd2ae012b0bb012fd1ec8fd2af01238fd2b0b8f7a0c5b2b6b9012574ab6b901254fd1ed0123574afd1ed012354bd0f5d,0x2359401f5d23574b90c612354f0ab90b2a01f5db0bd6f5d23594f626128be61f5d3b061f5d23574a61f5d2354b9f1cf181b0bd6b9235f5e4be6b91b0f876b912,852]
def rd6_2:=mD WD WP 464 7 [0x6b91235f754bd6b9f182354be6b9f18186b9c713574a6b9c71354b36b913574ab36b913546b9235c274a6b9235c24bdbb6b93594bd6b923574bda6b923546b91,0x3c1574a6b913c1546b9c53594bb6b913574abb6b91354fd133613594d06b9b26f12b91b26b9f00b06b913f07b0b91f5d235746b9c612354b86f0ab9b5ab91f5d,0xb0fa5b9023594bdfd134b5f19b9123574af19b912354fd1340123574afd134012354b90c523574ab90c523540123fd1ee5940123fd2b180123fd2b280123fd2b,0x38f05c4ba128f4a0123fc2b1aba0123fc24de6013574ade601354de0123f9374def4a0123b1bd023fb65940123fb6574a0123fb654fd1730123574afd1730123,0x54ade0123fc24ade0fd1ef1234de01b43574ade01b4354de0235c274ade0235c24bdde023574bdade023546f4a01374b3601358ab360135401b4f215c99401b4,66196852]
def rd6_3:=mD WD WP 458 33 [0xa01b43f215401dd3f21594012f21f0c801d93f2180123f5f8bf012f21574abf012f2154012f21f98594012f215c974a012f215c9401b43fd1f0594f4a01b4374,0xfd2b40123594f4a0123f09b1b3f4a012374f650135c994f65013574af6501354fd1f101b43594f651235c2b1f0bf651235b1f65123574af6512354b6ba125c29,0x4ba12fc335b1f05ba12b48bafd1351238b6f0bba128fa0b6b5f38b8f45b8b6ba12574ab6ba1254bfba12c0574abfba12c054fd1f2013594bad7123574abad712,0x354b7fd1f213594fbb01ddb2fbb01b0bdf4b02b2f4b0123574af4b012354bdf15ba02594f15ba012574af15ba01254f48ba012374aba0123f094bdfd13602359,0x4fd1360123574afd136012354f53ba012374fd1f30123594fd1370123574afd137012354f05ba012574af05ba01254f1201235fd1744f12fd175012354f12012,0x3574af1201235401b43fc459461cdb438]
def rd6_4:=mD WD WP 452 10 [0xb6b361594b361b43574b6be61594be61b43574f25b661594f38b6612b0f45b8b6612574ab661254c612b438012fd2b53594f64b60128b712f6938ccb7b6128b7,0xb6012574ab7b601254f9901235f3b4f99f2b0123540123fd2b6594fd1f401238f99013c18f990123574af9901235401b4f0cc1594b6012f0c8b6c30125f3b4b6,0xf2bc301254fd1f4b6012594b6c3012574ab6c301254f3101b43594b601d9b0b601d9801d9b4357401f693c15940123fd2b78fd1f501238012f6935fd2b84fd2b,0x9012f69354012f693574a012f69354b6012f4c594fd1f5b60128ccb6012574ccab601254b301b4357401b43f598a01b43f595401b43fd1f6594f3301b43c9b1f,0x3301b4374fd1f701b43594012fd1cd8b6012f77b0f48b60128b6012d5574f15012b48012b4f773b1f48012b48f52df123594df2b435c2b1b6df1235b1b6df128,958091507060]
def rd6_5:=mD WD WP 461 51 [0xb6012d3594b60125f09b1012f0e38fd12a01235b1b6012cd8b6b3025c2b1b302f0e38b302fc335b1fd2bab60128b6b3012574b3012f0e3b1f3c1cdb43594b3f3,0xc1b43574df1b43d3594df1b435f09b1b3f52135b1b3dfb435c28b3df1b43574bd0b43d359401b43d3574a01b43d354f2001b43574fd1761b4359401b43fc5b0f,0xd12a01b43801b43f88801cdf47b48b601cdb0f0601cdb43b101cdb43c9b1a01cdb434b36f1a3594b30f1ab43574b3f2f0b2b30fc6b43594b30b435c274ab30b4,0x35c24bdb30b43574bdab30b4354b301f47b4574f06b6b301594b6b301b4574b301f0eb43b1fd1ce01b43594f06b301b437401fd138b435940f1a12f47574a0f1,0xa12f4754b60f1a12574ab60f1a12540f1a12f0e374f060f1a1286f1a1235b1a6f1a12354b6f2f012574ab6f2f01254bdb602ce594bd02fd13938f1001b43574d,0xb43ce594fd1f801b4380f00b43ce801fd177b438b6012f788]
def rd6_6:=mD WD WP 476 45 [0xf53b6012594b6012ce574ab6012ce54012fd1393574a012fd139354012b43f7874f53012b43b1bf01b4f40594bfbb01b4574abfbb01b454bfb6012574abfb601,0x254f9ad2012594f9a0123574af9a012354b6f6a012594b6012f988b60ca25c2b10ca2b43c274fd2bbb6012594b60cafd13ab0b60ca12574ab60ca1254fd12b01,0x2b43b1d00b435c294f0501cfb45b1a01cfb43c2401f85b43594f05be01b48be01b43c274f3201b435b1fd129012594012fbab0b60125c274ab60125c24012fc3,0x3574a012fc3354f05012b4574af05012b454b6f4d012594fbe01b438b601f13b0b601f13801f13b43574b6012fad594fa501b438bd01cfb4374fd2bcb6012594,0xbdfa0b60b0bdb6012574bdab601254b601f5459401f54b435740fd13512b0a0fd13512354b6f0b012574ab6f0b01254b6012c1574012f0e3c1b10f741b435b1a,0xf741b4354f06b601c1594b601b4c157401f0eb43c1b1]
def rd6_7:=mD WD WP 450 24 [0xf0601b43c174fd1780b435940c51b43574a0c51b4354f51c5b435940c5b435f298f490c5b435b10c5b43574a0c5b435401b43f407401b43fd13b594d001b4357,0x4ad001b4354d00b43fd13b594d00b435c9b1d00b43574ad00b435401b43f79574a01b43f795401b43f07594fd16701b43801cfb43c974fc701b435401f66b2b6,0xf37123594b6f37128f3712b43574f550123594b6f6b0128f55b6b5b60125c874fbbf04123594b6b8b6f04128f0412b43574b6012f07594f31b60128b6be01257,0x4f561b43f07594f04b801b43f5f801b43fd17980f001b43574a0f001b435401b43f075f2d401f2eb43f0754b601b4f0759401fd1cfb43801b43f07574a01b43f,0x754be01f47b4574f31b601b4594f06b6be018b6be01b4574f06be01b43b1f38b6012594f45b8b6012574ab601254012f47f0e74b6012fd17a594b6012f0e374,0xb6012fd1f9594f06b6012374]
def rd6_8:=mD WD WP 454 66 [0xb6012fd17b594b6012fd1fa8f06f25b6018f25b601b4574b6012f0e5fd1fb4b6fd1fc012f0e54b6012f0e574b6012f0eb1ab6012f0e54f06b601d9594f06b601,0x2574f06b6012b1f06ab601254b60f9723594b601f67b0b6f6c0128b601f615c9b1b6f4601b0b60125c974ab60125c94d20f6312594b6fd13c0b2b6d20125f9b4,0xb6d2012f9c54b6d2012574ab6d2012540f63123574a0f6312354f9af38012594f9ab6012574af9ab601254b601fd2bd2594fd2beb601b0b601fd13a2574ab601,0xfd13a254b60125fd1d394b6012fd1d45b1fa0b6012574afa0b601254f380f6312594b601fa88b60125f5a8b60128b6fa901258b6fa9012b1b60f6312574ab60f,0x631254b6012fd12c594fd12db60128b6012f17574f25b60128f45f38012594f38b60125fd2bf4f38b6012fd2c054f380125fd13d94f38b6012574af38b601254,0xb60125fd13d74ab60125fd13d4f45b60fa62594b8f45b60f97b2b8f45b601f67b0]
def rd6_9:=mD WD WP 447 44 [0xb601f67594f45b601f61b0f45012fbc8f45b6012574f45ab601254b602fd168594fd169b602b0b601fd16ab0b6012fbc574ab6012fbc54f06012f0e374f0601d,0x9b48f4601b435b1fd16d0123594fd1d0012b43540123fd17c574a0123fd17c54bf012f70574abf012f70540fd17d123574a0fd17d123540fd17e123574a0fd17,0xe12354012f1735746013fc4594c4613f4c8c46135f09b1c4b3635c2b1c4b3613574f05c4612594c46135c874c4c612354f15c4012574f48c40123b1f53b8f05c,0x40125b1af05c40125401b43c1574bdf86602594f86be6018f866012574af86601254601fd16b2374fd16c601b060f00f573594601fd2c1b00c61f572354f0a0b,0x5fd12e01235f5e4bdf260b2f87f26012354fd12e0f18b2f2601235f754bdf260f182354bef260f1818f260c6128f0af260b2012f72f0c59401d93f728012f4cb,0x1f133b0fd1fd0123574afd1fd012354601cd3f4e94]
def rd6_10:=mD WD WP 405 126 [0x601fd2c235940c61235f4e4f0a0b50f1c1235fd17f4be601b0fd1800f1c12354fd180be6018fd12f01235f5e4f0a0f1c12354f87b8f870f1c12340f1cc612354,0xfd12f0f18b20f1c1235f7540f1c123b1b30f1cf1813540fd2c31235940f1c123f09b1b30f1c23c2b1b3f4b0135f5e4f0db36b2f4160b2601cdb0bdb360b0f87b,0x3601354fd10101235f5e4601f13b0bef1201b060f00b2be601fd1d5354f87be60180c61235f754b3601b060ca123b1bd60b2be60135b1be6013b1fd2c4601358,0xb3f4b0f181354f416b560f181cd8bdb360f188601fd2c528fd1010f181b060f181f138bef120f1818be60fd1d6b060f18f00b0f41613c059461cdb2bdb36b2b3,0x613c0574ab3613c054bdbf62c0594bfbe61b0bf612c0574abf612c05461f133c0594bef121b26f00b5be613c05f2d4be61f2e3c054be613c0574abe613c054]
def rd6_11:=mD WD WP 442 108 [0xc6123c054b7612f0c594b761d938b7612f4c8fd11c0123574b70c612354b7f0a0b2b36d73594bb6d71b06d7123574a6d712354b7fd16d123594f64b7bb618b7f,0xd1d81238b76fbdb2b761f67b0f9db7bb618b761d38b7b3613574ab7b361354b7bb6ca1594b761f1338bdb7bb618b7bb61574ab7bb6154b761f07594b7fd11c12,0x3574b7c612354012f6935f3b4f2b012f69354601fd1fe3594601f0cc18fd1ff60138c30c612354f0ac30b26013fd181594f3160138601d93574a601d9354cc0c,0x6128ccf0a0b2f336013740c6c71354bdf15602594f15be6018f156012574af156012546012f77374f48601280c612d5354f0a0b5a60123f094faa6123594a601,0x2cd34b30c612354b3f0a0b2f0d6f4b13594b3f4b013574ab3f4b01354bd6f4b035946f4b013574a6f4b01354b36f5213594b3613f898]
def rd6_12:=mD WD WP 452 2 [0xf0d613d3594f0d6135f09b1f0db3635c2b1f0db36135746fd13e13d3594bd60b26013d3574a6013d354f206013574af206013546fd1f30135946013fc58ab360,0x13f094ab3601cd34faa6135946013f88b0601cd3c9b1a601cd34b360fc63594b36035c274ab36035c24bdb3603574bdab360354601fd1383594b360c61354b3b,0x5b36f0a0b2bd0fd13f235940fd13f123574a0fd13f12354bdf10603594f106013574af1060135460f003ce594601fd1773860123f7874601fd2003594f536012,0x3740c6123ce54f0a0b5fd2c60123594bdbfbb608bf601f408bfbb601574abfbb60154bf601f07594bf0c612354bff0a0b2601fc83594fd201601b00fd2c7ca12,0x354fd2c80b560ca23c2740c6ca12354fd12b60b2f0a0cab20fd182123574a0fd18212354f446135c294d060b2fd20260135b1f05601cf8a601cf3c24601f8535,148]
def rd6_13:=mD WD WP 459 7 [0xf05be601594be6013c274f3260135b1af32601354f056012574af056012540c61235c24f0a0b56013fd203594fbe60138601f133574a601f13354fa56013594b,0xd601cf374bd0c612354bdf0a0b2fd1830123574afd183012354601f543574a601f54354f0b0c6128f0bf0a0b20c613c1b160c513574a60c513540c5fd1303594,0x6f5bc5b260c535f298f4960c535b160c53574a60c53546013f4074bb0c61354f44613574af4461354d06013574ad0601354fd133d063594d0603574ad060354f,0xc7601b0601f66b00c61235c84f0a0b5f1201235f2d4f12012f2e354be0c6128bef0a0b26f120135f2d46f1201f2e354f12013f07594bef120135fd1744bef12f,0xd175013546f120135fd17446f12fd175013546f12013574a6f12013546013f5f59460f00135f2d460f001f2e3546013fd17959460f0013574a60f0013546013f,7729876]
def rd6_14:=mD WD WP 437 60 [0x601f2e3f07546013f07574a6013f0754be60c613b1be6f0a0b0f46fd2c9013594f466013574af466013540c61235c94f0a0b5601fd1073594601fd204b0d20fd,0x2ca12354d20123fd2cbb1d20c6123b1d2f0a0b2fd2cc0c6b20c61fd165b0fd2cd0c61b0fd166b80c6123fd16eb1fd2ce0c6123b1f0a01fd2cfb0f0afd2d001b0,0xd712c0574a0d712c054f041d93c059401fd2d1d938bf1f3ac08fd205123b2cc12cd3c0b1fd2d2df1235b1bddf23c08df123c0574adf123c054bd02fd10e3594,0x12fd10e3574a012fd10e354fd176123c0594012fd2d338faa123c08012c0f888fd1d701238a012cd3c04b3023fd1405940123fd2d48b30123f2a74fd2d50123,0x5b1bf0f1d2f2a594bf0f1d2c0574abf0f1d2c054bf02fd140c0594bdbf0f2c28bf01f2c2574abf01f2c254bf012f2ac894bf012fd2065b1bf01fae28bf012f2a,0xc074bf012f2ab1f3fbf012c080f1d123f2ab1f3f0f1d123b101fc83c0594]
def rd6_15:=mD WD WP 458 78 [0xfd207123c0594012fd2d638fd184123c0801fd2d7238fd2080123574afd208012354f04123c05f2d4f0412f2e3c054f04123c0574af04123c05401fae235f2d4,0x1fae2f2e35401fae23574a01fae2354b7fbf01b0b70f76b2bb01fa8594012fa83574fd209012b0f390123f6894fd20a0d7125b10d7123f6874a0d7123f684fd,0x20a0d712f68940d7123f68fd2d84fd2d90d7123f684f3901235fd1854f39fd186012354f390d712374af390d71234f390d7123fd2da4f390d7fd2db1234f3901,0x23fd1854f39fd18601234fd1dc0d7123540d71235fd1dd4b30d723574ab30d72354bb0d712574abb0d71254fbf0d7123b1fbf0b20d7f76b50b501fd2dc235940,0x12f17f0c8f9db60128b712fd1de38ccb7bb1f178b7bb01f17574ab7bb01f17540c71f173574a0c71f17354b301f1735740fd18712b0a0fd18712354d00f17359,0x4012fd12cf17374fd12d012b00fbdf1f2359401f1ff67b0fb50123574afb5012354b301f1f3574]
def rd6_16:=mD WD WP 456 41 [0xab301f1f35401f1ff133594b7bb01fd1888b7f550128b7bb0fbdb0b7bb01f678b7f310128b7f3101f6780123fd2dd8b712d35f24b101fd2ded935b1b7f3101d9,0x80fd189123574a0fd18912354fd18a0123574afd18a012354b7fd18b12d3594b7012d3574ab7012d354b7bbf6a12594b7bb01f7b8b7fd20b0128b7bbf4db2b7b,0xb01f138b7fbe01280fd20c2380123fd2dfb0fd20d0123574f15f2802594f28023d3b0b3f28023574ab3f280235401ddf0cc1594f55012f0c8012dd3c2f3b401d,0xd3c15b1bb01dd380123fc98f5501238bbf2b01dd354f55f2b012801dd3f595940c71dd3574a0c71dd35401dd3d3594b30dd35c2b1b301dd35740123fd2e05940,0xfc0235c2b10fc0123574a0fc012354012fd2e13594f05012dd8012dd3c27401dd3c15b10c5dd3594bb01dd3574abb01dd3540123fc9574f550125c994f550123,0x574af55012354012fd18cf0c5940123fd18c5f3b4]
def rd6_17:=mD WD WP 446 54 [0xf1b01f0cc1594f1b013c15f3b4f1bf2b0123c24fd1410235c294fd1410123574afd141012354b3f1b035c294b3f1b013574ab3f1b01354f32f1b013594f05f1b,0x128af1b0123c24012f0cc15f3b4f2b012f0cc154012f0cf595940123fd2e280123fd2e38012f0cc1574a012f0cc1540fd2e423f0c594fab0123f3b4fd20e012,0x3580fafb5f2b0faf1235401fd18d23574a01fd18d23540fd124123574a0fd12412354fd2e50123594b3fab0b2b3c3023c274ab3c3023c24b3fca0123540fd2e6,0x123594bf0faf128fab012374fca0123c1540faf123574a0faf12354c30c523574ac30c523540fd20f12374fcafd2e7012354fca0123fd2e8b1fd142012d35940,0x123fd2e9801fd21023740123fd21159401d93f59801d93d3801d9cd3b10123fd212580c5d938d00b501cfd9374f310fd17023594f310fd143b2b801d93f5fb00,0x1d93fc4801d93fd212801d93fd2118f310fd170d938f310fd143b2]
def rd6_18:=mD WD WP 436 60 [0xfd143d93594fd2ea01f3a35401f3afd2ebb00123fd2ec594f330123f4cb10123fd2ed5b1012cd3f4cb10123fd2ee5b1bffd2130128ccbf012f40b1fd2140235,0xc2b1f05012f7c5b101f7c3c15740123fd2158fd21401238fd18e0235c294f32f8a0135b1f05f8a0128bdf8a012374fd18e01235b1afd18e012354012d3fcb594,0x123fd2ef8fd2f001238fac0235c2b1bdfac0235b1fac0123574afac012354fd2f10123594fd2f2b8bdb3f0802374fd2f301235940fd2f412374a0c712cd34b3,0xf33012374b302cd3fb094b3023fb0740123fd2f5594fb1023574afb1023540fd2161b2fd2170b5f30fd216b5f30fd217b5f15d002594fd2f60123b0f15f04012,0x8f150f00b0012fd1d93b0b302fd1dab0a0f3c123f094a0f3c12cd34012d3f5c594fd1250123f09b1adf0123f094b3fd125012374bd023f5c594012f5c5c9b101,0x23f5c574a0123f5c54fd2f70123594f20012d35740f0023d3594fa7012b0]
def rd6_19:=mD WD WP 475 98 [0x123fb2f0994a0123d3f094012d3f88594a012cd3d34b3023fd218594b30123fb274fd13e123fd219594fd18ffd18b1238023fd218d38012d3c1574fd21a023d,0x35940123fb2fd21bb10123fb2d374fd190fd191012394fd1900123d374b30f00235b10123fc5f0994b302fd13135b1f41b3023c274b3012fd16f3540123fd2f8,0x594fb102cd38ab302cd3c24b3d00235fd1324b3d0fd19202354ab3d002cd34b3d0023574ab3d002354bdb302cd374bdab302cd34b302cdfd131394bdb302cd3f,0xd1324bdb3fd19202cd34b3012cdfd16fb10123fd1db594bb01cd3c8b1bb012f885b1abb012cd34f6b012cd394b3fb1023574b302fc6b0ab302fc6354ab30cf23,0xc24b30f8523594b3be023c274fa5b3023594bdb30cf2374b30123f40b1b3012f66354fd2f9012359401fd2fab0bdbf0f502b0bf0f5012574abf0f501254bf012,0xf4074bb01fc83594fd21c012b0fd21c01fc8b0fd2fb012b00123fd2fc80c5f7b380c5ca23574a0c5ca2354f05f44012594]
def rd6_20:=mD WD WP 454 65 [0xaf440123c24f05d002594ad0023c24012f66b0fc10235c294f05f040125b1f040123c27401f8523b1bb01fd1443594fd2fd012b0012fd1443574012fd21dc159,0x40fd2fe12380123fd2ff8f1901f13380f50b50c5b2bd012f8b374fd19301235b1afd1930123540123c1fd21e74f23013c15b101f17b2012f07b0fa70c512594a,0xc5123f294af490c51234fd1e00c523594f5b0235f29b1f5b0c523574af5b0c523540c52f5c5940c5fd1e123b0f510235f29b1f510c523574af510c523540fd1,0x94c523574a0fd194c52354fa70c52594a0c523f294f490c5235fd3004f490c5fd3012354f490c523574af490c52354af490c5234be0c523574abe0c52354012f,0x8b3c974fd195d002594012fd21fb0d0023fd1eeb0d002fd21f8fd167012374fc70fd30212354fc70123fd303b1fd1df012f663b10123fd304594012f07f5f801,0x23f5f5f2d4012f2e3f5f540123fd305594fc10123574afc1012354012f5f5c994]
def rd6_21:=mD WD WP 45 69 [0x123f5f574a0123f5f540fd20c23f07594f55f6c0128012fd1453574f3101fd107594]
def rd6:=((((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))++(((rd6_11++rd6_12)++(rd6_13++(rd6_14++rd6_15)))++((rd6_16++(rd6_17++rd6_18))++(rd6_19++(rd6_20++rd6_21)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 392 67 [0xb90123fd306594f8401db3b1f840123f1186f84b913b1f840123574af84012354f0d01db3594b9bab5d8b90128b9012db3574ab9012db354ba01db3594ba12b2,0xc401b2612b2c30b8ccb80c71b0b30b502db35c2b1bd02db35b101db3c18bb01db3801cfb2be01b2012fd171db80123fd1e38d8012db8d801238d80128012fd12,0x7db3b0fd128012b0012db35c9bcd2012db35bc012db3574a012db354b90123f89594f0df36013b1f0d0123f118f0d6b913b1f0ddf12b0f0d0123f898b8fd3070,0x1238f0dbab5f0d01b4b0f0d601b0f0d612b0f0d0235c2b1bdf0d0235b1f0d01235c9b1f0d0123574af0d012354f36b9ba13594f36b90123574af36b9012354b3,0xf36013594beb8f360123574af36012354f16012f11594f8c0123b0fd220b8b9bab5]
def rd7_1:=mD WD WP 407 120 [0xbdb9023f11594b90123f11574ab90123f1154ba0123f11594bab5c40b86b5b7012b0c30123b0ccb8bd0b201fd1bcb5fd17201b2fd1720123b101cf23f1180123,0xf115c8bcf340123f115bcbeb80123fd1e78fd1e8012380123f11574a0123f1154f160d723594012fd1e9b0f16ba12b0f166b5f16012c08bdf160238f16bb0128,0xf34f1601238f160123574af16012354b90123fd221594f8c0123fd196bcf8cb9023c2b1012fd1ea35b10123fd22186f8c01238f8c0123c0b1bbf8c0123b1fd30,0x8b5b901fd1e4b0b901fd1e5b0b90123fd3098bdf7ab9023bc012fd1eb35b10123fd1ec8f7a0c71238b3f7a0b2f7a0123c1b1bbf7a0123b1f7a0123c9bcb90123,0xf215b16b9ba13b1deb9ba2b0b9ba235c2b1bdb9ba235b1b9ba1235c9b1b9ba123574ab9ba12354b6b9012594b9012b43574ab9012b4354c46b913594]
def rd7_2:=mD WD WP 435 113 [0x6b9c3123594cc6b9b2bd6b90b06b90123574a6b901235461f5d235946b91235f4eb16b9f1c1235bc6b91235f5e46b9f18123546b9c713594b36b9b26b9235c2b,0x1bd6b9235b16b913c18bb6b91386b91cfb0be6b91b06b91235c9b1d26b91235bc6b9123574a6b912354ccb9123c0594bdb90b2b90123c0574ab90123c054b901,0x23f0c594b9c3023c2bcb901d935b1b901f3ab0b90123f4c8ccb9023c2bcb90c7123574ab90c712354b3b90123574ab3b9012354b90235c274ab90235c24bdbbb,0x9023594bdb9023574bdab902354b9f73123594f19b9b5f34b9013c18b90123c1574ab90123c154fd1340123594f5bb8b90c5b2bbb90135c8b1bbb90123574abb,0xb9012354012fd30a3594fd133012b0d0b90b2b90123f798fd30b0123b1fd30cb8b9f37b5f8db9b5f6bb90b5fd30db5fd30eb8b90123fd1978]
def rd7_3:=mD WD WP 415 89 [0xfd30f0123594fd310b8b9f56b5b9f04b5b90f00b2b90123f078fd3110123b1fd312b8b90fd146b201f6023574a01f602354f920123574af92012354012fd3133,0x59401fd3142b0c4ba1235c2b1c4ba123574ac4ba12354ba01f6e23574aba01f6e2354ba01235fc294de60135bcde01235f93b1def4a01235bcdeba0235c2bcde,0xba0123574adeba012354de0123fb6594b8fd17301238de01235fc2b1de0fd1ef1235bcde01b48de0235c2b1bdde0235b1de01235c9b1d2de01235bcde0123574,0xade0123546f4a0135946ba013574a6ba01354b3601359460ca12b0be601801b43f218b7012b0c30123b0ccb8bf01280ca123b0bd0b5012f215c9bc0123f21574,0xa0123f2154fd2220123594fd2220b2ba0123f9374b8f4aba01238f040123594fd315b80123fd1f08f4a01b438]
def rd7_4:=mD WD WP 477 27 [0xb3f4a0123594f4a012374f65013594ba01b435c98ba01b43574aba01b4354f65123594ba12b435c28f0bba12b435bcb6ba12b1ba12b43574aba12b4354bfba12,0xc0594baca123b0bdbab5ba123c0574aba123c054ba01f173594bad712b0b7ba1f17b0b7ba123574ab7ba12354ba01dd3594ba0123f0c8ba01d93b1ba0123f4c8,0xf4b0123b1bdba02d5b0f15ba012b1f48ba01238ba012d53574aba012d5354ba01235f0994b3ba0235c2bcb3ba0123574ab3ba012354fd1360123594bdba023ce,0x8f53ba0123b1ba0123ce574aba0123ce54bfd2ba012594bfba0123574abfba012354ba012f7b3594ba0123f98b1fd137ba0123b1fd137b5f32bab8f05ba012b1,0xba01235c274aba01235c24fd3160123594ba012f13b0ba0123fadb1bdba0123574bdaba0123540fd317123594ba012f54b0f1201235c8bcf1201235bcba01235,0xc874aba01235c84fd1f10123594]
def rd7_5:=mD WD WP 448 109 [0xba01235c974aba01235c94f2501b43594fccb8c401b435c9b1c401b43574ac401b4354b361b43594beb8b66128612b43574a612b4354f64012b43594ccb7b5b7,0xb6012b1b7012b43574ab7012b4354f99c30123594f99b5012b43f0c8c3012b435f3b4f2bc3012b4354c301b43c1594b6c30123b1b6c3012b1c3012b43574ac30,0x12b435401d9b43594012f69b0012b43f4c8cc01b43c1b1ccb60123b1ccb6012b1cc012b43574cca012b4354b301b4359401b43f598f3301b4380c71b435c9b1d,0x20c71b435bc0c71b43574a0c71b4354b6012d5594f15012b48012b4f7738f48012b48012b4d53574df12b43594012b43d38012b435f09bc012cdb435bcb302b4,0x35c2bcb6b301235bcb6b3012b1b3012f0e38b3012b43574b3f3c1b43594b3dfb5df0b5b301b43d38b8f2001b438f41b8b301b435f09b1]
def rd7_6:=mD WD WP 448 3 [0xb301cdb43594b8b30f1ab2b3f2f0b2b30b435c2b1bdb30b435b1b301f47b48b6b301b0b301f0eb438f06b301b0b301b435c9bcd2b301b435bcb301b43574ab30,0x1b43540f1a12f47594b60f1a1280f1a12f0e38f060f1a1280f1a12b43574a0f1a12b4354b6f2f012594f2f012b43574af2f012b4354bd02b43ce594f1001b43b,0x101cfb43ce8be01b2b60128012fd13938012b43f788f53012b43b1012b43ce574a012b43ce54bfbb01b4594bf01cfb438bfb6012b1bfd2012b48bf012b43574a,0xbf012b4354f6a012b43594012b43f98b10ca2b435c2bcbb0ca1b435bcb60ca128b60ca12b10ca12b43574a0ca12b435401cfb435c294be01b2f3201b435bcb60,0x125c2b1012f0e38012fc335b1f05012b48012b435c274a012b435c24f4d012b4359401f13b0012fd318b0012b43fad8bdbb01b43b1bd01cfb0bdb60128bdb601,689]
def rd7_7:=mD WD WP 432 112 [0xbd012b43574bda012b435401f54b435940fd13512b0b6f0b0128f0b012b43574af0b012b4354b6012c1594012f0e3b0012b43c1574f7301b435940f74b5b601b,0x4c1801f0eb43b0f0601b201b43fd223b1fcd01b43801b43c1574a01b43c1540c51b435940c5b201b43f40b0bb01b43574abb01b4354d001b43594d00b201b43f,0x79b0be01b43801cfb435c9b101cfb43574a01cfb4354f3712b43594b601235c8b1b60128012f0e38012dd35b1f6b012b4b0012b435c874f0412b43594012b43f,0x78b6be0123b1b6be012b1f06be0123b1be012b43574bef561b43594bef04b5f040b50f00b5be01d9b0be01b43f078b8be01b435f2d4be01f2eb4354be01f47b,0x4594b6be01b438b6be01b4b1be01f0eb43b1f06be01b435b1f06be01b43bcbe01b435c9b1be01b43574abe01b4354b6012594012f47f0eb0]
def rd7_8:=mD WD WP 449 29 [0x12f47b4574a012f47b4540123fa3574a0123fa354f38012b43594f45b8b6012f0e8f06b60128b6012b45c9bcb6d2012b45bcb6012b43574ab6012b4354f25b6,0x1b4594f38b6012b0f45b8b6012f0eb1f06b60128b6012b4574ab6012b454f38b60123594f45b8b60125c9bcb6d20125b1b60123574ab6012354f9ab6012594b,0x601fd13ab0fa0b601b0b60f63b2b6012f178f25b60128f38b8b60125fd13db1f45b60125b1b6012fbc8b6012574ab601254f06012f0e3594012b43fd17ab1012,0xf0eb435fd1fb4fd1fc012f0eb4354012f0eb43574012f0eb43bca012f0eb43540123fd17a594012f0e374fd319012594f0601d9b43b0012b43fd1f9b1f06012b,0x43574f06012b43bcf06a012b4354f06012374f6c012b4359401f61b435c9bcf4601b2f4601b435bc012fd17bb2012fd17b8d2012b45c9b1012b435c974a012b4,0x35c94fd13c012b43594012fd1fab0]
def rd7_9:=mD WD WP 465 16 [0xd2012b435f9b4d2012b43f9c54d2012b43574ad2012b4354c4df123594c40123f8980123fd17cb10f961235c9b1d20f961235bc0f96123574a0f9612354bf012,0xf705940fd17d12380ca123f708bd0b50123f70574a0123f7054c401f1735940fd17e12b0f2501f17b0f25601b0f250123574af25012354c4f04123594c401ddb,0xc40123fc480fd31a123b10123fc48fcc60138c4f3712b0c401d9b0c40123fd31b8fd2240123b1fd2240b20123fd31cb0b7c46138ccb8c460135c9b1c4601357,0x4ac4601354c4b3613594c461235c2b1c4f0b61235bcc46135c8bcc46123574ac4612354c40123f0c594c40123f4cb1f15c4012b1f48c401238c4012d53574c40,0x123d3594c401235f09bcc4b30235c2bcc4b30123574bdc4023ce594f53c40123b1c40123ce574ac40123ce54bfd2c4012594bfc40123574abfc4012354c40123,0xf98594f05c4012b1]
def rd7_10:=mD WD WP 489 49 [0xc401235c274ac401235c24fd31d0123594c40123fad8bdc40123574bdac4012354c40123c1574f6bc40123594c401235c874c40123f07594fd31e0123b1c4012,0x35c974ac401235c94bd60f5723594f866012b1601fd16b238fd16c601b0be601f578601f5723574a601f572354f2601235f4e94f260f1c1235bcf2601235f5e4,0xf260f18123546fd12e0123594bd6f260b0be6f260186f260123574a6f26012354c30123f72594ccb80cab5bd0b50123f72574a0123f72540f1c1235f4e94b360,0x1b060fd31f1235bcbe60135f4ebc601235f4e74a601235f4e4601235f4efd17f4fd180601235f4e40f1c1235f5e40f1cf1812354fd12f6012359460f1c1235fd,0x32046fd3210f1c12354b360f1c1359460f1c123574a60f1c123540123fd322594b30f1c12380f1c123c2bcb360135f5e460ca12b0bd60b2be6018f8760123546,0x1235f754b360f18135460f18ca128bd60f18b0be60f181b1]
def rd7_11:=mD WD WP 435 60 [0xb3613c0594bf612b06ca123b0bd6b5be61b06123c0574a6123c054f6460123594b76c3b2ccb76b2b760123574ab760123546d7123594f25b761b0f64b7612b0f,0x9db8b7b3618b76ca12b0bdb76b2b7bb61b1b7be613b0b76123574ab7612354c3012f693594f286012860123f0cb16c301235f3b46f2bc30123546c3013c15946,0xc30123574a6c301235460fd147123594601d9860123f4c8cc6013c1b1cc60123574cca6012354f33601359460c713574a60c71354bd602d53594be601b0f1560,0x12b16012f7738f48601286012d53574a6012d5354b3f4b0123594f416b5601235f09bc6012cd35bcb360235c2bcbdb360235bcb360135c8bcb3be60135bcb360,0x123574ab36012354b36f4b013594b3b56b8f0db36b26df0b2b36013d38b8]
def rd7_12:=mD WD WP 456 97 [0xf206013594f41b8b360135f09b1b3601cd35bcb8b36035c2b1bdb36035b1b360135c9b1d2b360135bcb36013574ab36013540fd13f123594bd6023ce8f106013,0xb1be6013ce860123f78b1f5360123b160123ce574a60123ce54fd22560123594bdbf60b0bfbb601b1bfbe60138bfd26012b1bf60123574abf6012354601fd323,0x23594f6a601b06012f7b860123f98b160ca1235fd1484fd14960ca1235460ca235c29460ca13c15bcbb60ca13b160ca123574a60ca123540fd182123594601cf,0x35c2b1be601b0f32601235bcf326018f0560128601235c274a601235c246fd1010123594b86f4db86012f138601b060123fad8bd6013c1b1bdbb6013b1bd601c,0xf8bdbe6018bd60123574bda6012354fd18301235946012f54b0601b0f0b60123574af0b6012354fcd60135946013c1574]
def rd7_13:=mD WD WP 439 78 [0xa6013c15460c51359460c5b06013f40b0bb6013574abb601354f44613594d060b5d060b0601cf3574a601cf3540fd3241235c89460fce1235bcbe60135c8bc60,0x1235c874a601235c84bef12012359460f00b2be601235f2d4be6012f2e354be60123574abe6012354be6f12013594beb56b86f04b5be601fd198b0be60f0018b,0x8be6013f078b8be60135f2d4be601f2e354be60135c994be6013574abe6013540fd3251235946f6c0b560fb8b2f4660135c9bcf4660135bcd260125c9b160123,0x5c974a601235c946fd13c012359460fd146b2d2601235f9b4d260123f9c54d260123574ad2601235460c6b0b86f0a0b5b80d712c0594ccb7b5b7012c0574ab70,0x12c054f280123c0594c30123c05f3b4f2bc30123c054c30123c0574ac30123c054bf12c05f2494]
def rd7_14:=mD WD WP 412 106 [0xfd147123c059401d9b01f3ab2ccb312b5ccbf128ccf1d123b0b3dfb5b8b3012fd10e38b8f410123c08012cdb0bdb302b0b30123f2ab1b30123c0574ab30123c,0x54bf0f1d2c0594bdbf0b2bf01f2c28bf012c05c8b1bfbe012c05bcbf012f2a8bf012f2ab1f3fbf012c08bf012c0574abf012c0540fd326123c0594bd0f1db20,0xf1d123f2ab1f3f0f1d123b10f1d123c0574a0f1d123c054f6a0123c0594f6ab5012f7bb2fd327012b00ca123c05fd1484fd1490ca123c0540ca1f2c235940ca1,0x23c0574a0ca123c054f4d0123c0594f4db5012f13b20123fd14080123fd140b1bd01f2c23801f2c23574a01f2c2354f230123574af23012354f37123c05940fc,0xeb80123f2ac8bc0123fd2065b1bef04123c08b80f00b8be01fae23b1b8be0123c05f2d4be012f2e3c054f3fbe012394be0123c0574]
def rd7_15:=mD WD WP 434 10 [0xabe0123c054fd1e60123c05940123f2ac05fd3284fd3290123f2ac0540123f2ac05740123f2ac0bca0123f2ac0540123fd32a5940123f2a740fd32b123c0594f,0x3f0123c074012fd32c3594f3f012374f16b7bb012594b70123f68bcb7f390123b1b70d7123574ab70d712354012fa83594fd209012b00d71235f68b10d7123b1,0xf390d71235b1f390d7123bcf390b20d71235fd1854fd1860d712354b30d7235940d7cab2bb0d71280d7123574a0d712354b70fd32d23594f64012f17b0f9db8c,0xcb7b5b7bb01f17b1b7012f173574ab7012f17354c3012f173594ccb80c71b0b30b50fd18712b001cff17b0be01b2012fd12cb2fd12d012b0012f173574a012f1,0x7354f2501f1f3594f6401f1f2b0f9db8ccb7b5b701f1f23574ab701f1f2354fb50123594b301f1fb00ca1f1f2b0bd0b5be01f1f801f1f23574a01f1f2354b701,205378827668]
def rd7_16:=mD WD WP 358 99 [0xb7012f0c594f640123fd199b1f64b7bb0125b10fd32e123b1012fd188b0fd32f012b0b70fbdb2b7012f67b0b701b0b701fd330b0b7012f4c8f9db7bb0128ccb7,0x123fd14abcfd19ab70235b1b30123fd14a8fd19a0123b1fd19a0b20123fd16ab0b7012dd38b7b31235f24bcb7012d935bcb701b0b701f3ab0b7b5ccb7bb12b00,0xfd1891238fd3310b5b7f91b5b70c7123574ab70c712354fd18a0123594fd18fb8b7dfb5b7012d38b7b30123574ab7b3012354b7f6a123594b7012f7bb0b7bb0c,0xa12b1fd3320123b1fd333b8b7f4db5b7012f13b0bdb7bb012b1b7bb015c8bcb7bb012574ab7bb01254012fd3343594fd335012b0b712f8bb0b7f4412b0b7d00b,0x2fd33601b20123fd3378b7f371238b7f8db5b7f6b0128fd33801238fd339b8fd33ab8fd226b8b7f56b5b7f04b5b7012f078]
def rd7_17:=mD WD WP 443 26 [0x1fd19b2dd3594f1b01fd19b28f28f1b01b0f2801235f3b4f28f2b012354012fd1fe3594fd20d012b00123fd33b8fd33c01238f2802d5b0b3f2802b0f28023ce,0x8bff280238bbf2801b2f280123574af28012354012dd3f0c594012dd35f3b4f2b012dd354c3012dd3c294c301dd3c15bcbbc301dd3b1c30123fc9b1f55c30123,0xb1f37012dd80c71b0b30b50fc012b0012dd3ce8012dd35c2bc01dd3c15bcbb01dd380123fc98f55012dd38f550128012dd35c9b1012dd3574a012dd354c30123,0xfd18c594f1b0123f0cb1f1b01235f3b4f1bf2b012354f1bc30123c294f1bc3013c15bcfd1410123b1b3f1b01b0f1b01235c2b1bdf1b01235bcf1b0123574af1b,0x123540123f0c5f3b4f2b0123f0c54c30123f0cf2494c3012f0cc15bc0c7123f0cb1b30b5bf01280fd33d1238012f0cc180123f0cfc98fd33e0123f0cb1fd1ff,0x123b10123f0c574a0123f0c54]
def rd7_18:=mD WD WP 439 23 [0xc30123f24f3b4c30123c2b1c30123c15b1bbc30123b1f2bc30123f244f2bc30123c24f2bc30123c154bbf2bc30123bcc30123f2474ac30123f24401fd18d2359,0x4c30123f598c30123fb0bcc30c7123574ac30c712354fd33f0123594f30c3b5f15c301280fd1241238c30123d38c30123f09bcb3c30235c2b1b3c3023b1b3c30,0x123574ab3c30123540fd340123594fd3410b5f10c3b8bfbbc3012b1fab0123b1f32c3b8f05c3012b1c30123c274ac30123c24fabc3012394fd20ec301235b1c3,0x123c1574ac30123c154c30faf123594b8c30f58b2c30c5b2c30123fd19cb1bbc30123574abbc30123540fd20f123594f34c3012374fca0123540123d35f2494,0xf2001238b3012fd16135bcb8fd142b3012b0bffd142012b1fd3420123801fd210b2be0123f247401fd19d235b1a01fd19d2354fb90123574afb9012354fd2270,0x123594fd343b8bb0fd147b5]
def rd7_19:=mD WD WP 418 106 [0xf04012d935940c71b0b30b50fd22812b001d93c18bb01d93801cfb20123fd1818f31012d938f310128012d93574a012d9354f0401d93594fccb80fd228b5fd22,0x70b5bfb801d93fd1818f3101d93801d93574a01d9354fd2290123594b301f3ab001f3a23574a01f3a2354fd22901f3a3594bfb801f3a35fd3444fd34501f3a35,0x401f3a3574a01f3a3540c7123f4c594b30b5bf01280fd3461238cc0123f598ccf330123bcfd20501235b1cc0123d38cc012cd3bcccb3023c2b1ccbfbb0125b1f,0xd2130123b1cc0c5b2cc0123f40b1ccd00235b1cc01cf23740fd19e235b1a0fd19e2354012f7c3ce594012f7c35c2bc01f7c3c15bc0123fd2158012f7c35c9b10,0x12f7c3574a012f7c354f8a01235c294bdf8a01235bcf8a0123574af8a012354b30123fcb594fd3470123b10123fcb574a0123fcb54]
def rd7_20:=mD WD WP 476 42 [0xfd3480123594f15f080128b3fac01238b8f080123d38f20f080123b1b3f080235c2bcbdb3f080235bcb3f080123574ab3f08012354fd3490123594f10f08b8f3,0x2b8f05f08012b1bdf08012374f080123c15b1af080123c154f080123c874f080123c9b1f9101235c994f910123574af910123540c712cd3594b3f330128b30c7,0x123574ab30c712354b30c7235f0994b30c72cd35bcb30235fb0bcb30c723574ab30c72354b3012cd35940123f59574a0123f5954d00123594d00b20c7123fb07,0x40b5f330c71235fd34a4f330c7fd34b12354f330c7123574f330c7123bcaf330c712354fd34c01235940f00b50123fd1f68f330123c9b1f33012374fb1023594,0xc72d53574a0c72d53540c71f133594fd34d012b0be0c7123574abe0c712354fd1f70123594d20c71235f9b4d20c7123f9c54d20c7123574ad20c712354f3001,0x23574af30012354f30fd34e123594f301235fd34f4]
def rd7_21:=mD WD WP 456 31 [0xf30fd35012354bef30123594f30123574af3012354bdf1502594d002d53b0fd22a012b0f1501cf28f04012d5380f00b2f15be0128f48be0123b1f15012574af1,0x501254012f77374f48012b0b30123f89594b3012fd3513b1f0d0123d3b1f0d01235f09bcf0db30235c2bcf0db301235740f3c123d35940f3c1235f09bc0f3c12,0xcd35bcb30f3c235c2bcb30f3c123574ab30f3c12354df0123d3594df01235f09bcb30123f5c5bcb3fd1250123b1b3df0235c2bcb3df0123574ab3df012354df0,0x123f5c594b8df0235c2b1bddf0235b1df0123c18df01235c8bcdf01235c9bcdf0123574adf012354f20012d3594f410123b00123d35f09bcfd1620123d35bc01,0x2cdb0bdb302b0b30123fb2b1fd191b30123b1b30123d3574ab30123d354fd13e0123d3594fd13e0123b10123d3fd2198fd18f0123d3b1fd18bb8bd0b2012d3c1,0x80123d35c8b1be0123d35bc0123fb28]
def rd7_22:=mD WD WP 480 64 [0x123d35fd21b94fd1900123d35bcfd191b80123d3574a0123d354b30123fd19f594f2001235f09bcf20012cd35bcf20b30123574fd22b0123594f2001235fd35,0x2b1f200123fd19f5bcbdf20023b1f200123574af20012354b30f0023594b30123fc58f410123f09bcf41b30235c2b1f41b30123574fd17601235940123fc58bb,0xf4101238d2b30123f09bcfa7b301235bcab30123f094be0123f0994a0123f094b30fce23594b301f13b0b30123fd3538b3d602cd3b1b302cd35c2bcb3d002cd3,0x5bcb3d0028bdb302cdb0bdb302cd3bcb30123f885b1b3012cd35fd1324b3fd192012cd354b3012cd3c994d2b3012cd3bcb3012cd3574ab3012cd354ab3012cd3,0x4faa0123594012cd3c18bb012cd3b1012cd3c8bc0123f885b1012cd3c9b1a012cd34b3fb1023594b30235f80b1b3d6023574ab3d602354b302fc63594b30cf23,0x5c2b1b3be0b2b30235c274ab30235c24b301fd14b3594bdbbb302b0bdb30cfb0]
def rd7_23:=mD WD WP 439 17 [0xbdb3023574bdab302354b30123c1574b30123f40594bbb30135c8bcbbb30123574abbb3012354b301cf23574ab301cf2354f6bb30123594b3fd22ab5b30123f0,0x7b1b3be0123574fd3540123594b3012fd138b0b8b30fb82b0b3fd35501b2b30fd146b0d2b301235f9b4d2b30123f9c54d2b30123574ad2b30123540f71123574,0xa0f7112354f1e0123574af1e012354bdf1002359401f9523574a01f952354f100fd356123594f10fd3570b2f10012fd3588f100123574af10012354f440123ce,0x594d00b2fd1f801238f040123ce80f00b201fd1772380123f7874012fd2003594f53012374fd3590123594012fd35ab0bdbfbb028bf0f501b0bf012f408bfbb0,0x15c8b1f34bfbb015b1bfbb012574abfbb01254fd22c0123594bfd00b2fd35b01b2bff6b0128fd35c01238bf012fd1978fd35d01238bf0f00b2bf012f078bf0fd,0x22d128bf01fd22eb0]
def rd7_24:=mD WD WP 424 11 [0xbfd20125f9b4bfd2012f9c54bfd2012574abfd201254012fc8359401b201fd35eb20123fd35fb0f6a0123c18bbf6a0123b1fd207b501f7b3c18bb012f7b38bb0,0x1b0fd20b012b0fd360b8fd201b8bb0ca1235fd1484bbfd1490ca123540ca23c274f190ca1235940ca123c1574a0ca123c1540f50ca1235940c5cab0bb0ca1235,0x74abb0ca12354fd12b0b0fd1a00123574afd1a0012354f4401235c294d00b2fd20201235b1f3201cfb2f0501cf2b1a01cf23c24f0401235c29401f85235bcf05,0xbe0128be0123c27401fd1a1235b1a01fd1a12354f320fd361123594f32fd3620b2f320123574af32012354f05012574af0501254f4d012fd1443594b8fd363f4,0xd012b00123fd21db1f4d0123c18bbf4d0123b1f4d0123574af4d012354fd184012f133594fd1840128fd364012f13b001f133c1b1bb012f1338bb01b00123fd2,244743934520]
def rd7_25:=mD WD WP 442 13 [0x12f133574a012f1335401fd14b23574a01fd14b2354bdf190123594fa5b5bd0f50b5bd0c5b0bd012f8bb0bd01cf2374bd0f561235940fd1a2123574a0fd1a21,0x2354fd365012f543594fd366b8012f543574a012f543540fd1a3123574a0fd1a312354fd1930123594f730123574af730123540123c1fd21e5940123c1fa3574,0xf250123c1b1f190123b1af19012354fd36701235940f74123574a0f7412354fd22b0123c15940123c1fd19fb1f200123c1574f370123c1594f6b0128f8d013b0,0xfd14cb5f04012b2012f078be0123c1574fd3680123594fd178b8fd1780b2fd3690123c1b0fd22fb8fcd0123c1574fd22f01235940fd36ab50f50123574a0f50,0x12354f820123574af82012354be0f58235940f5823574a0f582354f5101235940c51235f29b1f490c51235bc0c5123574a0c512354f5b0c523594f51b80fd194,0xb50c5235f29b1]
def rd7_26:=mD WD WP 459 27 [0xfd36b0c523594f49b80c5235c8b1be0c5235b10c523574a0c523540123fd19c74fd36c0123594fd21ab80123f4074bb0fce123594bb0f00b2bbbe01235f2d4bb,0xbe012f2e354bbbe0123574abbbe012354fd36d0123594012f8b35c9b1012f8b3574a012f8b354f4401235c994f440123574af44012354d002f9e3594fd19501c,0xf2802f9e35fd14d4fd14e02f9e354fd1950cf2f9e59402f9e3574a02f9e354d001235fd14d4d0fd14e012354fd23001235940123fd13b8d00123574ad0012354,0xd00235fd14d4d0fd14e02354fd133d0023594d0fd230b5d0023fd13b8fd22cd00238d00235c8b1d00235c9b1d0023574ad0023540123f79574a0123f795401cf,0x23c874a01cf23c8401cf23c974fc7012354012f66b0fd36e0123594f370123fd2318b8f370123574af37012354bef8d0135940123fd36f8f8d0123574af8d012,0x354f0401235c894fd37001235bc]
def rd7_27:=mD WD WP 452 59 [0xfd14c123574a0fd14c12354fd1a40123574afd1a40123540f56f001235940f56123f07b10f561235f2d40f5612f2e354fd37101235940f561235c9b10f56123,0x574a0f5612354f0401fd19823594f040123f07b1f0401235f2d4f04012f2e354be0123f5f594fc10123b1f040123f5f8b8f0401235c9b1f040123574af040123,0x540f001235f2d40f0012f2e354fd37201235940123fd17980f00123574a0f00123540123f075f2d4012f2e3f0754fd37301235940123f07fd3748fd2260123f0,0x7b10fd375123b10123f07574a0123f0754012fd14535c994fd37601235bcf6c012fd145b0b8fd377f6c012b0f6c0123574af6c012354012fd37835c994fd14f0,0x123574afd14f012354012fd37935c994fd37a012b0fd37b01235bc01f6123574a01f6123540fd2321235c994fd1a50b5f460fd2321235bcf46fd1a50b2b80fd3,0x7cb5f460123574af46012354fd37d0123594012fd107b001b2fd37e01b2]
def rd7_28:=mD WD WP 24 48 [0xfd37f0123594012fd204b0fd380012b00fd381b5fd3820b5]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++((rd7_3++rd7_4)++(rd7_5++rd7_6)))++((rd7_7++(rd7_8++rd7_9))++((rd7_10++rd7_11)++(rd7_12++rd7_13))))++(((rd7_14++(rd7_15++rd7_16))++((rd7_17++rd7_18)++(rd7_19++rd7_20)))++(((rd7_21++rd7_22)++(rd7_23++rd7_24))++((rd7_25++rd7_26)++(rd7_27++rd7_28)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 323 119 [0xf84b90123594f84b5b9012dbb0b8f0db9012b0f0db5f36b9b8f36b5b90123f118b8f16b901238f16b5f8cb9b8f8cb5b901235fd196b1b8fd220b901235b1f7ab,0x8f7ab5b9bab8b9bab2b9012b4b0c4b901286b86b9b2b90123c08b7b90123b1b9c3b5b901235f24bcccb901235bcf08b8b90c7b2b3b90b2b90cab2b90235c2bcb,0xdb901235b1bdb90b0b90123c18bbb90123b1b901cfb0b901235c8bcf34b901235bcbeb8b901235c9bcd2b901235bcb90123574ab9012354c301da2359401f60b,0xf9201b201fd383b2fd38401b2be01dab201da23574a01da2354c4ba123594c40b5ba01f6eb2deba01b0deb56ba01b06012b00123f218fd38501238]
def rd8_1:=mD WD WP 370 17 [0xba01235f9394b8f4aba01235b1f4ab5ba01b4b0ba12b2ba123c08b7ba01238b7bab2bac30b5ccbab5ba012d58b3ba0128ba0123ceb1bfba0123b1ba0cab2ba01,0x235c2bcbdba01235bcf0bb8ba01235c8bcbeba01235bcba01235c9bcd2ba01235bcba0123574aba012354c401b43594612b2b70b8c3b8ccb80c71b0012b4d5b0,0xb3012b48b301b00f1a12b2f2f0b5012b43ceb1bf012b43b10cab5012b435c2bcbd012b435bcf0bb8012b43c1b101b2bb01b43801cfb2012b435c8b1be012b435,0xbcbe01b0012f47b480123fa38b6012b438b6012b4b1b601238b60128012f0eb43b0012f0e801235fd386b1f06012b435b1f060128012b435c9b1d2012b435bc0,0x12b43574a012b4354]
def rd8_2:=mD WD WP 369 12 [0xba0123594f0dc4b80f96b2012b4b00123f708f25c401238f25b5fccc4b8fccb501235fd387b1fd388c401235b1012fd3898c4601b0c4612b0b7c40b5c4c3b5cc,0xc4b5c4012d58c4b30128c40123ceb1bfc40123b1c40cab2c401235c2bcbdc401235bcc4f0bb5c40123c1b1c401235c8bcc4be01235bcc401235c9bcd2c401235,0xbcc40123574ac4012354601f57235946f2601b00123f72b1601235f4eb1b8fd38a01235b160f1cb5b8601235f5e460f18123546123c0594b7601238b76b26c30,0xb5cc6b560c7186012d5b0b360128b3601860123ce8bf60123b160cab2601235c2bcbd601235bcf0bb86013c1b1bb60138601cfb0601235c8b1be601235bcbe60,26800901441969]
def rd8_3:=mD WD WP 347 11 [0xd26012359460123574a6012354b7012c0594c30123b0123c05f24bccc0123c05b1ccb5b30b8bf01280f1d123b00cab5bd0b501f2c23b1f2301b20123c05c8b1b,0xe0123c05bc0123f2a80123f2ab101235fd38bb1f3f0123c05b1f3f0123b10123c0574a0123c054f16b70123594b70d7b2b8fd11eb70b5b7012f178b8f25b7012,0xb0b701f1fb0b8f64b701b2f64b5b701235fd199b1b8f9db701235b1b70123fd14ab1b8b7c301238b701235f24bcb7b5ccb701235b1ccb7b2b7f080b5b70c7b2b,0x7b30b2b70cab2bdb70b2b7bb012b1b701cf238b701235c8bcf34b701235bcb7beb5b70123574ab7012354c301fd19b23594f28c301b0f28b5c3012ddb0b8f1bc,3303552261045]
def rd8_4:=mD WD WP 411 77 [0xc30123f0c594b8c301235f3b4f2bc3012354c301235f2494c30123b1c312358c30c71235b1c3012d58b3c30128d6b8c30123ceb1bfc30123b1c301235c2bcc30,0x123b1bdc301235b1f0bc30123bcc30123c15b1bbc30123b1c301235c8bcf34c301235bcc301235c9bcc30123574ac3012354b301235f2494bfb80123c18be012,0x3801fd19d235bcfb901b2fd142b801235f2474a01235f244c301235940fd147b5012d9b001b201f3a2b201f3ab00123f4cb001235f24b1cc0c71235b1ccb30b2,0xccbfb5cc0123c2bcccf0b0123b1cc0123c15b1ccbb0123b1cc01cfb0ccbe01b0cc0123574cca0123540fd19e23594012f7cb2f8a012b00123fcb8f08012d538b,0x3f080128f080123ceb1bff080123b1f0801235c2bcbdf0801235bcf080123c1b1f0801235c8bc]
def rd8_5:=mD WD WP 370 25 [0xf0801235c994f080123574af08012354f910123594b30c7b5b30c7b0b301b20123f5980fd38c12380c71235fb0b10b5f330c71235b1f330b20c72d5b00c7ca12,0xb0bd0c7b20c71235c8bcbe0c71235bc0c71235c9bcd20c71235bc0c7123574a0c712354f300123594f30b5bd02d5b201cfb5be01b2f15012b1012f773b0f4801,0x2b0012d53574a012d5354f0db30123594b30f3cb2b3df0b2b80c7b5b30123d38b8f20b301238f20b5f41b3b8f41b5b301235f09b1b8fd162b301235b1b3012cd,0x8b8b3d602b0b30ca1b2b30235c2bcbdb301235b1bdb30b0b30123c18bbb30123b1b301cfb0b301235c8bcf34b301235bcb3beb5b301235c9bcd2b301235bcb30,0x123574ab30123540f71123594]
def rd8_6:=mD WD WP 425 79 [0x1235f809401fd38d235b1bed601b2d60123574ad6012354f1e0123594bd023ce801f95238f1001b201cf23ce8be01b20123f78b1f53012380123ce574a0123c,0xe54fd2250123594bdbf0b2bfbb0128bf01cf238bf01235c8bcf34bf01235bcbfbeb5bfd2012b1bf0123574abf012354f6a0123594012f7bb0fd38e012b00123f,0x9880ca1235fd1484fd1490ca123540ca235c2940ca123c15b1bb0ca123b10ca123574a0ca12354fd1a0012359401cf235c2b1be01b201fd1a1235bcf3201b2f0,0x5012801235c274a01235c24f4d01235940cab5012f13b001fd14b2b00123fad8bd0123c18bdbb0123b1bd01cfb0bdbe01b0bd0123574bda0123540fd1a212359,0x4012f54b00fd1a312b0f0b0123574af0b012354f7301235940123c1fa38f250123c1b1f190123b1]
def rd8_7:=mD WD WP 393 52 [0xf74123594f200123c180123c15c8bc01b2f34013c15b1be012b20123fd223b10123c15fd233b101238fd38f01235b1fcd0123c18fcd0123b10123c1574a0123,0xc1540f50123594f820b50f58b20c51b50c5b201235fd19c80123f405b1bb01235c8b1bb01b0f34bb0135b1bbbe012b0bb0123574abb012354012f8b3594f4401,0x2b001cf2f9eb00b50b5d001cf2b2d001b0d00cfb2d00b2f3401cfb2f34012b00123f798be01cf23b1be01235b101cf235fd14d4fd14e01cf235401cf235c8940,0x1cf23b101cf35801cf235c9b101cf23574a01cf2354f3701235c894f3701235bcf8d01235c8b1f8d01235bc0fceb5f340123c8b1be012358be01b0f6b01235b1,0x1235c874a01235c840fd14c123594fd1a40b50fd390b501cfb2]
def rd8_8:=mD WD WP 249 108 [0x123fd19759401235c8b1f340123574f34a012354be0f56123594b8bef040b5b8be01fd198b2be0f001b0b8be0123f078b8be01235f2d4be012f2e354be01235,0xc994be0123574abe012354f6c01235c994f6c01235bcfd14f01235c9b1fd14f01235bc0fb8b501f61235c9b101f61235bcf4601235c9b1f4601235bcd20125c9,0xb101235c974a01235c940fd22d123594fd13c0b50fd146b5012fd391b001fd22e2b0d201235f9b4d20123f9c54d20123574ad2012354]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++rd8_3))++((rd8_4++rd8_5)++(rd8_6++(rd8_7++rd8_8))))
def rx8:=t16 rd8
def rd9:=mD WD WP 164 92 [0xb9012359401dab2ba01b2012b4b0c4012b06b80123c08b701238c3b801235f24b1cc01235b1f08b80c7b5012d5b0b3012b0d6b80123ce8bf012380cab501235c,0x2b1bd01235b1f0bb80123c18bb0123801cfb201235c8b1f3401235b1beb801235c9b1d201235b10123574a012354]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1193364]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 3 rB s0B s0L (zS 4 rB s1B s1L (zS 1 rB s3B s3L (zS 4 rB s1B s1L (zE 0 1 rB s18B s18L (zS 32 rB s20B s20L (zS 1 rB s2B s2L (zS 0 rB s22B s22L (zS 16 rB s5B s5L (zS 18 rB s4B s4L (zE 2 4 rB s24B s24L (zS 0 rB s15B s15L (zS 0 rB s31B s31L (zS 2 rB s2B s2L (zE 1 4 rB s33B s33L (zE 1 5 rB s36B s36L (zS 0 rB s15B s15L (zS 1 rB s0B s0L (zS 2 rB s27B s27L (zS 50 rB s4B s4L (zS 0 rB s38B s38L (zS 0 rB s2B s2L (zE 1 2 rB s39B s39L (zS 0 rB s42B s42L (zE 0 4 rB s43B s43L (zE 2 3 rB s44B s44L (zS 48 rB s5B s5L (zE 0 5 rB s46B s46L (zN))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 420 1048575 44 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,1024,2048,16384,32768,65536,131072,262144,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,9007199254740992,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,2,8,16,32,64,128,256,512,4096,8192,524288,1048576,4194304,68719476736,274877906944,17592186044416,0x8000000000000,4503599627370496,0x40000000000000] rC1 rK1
  have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
  have n3:2=rd3.length:=by decide +kernel
  have l4:=lSF2 rd4 2 rx3 (dH rP 5 14 [0xf95e0f50f50f95]) c l3 n3
  have n4:38=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 38 rx4 (dH rP 38 109 [0xf95f50f50f951e8fc7fd1a7fc7fd1a7f51f511f3ef70f51121fd1abfd1acf3ef70f47f47f96f52f97f96f52f97f32f32f48f48f47f713]) c l4 n4
  have l5_1:=lSF2 rd5_1 38 rx4 (dH rP 41 102 [0x26fd1b4fd004fd1b429f72f72f613f613b93fd1b43f728226c0fd004fd0040f53e0f732c0f98f74f75f73f76f74f75f76f76b0]) c l4 n4
  have l5_2:=lSF2 rd5_2 38 rx4 (dH rP 16 45 [0x3fd00bf32f62b8fd0040f634fc8f77f3ffc8f63f77f3f]) c l4 n4
  have l5_3:=lSF2 rd5_3 38 rx4 (dH rP 41 96 [0xf40f63f40033f47f773e29363f403f62f78b8fd1c5f474e1f483bc39f73fd1c6f74fd1c7f75fd1c6fd1c6fd1c733b8]) c l4 n4
  have l5_4:=lSF2 rd5_4 38 rx4 (dH rP 17 60 [0xf71fd1c5f3f0fd010fd011fd1c8fd012fd1c6f99f99b0f99f76b6b6fd1c8]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 (LNa l5_3 l5_4)))
  have n5:302=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 302 rx5 (dH rP 249 62 [0x441e144041e221244bb1e2414e022f5022c02c0fc76f50fd1a7c0211fd1a722c062f516fc7f511e221e22c02f3e6b0f70f3e12f18612bc1431e3fd1abfd1a71e,0x21fd1acf47b04fd1ac4b04f47f961e0221122f52f97b0f524b0f9700121e2211f32f48f32400f4802232e044c0f712c02f71224242e046112112f186fd016f1,0x870b0f1840121f186f7221f610fd018f3ef72f6111bc112f18613911c011fd1b7f53f7311f981e021e1f74f751e1f76fc912f186f981122bc1f53f76f51f3ef1,0x8f18fd1acf52f18f186e0f18f73fc966f47f97407f724b00f6140f50fc7f62]) c l5 n5
  have l6_1:=lSF2 rd6_1 302 rx5 (dH rP 102 67 [0xb00f18404f63f77433c0c02c01f63041e02112121e121c8e04f1840121e221e22f3ff40f78f3ff40f18f3f6f401121213b9612122cbb6b06be30fd01840390cd,0xfd1c81e2c01e2fd1c8c0f99fd1cafd1cbfd1ccfd1cdf99fd1cefd1cafd1cbbb1f54]) c l5 n5
  have l6_2:=lSF2 rd6_2 302 rx5 (dH rP 131 9 [0xbbf55f56f55f9af56b0f9b4b0fca4fcb442fd1d64fd1d71121e021e0f9cfd1d9f9c4fd1daf3ffd1d9f402c022c02c0c0424422c02c0e0244fd1ccfd1cd2f54f9,0xaf632442b0fd1ce33f70f62f77f78fccfd1dcf9bfcafcbfd1d6fd1d7fd1dab01f96123f18963f323f9c9f489fd1d9c8c0104e13409044044b84bf393e19fd01e,18047615811]) c l5 n5
  have l6_3:=lSF2 rd6_3 302 rx5 (dH rP 99 44 [0x339239339fd0203343e06339f79f7938fd1def796336e03fd1df8fd1dffd1dffd1defd0226fd0226f7a23e2fd0223fd0226e0396011447fd1e171e0844fd1e2f,0x9d54e03406b07704070b962300763e19362fd1e4fcd6]) c l5 n5
  have l6_4:=lSF2 rd6_4 302 rx5 (dH rP 220 116 [0x1e121212fcd1e02f9e6fd1e7fd024f9e2fd1e8252e032256f9f69fa0f9f2121e02811f7b632b9612233f7b3e2b9fd1ec3f9e3f9f3b96696e13969696963d63fd,0x1e7fa13e0b833fa03e0b8fd1ec3321b9685018061221033603136312231932022f7c60f7c408631b96363393e1636911b96f7c369b0339fd0273343e021e0fd0,0x1661b96fd1ef2fd1f0f18fd016fd0183fd1effd1f0f18fd0167b04b07fd1ef04fd028b00fd1f02f50fd1f182e011fd1f122562fd1f26fc7fd1f2]) c l5 n5
  have l6_5:=lSF2 rd6_5 302 rx5 (dH rP 114 1 [0x11266fd1e4fcd21b9668fd1f11182113fd1f2f9e26fd1f32fd1f42622fd1f32fd1f422c0fd1f52fd1f66fd1f5fd029fd1f634944242e046fd1e4fd1f726fcd2f,0xd1f7fd1f86fd1f86446446621e0fd0246fd024b04fd02ab04fd02b3b09b0fd016fcefd1f81fd1fbfd018f9efd1fb42fceb0fd1fbfa1fd0246fd0186b021b96fa,2]) c l5 n5
  have l6_6:=lSF2 rd6_6 302 rx5 (dH rP 142 45 [0xf4133fa2f416934060fa24b0070f410f7d7f7d0736112313fa3fcff7e44b00f7e223f64f57f7efd02d40f57408fa4f58fa4f7ff58fd207040fd207f7ffd02e0f,0xd1df1fd208fa51181e3811fa31e4fd20afd20bfd208fd20af7efa5fd20b0fd20830fa5fd208070fa5022fd20c60fd20c1fd207f642fd20c369112112fd20d6b0,0xfd20d3fd20d3fd02df57693b8b834fd20eb8d0fd20e04]) c l5 n5
  have l6_7:=lSF2 rd6_7 302 rx5 (dH rP 177 112 [0xfd20e082e044b03b04911b52fd20fb5fd029fd2102e0fd211fd212fd210b01fd213fd214fd031b7fd2153fd21133fd03133b13e1fd03139fd031b7fd02bfd031,0x39fd2129e0bafd214fd215993e0443fd02ef7d3e2009b726f583343e29b7b73f5849e10fd02efd02e3e4049e0f7f49e0021fd2176fd21701fd21732e05122fd2,0x186fd21841b2122fd1e83fd2189f9f33b2fa6fa63092fa60fd1e83fd21af7c9f9ffd21a0fd21ab961223e0b933b96e036673661313fd20e3]) c l5 n5
  have l6_8:=lSF2 rd6_8 302 rx5 (dH rP 186 27 [0x131288fd21bd0f7bfd21b63e0633fd03633fd0366633fd21cf7c3fd21afd21c3633fd21b3e1fd03733fd1fb3fd03763e1690123066b93f00d0603304b9fd21ef,0xd21f60960411b96123fd2201b96fd221fd0183fd220fd22169fa712121fd2236fa71212fd224fd225b9611fa71e0211221fd226fd227b96fd228fd229fd22afd,0x22b213d0fd2233fd224fd228b9fd22cfd22d69f0069fd225fd229b96fa82fa9d03fa8fa9b8f7b1f806b9faafd232fab2facfadf7a1fd236fd237f8012fd238f8,0xfd2392e0122fd23afd23bfac23]) c l5 n5
  have l6_9:=lSF2 rd6_9 302 rx5 (dH rP 141 74 [0x22fd23c6fadfd2382fd239faafd236fd23afd23c3fd237fd23b691e181e0fd23dfd23e21fd23ffd24021fd24163d0fd23dfd23ffd2413fabfd2329f00fd23efd,0x2406943640fd21c03b960d0b0763399040403404336383fd242fd1defd243f623e1b8dd33fd242b83fd243300ab0fd244b0fd245fd246b0b0fd2470fd2482fd2,0x44bb33c3b8fd245fd247fd24899bffd246b9b71bb6faefae0fd24a1fd24abb3c33311fd03b]) c l5 n5
  have l6_10:=lSF2 rd6_10 302 rx5 (dH rP 128 27 [0x4336339369e23e11393b73631faf93e0b8faefaf33b8b89b7b83c31681fd24c3fd24d3fd24e3fd24ef59f54f593036fd00bc3fb0b0faefd00bfd2520fd253b0f,0xd24af55fb090fd00b3e0fd00bfb1b8fd00b9b733b83f5633b830b911fd00bfb2fd03b33fb0b9bbfd252fd253f81fd00bf813f9afb13fd258fd259fb33fd25bb8,0xfd024fb3bffd03c0b5fb40b5293]) c l5 n5
  have l6_11:=lSF2 rd6_11 302 rx5 (dH rP 261 24 [0x393fd25bb8fb4fa13b83e0b83e0030f6503e0403e021e021e0241e7fb5f82811211b11eb21fd260fd2617fd262fb5fd260fd2637f82fd26180fd264fd264fd03,0xdb70fd26520fd2660f65f653fd2651fd26601e321e2b511b5f83fd268fb5f83fd269f82fd26842fc810fd03db7fb6712fc8033d03f3ffd2603e3fc8303e1fd03,0xdfd26c9b7e099090b7396f009f40fd2619e1fc89094b22200b2b24400d0f78fd262b8b833fd26db800b8fd2693b83b8fd26c3363690363360b50f65330fd26ef,0xd26f6fd26e33fd26f99b73e1433b833f9b33b83c3b83e0ab0b0fd270fd2716b0fd2720f84fa13c3b8fd270fd272f84fd03e9bffd271f8566fb766f623fd1e7fd,0x2423f85fb73b064fd24c62e0]) c l5 n5
  have l6_12:=lSF2 rd6_12 302 rx5 (dH rP 162 22 [0xfd1f322fd1f4fd03f26fd1f5fd277c0fd1f63fd2782c0b5fd279f8334fd2689fb84246464fd27b22fd27c4fd24dfb24e1fd2584fd27dfd03bfd03b4fd03b4664,0xfd04044fb34e1fd27eb84bf3fd27f94fd1e7fd278fd00433fd279fb8fcafd004fd25bfd269fd280fd281b8b8fd27efd27ffd27dfd28240fd2830fd284fa133fd,0x282fd283fd2843b967200fb97f3ffb9f8607f402f7833fb8fb4f86a6060b9b0b040fd28743b00fd287fd288b04b094238fd289fd28a4438fd28bf492320fd289,0xfd28bf5a04fd28af494f29]) c l5 n5
  have l6_13:=lSF2 rd6_13 302 rx5 (dH rP 279 66 [0x4f29f5a43b8f6660f33fd2910fcbfa13fd27efd2873f66b8f33bffd291fb6f294fd1d60fd27f3fd292fd2886fd293fd29443fa13fd292fd2933fd28899fd03ef,0xd2949fd1d7fd041b8e1fd295b806b8fb833b0fd296f9c3b0fd1d99421122115e0b511b2fd297fd298fd299c02fd20f22c0c011c02fd29a2fd29bfd29cfd29ab5,0x11fd29dfd29e1b5fd042b7fd29f33fd2983e1fd042f87fd29b33b89b79e0b7b7bfb7399fd2999fd29c99bffd29efd29f3343e0433b8b8fb99b73e2fd296f873b,0x833fd1da3e1b8fd26c39b8f8633433b8339b79499b73994994fd28a4e034e09f492e0c0c0242c0c04e03e3b89b79e04b7349f4949e043e103433b89e10949949,0x4f5a4fd243336369fa033f81f594f59f81fd00bf81f593fd2a139fd2a234224344]) c l5 n5
  have l6_14:=lSF2 rd6_14 302 rx5 (dH rP 94 70 [0x4434fd2a19fa03fd2a230fd0436060b9030e09fccbb3fd2803bb3bbc33fd2a4b8f34fd247fd2a53fd1dcfd281fd26dfd2953cafd03e99f09bffba0fbb088bcbc,0x4bce000bc0e03b603fd2584fd259fb3fd047311f88f884f8800707e0fd0487b030f883]) c l5 n5
  have l6_15:=lSF2 rd6_15 302 rx5 (dH rP 165 106 [0x204e033fbb821122fd2aa63fd2aa00304b9fd2ab21a021fd049fd04a00a10440f89fd2ad00440c8a010c8fd049f89fd2ad0c8fd04ab9f35fd049fd2aef046f4a,0xfd04a04fd049f67f42fd04a04a4fd049f6704f42fd04afd049f4221e12f67fd04af35600fd2ae00f4ab9f043fb5b694f82b60fd260fd2aaf680fd2616b9fd04d,0xf89f67f670fd04a6fd04e6fd2adf42fd1e1fd263fbbfd04efd049b90f42fd04ef6820312238f690f693094b02232e04e00fa840fa9]) c l5 n5
  have l6_16:=lSF2 rd6_16 302 rx5 (dH rP 82 27 [0x4112fd266211f652f6512f653f836fd26831123211fb6242e14431e1227739041b5b50b543b5421fd04ffbcb0fbcfd2b53fd2b5fbcfd2b533fd05001e02e0fd2,0xb6fd2b7fd2b64fd2b7313fd0501]) c l5 n5
  have l6_17:=lSF2 rd6_17 302 rx5 (dH rP 115 34 [0x3b5868f8a4f8af8a392203974e07b577b573363f8b4fbcf8bfd0474f8a047400447f8b0e13fd2b6393fd2b7930033013e100303032242461e02e0b6b62e03443,0x303b03a3e0030362b0122b52e3b6e122b0]) c l5 n5
  have l6_18:=lSF2 rd6_18 302 rx5 (dH rP 154 108 [0x2b52e3b6e103393e003a03039e000a9009392bc1838764121883fd2ba34fd2ba9621f8bfd2ba0e1ab03e1b6fd051a6e033b0fa13e1fd0523b0363afd05236939,0xe1b03b03fa133fd0523b03363afd05236699b09399afd05391e022bc2b0771b962e01e0276fd03f1b966fd27764bc16e0bd4b96231b6]) c l5 n5
  have l6_19:=lSF2 rd6_19 302 rx5 (dH rP 97 102 [0x6b61f8cfd056fd2bbfd2bb3fd2bcfd0560fd2bca4b63fd2bdb0fd2bdfd2befd056a4fd2be3a66fd2bef8cb6b64fd2bd4fd2bffd2bfafd2befd27c17f8cb63b6f,0xd2c0b01fd2c14fd2c1fd2c0b81fd2c1b0b804fd2c042e04600f7dfb977077fd057b02e0b0221e02e0b0b030b0bab19b00fd289]) c l5 n5
  have l6_20:=lSF2 rd6_20 302 rx5 (dH rP 200 87 [0x40fd28afa4fd28bb6e344b6b644f58f49b6b644f7ff5a7fd2c07fbd0040e0fd058f8d0f8d0343fd05944fd207f29747fd2c10e2623321e02e0b6b64040330030,0xb004b00772cbb6fd2c4fd29af5bf323fd29bf489b6fd2c4fd29cf5bbcbcb5bcfd2c6b5fd2c7fd2c83cbb6fd2c9b0fd2c63fd210fd2cab13fd2c7b8b6fd2c9fd2,0x11ba9fd2c8b6fd212fd2cab03fd2cbb6fd2ccb09f8cfd213fd29db0b6e6f5bfd2cafd214fd29eb0b0b6e1f8cb6e1f8ccbf8cfd2ccf8cfd2cbb6fd05afd2cefd0,0x5af8cb6b6fd215fd29f7f8c9341e0b0bcbcb0b0774e3c04e360fd02eb80e04fbd13233fd2cff8dfd2d06943]) c l5 n5
  have l6_21:=lSF2 rd6_21 302 rx5 (dH rP 9 18 [0xfd0593e0fd2d120206]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10)))) (LNa (LNa (LNa l6_11 l6_12) (LNa l6_13 (LNa l6_14 l6_15))) (LNa (LNa l6_16 (LNa l6_17 l6_18)) (LNa l6_19 (LNa l6_20 l6_21)))))
  have n6:1350=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 1350 rx6 (dH rP 1186 91 [0x112e01211212121f9511241e344c5c5112be1e12121fd05c11241e22443e0d23e0b8303300334b33b93fd05f339b76b769b739e0f439e0bf9090949921212101,0x1241e221146121e42211241f511211441e7212121212121e22112f3ef7044344bbb1f3e4a46944d5baf7021e041f4711441e646114114411c02f962e1f522e1c,0x2c062e1c0f97f32621e021e021011241e2211461211be1e4221e0c021e1f48f7161242411f01f366410fd1b425011f214b010f721e32121e0241e1f61fd1b71,0x12121e021011241e8211f5361f521e1b11e141e0441e3f73141e521f98f742e11142e042be2e2f7542e1f76fc942f62f631e221e421e2201e00611242f7761e1,0x51f3f5121441e8f751101e0001f40f784e033c02424fd1c54e0fd1c6fd1c742244fd1c8f9900442e04fd1ca2e50fd1cb2242e14242e3046121e1b11e821121fd,0x1c8211f4b71016161fd1cd621e0be1e6221e0f4b41016161fd1ce61e30121e1f4b1e1f481e4221f992f541f5516161f5661e451e03121e0410161b91c01e7f76,0x12bc11f9a1f9b1f1816fcafcb1e3fd1d611fd1d7bc121f9c1fd1d9161f181e2bcf97121f48fd1b41f72161f181212121f732fc912121bc2bc262626f18fd1daf,0x186fcc41214220f3667f5411fd1dc244b0120f5511fd1ddb01520f9a710112424110f366410f9b4f324f714f02b13b03f71f36f36f61f53f02b033f98f6244f7,0x7f4044f36f36fd1cd00fd1cef56fcafd1da0fd1dc4b30fd1dd004f36b9b9f366e6f3646e046cd6696fd1b76cd669f74f636e0f784660066fcbfcc64606112e01,0x21121f952121e0241e0244bd8121f512121511241e621212442402e1fd1de2e0424246fd1de1221c011c04e01412e0121c5fd1df221132e040046b9b96f7afd1,0xe12422112c520242626211242e0462c0be2e1c02c024246212121be11241e02114641f474131e0441e641414e02c0f962211c02c02c0622fd1e222c02c026f9d,0x64411c54e1c5411fd1e244c54c5c522442252e042422fd1df2e14224244072027c544334f360f7a4040044b9b9fd0674e0f9d4fd067446e4464696e0fd1e1606,0x600664b36646441121121e221244f36b0bb3446b0d594421e021e0241e42fcdf9e2e0422b22232e0420443e2b03f023e0b83030343b93fd0683e0fcdb83343fd,0x689b76b769b79b73969e069cd9e0bf9090949e0f9ebf9941e301121e122144f37f370f25f3817fd1e8f9f71e22]) c l6 n6
  have l7_1:=lSF2 rd7_1 1350 rx6 (dH rP 989 99 [0x172174404a7440311c514c031e1c0c02e1bdfa02e1f7bfd1ecc021131e1c01eaf7c1e121c0fd1ee11fd1effd1f01e701141e34411431441f374110f25f381fd1,0xf1fd1f201174017e111fa0f7c4e0b02e144c8c8121121bd31e0221012421121e0c521202426262112c522c5fd1f36c01fd1f4fd1f51311fd1f6f25f38fd1f71f,0xd1f8121311fd1f91fce1fd1fb211fd1fcf25f38fd1ee1f371f3710f25f3811f4141e0f7d77f7bfd1ef4e03b03f25f25b1e0030c8c83fd1ce3fd1f344f414b30f,0x7d004f25b9b9f25baf25f38ba6f386f38f25b177fd1ecfd1f04e09b09babacd090c8c896964e00041e10121121e021e14fa31e2244121e1b11e8221e021421e2,0xf4b141016161f7e61c0b1212212212c01e1c0c042e0441e421e221e421121f64c02f57fa41e3be1141e144114bc14421b312e011242e0c82114224422441bcf4,0xb212bc221221e0bc2112e0112f6411b422bcbc2f58f7f2112bc4e0b13f7e434b140044b9b9fd06d744f574e0fd06d44b1f584fd06d6fd06e64fd06d4e1ba9669,0x4ba4004744fa44e1baf7f2e0121e12121e021fd06f22112121a1121fd207221e4221e04241212e0121b32e1fd2084212fa5142316262b364e01b012e01211771,0x223232e04e00116b9b9677fd20aac434bbb7f37dec102fd20b3272fd2083cb0211421121e0021202326261120062b02e4fd1e82020242a2642e242442b02e4f9,0xf2820242a2032e242442e0121e121fd20712121e321e041212121b32112fd20c4212fd20d142326262b361e871fd20e1231e1410121b916771f21122ab71fd20,0xf21b62c362281218da61fd210311fd2113fd20c3fd20e8cb01e471e4411842121121e021e2c01e3c01fd05c11c0414e02e0c042e2c02fd05c4414b1411f5241b,0xd4224bd1144bd4bdbd22442e042e0424be2e3fa02e04244b0bd44b14b0334f3244f7b44b0b044bb4e0fd0744e0fd074fd0754fd0744e0cd6b0994664fd1ec44b,0xb044d5441e7212121212121e22112fd212fd21334fd076bbb1fd2124a96fd077d5bafd21321e021e021511241e62121244]) c l6 n6
  have l7_2:=lSF2 rd7_2 1350 rx6 (dH rP 1061 73 [0xc4112c02bbd51122c041e0beac8442f02bbfd21834344fa6acd949441e2c01e6fd21b1e021e1fd21c11c0fd21dfd21efd21f1c0c02bbd5fd22012c02bbd51c01,0xe2c01bb1e2c01e2fd22111c0fa7bbfd2231e0bb1e0c01e0fd2201e261e0d5fd224d51e0fd22511c0fd2261e02be1e821e121e0241212fd227fd2282121e021e0,0x241ec2fd229fd22a1e041e4fd1e21e5441e321fd22bfd22c22112211fd21b242fd221fd2252e1f7c2112fd22d42fa8fa91e221e621e0212c02f80faa1e1c01e0,0xc01fd23221c041ebf641e0fd22dfabfacc04c0e3332c02c0fadc0c02c02c0fd23644c0c022c0c0442fd2372e3fd238fd23922c022fd21d2fa7fd22622fd1ee24,0x2441c0212c02bbd51fd21ef02b0b044bbbbfd23bbbfd23c334f714f9dfd1eff57fd227fd229fd22bfa8f80fab44bbbbd5bbfd23dd5e2bbbbfd21fcdb0b044994,0x646fd1f0fa4fd228fd22afd22cfa9faafac4411541e174770474a7047042121e241e241e141e0414e01e241e02b02e4fd1f12020242a2642e24244b0b03e0543,0x8fd1f24840040a403b0b03c0c054e25544042121e34141441e141be1e041e141e63f0243f613f024fd227a49cd69fd1b79cd4fd2284f0233f024f53fcdfd2296,0xcd69cd4a46f9efd22ab0b0f984c84e0b34e0c84c84fd22b44334c8c84c84c8c84c84c8c84c84b0b0f744c84e3c84fd22c44994c8c84c8c84c8fd23f23fd2402f,0x752fd22d74b3347334c84b0b0f624c84e3c84fa84e0c84c84c84c874cd947994c84c84c84b0b0f634c84e3fa91c0be21221221c02c0112e01142e0441e221e02,0x1e02fd241fd24211f77b8b8fd1ce4b8f804fd2416bf466bffaa4fd2421e451e03121e3f4b1410161b91e0c01e3fd240fd243fd24424221e02e001c52120242b9,0x26322112424425212be212212f3f21252b4282b62fd2112cb2b612212112fd23212c82fd245fd246221e03fd24334b1fd245a4f4030f58fab9fd24494bafd246,0xf7890f7ffac11c01e551e1431121e1412161b9144242e112e001fd2472121242b92632e042fad4244221be212211212242e0fd1c52e052fd1f42824242a2b622,0x42fd23644fd1c78fd1f582121c02b02e211fd2482120212b92642441e62121e22121212121142aa100212e1fd1f7202a241122142441e221e221e0212121142a,0xa211212e01e53121e2210161b91c011c81144aa2b02e01221fae2120212b9262242442121]) c l6 n6
  have l7_3:=lSF2 rd7_3 1350 rx6 (dH rP 1345 17 [0x1e52121e22121212144242e202211fd24a2121242b92624e01e221121e221124414be212e1fd1ca22fce2244112e04142442412be212e1fd1fb22412212242fd,0x2381244fd1cbb22e0121fd2392b02e3172122001e022b9bb2260421421441e62131e20121b9161e07e02412be2122c822114122122112244b13e5b83b0c33b03,0xe1b8303300334b33b93a3a9b7e06b769b73ba9e069e1bf9b069b09e1bf9090943e1c33b03e003b134303a3b93e0b033a6e43696969696e096969696969254121,0x2e01212e00201201310262620642424121557721213221177131046b9b967714238faf33043e1b83e2fd0786e236906966969633d2b0744399f434490fd24c31,0x3bd443fd24d1121e031e0441e5fd05c1e4b51b5fd24ef5904212424fd2502bd21fd24c4bd2d2f43fb01413348b043e0fd24efd250fb04b069fd24d499f594221,0x22811414128282b251218bdfd2521132e040046b9b96fd253fd254211422112e0b220242b9261128bd2e0fb1fb22242bd2f81022bd2d2f432fd2581121e2241e,0x621211fd259fb3441b6bdbd4e111b5b54433bdbd8bdb28bd22fd25bfb4bdd22252e042e082bdd222422fd2522e142b5f65fb5072027bd2bd2042bd2d2f4304b2,0xbd43343e0b0c330fd253fb104004d2b9b9d244fd259fd24e33b8b8fd25bf65d2d2f43d26f436f43e0d2d269949e06690fd254fb204f810e0fd2584b344fb3f59,0x99bfbffb4fb5545454554e0b5b24334e0554e1fd01ef82443303e4fd24eb83e14f823fd079433b89b799b7994b739909e2f59bf9944994b5121e031e0441eab5,0xc3f091b012a034bbb7454e0b5b2433442200552254e01ec3fd2621fd07a184fd263fd26488483113311808484848118b2811884483144fd2658fd26688028fd0,0x7bcaf838848f19284044883e0118bebdb5bdb51e18118bdb5bc177fd269fb6fd26b82b028fd07bca8b52728b5b02fd262b244bdbdb5b53384848753488fd26cf,0xd26dfd07afd07afd263b8b84b8343b8fd269b8b0fb1b03e003033fd26cb8fd07ab8b8004b8b9b9fd07bbfcacabf6ca6bfcab8fd264bf4e0969bffb6bfb0fb2b0,0x9e069699fd26dbf400421142e0122172121242b9262342252e272827242727e023242e27282724272732523583834343434332323232323287848b28b74b3b34,0xb7b33e0b03fd2503e0b83034b3303fd07d43e3b83b743b03e2030e03030303033b0a30e9303030303030e93004309b73e073fb033f823b83b83fd01e3fbe43e3,0xb82e011234202411f194131046b9b9622422454e221142e21172121242b926242b522722477fd26eb24141212112324e20136b9b9677242245fd26e4334e0544,0x55454fd020fd26f44]) c l6 n6
  have l7_4:=lSF2 rd7_4 1350 rx6 (dH rP 1046 65 [0x2fd27021fd2714b12c36fd272433447473b343b874b8b3b3fbe4343e0fd26f33f82b8343434337fd2723b877b8fbe7fd01e73b83b83fd01e3fbeb8fd01eb8fbe,0x311351131381435353f7931e541414141e241b51b51f7911f84141f791b74f79f854b7fb7f84fd2623fd2763e0fd25933f85fd2633e14fd26f3fd07f3343e29b,0x7b79b73669fb399fb7fd2649949e1235232238383535363f7932e2b2282fd2772fd2782f79263232323232328b28b26f79866f79fd279f796fb8fd277fd080fd,0x27bfd27c28fd27d2fd27efd07f6fd278fd27f388328fd28023223fd2818fd282868fd0226253235535353fd022362e2fd27b2fd27f2fd02226323232326fd022,0xfd283fd0226fd2843e1fd2793e0fd07ffd0813e1fd07f3e0b8fd283336e239696fb8fd0826e3bffd28411884bc1e1bcbc0e1bcbcbdb5fb9f86f393fd084b7737,0xb5273e103e0003e0fd084b8fb9fd0813e0b83e09b790b7bf9b7b7379e109909bff86fd0829664921e081fd28711841e54482e081b11211882e182e4822422fd2,0x88fd289121e181fd28a81e0440b80b804fd2884b8e0337b8e00b8b80b80e0b8b8fd085334caca400cab8040604fd289466499744bf0440e0992e14fd28bf49fd,0x2654e01154e0fd26603037432e0b0b024f010f834040046a4611443f193043221515421121e0b5231b2b2140046b9b962212215b253b5388bdf5ab25f29f66f5,0xa4f33bc1bd1bdbcbc82e011211bcb0b076abc6221221bdf33fd291fd292370307fd293f29b0743b8fd2914fd293f6649bffd2920fd271313fd27043fd2941418,0xf0243c3afd272cd66fd2944f092114211211231b22140046b9b9611b2b2b58b58bdfd295fd296fd297b0fd29543703fd2983b03fd29607434fd2989b09fd2974,0x9bd07bd37fb1343fd269007fb997fb2949fb60f86fd2992fd26b03b037123142114211211231bdbd140236b9b964411b5b5fd29afd29b1221bd1bd1bdbdfafc5,0xbd11bd1170070aa0bdbd1fd27dfaf1fd29cfd29db0fd25b07303fd29a4434b8fd29cb0fb470909fd29b449bffd29d411221123221177131046b9b964242b5b57,0xe1d7d737303703b0f650749709b0fb544121e0bd4e02112321e0bd4140326b9b964e1112e03a643211421125124231b2b2140136fd29eb9bbb9fd29f60225225,0x5b2b253434f87fd2a10b3f87fd2a1211421121223174140136b9b96fd276b27e1]) c l6 n6
  have l7_5:=lSF2 rd7_5 1350 rx6 (dH rP 1064 65 [0xfd26c0073037fd26d0909721e021021281e146242e10fd2a22232242e046023e043e00344343e043e26e236969660966996e0212121e22fd2a31e3fd05c1e221,0xe1fd2a4fd2a56252e1b22232242562e2b2fd2a622fba61e53512fbb1f881fd2aa161b91e235515151b951652512fd2a412121212135232fd2a632326b9fd2abb,0x96f893e103e0d6fd2ad3fd2a5fd0763e0b833fba3d63e0b8fd2ab336696e339696096fd0776e1996e1bff8932fd2aed660f4a18f6750f421e53121f4a1f8e161,0xb91e231e0811f42fd0881f68f6934b8b830f684096bfbf90f69100441fbcfd2b5011021123f01202431fd2b6fd2b71e0046b9b9644115b511f8a544f8bfd2baf,0xd2bb320fd2bc01fd2b7134fbc67fd2bd396fd2b50fd2bef8afd2bb182f8f6001fd2b71e1fd2bcf4a1ccd3f4a1fd2bf1e0f8e521123223116fd2bdb9ccb9fd2be,0x6d35515f8e1fd08c511fd2c0fd2c134f8b930fd2c040396fd2ba0fd2c142e052e7fbd3220022f8dfd2c4242026262f5b64401015f67115b52121e03502324fd2,0xc65441fd2c7fd2c8140116fd2c9b9bbb9fd2ca60fd2cbfd2cc230fd2cd01fd2c81fd2c6280011fd2c8f8d81fd2cdf8e10115f42f8e11fd2cef8e521123f8e2fd,0x2c42535116b9b96f4251155f8e11511fd2cffd2d0f5b3fd2cb30fd2cf4069fd2cc0fd2d0112121e021be11241e6211f2d61ec284fd2d2fd2d3442245fd2d4422,0x4e0544225545fd2d544fd027fd2d644fd2d52fd2d724fd08eb743e1fd08e33f2d33fd2d23e14fd2d63fd08e3b03e1fd08e39b7b79b7e039e16699fd2d39949b0,0x991e3f4b1e1fd2d8121e1f4b1e15121e222152fd2d91fd2da16161fd2db61e3f4b1e1b1121e8221bc271b016161fd2dc6132241b017fd2d9d66fd2dd230114fd,0x8fb00fd2dafd2def023f02b0f2df363b037fd2db7b0d0fd2dcfd2ddfd2de2211fd2df2f962e1fd2e02e152562e1fd2e1fd2e2fd2e3612211b1fd2e4c51b11fd,0x90b0310fd2e5fbf041016fd2a32312411fd2e7d667fc04a6fd2e04b113b6f90fd2eab6fd2ebb6821b118211fd2e11fd2e421128121fd2ec182112215125fd2e,0x222112fd2e52fc026262112fd2a42112f9022562fd2ed62b024fbf4b12fd2ea2c36fd2ee3fd2e3433b1fd2a53f6ab1b1fd2edfd2eea2121e22fd2ef1e4211fd2,0xf06112e1fd2f12fd2f2226b52fd2f32e0fd029fd2f42e0fd2f5621e041f4711441e44611411441fd2f11b12e01ebfd09251e0fd2f61e2244fd2f7fd2f8112121,0xe021b121241e4211fd2f962e04fd2fa2e3afd2fb224224242e046fd2f2b042126]) c l6 n6
  have l7_6:=lSF2 rd7_6 1350 rx6 (dH rP 957 112 [0xfd2ef42122f2d664e0fd2a3442424524244fd2fcfd2fd42244fd2fefd2ff4fd300fd30146446fd30212121211fd05c1e2211fd30462112121e121e2fd305611f,0xd2f41e0b11b11144fd3061ecfd0921121fc1fd3082252e31e12e042e1befd2f62e14b52e0fd309fd30a112121e221b12fd2fe1e6211fd30b61e52121e021f4b2,0xfd2ff11fd2a41e221fd30c61fd30d624e0121f2d6fd30efd30f221b0fd3001fd30cfd310b0fd3012fd3111212412f2d644fd09214fd2f0fd2f54334b0b1f02b1,0xfd2f7fd2f944f2df2dc3fd2a5f2df2dfd304b0b0fd305fd02afd02afc1fd309fd30bfd30dfd30efd310f2df2d6e2f2d6e04696e1cdfd2f86e14fd302f096e0b0,0x6fd02bfd02bfd308fd30a661e321e02121e221212121121e021211fd312fd3131e921e0212121212121121212fd314fd3152121e121fd093fd094fd316211212,0x21e0fd317fd07634b0fd30433fd312fd314fd316fd317fd07796b06e0fd313fd3151ed2f4b112121212121e021e22121252fd31afd31bf023f02fd305337fd31,0xa7b069cd6e07fd31b20fd31cfd31db01121e221be11241e421e1fd31e6fd31f3fd320fd32102fd3221e7beb21e5fd31c3151121fd3231fd324161b91fd325fd3,0x26c01e9fd31d31121e101e1410161b91fd327fd3281320fd32341b01d66fd3292301170fd324fd32a3fd31e0fd325fd3273b0370fd329fd32a960fd326fd3286,0xb06121e5b112bc1bcfd32b1e221001fd32cfd32d2e0bc1e051e6212121212121e421712112fd32efd32f1fd3307bc7013fd2f9fd095337fd32c0fd32e7096fd0,0x96667fd32d0fd32f23fd20a4defd333320fd33471b0144b0fcf0fd33540fd3362e01b0fd097b7021b01b021fd33421ccd321fd3371fd338221fd33312e51122b,0x9cc226d31fd33521fd339fd33a34433b0fd33bfd33640fd33940fd09896466b00fd33afd33c208fd33dfd33e40fd33ff1efd340fd3411121e221011231e8061f,0xd34261e3fd3431e1fd34411fd27b1e5f901fd3351e1311221fd345fd34661b91e5fd2ea141e421121771e0fd036fd27c1e3fd2eb1e131121101e0fd343141216,0x1b91fd347fd3481e1fd3431e101fd27d1e7c51fd33dfd340710101a1fd349fd34afc1fd09ab0fd336fd3413fd3420fd34570fd347303d0fd349fd308fd09bb0f,0xd33e960fd34670fd348606f00fd34a32f010fd34b42e0d72e602e0fd34c32e1fd34dfd34e20fd34f601212e2121e02e271271421162b9277230fd3500171fd35,0x13172b020fd33f2fd3522117fd34d81fd350212b0fd31c2211fd353211fd34b2e2fd34e2e05112b9262fd3542fd09c2e211fcffd355fd356]) c l6 n6
  have l7_7:=lSF2 rd7_7 1350 rx6 (dH rP 1319 56 [0xfd34f30337fd309fd09db0fd3520fd35570690667fd30afd09eb00fd356121e6221be1e1421e1fd3571411fd35861e1fd27e1e23121e2210161b911fcf1144fd,0x359fd35a1ed2fd35711351211b9cc116d3fd27f1e3fcffd35bfd35cfd3583b033fd359fd09840fd35b40fd33b69b066fd35a40fd35c40211232121202112b282,0xb212125112121e0286282826262fd35d6288228da6fd35eb8b8330fd35d0343fd35e021e081fd28711841e3441e121e021e0241e3fd35ffd3601e021e1b2121e,0x42c91e0fd3616182fd3626082f8f64fd36328fd36101fd3648e12828fd3658e4083882288442e042e302f1e282242e1046b8b84b84b8f8ff8f77fd35ffd2f9d0,0xfd3620d00040fd3630fd36400f8ff8f3344f8ff8f6e4d0bf646e17fd3606606e106e0096461e021e321e021b111241e051e421212121e0fd366fd3672155fd3,0x6811551e15151515121512b41fd092212fd3692fd36a2fd0312b7151151515151511fd0921fd0921fd0311b7b7fd031fd36bfd031b7fd36c454e3f1efd32b225,0x5405004050f1e2f1e4334e0fd0a0fd36d443e2fd366fd36b3e0d03e04fd36d3fd0973e1fd09733b0d0fd32c3003e200fd09739b7b7909b7e039e2fd367fd36c9,0x966949e2b0f00fd32d9009e00242e1fd36e224234252e3fd31f282fd33c242fd0a12b722fd36ffd37023242e2fd371282fd33c242fd0a12b7355838343434343,0x852852425252528fd372848fd0a18b74fd0a1fd3734b7fd374883388228e20338482fd375fd3762e042e30f1e2232242e3046fd372f1efd3793e343e0fd36f3f,0xd3734fd35233fd3753343fd0a2fd37a3e200fd37949b7b79fd37bb739e3fd3709fd374fd33e499fd3769669e0021f012e5fd37cfd37d2026fd37e60f1a121fd3,0x7c125121fd38052fd38112152e052fd37d121252e0121252e132fd382662621e12e132b36264201212e01212e054212f1a142316262b3612f1a11020fd380fd3,0x7e340fd382b30b33032251fd3832e5542e1fd384fd38542fd3866b22120fd3877101210121fd3841fd38721ccd3b2521fd3881252215125fd3852112e13226cc,0x226d32252fd2a62e2562fd389632e0021e12e06a2e053fd38643309fba330fd38940242e1fd38a2232e546242e1fd38b2242242e2462e145f49fd38c43454455,0x4e055442424b52e2fd38d22422fd32122422fd38efd38f24242e402020226a2260242e0006fd38afd38b002fd390fd391b2b24e12e1f1efd392fd393fbd00224,0xe03fd394fd3952e042e3afd3902232642e30462e042e062e10fd39122942462e202e0522f1e2e20232252f1e2e10fd39662fbdf8dfd3922b2f1e2fd397f1e2e1,0x52e3fd2c4232252fd2a62e2fd39862fd39962e542424622300fd39842fd39a63242e452e0084e2fd38e400f5b0fd3944334fd0a4fd37b4fba334fd0a4fd3414f,0xd396fd39940fd39a04fd02e6e1fd37a646e046fd38f6e10fd39566946e301e53121f441f45161b91e2351215515161b91212121212121323232326b9ccb96d30,0x101e02121e0773232e01717e01167fd0a5fd0a577607fd0a6fd39f77]) c l6 n6
  have l7_8:=lSF2 rd7_8 1350 rx6 (dH rP 1415 123 [0x3e3fd0a533fd30bfd312337d03e1fd3963fd0a5d03cc37fd39f33003fd0a53036e6396e09696fd313667696696f006d376063e1fd0a73f0233b03e0fd0a7d03c,0xc34b333003fd0a73b936e436696cd66b066f006d34606320d667f44122370f454101e1fd3a0f441ccd3fd3a10114f8d1fd3a2f451011fd3615fd3a301b232fd3,0xa41f4511032f4411fd3a5cc6b2340b8fd3623d033fd3a1fd3a3960bf69f00662121e021c9281e1fbb1e0fd3a661fd3a7632fd3a5cc67f881223fd3a40fd2aaf4,0x41f451e05e0151e02121e03232e0116fd3a8b9ccb9fd3a96d3fd3aafd036fd3abfd036fd3acf4511f44511521123fd3ad2fd2c4253116b9b965fd3a6115e1115,0xfd30c11522fd398fd3aefd037fd3affd037fd3b03fd3a7d0303e3fd2abcc33fd30dfd31433fd31a3e0fd3993cc3fd3aafd3ab33fd3aefd3af3cc3b936e6396f0,0x6096e096f8996fd31566fd31b6696fd3ac6fd3b060fd3a0ccd31141fd3b1fd3b28fd3a2114114f4441f45175b2b2fd3b31f8e1e021213fd3b45232fd3b511fd,0x3b6fd3b76b9b96f44100f4501fd330fd3b81001f4a11fd3b921123223116fd3bab9ccb9fd3bb6d3b2b211fd3bcfd3bd0330fd095b0b0fd3be3d043e04004ccb9,0xb9ccb8b8d03f683ccccd0fd325fd32ed03fd35d3d0ccccd0fd3b6d0fd3bcd0b9b9ccf00cc6d36d36d36f00ccd00990fd096b0b0fd3bf9669664004bfbff009f6,0x99f00fd326fd32ff009696f00fd3b7f00fd3bd1e5212121212121e421fd3c012112fd3c1fd3c21e981e18fd33813121fd3c31fd3c4161b91fd3c5fd3c61e72f4,0xb11351fd3c71fd3c81b9161e1fd28011fd354fd3c9fd3ca1e521fd3cb1e1511c91e021e22fd3cc112511fd3cdfd3ce11fd3cffd3d011b9cc116d31221fd3d1fd,0x3d2121e221e1c91e151e32182fd3d31fd3d416161fd3d562328b22112112828262621122112fbb112862fd3d66fd3d7f45f4a11fd3b921123223116fd3d8b9cc,0xb9fd3d96d3fd3c0fd3cb1fd3dafd3d71fd281f8811fd3dbfd3dc1fd3da1e181e83112f451fd3ddfd3de61b91fd3d7f44f8e11fd3b32fd3df1fd3e01fd3e12fd3,0xe23fd3e32fd3e42fd3e535116b9b96fd3d711fd3e6fd282fd2aa11fd3e7fd3e81e4fd3e681e1511c91e3fd3e911fd3ea1121fd3eb31511f4411b9cc116d3fd3e,0xcfd3edf6833d0fd3c1fd3c5fd3c9fd3d13fd3d5fd3d63fd3dbfd3ddfd3e7fd3ecccb9b9ccfd2123fd01833fd2833e0fd2abfd2c03fd2cf3cccc3b93cc3fd2dbf,0xd2ed3fd339fd345fd355fd35bccb9b9cc3fd3823fd3893ccb93cce0d3cc6d36d3696b76d36d36e1cce0f6999f00fd3c2fd3c6fd3cafd3d29669fd3dcfd3defd3,0xe8fd3edfd2139fd0a899fd284669f89fd2c19fd2d099669fd33afd346fd356fd35c9696411041a0fd3ee327fd3a07101344a67fd3a83e296607fd3a966343406,0x7fd3aa3fd3ee3e4f5c33fd30efd3163373433fd36333f5cfd3ee306637fd39f33fd3a1fd3ab3f5c3fd0363e096607fd3ac6601012121e032324e20116b9b9677,0x4343e243434343434337fd2ee347747e1f5c7fd03673b3343fd35e373fd0363f5c4747b3b3f5c7fd0367f5c1e5312101016101e2312101016101212121212121,0x3232323260e0603420fd3ad22fd3ef230fd3a20141f5b343fd39a0fd3aefd3ee33fd3ef3fd3ee3b363e4fd0aa33fd310fd31733b033fd36433fd0aa30033fd3a,0x3fd3af3fd0aa303694360fd3b0660330e230e030e430e0a3b03e203030030303b0a30e530030030030e332f010fd3b32fd3b43003fd3b5202e042e30f1e223b2,0x2e1f1e20fd3f0632017fd3a401012121e032327e010774140116b9b967e140170fd3793fd3f00fd3b6707303960fd3b7760623fd3f10fd3b923410fd3a5]) c l6 n6
  have l7_9:=lSF2 rd7_9 1350 rx6 (dH rP 1093 126 [0x4e004060fd3ba464660d60fd3bb344330f0040fd3bc40d09646600fd3bd2402e552e0424246c012e0311811881812e01213e02112280846b9b96fd3f3fd3f407,0x20272c52042fd0abb7043e7fd0ab3343e2fd3f3303300334b33b93fd0ab339b76b769b7e039e76696699fd3f490909466242e211bcbe211211211bcc52127bcf,0xd3f5fd3f62120421322112e01e02e001c52120242b92622c52c52c52fd3f7fd3f8232b0fd0acb7232722b03e7fd0ac3fd0adfd3f5fd3f733b03e34334b333003,0xfd0ac3b939b7e0696b7b739e7fd0aefd3f6fd3f899b0669696e0490921e221021e0281e3462181282112e21e082120242b92622822422fd3f9fd3fa21e021021,0x281e34681fd28781e031481e6414e0b8b84b0b0fd3f94d03340044b9b9fd0afb844b84fd0af336e44646b06fd3fa6e0960646646e02402e352e14224246242e0,0x122052e14211246fd2a22e03212141242b52e21172121242b92622722477fd2a2fd3fc4e01412e0121221232e04e00136b9b967745f494e0b5fd3fc433442255,0x2254e054e02002e352202262e04246242e212e102520220224526262112462e032121142e0122172121242b9262342252e272827242727e023242e2728272427,0x2732523583834343434332323232323287848fd0b08b74b3b34b7b38833818121213e0231338480126b9b96771e031e441481e031511481e14e035344522fd3f,0xd411dd44545544334551144f84431433f853343344343e2433434349b7949e04b7399fb799499449664994942211252e15522522b22fd3fe2625628fd3ff2fd4,0x6fd277fd1e223fd3ff328fd40132fd27823dd6252252e01242562e0b232fd40262633fd279f9d3e1b83e2ddfd4033fd400b83fd4023dd36e196e1369fb8696,0x696969669690423232323fd3fd21bc1bc22bc2112112b02bc26262112c52fd40462332fd4053343b0343fd0adfd4044fd40512e0311b22e1313fd3fe6411334f,0xd3ff843b03e0f2d34fd4002e0332fd40643b034fd4066969c50bcc54334fd3f506996fd3f602323c51c51fafbdc511c51170070aa0faf11fd401fd407fd408]) c l6 n6
  have l7_10:=lSF2 rd7_10 1350 rx6 (dH rP 927 99 [0x4b07043034fd0adfd4074b0076969fd0aefd408242112e01721201326262446232303344b00769964b0d0330343b8b832132e0b2334303fd40243f1e2e032124,0x2112e0172120132626244607430369691132ab02b5fd40a1eebc1b01711aa11b0c41e2bc1e0fd40abcfd40bfd40cfd40d1b012b04ab0134bbb7fd40e1721d730,0x7a0fd40ffd4104fd411525b2fd40b33f02b0fd4123bb3e0c3b8fd40cfd40efd40ffd413b099cd9d59e0f09bffd40d1121211215fd0b1fd0b22121e12fd0b1fd0,0xb21e431c31e2fd4141a1b71b91e031e1fd415b71fd0b1fd4161e161bb1e03161e2fd417101e3fd0b2fd418fd0b231e1fd419115fd41ab0fd414fd41734bbb71e,0x3b0fd415fd4192b54b5b5fd41a2e0b033fd0b1fd41bbb33c333fd41cfd0b2b099d569f0999fd41d11fd2c701fd0b3cafd41e8fd41f11fd2b601501b021fd0b3,0xcafd42081721b02330303b8b0fd095b03e0030b8fd0b333b8004b8b9b9fd0b3bfca6ca6bfcab8990609bfb0fd096b09e0696994004011a0441fc2f34fd4234fd,0x4241c3f091b012b02a0341bbb73340a0f22f2a3340fd42533439fd426039e0499433fc2fd42533f2299fd4263399f3499f2a5151e0fd41411fd42b35531b2b21,0xe0b7fc2b90b9fd42cb7c2113311b7fc2fd42db7fd42e0101fd2205e1b2116fd42ff34dbbbf3460fd41711fd43036631b2b21e0f34fd431fd432f34f345fd4331,0x1b25331e0721d73172fd42bfd4302b5a33fc2fd42f3493fd42cf3409939494e0fd4331b5c3f091033fc2fd42f3493fd42cf34309e049440101772121e0b27323,0x244141474501e06b9b96772fd43424fd4354b125c36fd4361e341e271771fd4361e131e0b211fd4371fd4381e031e0fd439fd43a1e2c31e4fd43bc3fd43c1a1f,0xd41403fd439bbb71fd43da1fd43e3afd4150fd221fd43bfd43f5e0fd439fd440b2b233f22fd44155a55f22fa755b2f22fd4429b79c209099b7b79bb39e0b09fd,0x4169e0bf90990099fd42dfd42efd2239e3bf9fd43cbf99fd4423e0b03fd4183e0b830330033fd431fd432330033fd443dbfd2243e3b83e0fd444fd445fd446b8,0x3e1fd447fd4483fd449b8b89b7fd44a161e031e0fd44bfd44c1e0c31e2fd4331e2f09fd444f091e0fd44da1b01fd417fd44eb7fd4453fd44b1fd44f01fd4503a,0xb0fd419fd225fd446fd44dfd4515e0fd452f2afd44bfd453b2b233665f225fd41ab2500fd22655b2f2afd447fd448f2af2a]) c l6 n6
  have l7_11:=lSF2 rd7_11 1350 rx6 (dH rP 1027 117 [0xbd131e021e0fd454fd4551e7b21e1fd05c1e0fd45611fd457fd4581eabc1101e10f5d1e2fd45911bcfd45afd45bfd45cf391203fd454fd0bab771fd45d3720fd,0x456fd4592fd45e5fd454fd45fb2b25533fd460fd46155250055b2fd45a224455fd462fd46373e303e1003e1fd0bafd4643fd457b8fd45bfd0763b83e3fd4623f,0xd0bab83e09b799090b79b7bf9b7b7379e3096990099fd458bffd45cfd0779bf996699fd463bf9fd3f134bbb7fd0bb01f67084fd4651fd0bcca51fd4668fd4671,0x45fd0bd05d034330fd469b843e0fd46a0f009499449e011b11e421e421e82fd46b1121e021fd46c82fd46dfd46e8181fd28a11815481e44141e144fd46f84fd4,0x65fd0bcca0fd470fd4711fd472fd4738fd46740fd474121e5fd46b11b5181b51fd47511441e6b5fd476fd4772fd0be1084fd0bccafd47871fd4798270b5fd47a,0x3158511c951f641e0fd46cfd4701fd4741b71fd03d11353103151553535353511b115115010510551550fd0bffd4781fd47a1b71fd03d1b7fd03dfd47bfd03db,0x7fd47c4e0b222454b24b54b2fd47d4488445500b2b244d0b8f57fd46db8b84b8337b8e03030e0b8e0fd0bcfd47fb8fd4763b83b8fd47bb84b8fd0bcbfcae00bf,0xbf0cabfcab8f00bffa4fd46e46469977449090e0bffd4779bf9bffd47c4e111fd480fd48100a017211fd4823172ac42b5fd41d01fd2c710fd0c00fd4651fd48,0x33fd484fd480af0e349f230fd481394fd2c60fd483184fd0c3cafd2cb330fd48534933fd48603fd2cc941b012b02a01223b51bbb72e0b0b02440fd41e5040046,0x5aa55602242425fd466f015b5b5fd487fd48834fd489fd48afd41f01fd2b610a0fd3fdfd4671fd4873f8afd487804f8bfd4893e00fd48b43fd2bafd48a9fd48c,0x454e1b5b2433445454554554e1b5b244fd0c4fd48d443e1b13e0b03e2fd0c5fd48e3e1fd22733b83c3b83e14fd48d3fd0c59b79e0b7b79b7e039e1cd9e0b09e,0x3fd22899bf9f09bf9943beab0fd0c6b5fd48f4d745b2fd49041eebc1b01711aa116c41e221e0fd48fbcfd490fd491fd4921b014b04ab01344bbb7fd4931701d7,0x307a0fd494f02b0fd495fd0763c3b8fd491fd493fd494fd4966cdfd0779f09bffd4921223211225fd299bbb7a620fd435101fd434a0fd3fef01131fd4971a14a,0x4ac4fd2a31fd4983314bbb7fd499bdfd1e2b6fd436ab61fd3ff3833f5a2ab62e041b541241b5c3f096f29f9d3c3fd49afd2a5fd4003fd49b6f6666fd497fd499,0x669fd49c132fd437fd44a21e0212155bdb521bd1b11122bdb5b5b2bdb5fd49dfd49e1b51e5fd49c1e4441e4fd49ffd4a0fd4a1112fd4a2fd2f3225fd4a322fd4,0x9c22fd4a42fd4a5262fd43862c0fd4a62fd4a7614be1e141e2441e24e0bdfd4a41b5e01b551eefd4751fd4a81e4b251e0fd4a91b544fd4aafd4ab]) c l6 n6
  have l7_12:=lSF2 rd7_12 1350 rx6 (dH rP 873 123 [0xb5121e081b51441eab5fd4acfd4ad4fd4ae4e0b5fd4af4e222fd439fd44b22fd4544e2fd4a54b51b513fd4b0fd03f41b515b5c3f09fd4b1fd2a34fd4244fd423,0x4fd43afd44c4fd03f4e1fd4b2fd4554e03454544b54fd4b34e2fd4b44e1fd03bfd4b5bd1fd4a61e244fd4b61eeb211b51fd4b7fd4b8b55534771e1b5fd49f242,0x4fd4a9b54b5b5422fd43bfd44dfd456b5fd4b9fd4bafd4b4b5fd4bb1b51441b5c3f094b21fd49dfd4a0fd4a74fd024433fd4aafd4ac44c3c3fd2a5f2db0b0c3c,0x3fd4bcc3fd4bdfd229fd024fd457fd476b8b8fd4b7fd4b9f09c3f09f09fd4bef09e0c3c3fd49efd4a1646499fd4abfd4ad4fd4b0fd4b14fd4b566b0b0fd22afd,0x3cfd458fd477bfbffd4b8fd4ba1e73121e2410161b91e1fd4bf11fd4c0fd4c1b0fd4bfa0fd0c6fd4c2bd121e4441ecfd4c2fd4c3fd4c4fd4c54fd4c6451b014,0x4a0134bbb7fd4c71701fd4c8307a0fd4c93b03fd4c00fd4cafd07633fd4c3fd4c7fd4c9fd4cb09b09fd4c1fd07799fd4c41fd4cc2134bbb7a01722b50fd0c7a,0xfd459fd4cd1bc11b11e1f641e1bc11bc1bcbcfd4ce1e101e10f6b1e0fd4cdfd4cffd4d04b522b5fd4d1fd45a1e0bca0137fd0953f5733fd4ac0f6c0fd4d2fd4,0x5bfd4cffd4d3097fd0969fa499fd4ad0fd0cafd45cfd4d02ab034bbb72fd4d43ab044a6241b017a03fd4d52b0b02b0fd4d644b7fd4d70bb2b0b0244b0404a04d,0x7fd4d8fd0cb1084fd0c3ca034b5b010fd478fd0ccb73b034400fd4d934fd4dafd4d84fd4db0fd0cd9b094941e53121e2412161b91fd4dcfd4dd04fd4de43fd4d,0xffd4e08fd4e1fd4e24fd4e30445b2fd4e4fd4e5bd21a612bd121e4431e101e1601e1fd4e6fd4e71ecbd101711aa11001e2fd40111fd4e1fd4e4fd4e8fd4e9b0f,0xd09a07303fd4dc0fd4eafd22bfd0763fd4b7fd4d8fd4e53fd4e6b8fd4e8fd4eb0b0fd09b07909fd4ddfd22cfd0779fd4b8fd4e29fd4e7bffd4e92fd43dfd44fd,0x732110211232231771e0046b9b96227e1117e12a034b5a62e2b5b5fd420fd0ce00fd43efd4502244fd45dfd479b54fd4ecfd4ed34fd4eefd4ef1710a0fd4ec37,0x1fd4ec8702b5fd4f03710b5b00fd22dfd47afd4cdfd4e304b5b5fd4f1fd4e0423703fd4ee3b0fd09d700fd4f2fa8fd4b9fd4f19709fd4ef9fd4f30b0fd09efa9,0xfd4ba1e62131e201211b9bb11601e0d71144fd4f4fd4f54a612121e241e041e421e2d71144fd4f6fd4f73fd4f4b033fd076fd4f63fd0cd040fd4f84fd4dafd4f,0x909fd4f5b099fd077fd4f7904e0b24e0b54b288442200b2b222b24e0b8d07b800b8b800b8e0fd0c3fd4faf80fd0cfb8e14b8b8fd4ac33b84b8fd0c3bfca]) c l6 n6
  have l7_13:=lSF2 rd7_13 1350 rx6 (dH rP 1279 26 [0x6bf6bf0cae0bfcab8667700bfbf00faafd0d0bfbf4646bffd4ad99441e0b51e2b11e321e1fd2321e151131e0441e1b51b51b51b51fd4fbfd4fc15515fd4fd155,0x1e251515515e0fd4fe15151151b21515151511b2b51b5fd4ffb5fd500b5fd042b5b71b21b21b21b7b7fd042fd501fd042b7fd5025454e050e04554554e2b2fd4,0xce4b5b24b24334e0fd0d1fd503443303e6fd4fbfd5013b83e04fd5033fd0cc33b03e1003e1fd0ccfd504fab3e1b8fd47bb8fd4cf9b7b79e00909b7b7bfb73990,0x9e6fd4fcfd5029bf9499b09e1009fac9e1bffd47cbffd4d03554fad34358358b23434343433535383835343553558b2b584fd4deb54b5fd0d2b5b78b2848b28b,0x74fd0d2fd5054b7fd5065524fad2433b2b544223535e042fd236343255b58b2b584fd4dfb54b5fd0d3b5b7fd507fd50835534fd50933548b2b584fd4dfb54b5f,0xd0d3b5b7355383835343553558358b23434343438b2848b28b74fd0d3fd50a4b7fd50b3e103e003e143e2fd5053b83e1fd5073fd50a4fd4f1b83343fd0d4fd50,0xcb8b89b79e04b79fd50db739e109e009949e2fd5069499fd5089fd50bfd4e24bf99422131b012b02a0214b51a63340fd50efd4024fd50f646413fd510fd51142,0xa624171272ac4221d7b5fd5109a623fd5113f1f629f879330fd512fba3e0fd5136fd2a1693fd514fd5152fd43ffd451f22f2a4544fd5164e220e0fd517fd5182,0x2fd45e4e255b25445544b5b5b2b243fd519fd51afd23755b2fd51bfd51c54054554e0b5fd51d4344554e3b52e04fd51efd51f2e0fd411b5fd410b5fd440fd453,0x4e02fd23842fd45fb544fd520b534fd4c5b544fd521fd522fd5164fd523fd5244b2f1eb2e100b2b2fd239fd0d64b24b2fd47d44b2fd4d1b5b54e23fd525fd526,0x4fd5144e0fd51efd5234334f222200f22fd45222fd4604e1fd5154e0fd51f4f22fd52449922fd441f2a0022f2a4fd4614e084fd51b4e0fd521fd5254334f22fd,0x50dfba43030f22fd5274fd0d7fd462433fd4e54b8b84f22f2a4fd50cfd528f2af2a4f2244fd51c4e0fd522fd52649966004fd0d8fd4634010177211232231741,0x40116b9b9611771177f91a0341b012b02a023b51bbb7b5300fd529b244b5b5b244322b2b200b2b222b2b2fd52afd52b1a0b8030370fd52cb83fd52afd52d0909,0x79fd52bfd2aefd0da0fd52e34171272a02fd52f31b5b8040b84bf0fd530404044b8fd5310304334bfb800fd532b8b8fd533090499433fd2ad3bb03fd4123fd41,0xb3e0b83b83fd4253fd42ffd23b3e3b83db393fd4bcb833fd527db3bb3fd218fd23c3fa13fa133fd2ad3fd4033b83fd464fd469fd47f3fd4853fd48b3fd534fd5,0x35fd536fd5373bbdb3b8fd538fd539b8fd42ffd4430f34033fd48efd495fd49afd4bd3b8fd4cafd4d2b8fd4d9fd4eafd4f2fd4f83b8fd4fa3fd504b83fd50e3f,0xd512b8fd52cb8fd5329b709e0fd4139fd41c9e0bf9bf9fd4269fd42c9b7b7939fd23d9e3bf9fd4bebf99fd528b799b7b7fd53ab7fd53b9b7b79bfcab7bf9fc20,0xb70fd42cfa69fd03e9e2bf9fd46a9fd4869fd48c99fd496fd49b9bffd4cbfd4d3bffd4dbfd4ebfd4f3fd4f99bf9bf9fd50f9fd513bffd52dbffd5331e1b41e18,0x1e1b5b51e78114181fd53cfd53d1e1300350511004b5001e1550e034fd53c030343e2043e29b7b7409b73094fd53d090949e209910211017b52700930e193403,0x1e8011bc1101e1b111010e01]) c l6 n6
  have l7_14:=lSF2 rd7_14 1350 rx6 (dH rP 979 52 [0x1f37211b01c1002b05f39fd53e50040e5b52b02b0fd53f252040e1600600355380e0fd540853350e53853803e203030530080580808080030303030e3fd54105,0xfd542b6b61e10e0bcfd54007110e14f3711b5de10e010e11e050411b511221b52113bd1e1fd54350e1b5b522bdfd5442244fd545fd546125b5114121552121b,0x5b5bdfd547321e0bd4140046b9b96fd548fd5491fd54a211fd54bc10fd454fd4551fd54cfd5423fd54d1411fd54ec104afd54f32fd550fd5442fd547fd4562fd,0x55124045fd0dbb12ce25c36fd5523fd545f6a33fd548fd457f5ef6ab1fd552a9fd546696fd5490fd54ffd458f3afd0dfba1e5bc1e1b5b51e10bc1fd5541fd555,0xfd556110e2fd5571147744b07f37be11b5fd4590e3fd558fd0c70e1bcbc881e5bdfd55811bc7fd559fd55ab0b51fd55bfd55c141b51b51fd55dfd0e0f5dfd45a,0x741011b5fd5541fd0e0f5d1fd55e001e27b101100117b1711001bcbcfd55b7117e0fd048fd55f7701017b011fd5604774004b07b1b177fb9fd45b0e1fd0e0fd0,0xe0fd555b0b0b100fd559f6cfd55e7fd55ffd5607fd0e0fd0e0baf5dbaf5d00f5de0b14774004b07bacd77f86fd45c0e1fd556b0b0ba00fd55afd0ca771f37b0c,0x101e174b00102121e0fd554121fd0e1fd0e2fd56121121201e0fd56237304b0fd55533fd561fd56297904b0fd55699fd563374113f39f3935117710e0b5b5221,0xdef3714e1f39f39fd5641fd565112f3712f39f392b02b00b1b7f392b02b02b023fd0e3b73f390433b0ba040b19f39499b0041133110e010e072211040e1fd45d,0xfd5661272fd0cefd56711201fd55720121007fd55000702121e032321010e0116b9b96002723b02fd5583e6b0f6a3b8fd5593e0b83030343b93fd0e3b839b76b,0x769b7bfb739969e3b0fd0df9bffd55a9e0bf969094bf93e003e0f6a3b03e003434303fd0e43b93e2fd0e43fd0ad36e43669066969696e096969696696691131e,0xe030e0b52e1040e31f39211b000110fd55b11003340e033b30e1501210e0fd55c21210032121010e0316b9b9600122fd56afd56b54113fd53e51e07710e0b5,0xb52e14e1fd56cfd56d177fd45f2117b5271fd56efd56f30412155442121f19fd55d32211f194131046b9b96fd570fd5713fd56a232fd56e9fd4604a9fd56b329,0x2fd56ffd461403e11e10e1a0a00553fd56c433fd5709fd462340]) c l6 n6
  have l7_15:=lSF2 rd7_15 1350 rx6 (dH rP 1389 30 [0x39fd56d696fd571fd4634010211017b527303093e2909099303009303373e003e0033fc33fd0e6fd55efd5613373e1430309b7fc3303e09090994201212e0121,0x252242121f1a42316262b364343e2034343b3003430337fd55230fd0e677fd55f04774fc30073fd0e6303b334303fc307040e1b3b3fc31f37211b01c1002b003,0x3b3033f393e003e1030fd560fd56233b03e10303032541212e012122022062120131026262060330e230030e330e0a3b03e203030030303b0a30e530303030e,0x211b11e121e4fa31e0a18121e001010101e2de81e30011811011810e04141e48121e0414114e01181e24118b044fd53c704040fd572fd5730b044fd53d704042,0x11282121252e0121e02e08fd574210223182826262fd57561e301e021e0be1e200114b3116bb11602112fd57660411fd5774a021211fd578fd579fd57af04f35,0x1e201e221e2fa312121e2fd577b311aa1100121121121fd57bfd57cfd57d021f04f3541fd5771fd57efd57f21fd580fd581fd5771021fd582fd5831e2ce1e221,0xe32121e3fd049fd58411fd04afd585121e0241142112822817414fd049b34fd04ab31e18121e241412121e22121128182821fd0491fd04a1e2fd0e71e221e321,0x21e3aa11fd57efd5841f35012112112f04fd586f351bbfd587f351e201e221e32121e30011fd57ffd58512112112e182252211282e042e0112fd46b882e282b6,0xf462e3fd588fd5892e142e0442202e0002e3b42112e144118282112282b222822112fd46c2e1fd5742e312212b42882fd58afd58b0370b1034747fd288fd46df,0xd53cb1f04f04443fd575fd57630b1304fd5790e0fd5804b3f04f04b90b9fd58cf04fd58db1fd588b1b144f04b1b1fd58abaf356f35fd58efd58f6f350f35baf3,0x5f35b10970ba094747fd289fd46efd53dba4496690cd904fd57a0e0fd5814b3bafd589baba44bafd58b882842312fd0e921353348484848848118b2833884483,0x34482fd590fd591f6d60f4a1228f210f8e180fd593fd5940f42121e481881e451fd594fd0eb1e1001fd595fd59644340b8fd5953f684046940bffd5969f69820,0x11f01fd5911f6d60528011f21051e32121e0241e1fd597fd598112121e021be21e0241e8211fd59961e121e02121e22121212112121212fd59afd59b8e033828,0x28fd59c8e122883880442e042e302f1e2e082e142e304648220f6d6fd3d311fd59d28402fd3d411fd59e4b84b80d00303b8f6df6dfd597fd599fd59ab0fd576b,0x443d03d044f6df6d3e0fd3d5d0cc0fd59d4b30fd59e004f6db9b9f6d6e6d046e00606696fd5986fd59b66b06e2f00466966f00d36460681e081fd0e931481e0,0x4e0f2134fd0ecb71fd59ffd590fd5a031e084055d0340b8b83e06940bf49e01e32121e22121212121e12fd5a1fd5a21131b51e0441e6b5fd5a3fd5a41b02134f,0xd0ecb71721fd5a53b02b54e0b545b2433442400443e4b0fd5a133fd5a33e0b83030343b93fd0ecb83343fd0ec9b76b769b79b73969e2b0fd5a299fd5a49e0bf9,0x69094bf994420121401fd5a61fd5a7]) c l6 n6
  have l7_16:=lSF2 rd7_16 1350 rx6 (dH rP 1557 103 [0x4b5fd5914411004114744fd4654110e2113344014141fd0ed4011fd5a730fd5a63fd0eeb7f4afd4702101242e31721e1224b32b92622722114774201212e01,0x212e0f1a4212f1a142316262b36211821121e032128232626112806002b0b02422fd59f40e6b544fd472040e41b500fd5a800422fd5a041214fd473410fd5a91,0xfd5aa002b0b02422fd5a040e26006b544fd473040e4fd5ab008848b083883e008080808848e03388008330e14b501100100100b544fd4670110e2113300fd5aa,0x3cfb4fd5a8fd5a93f8efd47410080101e4de1e081e78121e04141414181e344118441fd5ac21b5b12c361e32121e221212121e22121e221212121771e12121e2,0x212121218121e24141414112818282828217141c81c84c8b34c8b31181212121281182121382326262b3642012140151fd5a7fd5ad11442254121fd46641051f,0xd5aa002b0b02422fd5ae40e26006b544fd466040e4fd5af008848b083883e0080808084848e338538080808083388004848e350080808088b2b5880080e58088,0x58808080b280080808080e4880500b10300353300f425fd594588550e05fc8fc80de0e31e181e23121e2410161b911813fd5b0fd5b18821121e0283be3348086,0xb9b968118334413021223113e01e188b11331800833443fd5b043fd5973fd0954b8049fd5b149fd5989fd0964bf1e53121e2410161b91fd5b2fd5b3442811425,0x342be1e04bd40046b9b96114e114021288212214511841e04410e1445544b5b528821221211fd0f0beb5e011b2fd475b511fd5b4fd5adb5b5fd0f111b58b4b51,0x3fd5b5fd5b64fd5b24fd576b1fd588fd599fd5a3fd0954fd5b50fd4766fd5b346bafd5896fd5a4fd0964fd5b6004fd4771402124424f3744118448b2144110e0,0x1441defd5b744b02412141fd5b81fd5b9223fd5b7fd478fd5b83fd0eeb71e3b31e13121e2010161b91e101811010e12112322340e0116b9b9600110010021224,0xe0118814010100110fd5ba002fd5a54121fd47941fd5bb1fd5bc3fd5bafd5bb322b4fd47ab4520022115e20fc8fc80e011050011330e1f683cc3303f58fd58a,0xfd5953ebb13e1fd47b30fd0ee3b13033fd0ee9b7e00990b73f699d36909f7ffd58bfd596669e7ba9e1fd47c90ba90981e83112131e1410161b91448821123812,0x8303321086b9b968e1b23e14431e241e081131e00014413031388353348118e10133110083344284288382fd59c28353348484848848e1b28338844833440021,0x12322140e0316b9b960e11e201e4231801e20101b91600100212e140e211811401080e05001e221e00101e081e101e1001131580e010021002e10e211031fd0b,0xefd0beb2b20e31101e53121e2010161b91811001e03180e08821123123e008216b9b968e000833001e53121e2410161b914e1241be142fd5bd34202414f19310,0x46b9b964e11e221141e081e30011344140212242244544118441144110e0554400224224211754474e1b2fd47d41170e1130044]) c l6 n6
  have l7_17:=lSF2 rd7_17 1350 rx6 (dH rP 1294 96 [0xb5b515251211b5211b5b53b5272173372b50334e037b530770370074b30b9b9744b577b5774774b57e067b5609904496690770970074b37b577447b57747742f,0xd48242121252e01212e071271310262627621102e11fd5be21120224be2626fd5bf601012e0121e03232e011046b9b967721102e471e0224be2b926117e12e11,0xe12242be2e272e07fd5c042772252e0422fd5c12e142e282b62e0b5fd5c2fd5c311771107442e1447712021242e0721141221e022b57227e1273272733720330,0x4437fd5bf30770370074b3ab9b9744a77fd5c2774774a77a7e0a676a7aa709904496690770970074cd447fd5c3774774fd5c4720fd5c502314e0303e0b5e07b5,0x7fd5c6b344fd5c7fd5c844fc4fc40fd5c9fd5ca04033f0eb930b36e4b36460669b56b566b06e0fd5cb4606fd5cc64696fd5c6b5b518fd5c4f1a42fd5c76044b5,0x43fd5c8fd5cb8fd5c96053101fd5c5f1afd5cafd5cc4212e14112e1fd5cd22411fd5cefd5cf242e0122befd5d02e141121122fd04ffd5d12fd5d2621b012e211,0xfd5d32120212b92622fd5d42fd0f32fd5d5fd5d652fd5d7112fd5d1fd5d415215112f1afd5d8fd5d91142112e01212202128625242fd5da6442552fd5db77224,0x411551122110300fd5dcfd5dd0121212122f1a242816262fd5de65212e00110211232212240316b9b96f1afd5a72e1fd5dff1afd0f4f1afd5e0fd5e1720fd5df,0x7231440303e0fd5cefd5d2fd5d5b0fd5bfb0fd5d9b344fd5dafd5dc3434fc4fc40fd5defd5e00b34b303e0fc4b93fc4fd050fd0506e6b3460669fd5cf6fd5d66,0x6b06e0fd5dd4606fd5e164696fd5e281208fd5e3cafd5e201230fd5e4373e273b53e0fd5e33030343b93f0e3e0b5fd5e53343fd0f5396b796969e0b09b59e0ca,0x909694b7939e1b5fd5e6b3ca9941b5fd5e6b52fd5e4884fd5e5ca211b02e01221b22120212b9262e08fd5e72fd5e8fd5e9774433b2b54411313188fd5eab5fd5,0xebfd5ec1fd5e71311fd434fd5ea3fd5ed8fd5eefd5ef272173b02b53e2b03fd5e83e0b83030343b93fd0f53e0fd5ebb83343fd0f59b76b769b79b73969e0b09f,0xd5e99e0bf9096949e0fd5ecfd5efb3bf994e1303f06007e6fd5f073fd5c9374e17fd0c040037b9b90e26060e1409090e077b07b007fd5f109696040e290fd0f7,0xf060fd5c4fd5e4844fd5f0fd5f14fd5f202fd5f327070b52fd5f42707b52b1ce44007b54117be41141100711710ce01bcbc71772120b02172e4172122001e022,0xb9bb226022721721727e1fd2bbfd483440077b5b5cece37370e37854344fd5f5fd5f672fd5c537fd5f7fd5e22073722101242112e01721201326262fd4842776,0x403030e07077b07b007fd5f503fd5de3770040e370b30e030b9b90e26060e1409090e077b07b007fd5f609696040e29]) c l6 n6
  have l7_18:=lSF2 rd7_18 1350 rx6 (dH rP 1324 39 [0x34b533f06443fd0f8903e040047b347fd5c67e2fd5f80044337b57744b57e0fd5c7fd5e5fd5f0f064fd5c94fd5f963fd5fa347b5a4fd5c839030949fd0f99e0,0x4070e147477fd5e6007044997b50040e0da6cafd5f10466ca9fd5fb947b5043fd5cb9034a330043fd0f8903e003303343303030390900949fd0f99e040101212,0x15532211fd5f3b5140216b9b96fd5fcfd5fdfd5cd8fd5f288fd5f348fd0faca0022330033b50a001155113fd5fc43fd5ce390439fd5fd49fd5cf904b00171502,0x11232231771e0046b9b96b0b077117e1b0b00055211232231771e067aa776c477117e21717711b0b0271b1172fd5c0bc22bc1167aa776c41b0b0117ce7177010,0x1211231231fd5f4b5140216b9b96fd5fefd5ffb1fd5c1fd5d0b24fd5f44fd600f20f2b5ce002e100b506b50601e14e1fd5d1fd5eafd601ab6b6fd0dbfd602fd6,0x34e111ceb5b5ceb6b6b5b5ceb5b5ceb5b511cece4fd5fefd5bf404b1fd5c2fd5d2fd5ebfd604fd602fd0fd6fd5ff6404bafd5c36fd5ecfd60301212112e2127,0x1421162b92e21127e00110211232231721e0046b9b967711772fd60524b122b2a6ce7fd606bc7b122bcfd0fef6bce2110271514232231001e12706b9b964470e,0x7fd6010e0110e0fd607002fd4342302fd5eda60101e00071177fd5d87fd5ee11070a0e11001e00e147b347fd5d970070fd6077044337fd6020040e03300fd0e,0x60e270e347477fd5ef007044997fd6030040e01e1715140041417afd5f877447b5772fd5f9cafd5dab8fd5f50b8fd5de4b8fd608040fd0ff6bffd5f60466bf3f,0xd5fafd5fb010101552112322112f1a140316b9b96f1afd60655fd609fd60ab0b0711735731771e0b07aa77b0c41b0b01771177b6b62b5b523b52fd5db25358fd,0xdbb5833b6b5cbe0b5b6f16553b6b6375b5b5fd60bfd60c00330033a0a001e13fd609347fd60b04fd5dc39339fd60a947fd60c04fd5dd9012100211232211001,0x2316b9b960e3fd60d003b3fd60d3373e103003aa33009003300994b777fd60e9b7b790fd60fb7090e144949e20949490e0997fd6049077040049fd608909094,0xe1fd5ad3b1fd610411421141e0412154e0212144321e0fd6114140026b9b9644214182fd610181101e331101e3bc10110e021182112112328282626112e0806,0x4121440e121213020201100131026b9b960e1fd61200334a030043fd612903e003303343e10303e503e0b0a3403e003033003303b93030330090906069039969,0xe109b0a9e10909096093e143b03e00303030303b93e003036e43696969696e09696969696921142e11fd613212200124226bb22602b52e0b6b62a621142e4022,0x1e022b9bb2260201021002b032b02b033cb02]) c l6 n6
  have l7_19:=lSF2 rd7_19 1350 rx6 (dH rP 1793 46 [0x42512e2542112e2fd6142020242a2611aa25242e012e102fd61520220224fd61626261121122b6b62a621412b52e202211fd6172121242b9262e1aa114225112,0xe21212202e011062020202626206455425b0ab052fd61800220e16006110511221e00e24e13e12b04a24fd619b0040e322640a0060230200fd61a002fd487412,0x12e012102e1062028102626206a2022012e141142fd61b1b11fd61c2fd61d30202012231006b9b96fbdfd4880fd5aab0b0220220e64f5b4fd4894343e000ab0a,0xb0ab0ab00a0e330fd61a030e83e00e23b90e06e80466fd48a4669a66b0a66b06606060606060696062e0b0b02450fd61e4040046a46224224fd53e4e2242e4fd,0x61f20245226a226022424625422b52e2fd6202020242a262e1aa25242e2fd621202200224fd616226a22602b52e2b6b62a625242e4020202026b502e0002e00e,0x12fd48742252e402e206202020262620645542fd622b0ab0fd6232fd62400220e16006fbdfd4880fd5afb0b0220220e64b0b0a4f5b4fd4890e6fd0f80e3ab0ab,0xe6a0e6fd61a0ef30606060606e2060e14b0b0a466fd48a0e5a66b00e660606060e121142e112e001b22121242b92632252e28b62aa433433b0b08b2b584004,0xab50115b51188b6b655aa3e603b0a33b0a3e1030303033b90330f4c3030303030309090609f1f6909900903969e409b0a99b0a90a9e00909096909090904334,0x33b0b08b2b5840040ab5033255b53b0b0388b6b655aa4334883b2b53b00e6bc0fd540008b0080e0bcb20e25353e28358b235303535335538b2b28a00ab7aab73,0x83830350e080808b28b7b700a0e0330e4580080e353b03e283080303033b05380080e13803083030808043b03e2030e03030303033b0a30e93030303030030fd,0x6250e99090e390fd6260090e449b09e2090e0909099b0a90e6a90909090e22fd627200fd6282fd629200fd62ab62b6b6440e0110010010011011010e010bc10e,0x41415e0b521123b5202b011fd627b5121046b9b96b0b0aafd61488fd6270833442234435fd6284fd02741e14e154411421123b012b5301fd629b5121046b9b9,0x6b5b5fd541b5b0b0b6e1aafd615b20fd6290fd62bb5b6b6442242fd61624e0fd62a4664411fd5424144144b6e0b5b6e12b64411b6b6b5b611b6e3fd62cbc2bcb,0xfd62d0411421123020201120131006b9b96550050b0b00fd62c0e5b652b5b623b62fd6182b6358b6b6833b6e155b6e033b6b0b6b6b5b6b60430035003300440,0x110fd62d110040274244342fd61924358b648334b64b6b64e0b644334e0030a03fd61203fd61a330e03e3003b03a3e203043b03e243434b33b0a343b033b0b1,0x37b1b07b1b0b0b1b0b0b1b0e23b1373b0a34b33b03a4b0b1b04b17b0b0b1b0baab0994b0e19b7b09b0bab07b0ab149b09e249494b39b0a99b0ba97bab07bab0e,0x29ba979b0944b0b0431121fd1023231128fd62f1e321212201128623282fd6306118121212122113282826262fd63163232323e4b0f6a3e0fd6303343fd1033f,0xd6313030343b93fd1036e6369966996696e0996969696961fd102311fd2703fd6348fd635272373b02fd6363e2b03f6a3e0b830330334b33b93fd1043e1b3fd6,0x36b83e143fd104b8b89b76b769b79b739e069b09fd0df9e0bf90969499bf994fd63911fd63a21281e301e221e051e10141616112176330303007b07b03e0fd63,0x137330e6b9b90e26060e0990909007b07b09e0696990e3]) c l6 n6
  have l7_20:=lSF2 rd7_20 1350 rx6 (dH rP 1304 121 [0x11be1e3be1e13121e2410161b911b031e1711771e8b11e0f4b121bc1711aa116c41e0b017e013522114251513211231fd63afd63b140246b9b9611553388fd63,0xcfd63dfd63efd63fb1fd0f0fd639b11fd63a1fd640f20f2b31fd64121b12fd1056fd63cfd102b5b5ab683fd601fd63d2ab6fd6423fd63ef6a340b1f6afd0fdfd,0x642fd6046fd63f6904bafd0df1e3be1e13121e2410161b91e17e01fd64321b12a61fd27021b122fd634a61e6b11e0fd1061fd62f1fd63510110a11001e00e17f,0xd607040470e47b0b1b077fd6360070447fd6420e1b1fd107fd630b83fd6313b8fd0ff004fd608bafd1086bf966bf3e0b0a3e2030fd60d3033a0033030e030e07,0xb0b1b07b8b80070fd0e6704070070e3b04303e043b03e4b10343430343b9343e34439b76964b739969b09e06699cd0949490949e342b121a42ab7fd6452b121a,0x4b62c36fd646b0b0afd646b13b0afd645b0690b6b6264b42fd647fd10966b0b0b6fd647b6b45e0b63e1b6b68822b6b6fd648b6b6c330b13e3b83b6fd6483e0fd,0x1096e236906e29969b6b69022b622c366fd2d2b8b83437b8b8b1b80b103e0030b8fd0fa33b8004b8b9b9fd0fabfca6ca6bfcab8fd2d3bf494977bfbabf0609e0,0x69699400421142e0122172121242b9262342252e27282b624272b67723242e27282b624272b63252358383434343433232323232328b6848b68b64b6b34b6b33,0xe4afd6483e0b8303ab3303ab03e1a3b7a3b03e20303030303033b0aafd64830e93030303030030ea300a93e003993093a3a309b73e4fd6463e0b83b83fd0273f,0xd10a73e1fd10a3309944211234202411fd6494121046b9b964454e22141242b52e21172121242b92622722477fd2d4b24141212112324e20126b9b96771e1887,0x7fd2d5b244223344fd0277433447473a43b874b8b3b3fd10a4343e0fd2d633fd48db8343434337fd6463b877b8a7fd02773b83b83fd0273fd10ab8fd027b8fd1,0xa5232e282b22fd10b2a262a232238383535363533232323232328b28b26b2866afd64aa6fd64bb13e1b1fd64a3b83b0a3e0b1b8b1e06e23669696fd64b97b09,0x6e1b52112e1720211774112211212e01271421262b92252e072277b09043b0411421121223174140126b9b96fd2d7b27b277b8040bf044040b8043043bf04b89,0x49043e0b0343e2b130303433b9033afd64cb13b03e273b1373b03a3b033b1b139b76b79fd64d6909696b7b73669b09496699ba909094ba9b09966979ba979b0,0x99baba9b0b01b01b055211232231771e067aa776c47711773311771e23131e2515e0a3515a1e2a1a1b71a118fd10c351353535351a1a1a1b7b7ae0b7a]) c l6 n6
  have l7_21:=lSF2 rd7_21 1350 rx6 (dH rP 1251 98 [0x55a1e231311fd10d1511b015611b036631c4616b0a6ab03516c41e2b01b0116fd10d35136361b01c415212112e0172123226a226c452562e072e0b0763b03b13,0xe2b1373b0373b0a3afd64e3b1b0b1b137b07b0e63b1b13b173b0373b03a7b0b077b0b0b1b0baa6b7fd64f6a96b06b06e2ba67b0ab19b09ba96699ba979b0979b,0xa66ba97b07b0e296ba9ba696967b0b0727b12b1727272e1b0b1b12b02b0b47b47b42277b0b07b07ab0f3322fd48f7b0b07b0aab072b02b02a2b0b0ab0b0a2e31,0xe022542fd10e223252e072b028b2227fd650242b62b62a277411472513123123177121046b9b96553388b6b6772277bc8bc171bc1bc1bcbc21bcb12bcfd65017,0x7b0b0226bcaabcbc6c42b0b02772411fd651245f19fd65242fd10f2e01221e02e172e07fd6534276217172211fd652221b1122fd6532e0bc226a226c42fd4907,0x2e1b07602e0112e06a22b17b177b0b1b07b1b17b177b0b07b1b0b07b1b0b0fd018fd291fd2dcfd404fd4917b0b07ab0b0ab1b0b1b0e0b1b0ab0e27b0b07ab0b0,0xab0baa676ba6a6a6b06b06e1b0ab1ba7ba77b0bab07baba6677b0b07bab0b0bafd29266fd4927b0b07ba66b0e0bab0ab076b064b0b0b14fd2dd4fd4934b0b044,0xb1474b0b0ab1b0b1b0e0b1b0ab07b07b0e24b0b047b1b17ab0b0a4b04b0b0baa7b0b0b10ef40b1b0b0fd028fd293fd2defd405fd4940e5b1b0b1b00ef40fd0f0,0xfd1de2e0b111fd4a3228102422b622c3661221fd4a42e0fd110fd4a52461fd655fd1024fd4a6fd11133f53f6a4fd4a71b5b51e0b5e01413b51b50b5101fd656f,0xd2ef1b5441b514b53fd112b7fd657fd10241e0b5b68f6a34fd2f0b0c3664fd656fd65766f09b11fd658b11145fd2f1b5455b00fd6594105fd2f245b54fd65afd,0x658bd1125b5252521fd659452c36fd65b4b11fd2f4fd11334fd081b1c3afd65bfd2f5966fd65a46f096bd1441452114e0121b5b52121bdfd65cbcbc321144fd6,0x5dbdfd114bd40046b9b96fd65efd65f4e0b1b111bd4e1bd1fd2e041bd4e1bdbd4bdbd4b54474b542242be24fd65c4e1224fd5444e02182112e1421fd6602b0fd,0x65d04007bd4433b0d234b1b1b0430fd65e40440e044b34b9b9fd1154fd0814fd2e344fd5454e1fd1156fd11664fd1164fd11546699b0f43946cd6490fd65f404,0x44fd0824664fd5464e02b52e2b102b52e0b2b42e0fd6616fd662b00f20f2b2b6e0b1fd663fd6640b1014fd665772b6b2f4dfd666b1104b1f20f2b4afd667b2,0x2fd118b02b62b121fd6644fd118b1225c36fd6690b62c36f4db0b1fd6610f5ef5eb8fd669ab0660fd665fd667f3af3ab61b1b521fd4a8b5fd66a4b54421121e0,0x24301c52140046b9b96c011c0c54e2fd66a13b2b1b548b2b11fd65814fd66bb5fd0f0b541fd5b41fd66b3b6b688b6e0fd118b6b6fd2f6fd4a9b6b5442e344b6b,0x62b2b52e182e1b422b12e2b262b12022fd66d6220712b1b1fd6622010f20f2b2b1fd66efd118b0b10f20f2bfd66f4fd670]) c l6 n6
  have l7_22:=lSF2 rd7_22 1350 rx6 (dH rP 1057 110 [0xb6b2b1fd663fd66f04b684b60fd671fd672b6b2fd6660f20f2bf4d4fd671fd2f7fd4aab1fd5b54343b0b0b1b8b1b8cbf5ecb030b8b6b6fd66db13b03b1f20f20,0xb1fd661fd6704b30fd672004f20b9b9f20baf20f2bba6f2b6f2bf20b1fd2f8fd4abbafd5b64949b0b0bab6bab6baf3af3a090b6e0669696e04004102422b622c,0x3662272b66022b62fd105660b877fd661b12e0112342b11e1bd4140046b9b96221221bd4e0bcbc442242b626022b622fd1056622b22e282b6242e0b62e042b52,0x2b6b64334b8b877fd661b14004fd105b9b9fd105fd2f9fd4ac77b8b8b6b6b1f6cfd105fd1056e4b169646bf6e0ba6600664b36fd4ad67b6e166242202e1fd662,0x2e142b52e28b62fd67362e0b121fd67472282b52e1fd67422afd1192e060b0fd675ab64fd118fd6760fd673b0fd677a4fd6762e0112342a2411fd6784141046b,0x9b962242fd2fa24fd54a4e4fd2fbfd4af4e01412e0121b6b6221232e04e00146b9b9677f9272b0cb02e064b6b62041b62fd6630b66e4fd6566fd65a6a6e0fd66,0x5606ab36fd4b066b06b6e12b52e102202e06022606060606e2060600600ab0b0afd29466fd4970e5a66b00e660606060e12202e2022622b52e28b62a6b52e112,0x207220221121122b6b62762e0b1210fd119228fd679232a664b62ab6f4d2fd67ab622b62fd67bfd67cfd67d2e03242e0b2282b6242a2b62e28b6225fd67efd67,0xf4fd6752b6ab6fd680fd6812e2fd6822e0b62b5fd683fd684fd666710272b1a4aafd67bfd68366066c36b6fd67cfd684022b62e260b6f4d04ab6fd67efd68066,0xfd67706a6b6fd67ffd67afd6816e2fd6856fd657646fd6456e0a06fd667676fd4b16676fd67afd67df8cf8c44211234124301fd6864121046b9b964e0fd498fd,0x4b2fd54c4e422828218da62267f4d3b131a43b13fd687fd6888cb0fd68942b62e3fd68722b32a62fd68a62fd2fdfd4b3fd54d741412121b6b67fd68832314e20,0x126b9b9677fd301fd4b4441b6712e1117e1446e0fd11b64676a6e1b3fd11bb36fd11b67474fd11c46fd3026fd499fd4b54e2fd54f47fd64566747b37b347e146,0xa676fd689647472e03252e0b2282a2fd67926262e1822b6fd68b62e78232b6b6fd68b3fd64ab03e1b8b636e2369fd64b6e1969b6b69b1b1b6e1aafd306fd4b6b,0x5b53388b62b4b4fd68cfd68db02ab68fd68e414fd68fab6b6b2fd69044b0b0b6b6fd6764b3b64fd68cb6e0fc1fd4b7fd602b6b6fd69033b6e1b8b6f5eb8b6e64,0x4b0b0b6b64b6fd67a4b3fd68db6fd308fd4b8fd603b6fd68eb699b6e1f3ab6e132e272021e0221b6277fd691237b023fd68fb0ab6fd692]) c l6 n6
  have l7_23:=lSF2 rd7_23 1350 rx6 (dH rP 1328 86 [0xb6fd67eb3343b6b63b8b8b6b644b0b0b6b64b6fd6804b6b6fd309fd4b9b6fd642fd692b6e5fd67fb3949b6b69b6e544b0b0b6b64b6fd6814fd30afd4ba7fd66d,0xb0b10b8b8202104b2b125c36fd693b020fd6871b127b1f5eafd693b00f6cb87baf3ab0660fd689bfb040b1fd67efd6926fd694b004bafd67ffd68e21b12b62,0xe00fd68a2332312e00210722b1400b004b1fd673fd694fd69021142e117212200124226bb22602b5b627602b1fd311fd4bb41412121b6b63231174140126b9b9,0x677b52e002e1b422022a22b52e282b6b22e1ae14b62b6242252e1b62e142b52e282b622b6b64040b6b6604b6b66046b6b6c304b6b64040b6b6ba04b6b6b16046,0xb6b604b6b63e0b033a343b03e203b1334b333003a3b933b1b139b7696b7e139e0b09946b09966909ba949099baba93e00343e2b13030343b93a3b03e0b1a3b1b,0x19b76b769b739e009496699cd9090949b09e0bae02e282b62422b62242fd4c22b6e03e40c33b03b8b13e0b83030343b93ab833a9b76b769b739e4069b09bfba9,0xe0bf969094bf92141e12e012022b62a64334c3003b0b00b1b134004ab9b9afd31efd4c3b0b0b8b8b6b6b1b1aa6e4b1696460696e0ba6960646fd4c46b0b6e16b,0xa04113b2118810fd31fb243433232e04b6b64b67ab677411472518123123172121046b9b96fd320b288b6b6770411fd69545fd321fd4c5441177102e14477414,0x1fd322fd4c62121223221172131046b9b96774b0b0b14fd3294fd4c70b1404b0b04400ab1b0b1b00b1b07b10b0b0b10e0b000b00b1b104b0b04a00a0b0040e1b,0xbaa2fd4c8412121212e00120131026262060ef40b1b0b0b1fd298fd32afd406fd4c90e5b1b0b1b00ef202e0112342fd69624351ab01e0046b9b9622de4e0144,0x14e01212e0121b32e1f924212a142316262b362e0fd0c72e202b4a2e0b42e3fd697fd0c702002fd4cd2002001e7bc1e0bc1711fd697fd698fd6990011fd32bfd,0x4ce117fd62d17b1710010bc7b1bc0bc0bcbc7e0fd057fd69a77b022f922211b020072110211020e0201100bcb1101e12200b0bce088b0bc00bc0e27b1b1f6cb0,0xf58b1007b1f6c7fd698f6cb1b0b0f6c007f6cf6c7fd69af6cfd0fefd32cfd4cfb0b00e1fd0fefd0febaf6bbaf6be000f6bb17baba6b0f7fba007667fd699fd0c,0xabab0b0fd0ca0077fd32dfd4d0b0b00e121142e012e0721242b9262b5bcbc28b62e07e1212021223242e272b624272b61221122b5bcbc227e121142e21202021,0x2b9260200100212f922e102021101122101020021142e012e0020212b9262802e000883e01180e01181180e0bc10e021142e212721242b9262b57e124120212e,0x7242b5b57122112e07e1242e2117b1242fd4d11121170212207bc771e301e0bc10110e0881e30e0bc10e2]) c l6 n6
  have l7_24:=lSF2 rd7_24 1350 rx6 (dH rP 1466 24 [0xe170e2707007070e670e3b00e270700b0070e670e3b00e270700b0070e2ba070e1770e2b10e3b00e270700b0070e47422fd4d441212e2121a2e0fd11d2fd69b,0x242b02626212fd69c141026262a62b0b02422fd4d44fd5634fd11d4b0b046a462e2b02b02b0a2ab02b026fd11d2fd69d242b0262624b0b046aa66b0ab06a4a3b,0x353e18358b2343b03b03433b0538b0b58b0e538383b0343553b058b0848b28b0e0ab0b0a4e0121b5b521211aa13232b0e1aa11046b9b96aa2882283fd69e3b0,0xb0b5fd69b3fd5b72e011232211fd69f4140316b9b962e1fd5644b0b0a4e21e122fd0cb22121220212862b0242fd0cb6b02722b0fd11e2fd6a07b022b0b011f92,0xfd5b81122b0b0110300b0b041142a151fd11f232212240316b9b96f92fd5b922aa22b0b0ae1b0b021123223172140116b9b967414414421142112e0172120142,0x6262fd4d5b6227762b0b02b02b0b002b0b02b02cbb0b04b3b0b0a44fd3364fd4d80e94b0a4b3b00e4a00ba0ef901b012fd120b7fd0cbb8b8b04b0ba0040b16bf,0x466b021b012fd121b723b522b52e002e302e2fd6a02e1b4282b122cbcb22b6f16fd6a1fd6a23b034b0fd6a104b03ba00b19b094b0fd6a2b09b0ab0400b0e0ab0,0xa0bab00b00e1b04b0b0ba4fd33b4fd4da0ba404004bab0bab00b070b00e1b00baba04b300a40e13e1b0b13343e2030330033033b90330f0e3e0b03e2003b1033,0x90609f236909090e039e1b0ba9949669909099009909e0b09e2041012113fd4de7438fd6a3fd6a4441b6e02424e0fd33cfd4df7b64343223232b6b68b6b2b6,0x8b6b6fd6a522b6e1fd6a6b6e1211422512122122102121232b926242fd4e022022020e12b120a626010171fd6a31fd33dfd4e1717b177fd6a510070070a0e470,0xe27fd6a700447fd6a4fd33efd4e27e1fd6a67fd68e0040e27066001fd6a80141154745f19fd6a9fd6aa4e0141fd33ffd4e321752417fd68f0e13221100131226,0xb9b960e1fd6ab0e0101711fd6a971170070070a0e1fd340fd4e470e27fd6aa47b3470e170fd6ab70fd6a744fd341fd4e5337fd6900040e03300fd1220e063e6b,0x3b1c333b03e0b103e003033003303b930303e00e090e0606990039e4b09ba699b09e30909096092141e12e0124334c3b0b030e630b9b90fd342fd4e6b0b00e1,0x6e6069646b0696e006066006696fd4e76b06e00ef30b1b0b0b1fd29cfd349fd407fd4e80e5b1b0b1b00ef42bab0b0bafd29dfd34afd408fd4e90e1bab0bab00e,0x54234201212e01212e0fd6ac4212fd6ad142016262fd6ae62340401210e072121e0fd6af03232040e1116b9b960028fd6af882283fd6b0347b5fd6ac3fd5ba00,0x43b073fd6ae430e6430b9b90470e240440e26060e249b0796690e49470e242d712e311234202411fd6b14131046b9b96224224fd5664e2d724a6212112fd6b21,0x12e01212202110620220067202fd6b3fd0ce27fd0ce2fd6b4002200110fd5bb11221e00e22fd4ec412121212e000281026262064114271517232212231006b9b,0x96fd34cfd4ed0fd5bc2e10e3]) c l6 n6
  have l7_25:=lSF2 rd7_25 1350 rx6 (dH rP 1704 114 [0xfd34ffd4ee434307e1b043070e170e4730e3b9b90e06e406fd4ef46697676696e0060060696063e4b0373b33e073e103030303b930030390e06069039e46979b,0x39e079079e0090909609091721fd6b23b022411427151723221120131006b9b96fd23f7fd351fd4f07fd6912020e42117fd6b332b02fd697232b52e052e3fd6b,0x42e1b6282b62b62b6242b52e1b62e14b6b61421142b0fd6b5040407fd6ab70e244fd6b57fd352fd4f1b07b17b07fd6920e57014211422b03e0b03e0434334343,0x3e2034334b3330343b934b133b149b7946964b739e0b09e04949949099669094994cd99092112e0114a6112fd358fd4f64343b0b030c30b6b6b0b0b1b144aa0,0xb1b104034ab93a6e6b16fd4f746696b09660b6b66e0ba646606ba664b366963e603c33e0b830330334b33b93ab03b1b1b83e143ab8b89b76b769b79b739e4096,0x9e0bf909694b09bf99421142211221b22120242b926241128bd2bd2e0fd6b6fd6b7b84b8b0b0fd6b63b80e0b830b833b8b80e0b84b3b8b9b9fd1234fd1244b8e,0x2334ca6ca64ca4cab8664b0b0fd6b794606490bf9940044fd1254664bf4992828282e0da6fd6b8b8b83fd0adfd35d4fd6b80d033b8e03e1b03f023e2b8303034,0x3b93fd120fd2413e1b83fd1209b76b7699b7b73669b09cd96699bf909094fd2429669bf2e01121e0283be183881048086b9b96228118e244b8343fd35fb8b8b1,0x3b80e0b830b830b8b80e0b84b3b8b9b9fd1267b8e5fd126bfca6ca6bfbacacab84949fd360bf669bf606790bf9040047667bfe12182112e0bc2282828122da66,0x7fd66db0b8b8f6c2182212e102e00202b2b22e5062e1026061e4801e1601e2210101380e011811001e28110611380e02182212e1b242e302e20620202e0422fd,0x6bb60fd6bb0e2bf0b808821123812830138121086b9b968e1b288484421142e0122172121242b92628422b52e27282b624272b67728242e27282b624272b682f,0xd36528b28e1484848488282828282828b6848b68b64b6b34b6b32182212e1182212e00fd6bb0bf0b802e011234202411f194181046b9b96224224f194e221412,0x42b52e21172121242b926227224773e4d0fd1213f023b03e3033d0cc34303fd1213b93d0fd6983fd1219b7696b7e139e4f00cd9b0996699069f00d394909f00f,0xd6993343b03e400343430343b93e34439b76964b739949b09e06699009694909e3471157117b0b0177133b07aa77b0c455273b03b077b13b03e2b83b1373b03a,0x3b033b0b13b8b1b07b1b0e63b83b83b0373b03ab8b0b07b8b0b0b1b0baab099b7b0e19b7b09b0bab07b0ab1ba9b09e279ba979b099b0ba97bab07bab0e29bf97,0x9b0977b0b072e0311425342be1e14bd441040046b9b962332122154e20224b02e0b62b1b1fd6bcfd6bd02b6b12cbf16722722fd6be4343fd2453b13fd366fd4f,0xb3e0b0b0c3b1300b1b104004cbb9b9cb3b0b1b1f5eb03b8b1b1b8fd6a1b6b6b1cbb6b6cbe0bacb6f166f16b6bab6f16f16bacbcb4949fd2469ba9fd367fd4fc9,0xe0b066ba900ba604fd6bd0e0fd6be4b39b0babaf3ab09b6babab6fd6a2b6b6ba252e2f3f2e052fd111282b62fd6bf2cb2b632e252fd4fe22fd6c02fd6c1fd6c2,0x223e0b52b425358b5fd113fd6c3b5b58b2b5b6b6fd6c4b6cbcbb6233252fd368255b5b55fd6c5b5fd6c6fd6c723b522b52e2fd6a02e052fd118282f4d22cbcb2,0x2b6f162e0b622fd6c8fd6c9fd6c0fd6c5fd369fd4ffb5b6b53b63b0b0b6e12b62b6f4db6223232b6b68b6b2b68b6b6fd6ca22b6e1fd6cbb6e1]) c l6 n6
  have l7_26:=lSF2 rd7_26 1350 rx6 (dH rP 2195 58 [0x232b52e2fd6b42e052b6282b62b62b62b52b52e1b62e1b6e0b533b5b6b632238f4df4d822b6fd6cccbe0fd6cdb6f16fd36afd500b5b57f4d2b62b622f4df4dfd,0x5afd6cefd6cffd05afd6d02552232e6b62b62e1822b632b6e02b6223252e4b2282322cbcb22b6f16252e4b6b62fd6d1fd6d2fd6c13fd6c63e0fd36b33fd501b,0x83f5e3fd60b3b63cb3b633b1b1f5e3f5eb8f5ef5eb8fd6c8b6b6fd6cecbb6b6cb3b83b83b63fd6d13cbb63cbcbb8b6b8b6b8b6b8b6b6f3acbb699b7b6f16b6f1,0x69b7b69b6b6f16b6b6f3ab6cbcbfd6c29fd6c79e0fd36c99fd502b69f3a9fd60c9b699babaf3a9f3ab6f3af3ab6fd6c9b6fd6cbb6fd6cffd6d09bf9b69b69fd6,0xd2b6e1a3b03e20303030303033b0a30e93030303030030ea30044211234202411f194131046b9b9645454454e221142e21172121242b926242b5227224774343,0xe0fd36d33fd50303434343430337fd69330fd12277fd69a04774fd1270073b8303003b34303fd12707040e1b3b3fd1272b012b02b01201272017207209072030,0x7fd6d104093307fd6d201e53121e0410161b9181e33414e01044101fd6d33e24343343433b04fd6b53e3034334b3330343b93fd6d349b7946964b739e2449499,0xb096960949490604103b243e043b03e400343430343b93e2fd5053443439b7696494b739949b09e06699009496909e2fd5069449fd6a4441143153e0177141b0,0x4b07ab055434332322b0b0278b27e0fd6d484b622b67ab677bc8bc171bc1bc1bce01bcb17bcfd6d4177b0b0bc7b0bcaabcbcb0c4bcb0b0bc773e143438383434,0x343433735383835534535358b277a84774b77a787848b28b74ab14b7bab033435b03b0e18b2b08b0b0b1b0bab03e143b03838343b033b03538383b0348b2b07c,0x48b0e18b084bc17188bc1bc1bcbcb0b0bc7fd6d4bc7b0bcaabcbcb0c4bcb0b0bc7e13e143b03b83434b33b0a343b033b03b13b83b83b0a34b33b03ab8b1b07b1,0xb0b0b1b0b0b1b0e2b8b0b1b04b1b8b0b0b1b0baab09949b7b09b0e2bab07b0ab19e149b09494949b099b09ba9bf979b0947bab07bab0e24b0b0443343e07c338,0x77840040b9b97434355375387784774b77a7e067a643343e066387786004b67b6c477434355375387784b6b642e0311425342be143147fd6d5441040146b9b96,0x23324474e2fd36eb2414128282751218b6b63132e041046b9b967743343e0b0c3307704004ab9b974343fd36ffd50737fd67e3b877b84b6b64ab6b677a676ab6,0x7b6aa749949e06690770670074b34949fd370fd50897fd67f9b677b647b6fd6a6b6744334375387784774b77a733533583834343434338383534353587848b28,0xb74ab34b7b3b67f6eb64334375387784b6b64433435b638b6b684b6b3b6b343353358383434338383b6348b6842e042e0fd1c52e052fd6d62824242a2b623224,0x2e042fd509443323234422342fd10e2435847fd6d7448b24e2a4b64474e02828e0b6b6fd371b243433232e04b6b64b67ab6772e03242e272b624272b62e08b62,0x2b5bcbc227e12e6542232b6242e1822b632b6e02b62b672b627fd372b2434332328484e088b6e3433437fd67e3b877b84b6b64f6fb6b6733fd37333fd50ab834,0x3434343433b83b83b6343b63f6fb8b6b84b8b6b8b6b6b3f6eb67b6f6e49949b7b69b6e2f6eb3499497fd67f9b677b64b6fd6a6b64b399fd37499fd50b4949494,0x99bf9b69b6944b6b64fd375b833b8343b8b07b03e0030e0330e6b9b90e26060e0fd376bf9949497b07b0079e069600990e263e1b03a33a03e0030fd12a363030,0xe030696e199679696fd12b66fd6d3b8fd379b840b0b8b1b8b070e2b80fd122b800b80e36334676fd6d936636fd6da606006034343e0fd37a33fd50c034343033,0x6630770400436363603060e14949e0fd37b99fd50d49490949490997fd6949b77fd6db7077040fd6a704b39b7909bf909009040cab7090e140e121102212e01f,0xd6dc21120224be2b92624aa0414020401210e0b5212132120400816b9b960e14b0b0a3b3430e53e00b9304afd37e40030e030e04330e16060e2664b0b0a96690,0xe3994a660e14e1003340220050220e51e401e231231e10101b916003e0b03a3e2030303033b90330f0ea3e10303003303090609f236909900903669b09cd9669,0x90909090a9669090099023125451e53121e0010161b9181e10011310e0]) c l6 n6
  have l7_27:=lSF2 rd7_27 1350 rx6 (dH rP 1604 47 [0x3e4003a3b03e20303303300303b93a003e1030e09009696009039e20cd9b0996690909060909903343b03e20303030303b93e100390696009039949b09966909,0x90969e1004142e014124b5fd38a4410b20401412e3344363234232230343430363b93392e394944929b029229694609494909391e53121e0410161b91e134e0,0x141013343e14434343b03e20343430343b939b7946964b73664966944949b09966909494909122112e30b2fd6dd01140fd38b4472e0742342a2430fd6de40330,0x463b96224224fd56a4e06633442e0b0b0294202496f1f460fd6df409904224224fc54fd56b4e2fd6ddf191125fd6defd6df8021142212e01fd6e021220012422,0xb9bb2260242b52fd058fd6a82fd12d2fd6e1fd6e2fd61efd51d441452fd38cfd51d4e0121b5b52121321244fd6e3f19fd12ef1981046b9b96fd6e4fd6e50fd6e,0x308107474e0b0b0fd6e1340e0430fd6e4403e0044b343b9fd12f4fd1304fd38644fd56c443344fd12ffd6aa4334fd0594fc56fc564fc54fc54664b0b0fd6e294,0x606490fd6e54099044fd1314664fd56d4e02342242fd51e2e472020242b9262272242622772942242fd51f2e47262720202422727224772e0112142243be1741,0x40136b9b96224474e0fd38dfd52041412e01213212e081046b9b9677434344fd38efd521a74430030770370074b3ab9b977fd673774774a77a7e0a676a7aa749,0x4944fd38ffd52266966907709004667744fd390fd5234e03432e0727223232b80b8022446640036b9b9600fd391fd5240449492e0b02b02292920e16060e0220,0xe294421121422430172140136b9b964474e07144707fd6e60b2fd6dd1472141722b52212e201721220012422b9bb22602272b62727e1fd394fd5250443430707,0x7b07b007fd6bb03030b80e140e370b30e030b9b90e26060e0fd395fd526044949077b07b066969600660e29720fd5df723121102e31721e1224be2b926241177,0x4230fd6e74201212e01212e0f1a4221022f1a142816262fd6e86234004b0b073fd6e8430e030e2430b9b90e340440e26060e24b0b0796690e090e090e2432323,0x23e0b0373e203030303b93030309060690e039e0b09796699090909090907104710102103b24321142e0122172121242b926252e08b62773e4b073e103030303,0xb93003039060690e039e4b079079e0096909609097171010fd6e3031074721422b212e0b22e111234202411f194131046b9b96224224f194e221412b52e21172,0x121242b926227743347b0b070e230e2b830b9b90fd3f0fd52a070700b80e26e4069646b0676e006960696fd52b606021142e3102122001e022b9bb2260242010,0x210200422fd52e41212e212122020202026262210220181026262062b542422fd52e0e560062e2020202020260020fd6e92020262620e1600660e0603e253538,0x38303030530043438308030303030380080e580808080e4]) c l6 n6
  have l7_28:=lSF2 rd7_28 1350 rx6 (dH rP 143 37 [0x2e01123223140e010e0116b9b96220e111002fd52f41212e01212e0020210220181026262062e01123221100100316b9b962e10e521412e21102120212b92622,0x2020021142e0122102120212b9262e080200]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa (LNa l7_3 l7_4) (LNa l7_5 l7_6))) (LNa (LNa l7_7 (LNa l7_8 l7_9)) (LNa (LNa l7_10 l7_11) (LNa l7_12 l7_13)))) (LNa (LNa (LNa l7_14 (LNa l7_15 l7_16)) (LNa (LNa l7_17 l7_18) (LNa l7_19 l7_20))) (LNa (LNa (LNa l7_21 l7_22) (LNa l7_23 l7_24)) (LNa (LNa l7_25 l7_26) (LNa l7_27 l7_28)))))
  have n7:1797=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1797 rx7 (dH rP 5083 106 [0x22c624c622c61e0f952124242bb2d5242212f5021252fc72824242fd05f2b732e1112fd1a7424435525c6255208b225802540204b3205bb2bb50234232523583,0x83434343432e2b2282bd242bd2b73232323232328b2848b28b74fd05ff514b7f3e1e22f5012f701e051e121212121e32fd1ab1e1b41e1f3b1e4221e04211b41e,0xfd1ac141a1d51bb1f47f961e15f52f9712f321f481b4f93b4151be15f481e1f711fd1b4161f3612f7212f6111c61b11be151e121fd1b72f53121212c6f7012f,0x735f9815f74252f7562621f760b41fc91f62f63f7710f3fb310f4001b3601bb6bb101f781fd1c51f36166f36fd1c6f366fd1c722524f102251e0fd1c82124242,0xbb2d5242e012f7012f992fd1ca2c524242fd0672642e1112fd1cb424e0fd1ccf102552f70f9320fd1cdfd1ce2f54c502b340204b3206bb2bb6025424f552f562,0x5f9af9b45454e165462e2c52c52c5fca2fcb42c5265252425262624fd1d6c546fd067c566fd067fd1d746f9c11f9311be1e0f3b1e321e221212121e225112f99,0x1e121212121e32fd1d91e221142fd1dafcc1be1515151be1b1151c6255101b215101520102b3102bb1bb201e1351251e2515151512512fd1dc1e22121212112b,0x235135232fd1dd32321b21b21b21b7b7fd068fd1defd068b7fd1df11b111fc71fd1ca1e0b411f7a1e00fd1e11fd1e21f381f251e2f9d1ebfd1e451121141a1d5,0x1bb1fcdf9e11b11b11fd1e7fd1e81f9f1fa01b411f7b11b4151be10fd1ec1f7c1f381f251b41b411b411b411b41b11be10b41b4b4fd1ee1f381f2511b4b41fd1,0xef51fc915fd1f0fd1f1fd1f2fd1f3fd1f4fd1f5f38f25f25f381b4f7a1b41b41f251f38fd1f6b310fd1f701b3f3801bbf25bb10f38f25fd1f8f25f38fd1f9110,0x11b111fd1362121e021212121e0b1112121e1f7a11b421212121e221e1212441b1b11fceb4251fd1fb2f54151f7ab42b310201b3201bb2bb1011b11b114fd1fc,0x121fa211f4111b4414141412121e221b42f7d121211b42b4fa3142f7e2fd06e2fd06d21b4141b41b44fd06df644fd06ef5722024a22f112e11fa421e022bbf05,0x22d5f12242e4fd1e12714f58214b32a2c442e214f7f214e0aa2b3f11252fd2072b325207fd2082b3704b3b320ab3bbc12bbb3b30c22742422fa54fd20a474e2a,0x4c42e272727ceb32b34b3272772fd20b242a2c42a247747a7c44ab34ab31e14141e34f581001e0b30141e241e74fd13a1e0b411be141121e3214e0141e24141e,0x20c710011b41010150101a1a1e20a10011a10101b1010110010e2510100fd20c0e1100100101010101010e910e01022b324fc622fc62e0fd20d2e0fd20e1fd20,0xf21e02bb2a2b02e4fd1e220210014fd06f2a2042e214fd13a21441101e4b41e0c612151e2211bbf0511d5f121e14141e34b3114fd06f4141e241e34fd2101144,0x1be10151b41be1b301b11b3c6c615b3fd2111b3b35101fd2121b3104b3b310ab3bbc11bbb3b30c21e14141e24b314fd06f14141fd2131fd2141e24b31b37fd13,0xdb31a1a11fd215fd21614aa4c4aac417fd21714b31a1c44ab34ab323514b424c613be443e015f5241358fd1e7484e2d24b72e041b4142c61e0fd218414e2bb4d,0x53543251221c0fa6c054c04e25454e124b4f10b42f55c0be25522fd1abf972f552fd1d92f9dfd1e82fd1fcc024242fd0742fd0752b5f10b1c0be2fd21ac0fa6f,0x3bc0e24c04c0fd074c0fd0752e2bd2c02bdfd21b2fd21c42bd2bdc02c02c02c02c02c02c0fd21dc04c0fd074c0fd0754fd074fd21e4fd075fd21f1e225112f56,0x1e0f3b1e121212121e321e1f3b1e4221e04211b41e0fd220141a1d51bb1fd221fa722c621521be22524f10221512251e052124242bb25242e012f3221252f9f2,0x824242dd2632e1112fd223424411f931e441e2a1411bbf0511d5f121e235115f9a1e2fa51f011b71bb1e351c0fa6112fd2231e1fd2241fd2251d51bb1e1fd226,0x1144fd227fd2281fd229f9311b11b11c0fa6f101e2fd22a1fd22b1bbfd22c1d5fd22d1552fd1a71f482fd1cbf9b1e0fa01fa21212121212fa812fa91e221f802,0xfaa1212112fd232c0fab1c0fac2c02fadc02c021fd2361fd2371bb1d5d5bbfd238bbd5fd23911b1113151e0b41e0f411e0b1fd20a10101c11e251e5fd23afd13,0xe1e5fd23b51121141a1d51bb1fd23cfd23d11b411b411be1101e2b41e0fd1364121e041414141e0b1118141e1f7b1e0b441010141e241e344114154424b314b4,0x20014be4e054f71450fd1ec40410c7014b30a4044241b4142f1142251fd23e41e044bbf0544d5f12474e0fd22414414c414fd23f41441e13141e24101e0fd13f,0x141e241e141e241e0511be141121e1414e014102041b401042b344241b4142fc6442fd240245fd2411fd24241e04bb4ab0b04be4fd1b4450f7c40410e014fd0,0x6f0a404b0b044fd225fd23a4411414fd243414411a1e2b41e0c612151e2411bbf0511d5f121e13141e241010141e241e144114e02522512c622c612be2e012f7,0x221252b4282a2fd2132a2b7212c642c6132e1112fa8221e0b4212a242bb2d51221b42b42fd244fd24522c621c621be225221c6124f10221e0b4212a242bb2d52,0xb52e012f61212fd1dc2b42b12a2fd2142c32652e1112fa921122b4b42fd246fd2472b022b312a22012be2e4b420210a214b32a20212a42a142e4f112e11a21e0,0x22bbf0522af1214b421441b1b141fd1b74fca1e0b41b414f7fb314fd13a1b31fd13fb441414fd21b141f801e14fd23f14fd2431e0511541411b4b414c8c84b41,0x1b4c8aac81c8b414b41b41e0b41c81c8c8f11b44c8fd2484c8faec81c8122021c621022b3221c6124fc62e31b421e02bb2a2b02e4b4202100217fd13d2a20b52,0x42be2e5a2c821c8b4142a2c8aa22f11c6c62be2b32b5f1152be4fd13a2e2c82c8c8b4b42c82c84bebe22f532fcb22fd1e4fd1ee2f7dc82b34fd13a24fd210b32,0xa2c84fd21c22fd226faa4fd23b4c84e2a4c8c82fd24a242c82c82a24c8c84c8e14c8faf4c8fd24c2b12e012f73212b22b42822b212fc922f5412b2202fd2152d,0xa2682e1112fd23242fd24d1212fd24e112121b422121e02f59fd14025242a2d52bb2fd250fb032551fd25231552fd2534114251b4152fd25411224a545bbbbd5,0xb153e015f98513528b2b42b4fa38fd20b00fd2160cbcb035b13c011c0fab551122b4fd24a1221fb155fd141fb2f81443323514fd25824fd259135345f7444358,0xfd1f24840040a4037434141c044c0fac214b424fb314e051fd25b412244bbf0544d5f122442442b02e4fd1f320202a22fb412022012f652a2652e242fb51212f,0x82c8221212fb1242e1121fd26052ae02bb232051fd26131052fd26241142112441fd26351225bbbbab0b03e05538fd1f4f7e8a00a0aa03b0b03c0c0c8c8f5954,0x224aa22b321fd26421b322fd265221fd266124f83221b4122fd268221fd269212422bbf0522d5f12242e2f752e0fd1dd2fd1f52020242a2642e242fad42e14e0,0xb0b0fd142ab2f78fd1d6b20b4b40710e017fd21727fb610020017fd26b0aa0ab0b0fd142fd21dfd23641411c8b4c81212152521414e011ae0bbbba42b301041b,0x30204114241b4142fd26c42254a1144bbf0544d5f124e0b44fd1c54b20b440410e014b30a40474e0fd237b4b414b4411414e1b1b1f02e04f51f47fd1c64fd1d7,0xfd1dafd1de40fcdfd1f84f64b104b340404b34f05bb040f05f05b1f2eb14b1f02f024fd21efd2214fd227fd2384fd23c4b14e2f05bb4f05f05fd244b1fd246b1,0xe24b1fd248afaf4abbbbb1b1fd250fb2b14aa4f05bbbbf054ab14b1bbbbf05af12f0540f12f12a04f124f12a4ababaaaf12af12baf12abaaf05f054cde24f3ef,0x96fd1c74f9cfccfd1df40f9efd1f94f57ba04b340404b3baf2fba4cde04fd21ffa74fd228fd2394fd23d4ba4e1fd245bafd247bae24bafaeafd24c4bafb0f81b,0xa4aa44aba4b0b07117e0f1135731771e0b07aa77b0c4474757e01b0b014411575707704105014507b50775b435353535353be3353358358b2353535353355b15,0xb43be35b15358b1b58b5b1b5b1b5b1b5b7355308b235803550305b3305bb3bb503838353535358b28b28b28b7b7afd26dab7fd26e25352be352b4252be252552,0x352b4302b3302035203bb2bb30235232523583835353635322b12252b1282b12b12b1263232323232328a8b46a866afd26fa6fd2704b0b054b3b05b004be454,0x545474b05b045b054b0b0ab0b1b00b0be5b0b5b07b07b0e0b1b0b0b1b0e145b0a4b3b0540b0a4b3b00b055b00b0abbc1b0bbb0a0c27b4574b0b04b0a5b04b0b0,0x4b0a7b0e0ab0b0a0e050e0b30e0b10e0a0e0fd2710e050ef10b5f11b0b0bebe5e10e850e15b0b5b00e6b10efc07115711727b371521577fd272b0b0177133b07,0xaa77b0c44242e055774452270770400467a63b03b077b1f2eb1b0b13b13f02b13e173b1e0373b03a3b03b0b1b13b0b137b07b0e63fd26d3b13fd26f3b1703b17,0xb130b0a30b003b1b0a30b003b13b1373b0373b03a7b0b077b0b0b1b0baab099b7b0b0bab0b0ab009ba90b0a9b7b09b0bab07b0ab1baf2fbab0cd9cd9cdcd9e17,0x9bae0979b09b0cdcd9b0ba97b07b0e29fd26e9ba9fd2709ba709ba7ba90b0a90b009ba9ba979b0977b0b07355b42f552e052552352b232323232325323553838,0x343435362e2b2282f84242fd078263232323232328b2846b2866fd078f8546fb73552c6252be2525520352d4302b3302035203bb2bb302342352535583834343,0x63432e2c5282c5242dd263232323232328d4846dd866ddf0746f1b5535531beb55b5c61e0b2517b0b07b0a5b04b5f10454b5f103435515515b53e188bdb5bdb5,0x35538b2b584bdb54b5bdb5b7fd276fd277b55b124f55323543e05538b2b584fd278b54b5d2b5b722325b535e1fd2795b25b25fb85fd27b5d25f4342fd21a4252,0x255b53388fd27cb5d2b5fd27dfd27e2c6552beb5f102552be2b12b42520fd27ffd2802fd281b202b3fd282020fd283b320d2bb2bbf4302c65b5fd05c252fd284,0x25fd279b55b55b55b55b55b55252e052b2bd2b2b22bdfb92f86bd2bdd22d2bd525252525252b2fd287b2fd288b2d2b2f43f43d2fd289d2f43fd28a355b41551e,0x651415515535535115fd27918b235135434fd28b35351fa61e051151b2141414141e241b51b51b511b2141b21b74fd079f494b7f5a1551be1b1151c6355101b2,0x15101550105b310bb5bbc11bb550c21f3b1e0535153551151b21515151bb13515f291e2f661d71b71bb118b235135535f333bb351b21b21bb1b7b7bbdbbbb7c2,0xfd2188bd8e0fd29188b28b288fd29288b2858d480fd2938fd2948ca8fd07b88b2b288b2e0fd29588b2b2b1b2fd2818b1fd296bdfd297bdcabdfd07bca8588588,0x58b285808b28b28b28b28558b2fd2988b2b28b2fd07b8b2b28b2b2080b2b380b2bb8bbb20cafd07bfd299fd07bcafd29a3553575b1b43be75fd29bfd29c35530,0x85b2f0a35850b445b33055bbc13bb550c24343e05335838343434343375387784774b57b5738383534353587848b28b74b3b34b7b3]) c l7 n7
  have l8_1:=lSF2 rd8_1 1797 rx7 (dH rP 5134 89 [0x4e0b0b0fb8450b2403453004e0b30a4045454454e13434bdb543e05348b284334fd07dfd29d4e0d24b74b0b0545450e4c70e2c70e250e15b0ab00e6a0e2b10e6,0x50e250e2b30ef90fd29e0e944043344bd4b535438b2483344d2f0b44b7f174e074fd27b45fd28b4b24734543454fbe4fd14b45454454e0334fbefd29f4e0b340,0x454f874b37b14b17fd2a145b304b355407fd2a24b37045540b3b3bbc14bbb3b30c2474545fd2a345fd28b45474b344fd14c4454557fd2a47e24774fd14b7fbe7,0x7b25745b35545fbe5fd14b47747fbe7fd14b4b3b3fbefd2a54b3e035535115fd284355fd2a618fd29135135434fd2a335351e2551e141414141e641b51b51b51,0x151151415151511fba141fd07f1b74fd07ffbb4b7f882532355355fd2aa3838353535362e2f1022522b2282fd2ab2f892fd07f26255323232323232852585b2f,0xd2ad2525262628b28b26b2866fd07ffd2aefd07f6f4a35b135535530838035535030530535035538b2e0f6785f103355f42bdf68bdb7bdfd084b738383353353,0x53535358b258b28b28b28b753535353b7fd084f69fd084b7fbc83518b488d4130884848318fd2b581353348484848e111b51e088fd292881b480848f04804848,0x18818b2838538548484848334488b4b2b48b2804fd1fc848fd2b688fd2b7b28b28b2855484848488b5b18b1b58b2b2808b288b2084080480b28b208b2b588b2b,0x584bdb54b5bdb5ca8588588b2848b28b28b2848b28b24fd085f8a4caf8b34544c730044b34e074b5450fd29340440c7044b30a404e0b54b5345fd2ba44358fd2,0xbb483344d2f0b44b7f1745454454344354b54e003044f870404354e0b54b5345fd2bc44358fd2bd48334d24b74e0b0b0b5450fd29440440e044fd14c0a404545,0x44544334b54e02e0112115bdfd2be1b2517b0b076a562212214bdf103435e0b253b53e088bdfd2bf5b5b25b28b2b2bdb2fd2c084bdfd2c14b7bdd2b7fbdf8db5,0x5c624f553235433b558b2b584fd2c4b54b5d2b5b72e0b55255f295b25b15a5fd2a46c3c362252255b53b55388f5bb5fd2c6fd2c7b2c5b211bd1e0b2b213b25b2,0x1b131beb2bdfd2c870070ab20bdbd1b2b21b2b24bdf10343bd5b58b58e0bdfd2c93b23b2b5b54bdfd2ca4b7bdd2b7fd2cbfd2cc2351b5b12b5fd28113524fd1f,0xc32354883b2b53b5b24bdb54b5bdb5b72e01121e0b5b2fd295b5b51b170070ab50221221bcb2f67b5bc8b5b58bdb5bcbcb2fd2cdfd2cefd2cf223254b0a3b054,0x2b32b0b024f660fd2964040040a404343224224f4244b53fd2d0438fd2d1484e1d2f0b44b7f17b54e2f84c5bdbd1b11fd27cbdfb91e0bdbd170073bd5bd10310,0xfd2d2bdfd2d30aa04bdfd21b4bd1fd2abf841bdbdb5b54bdf10343bd5bdf5bbdbdb54b54e03bd3fd2d4bdbd8bdb2bd8bdbdfd2d5b5b5fd2d6fd2d7b7bdd2b723,0x7b5fd2d82b507354334e03fd2d9b538fd2dab58b5bdb5d2b5b72e0b5b0ab0b52f86b5d70fd297b5070070ab5042fd21c42b522b5f68b5fd2bfb5fd2c9b54b5b,0x54fd2dbfd2dc13be44fd2dd14b14354435344f104bd3fd2de438bd484e1d2f0b44b7f174e011bd1e0bd4140040a404bd1f8941bd4e2b54bd4e02e0b0b02550b2,0x50500b35fd2dffd2e06a562252255b24343b5bdb5bdb253434e08b28b233fd2e1fd2e2b7d2d2b744c743344bd4b5458b2483344d2f0b44b7f172e074245f330b,0x24040046a46224224543434e0b2d4b2b0b0fd287b2b20b2b2fd298b2b2007007375b200300b27fd2e30ab20fd21dfd14dfbab2e24343bdbdb5bdb5bd3b23b284,0x84e088fd2e4fd2e5b7d2d2b743504044b303043344bd4b53b2434b28844d2f0b44b7f174e074fd2884b20b24040040a404fd14e4b244b24b2fd2cdbd48484e03,0xf85f073f51fd276b13b1fd27dfd2893f49db30b8fd2993f1cb803b34fd29d0fd29e304fd29fb3fd2a53f0bd2030f0bf0b4fd21e343fd0813fbbfd2ae3f853f49,0xb83f694f8a3434343433fbdfd2c63b8fd2cbfd2ceb84fd2d6fd2db4f0bd2d2f0b3b83b83fd2e1343d23f0bb8fd2e4b84b8d2b8f0bf0bf17f0b90b7f17b709f17,0x49f1794f17b7f17b7f179b7b79bfcab7bff0be09fb7f1b9f3efd277ba9cdfd27efd28a9f5ac290bffd29a9f26bf09b340904b34fd21f949fd0829f88f4a9fb79,0xf5a49fbc4f8b949499f8dfd2c79bffd2ccfd2cfbf4fd2d7fd2dc49bf9bf9fd2e2944fd2e5bf43552f561125255b41352fbf12fd2e7323523231e2551e1414161,0x41e621212121151151415161611fc0141fd151166fd151f9046fd2ea1e1355155b41e25151551652512fd2eb11f3b1151e22121212125512b235135232fd2ec3,0x232151515b2fd2ed1515161611b21b21d6166d6fd2eed66fd2ef1e435112fbf1e0b211fd2f01f91161d61e181e1b21e2fd2f1fd1521e481e03158411b41e0fd2,0xf21410101f041fd2f3fd2f4f9152112435242fd2e73fd2f55fd2f61fd2f7fd2f01e06fd2f8d6dfd6fd2f96f144545e015f911fd15555b5b57571144fd2fa5445,0xcf55fd2fbfd2fc0400405a0fd2fdfd2fef91521123f912fd2ff2535f915fd3001fd301f911e06d6d664545e1fd2f1f911155b5b5b0beb01144fd30254450055,0xfd303fd3040400405a0fd305fd306251351e3551e15151515125fc125518fd30825125525fd309252511511b11e121212121151151515151511fd30a1fd30b1f,0xd08e1b7b7fd08efd30cfd08eb7fd30d121e3f931e15121e1f931e1b11e222121fc1115211f9311511be11be11b11e0fd30e171b016161e0c91e0fd30f1fd3101,0xfd31116161fd31262215125fd313221122c621521be22b41fd314212fd3152fd316262652212fd2eb52e05112e0c62e1b428fd3172e01251525262622b1b422f,0xd318fd3192fd31a2a26262fd31b62f561fd31c1b5fd31dfd31e2552f561b112b4f93b41fd31ffd3202fd32112fd322fd3232fd324fd32526261e2f29fd2eb1e1,0xb51b5161b511fd3261b111b1fd3271fd0921e0fd09221fd3282fd329121211fd32a11fd32b1fd32c1fd32d161611fd32e1fd32f1f2d166f2dfd330f2d6fd3311,0xe421e1f3b1e025112f561e0b11e121212121e12fd32611511be1121221e05211fd3321e0fd3331fd3341fd3351fd0941fd0931fd336fd3371e52f93112511c61,0xe221212121e021e42fd3271e05115121221e05211b11e0fd338171b01b01a1fd339fd33a1b21ef30fd33bc51e03151121fd33cfd33dfd33e11b11e0fd33f1e0f,0xd34011511b1115710101a1e0fd3411fd342161d61fd343fd3441e425112fd3211e0f4e11511be11b11121212121121ee221e021fd345fd346211b11e0fd34717,0x10101a11fd348fd349fd34a21fd34b142e0f662e252e0fd3222e0b321521be22a1fd34c21e022d6df226f142e31fd34d212e0fd34e4220b422fd34ffd3502420,0x202a2fd351fd3521e0fd2ab1eafd317fd32811fd1571e1b11e0fd34d1e1c51e0fd353fd3543151121fd3551101e0fd356117fd35711001e0fd35811011011501,0xa1e2c91e1fd35921fd35afd35b61d61211fd35c2e2fd35d2e0522021521022fd35e1fd35f21e02d6262beb52e0d72e2fd32922f112e1afd33b2211fcf2e0fd36,0xfd361220022fd362fd3632720202a2fd364fd3651e52fd366113511b111511511fd3671e2211d6df116f141f891ecfcf41e04411b11e0fd368114b3110a101a,0x1e0fd369fd36a82212b28282b21212521212e21212e012851e08282626228b2228fd36b2e0b212522d4120fd36c20262623282826262fd36d61e2b2b21e18fd3,0x6eb212fbf1b2fd2fa1fd302161f8f1e0b111b11e12fd36f12fd3211212121211c9011fd370102c9b2b412fbf10fd37110fd372016016108551c91c91f8f168fd,0x373282fd37462626f8ffd375f8f6fd3763511353515155fd377fd37835585c935535fd37935351e25515115151515151e0511b11c911fd3451fd34e1fd3601b7,0x1fd0971150b4115105105015015101c91c91fd0971b7b7fd097fd37afd097b7fd37b434335335335583834343434335e1fd37c5fd37d353358fd33dfd34684fd,0x353fd3614b7fd0a2fd0a2b735538fd37e35845fd37f35535585385343050353538fd380848fd0a28b74fd0a2fd3814b7fd38252e05252fd383121252e41212e0,0x5252e1fd37f20022fd384fd38522b3fd38622002e0fd3871202201256262121fd38832fd38966262e015125fd38a2112e2b321021522c71fd38b2123226df226,0xf1442252fd2ec52e85252245225626220d822fd38cfd38d224b3220fd38e26262fd38f62fd2e74fd39024fd391fd3922fd3222e0fd3932fd2e72022fd394fd2f,0xfc72fd395fd3962fd374f1e45526fd39726fd39825425f33fd2ec45454e165462e2fd33e2f1e2fd354242fd0a426f1efd3992fd39af4424f4520fd39dfd39e02,0x62624fd39ff1e46fd0a4f1e66fd0a4fd3a046fd3a11e135525151e25e015161512512fd32a1e3fd33215151b12121212112c935125535232fd39932321c95fd3,0xa21c91c91c9165fd3a310501560156fd0a5106fd0a5fd3a4fd0a56fd3a51e13512151e25e015161512121e3c6151be1b1212121211231255323232321c95fd3a,0x21c91c91c9165b3105015601bb6bb106fd0a7fd3a6fd0a76fd3a71e635112fbf1e0011fd3a81fd3a9161d61181e1b21eb81121fd37031518fd39a11c9115115f,0xd3aa1fd3ab1d31cc11fd3ac1fd3ad1cc16fd3aefd3af1e53512fd3b011c95b4fd3b11fd3b2161cc1e23552515155fd2ed515161512512fd32b11fd33315151fd,0x3382121212125535232f4432325fd3b3155fd3b4156d3156cc156ccfd3b5cc6fd3b61b41515101f4e1b11b11fd136851c98d410155fd3b7b310fd3b801b3d301,0xbbccbb101e18b2181b21c9151fd2f215fd2fb1fd3031d31cc181fd31811c91fd33f1fd3471c9fd34f1fd3621d31cc1158fd36b851c98fd3848fd38c8cc8d31c9,0xc9fd3b91c9c9fd3ba1d3cccc1ccd3e0ccfd3bbccd3fd3bcfd2f255c9fd3bdfd3befd3bffd3c05fd3c1fd3c25fd3c3fd3c4fd3c5fd3c6d3ccccd3fd2205f4b55f,0xd2ad5e0fd2edfd2fc5fd3045d35cc55fd30efd3195fd350fd356fd363fd368d3ccccd35fd3855fd38d5cc5d3d3ccfd3c7ccd3fd3c84545515155115fd32c2121,0xfd334757113452324fd2e744fd37154224f45fd3c9501fd3cafd3a81e06fd3cbd6dfd6fd3cc6f1457fd3a355fd3aafd3b37155fd3c9145fd1595f5c5fd3cdf5c,0xfd3cef5cfd3cf474545454b34540454547445445454557fd31a74b37b17f114b17e147fd35774b3fd1597f5c745b3fd387504b37fd36c574b3fd38654b35f5c5,0xfd159407fd3d04b37045540b3b3bbc14bbb3b30c247747f5c7fd1594b3b3f5cfd3d14b3e01e13121e2010115061012121e221211a10101b12121120301302320,0x25032321010100b41010100fd3d210160e060e06060106010511521123fd3d32fd2ff2535fd3c95b31fd3d4fd3a91e06d6d665e3115fd32dfd335b05b01155fd,0x3725522fd39dfd39e50055fd3abfd3b40fd3c910015505a0fd3d5fd0aafd3d6fd0aafd3d70e050e0b30e0b10e0a0e1c7c70e150ef10ab0b05e20e650e15b0ab0,0xe6a0edfd38e0eefd3d80e1fbab2fc0b2e0fd3d91f911fd30afd32efd142b0fd142b0112121d4fc0c9c9fd380fd39f3fd3da5232fd3dbfd3dcc900c9fd3acc9f,0xd3b907007fd3dd7fd3de100fd3a9001750aa01c91fd3dfc9fd3df11fd3e0fd3e16d6d66fd2f011fd3e22112435242fd37434fd3a8b30104150fd3e30fd3dfc91,0x16fd3e4d6dfd6fd3e56f144b24b2e0fd30bfd32ffd15a7fd14e7c9fd3481144c9c944c900c9fd3adc9fd3ba040040aa01fd3df1c9fd3e6fd3e7fd2213f0233fb,0xbfd2ae3f903fd2ee3dbfd2eed03fd2f33fd2fd3fd3053dfdf3d63df3fd30cfd312fd31bfd3303fd336f2e3b13f02fd339b1d0fd343fd349d0fd351fd35afd364,0xfd369dfd6d6df3f07f903fd36dfd3753fd37ad03fd381fd3893fd38ffd3a03dfd63dfdfd0fd3a40f033fd3a6fd3aefd3b5fd3bbfd3c730fd3cdfd3ceb3fd3d13,0xfd3d5fd3d60fd3d83b3dfdf30d603dfd0fd3e0d0fd3e6d0d6d6dfdff14df696b76f146f1466f1466f14606f14606f146f146f00dfe0fa79cd99f88f4a6fd2ea,0x9fd2ef9c2fd2eff009fd2f49fd2fe9fd30699fd30d66fd3319fd337f2f6ba6cdfd33abaf00fd344fd34af00fd352fd35bfd365fd36a6f1bfd2ea96fd3769fd37,0xb69fd382696fd3a1f00fd3a50d96fd3a7fd3affd3b6fd3bcfd3c860fd3cfb360fd3d706b3f00fd3e1f00fd3e7]) c l7 n7
  have l8_2:=lSF2 rd8_2 1797 rx7 (dH rP 5242 7 [0x355355b13be5c6355308b235803540304b3305bb3bb504f10343535535358358b234343434335538b2b584bdb54b5bdb5b73838353435358b2848b28b74d2f0b,0x4b7f1722be24fd3e82e1f322fd3e9282424262624f552252e0522f56252524242626224242462535352be2535523525235583835353535325c625252be25208f,0xd3ea25802550205b3205bb2bb502252522c5282c52c52c52b73232323232328fd3eb8fd3ec8fd0ab8b7b7fd0abfd3edfd0abb7fd3ee1e135525151551e151516,0x1512512fc111c6151be1b11e12121212125512c935135232fd37f3232150b41515c9fd3a2105b3105015601bb6bb101c91c91d6166d6dfd66f14535335353355,0x853853353535305353535335538d4c5c5fd3ef85fd3f035355b1fd3f1c5fd3f2c5b7c5fd0acb738538530353535353535358d458d48d48fd0ac8b75b33050355,0x3bb5bb30b7fd0acfd3f3fd0acb7fd3f422028b22e3fd3f5232828262628b22e3fbf2285285282826262282e0468b2b22f542b12be2fd3f62fd3f7c98552b380,0x208b3206bb2bb6028428b22fbf28fd3f8b28e1484868462e2c5282c5242c526852852828262628d4846fd0af866fd0affd3f946fd3fa22024fd3fb2e3fd3fc2f,0xd3fd2823226f07226f1b242e3fd2e72527245224526262242464b3f872b32b12be2fd3fe2b3fd387207fd3ff2b370455206b3bbc12bb6b30c2274242fd2e725f,0xd40045474e165462e27272724272672524252626247746fd15d766b3b346b343b03e283830530033530303503033b05380080e2a30300b10e138383003053530,0x303530308080803030808080e930e03022b324fd4012e3fd4022fd40328232626242e4520220024526262242464343e053353530353583834534534343375335,0x7b15b47fd4045fd4053587784774b77fd15e73535303538383553453535308fd406358045b33055bbc13bb550c287848fd15e8b74b3b34b7b3355fd2a63554f9,0xa11351358fd3f814fd400343543431551e65141551551fd2231e051151fd40714154fd40814154dd1e241b51b51b511fd409141dd1b74ddfd40a4b7fd40b355f,0xd2aa2f9b2e052552352b23232323232532355383835353553652522fd40c22b2282fd40d2fd40e2dd2632b235232fd40f35232dd3528b28b26b2866ddfd410dd,0x6fd41182d4135835120882842312fd3f52135334848684688b241181e0385831548080848848118fd40783388448334424b33452003454e07454505404305034,0x50540442b542342fd3fc24358fd412483364ddf07446f1b4e05344345b54e002043503042b3442b542342fd40224358fd41348336dd464e0b0b05450540430e0,0x34505404e05fd408544334b54e025221512251122c621521be22515212b0272626211242c6223252e48c52e1528d422c5fd414242fd41526262fd416622c6225,0x22be22be252e052e0522fc12525252526262235224fd3e82e2fd417282fd4182426262252fd40c2e28fd4192fd41a6b2b2c511c51e0c5c512c5c631521be3c55,0x70070aa0b211b243432828e0c5fd41b3232e04c5fd41c46dddd6fd41dfd41e22f5412522512b123242e4c52c5242dd262b521121e02c5fd3ef221b120272a202,0x112bcbc2e08c52e0c5fd41ffd420fd4212422b322522a2252e4fd3f12020242a202342e042e5fd422282422ddf07226f1b242244f84bd4c5fca141b1c51e0c5c,0x5170072c5c63102103c550aa044f8411fd40db5b54343c5fd419c5c52424e03232c5c58c5d4c58c5c5fd42322fd424fd4256dddd622022522022fd42623242e4,0xfd427282c52dd262b522fcb2e0be2e1fd3f22020272a202422b52e0fd41b2e14fd428fd42921be34524c63154e011c51e0c54140040a4043344c532238c54822,0x64ddf07446f1b411fd40e442424c54e0282e3c92285228522022522d4225282826262282b282b2223252e482e28623282826262fd42a6252e45202200225522b,0x322022022526262252fd40f42fd401223252e25242e1822fd42b32fd42c66262e0b3225220225242e3fd37f25202205224526262235224fd3fb2e4fd42d28232,0x26f07226f1b2242e1446b2b2fd1d6b0b0fd3ebfc0c90d4d40700727fd42e3002003750aa0b2fc0fd409b24343c5c52c52c532328484e088fd42ffd4306dddd64,0x2b303043502043342c54232234d48864ddf07446f1b4e074fd3ec4c90d44040040a404e0b2d4fd41fc548484e03f85f0b4fd1d73b14b13fd3ed3f90df403fd3f,0x34fd3f9304b330403b34f0730403f0743433f853f903fd40afd410434343434f07343f073fd416fd41a3fd0adfd41dfd420fd0ad4fd424fd4284f07ddddf073f,0xd42a3fd0ad3fd42c343dd3f074fd42ffd0ad4fd0adddddf07f07f1bf07606f1b606f1b69646f1b6f1b6e2f1b6fd0aef07e09fb7f176f9c9ba6cd9fd3ee6fd2ea,0xf14609fd3f46fd3fa906b390609b349499fb76fd2ea9fd40bfd411494949499669fd0aefd41efd421fd0ae4fd425fd4294969696964fd430fd0ae41e1be1151e,0xc6151e2b01711aa11b0c41e1511f3b1e151e051e2351e2fd431135115f291e0b21e0fd4321fd4331fd4341b71bb1e05fd435fd436fd43711b11e1be1e05151e,0x2fd4381fd43911fd0b1fd43a11fd0b2fd43b11f3b1e051e135115f291e2fd43c1d71b71bb1e251e021e0351e2fd43d115fd43efd43ffd4401e18181e05115101,0x51b415fd4411fd4421ca1fd0b3181b21e3b21b11f4e1b1fd4431fd4441ca1fd0b31158851158b285108b28b28b28b21551b21b21b21b21b2b2010b2b310b2bb1,0xbbb20cafd0b3fd445fd0b3cafd4465e0b0b0fd438550b250155100fd4475fd447b305aa5500fd22a5e3b21151515fd44811fd4491d71b253553fd44a35e035fd,0x44af331e0b21b211fd44bfd44cb7fd44dbbdbbbfd44eb7c2ab0b05e20e850b30e250e15b0ab00e6a0a0e2b10e850e450c70e2b30ef31c10e2c2105101b1101a3,0x510101010e110e1c110e1c21e13131e00101010101013151e201010101180301300300303010101010e45e0fd4470577fd439447b257145fd44715e1fc2fd44,0xf55f34fd4505151fd22b545455b211fd43c11fd451435545f3331b2b21e0b7fd452bbdbbbfd453b7c25fd45411b253453411fd455fd4564b3454045474545454,0x54744544545454b37b14b17f1145b304b355407fd4574b37045540b3b3bbc14bbf34b30c257fd4587e247fd45974b3f347fc277b25745b35545fc25f344b277b,0x247fc27f344b3b34f34b3155151a151fd43a355151b2151b2155a155fd44f55c2c21fd22c1e0535153551151b21515151bb13515fd45a1e2fd45b1fd45c1b71b,0xb118b235135535fd45d3bb351b21b21bb1b7b7bbdbbbb7fd45e15e1c2c1151c4151fd43b355101b215101550105fd45051511fd22d1e0535153551151b215151,0xb711c235531b2b71b7c2fd45fb7c2c23515fd4601e2fd4611fd462118b235135535fd4631b21b211b11513551015115010151155b415010510551550f303515f,0xd46411b211fd46511f3b1151fd4661fd4671b71fd0ba118b23513515135535535fd46835351b251b21b21b21b751515151b7fd0bafd469fd0bab7fd46a11c91e,0x435118fd3f81e0fd46b1f011b71bb1e581151e051101411f04f08110f0c1e28b2118fd4071e05115fd46c1fd46d1ca1fd0bc1e231584fd46efd46f1c9b21fa21,0xe0fd4708b21b28fd471b21155fd4721fd4731ca1fd0bc1e0b11b118b2b2150115101b2010b210b2b21b2b20f0c8b21b2fd4741e2fd4751fd4761ca1fd0bc1158,0xb285b2fd47718b2b28b2fd4788b28b21b21b21b21b2cafd0bcfd479fd0bccafd47a5fd47bfd3005e077b5440fd44150400405af23550f0ef015fa511fd47c435,0x545fd40031fd47dfd46b1e0b7fd47ebbdbbbfd47fb7c2fd224545455fd46c15f0115fd1625b511fd480544fd481fd482f015fd2f6f015f0111fd4833f015fd48,0x455351fd485f011e0b7bbbbb755beb0b0b5440fd44250400405aa5500fd22554545fd4085fd46df011155b511fd486544fd487fd4881551355b41535115b1151,0x51e2515155155351535511fa81e051151b215151515155f2918b235135535fd48935351e1b51b51b51b511b21b21b21b7b7fd0c5fd48afd0c5b7fd48b1e4511c,0x61e2b01711aa116c41e2211f3b1e151e031e4fd48c51f29115fd48d11b21e0fd48e1fd48f1fd4901b71bb1fd491fd492fd4935fd2be25f9b12155331e0b2b21f,0xd494fd495d7fd496b7bbbbb72e0b1525e0b25b15a5fd45865c3dcc356f0f22512fd2eb52fd40c5b253511388fd497fd4981b2515fd4995fd49a5c3c3f09fd49b,0xfd49cfd49dfd49efd49fb5fd4a0f9a11fd05cb5fd4a15e01fd4a2fd4a3b5fd4a41b5fd4a5fd4a6b5fd4a7fd4a8b5c3c3f091fd2ebfc111b11b11e3fd4481fd45,0x41c3fd45a1f09fd4601fa91e0fd05c11fd4641fd4741b51b51b51c311b21e0b2b51fd4a9b5fd4aa1b51c311fd4ab1fd4ac1c31f09f09c3fd4adc3f09fd4ae1e4,0xb21e3511b111511fd4af101711aa110c41e2b21e1f3b1e151e6fd4b01131511b21fd4b1b2fd4b211fd4b31fd4b41b71bb1fd4b5fd4b611be11b111f4e11511fa,0x21e051e13511b2fd4a41e0fd4b71d71b71bb1e5b511b11e0f5f1101711af2c110f3c1e2211fd4651e6fd4b811bc1fd4b9b2fd4ba1fd4bbfd4bcfd4bd2212befd,0x4beb0a1b05fd43c2b32b0b02440fd443fd168040040fd45bae0fd4610c4fa51fd4bf1224242fd466fd475d7d7435fd4c04fd494fd4a531fd4c1fd4b71e0b7fd4,0xc2bbdbbbfd4c3b7c2b5b51fd4c4d71fd4c5fd4c644fd4c7fd4c81e2b11e0fd1571bd1e300117fd45911511011011fd4c911aa110011f801e2fd40d1e3f3b1e15,0x1e0fd497fd4a91e0fd4c41e3fd4cafd4cb31511fd4cc1fd4cd1e1b21e1fd4ced71fd4cffd4d0b71bb12107fd4d1fd4d22d70715f0111fd4d3d7f663d7fd4d4fd,0x4d5d7d7351fd4d6d71e0b7bbbbb72e0fd431b0ab0fd43d2f11b5b50fd444fd169070070fd45cae0fd46200fd2262faafd0c62b52b52fd467fd476b5fd48cb5fd,0x498fd4aafd4b0fd4b8d711d7fd4d7fd4d8fd4d9fd4dafd4dbfd4dc11511fd4dd11b11151e051e0f3b1e1fd4defd4df11351e2f6611bbdb11b7c21e441e30a114,0xb311aa110c41e2fd40e1e6d7114411fd4e0fd4e11b2c911b11b11101e008b2b21b2010b210b2b21b2b20f241fd2321e0fd16b11b21b218b21b28fd3f8b21fd48,0x1fd4861ca1fd0c31e28b21b2fd4a41fd4c51fd4d71ca1fd0c318551b21b21b21b28b2b28b2fd4e28b28b2cafd0c3fd4e3fd0c3cafd4e41355b4351035151355,0x3515155fd4e5fd4e685b235535fd4e7353515511b11511015115015010510551550f3d1fab1e05151515b2fd4771515151511b211fd4b91fd4c61fd4d81b71fd,0xcc11b21b21b21b7b7fd0ccfd4e8fd0ccb7fd4e935535353355c730353838355030453553554fac34353535355fd4ea38358b234343434335e1fd4eb5fd4ec38,0xb2b284fd4cafd4d94b7fd0d4fd0d4b738b235845f333553558b2848b28b74fd0d4fd4ed4b7fd4ee2e0b0b02550b250500b35fd4efc765aa5560225252fd40f5b,0x251515fd499fd4f01d71b25353fd4f15fd4f1f331b21b233fd4f2fd4f3b7bbbbb7fd4f45fd2e05115fd49411fd4f5fd4f151b2b2133b7fd4f6bbdbbbfd4f7b7c,0x22e0772440b250400465af1f556f4c22452fd2ec425b25fd48dfd49a55b25b2345fd4f1355f225f2afd4f8fd4f9fd4fafd4fbfd4fc4fd4004e0fd4fd4fd4a5fd,0x4fe4fd4fffd5004fd501fd5024fd4e2b24554f22fd5034f2afd5045fd2ecfd37f5fd4355fd43e5b25b24fd44a05045f22fd45d5f2afd4634fad545fd16d45fd4,0x684fd47854e2545b2fd4b2fd4bab24fd4cbfd4da4f2af22f22f2a4fd505b24b2f22b2f2a4f22fd5064f2afd507b2c9b2b0b0fd142b2b20b2b207007175b20010,0xb27fd5080b2aab2b200fd236fd16eb2b2fd409b2e0fd5091f011b2fd4ab11fd50a1d71b2e0fd5053b25b23b2fd50bfd50c1b21fd50db2fd50d11fd50efd50fb,129743799]) c l7 n7
  have l8_3:=lSF2 rd8_3 1797 rx7 (dH rP 5203 29 [0x4150b204b2b3010fd46b11fd510fd4b711fd511435b24b2fd4e23fd50db211b7fd512bbdbbbfd513b7c2b2c9b277fd15a440b2b2040040b2af06b2b200fd237f,0xd16f4b24b2e1fd4acb2fd4bb11b2b2441fd50d1b2fd514fd5153fd2eedf3f02fd436b13b1fd43ff2e3f49f0b30b8fd4453f1cb803b3fd44b030fd455b33dbbbd,0xb0c130dbfd516dbfd517fd227fd2383fd0763fd0763f493fd2ee3fd40afd410b83fd469fd46efd4793fd4813fd4873db3bb33fd48afd491fd49bfd4ad3b8fd4b,0x5fd4bcb8fd4c7fd4cffd4dbfd4e0dbbbbbdb3b8fd4e33fd4e8b83fd4edfd4f23fd4f8fd5063dbbb3dbdbb8fd50eb8fd514b8bbb8dbc2e090b7c2fd518fd519b7,0xc2c29c2b79c29b7c2b7c2b7c29b7c2b79c2bfcab7bfc2c2db9fd2eff149cdfd437ba9bafd440f2f9f5af1790bffd4469f26bf09b3fd44c090fd456b3fd228fd,0x2399fd0779fd0779f5a9fd2ef9fd40bfd411bf9fd46afd46ffd47a9fd4829fd48899fd48bfd492fd49cfd4ae9bffd4b6fd4bdbffd4c8fd4d0fd4dcfd4e19bffd,0x4e49fd4e9bf9fd4eefd4f39fd4f9fd507bffd50fbffd5151b451f411e0fd51a31811b45b441414141e051b413513151554154fd51b14fd17014153151e241b51,0xb51b5135115335343535415151514fd171fd51c4b7fd51d0e0fd20a11fd51e35531cfcf10e0110fd51fc1e0fd5200f3077554040e0100100b5e0757115e14e00,0x405a0fd521fd52231511011fd5231e20101e0011b101011831311330303511033030105101010011010101005010010150b41101001010e8101005011fd5243,0x5fd5250035100105cf110e1fd23a5f375e20040fd51b0e110010e3b5b5b0beb0115e1040e9b10e75fd5260e5cf0e65defd52750e1fd5280fd52955de0e2de0e,0x55e10e7fd51b0ef6055151fd52a5fd52b331e0b4b4125c651521befd52c5fd52dfd52e00fd52f0c1c105b15115fd4645b15e2fd527fd17253113b58f31b5825c,0x652b15b4b4fd5305252b55fd5315a56c3c36fd532fd5331f411b111b1b41b4b4bc1b511f411b111b1b4b4b51b51b51b51e0b11b11bcf671bc1fd4651b1b1b51f,0xd523b5fd5281b5f5d1b51f5dbc1b511fd5341b111b1b4b51b4b5fd5351b51b51bcfd53611f5fbcbcfd537bcfd538bcfd0e0bcf5dfd539fd53a1fd53b1fd174f5,0xd1fd0e01f5dfd0e0fd53cfd0e0f5dfd53d1e0511b11e051151e5fd529fd0e21e03151e0b41e0f411e0b1fd53e10101c11151e1fd53411511be11fd53f1fd0e15,0x11211fd5401fd5411fd0e21fd0e11fd542fd543fd20a1f395fd544f39fd545177f42fd4664040e63fd546fd52e31b4b412fd53eb3b01521beb0fd547a110fd54,0x8c1e0fd5490f30b5b52b02b01001fd54a2fd16824e00040aa0fd54bfd54c001510fd54dfd54e0b43fd54f03100120e0152100fd550fd551110e1fd23b7f377f3,0x7f68fd46700b50e4b4fd53000b50fd5352fd53ff11b02b0b4a0110fd5522fd16920b50e753533535353033533585385353535353355b15c63535538b2e0fd536,0x8fd54abdfd552bdb7bdfd0e3b7355308b235803550305b3305bb3bb5038b2358353535358b28b28b28b7b7fd0e3fd553fd0e3b7fd55425355b4203552c6252b1,0x2525520352d4302b3302035203bb2bb302352352523558383535363532e2c5282c52c52c52632d4352323232328d48d46fd0e4866fd0e4fd555fd0e46fd5565f,0x39550050e250fd557101050e0fd5372b02b0fd55810100525230305005101050fd5590e250fd55a1200201056006330e355151fd55b5fd55cfd52e11fd55d001,0xd8d8125b3515215fd55e5fd55f330fd560c1e0fd5610f30775e1fd4684040e4d8fd5382727525230304454b3050fd562465a6fd563fd5647755404051550e010,0x1050100cffd539fd53e1fd5651fd540757113535e41cf1cf44cfcf0e0110fd566c1e0fd5670f30105014505fc30fd568fc3fd569fc3fd56a4745454505404b3,0x45b3b40e24050e045054057fd53170cf77fd53a04b37b17f114b140ce04b307fc300cf5045b3fd56b554b340fd55904b30fc350e07cf004b300cf00b30e14550,0xb3b3bbc14bb0b30c200b3fc3fd56c0b30b31e13131e2010115001013151e201011a10101b101011831303035101035303010101001010e910e010e110105011,0xfd56d3503100105b3110e15de550050e010e010e0fd53bfd541b05b0115e105050e01001050e3fd56e0e250e0b30e0b10e0a0e0fd56f0e050ef10ab0b05e20e6,0x50e15b0ab00e6a0eafd5620ef00fd5700e1fd23c3b1e033f693e0fd4690f030f03fd51c30300fd52130e03c1c1303c13b1fd53230f03b1b1fd53c0fd542f2e3b,0x13f02b1b1fd54b00b1c100b13f03303fd5533fd3a63f1c3fd555303fd563303c1f03f03fd51c0e5fd568fd569b3fd56c300fd56e0fd5703b3c1c130e03c10d9c,0x100990b70ba0f309b70900f3000d9009f3090b7f300c1c1fd23d9bae099fbc9e0fd46a0d90d9fd51d90900fd52290e099bafd53390d9babafd53d0fd543f2f9b,0xa9cdbabafd54c00ba9d9909fd5549fd3a79f269fd556909fd564d9d9fd51d0e1fd56ab390e09b311be11b1118141e0f7b41010141e2b41e0fce4121e0f414141,0x4141e041e3441141fd571441e1b111fce1e0b48121e0fd51ab51b51b51b51e1b111b41e2b481e3b5b51e18181e30fd572114fd57311f04f08110f0c18114118f,0xd574fd5751015b11b4e01be1fd1361b11b4b118fd2b6121fd47011fd51a11b4b51b51b51b511fceb4152fd5761fd57725101b41be101b3fd578fd5790f1d10fd,0x57afd57bb3fd57c10f04fd57dbbc11bbf35fd57e0c221b42fd57f1e0b41b412fd580121b421211b428fd5811828282821b41b41f041f35f35f04fd582f04f35f,0xd58388d488d4881b418b5fd5841188fd29280848f048088484818fd0e981353348484848848118b28338844833441e48fd0e912fd3f71e0511fd5851fd586161,0xf6d1e18fd2b71e1b41e1b21e2fd587fd1761e481e081fd588841151e0fd2f21410101f041fd589fd58a1e18fd2b5b212fd3f51b21b4c9b4151015b21e1fd58b1,0xfd58c161f6d12fd58d12fd58e11fd58f1b11fd5771b11e1212121212d4fd3f7152c985c918fd590282fd5916262150151fd3c1c9fd3a210fd592b310fd59301b,0x3601bb6bb101c91c91c9166f6dfd594f6d6fd59588588b241181188548080848e02842812fd3f718fd5968848486846848118fd4718e2448e0441e5c9135118f,0xd59611fd5971fd5981b71fd0ec1e201e1b218b21e4fd599ca1e581151e05110141f04101131584fd59afd59b1e20151515351351e251515151151b11fd59c153,0x515fd59d1e2fd59e1fd59f1b71fd0ec1355101b215101550105b3105bb1bb5018b235135535fd5a035351b21b21b21b7b7fd0ecfd5a1fd0ecb7fd5a20e3411b5,0x8fd5a3484cffd5a41104f04f08440f0c00474b54fd5854fd5974cf10fd5a5014b30fd0bb40744fd4720440e211cffd5a6440e04b37b14be7fd5a745b3fd5a84b,0x3b357b3cf4b3b300b3b3bbc14bb0b30c2474b54fd2f04fd46b0cf4040e140fd0bb40b57b57077040ce04b307b500cfcf040040fd0bbfd0bb0e8b300b31e38181,0xe10fd5a51001e0b30101e081e5001e00110101e3881181e3010e0101e28181e20c710011b4101015010181a1e201011a10101b10101188180808510108fd5a98,0x80100100101010101010e910e01004b304cf001b410b5fd5aa80fd5abfd5ac008fd5ad00fd5ae110e34b0b0b54fd5864fd59840010010fd0ed0e1b544fd4730,0x40e3110fd5af001e38181e2014b3110fd0ed0141e081e5011b41e10fd5b001e1b411fd5b11181881e5411f04f08110f0c441e18181e301001b4b3b4154b3100f,0xd0ed01014181fd5b21e3b31b1b3b41fd5b3b3fd5b41b1410101f0611881158fd5b5851b380848f0680101c7101510f6010b310104b3b310b3b3bbc11bb0b30c2,0xb300b344b314b40e010e1474b54fd58b4545410c7014b30a40e1411b58fd5b64814cffd5a4441b41104f04f08440f0c744fd46c04401001001155441e33181,0xe00101e0f600101e28181e151e001001e00101e3381181e1010e0101e28181150e010101f600010181fd5b71e20101e0011b1010110885180808b21108808010,0x101011011010e91010e21b401004b304011b580fd5b8fd5b9008fd5ba100fd5ae001b4110e34b0b0b54fd58c4540010e010fd0ed0e14b54b54fd2f14fd46d040,0xfd51b0e010010e211050e2b4b40e3b10e7b2fd5bb0ee4b54b54fd5874fd5990fd51b0e4fd5b00e2b5deb5de0e6de0e5fd5bc0ef501101e33181e041010141e00,0x1e0b41e0f4e18181e2411f04f08110f0c1181e500113448e02518fd5bd88fd5be12528b52312fd58d213533b58b58b58b58818f4e88fd5bf18b58118b283388b,0x5b588b51e088180848f0480188133fd5c0fd5c142f541b5fd5c24b5fd5c312fd577b5b528b5b4b582fd57f512fd58e215fd59d55b5ab5fd5b26c3c364b51f4e1,0xb54fd5c4881e0b5b4fd5c5b5b51b440040f04b50b5e011b2fd474b555b1fd5b7b5b5fd1788118e0b4b555fd5c6fd5c70042b31b0a4b0a12b324b0ab042fd5804,0x22fd59e4b440040a40414f4e44fd5c81744fd4750440e48fd5c9481b441e004f04f08440f0c1001b4fd5ca4420e01fd5cb21004fd5cc001f4e104fd5cd048fd5,0xce081001e00e342f7db04b0be2b522fd59fb50e64747b4b5fd4760b50e3b4b50e01100fd5cf0038fd2f25fd3a285358b25fd571fa38b48fd58138fd58858535f,0xd5a68fd5af8b78fd0ee833553535355355355353535355355b4335353355fd4775355fd5bc35fd0bf353535b4535fd5cab4fd5cfb4b7b4fd0eeb735fd5d03553,0x5535fd0bfb7fd0eefd5d1fd0eeb7fd5d288484883518fd5d388fd5d4135388fd5908835334808084884818fd5d588fd5d618e1b283388008818b4b58fd5d7188,0x18818488f04f08880f0c33808844002b0b02522550e240fd5d812002010fd5d96006fd0befd0beb2b2050e140fd5da1010fd5db00b51010050fd5d080804010b,0x40100fd5dc880e338081fd5dd31088fd5de88018108811b588188180808088f7e8b083883e0080808088fd0be8e03388008383858e00e042b314fd5df44fd5e0,0x12b3002742442fd591245fd5a04540046a46441fd5e1144fd5e2411b50014d8fd5e3441b48804f04f08440f0c74e1b2fd4780440e2558080440e04f64b1b14b1,0xfd574fd5824f1cfd589fd5944fd3f9fd59afd5a1f03fd51cc14b30e14b34f080e1f08f084b1b14b1fd0954f8afd2f34fd46efd47900f03fd51c0f03040e144f0,0x800f08f08fd5c0b1fd5c6b10b1b104004f0800b10f03e0fd5d104004f0800f080e6d9f0800f0cf0c004f0c00f0c0040ba0f0c0f0c0f0c0e2f08f030e04f57bab,0xa4cdfd575fd5834f26fd58afd5954fd3fafd59bfd5a2d9fd51dd94b30e14b34baba4bafd0964f8bfd2f44fd46ffd47a00d9fd51d0d9040e14fd5c1bafd5c7ba0,0xbaba040040d9e0fd5d2040040e1b0b047b341be7e0f117fd5e47fd5e51771e0b07aa77b0c44e07051b0b01447b5774114b357b570770410ce014507b507e1b10,0x754e057b570770470ce074b307b507b542b3747be722fd5e67e5afd5e777c4fd5e844b57e1b5774774b37720752be7c72b3b3252fd5e92fd5ea25207fd5eb2fd,0x5ec702be7ce0207f11b3c6207bb2bb702f1177be2b522fd47c7fd51eb577ab57b5ab5c422fd5ed2fd5ee227fd5ef2fd5f072b37ce27ceb3272772fd5f1272a2c,0x42a27e2a7c47afd5f27afd5f3b3f912fd5e4b3245b342b35e1b3fd5f4b3f1a556b3fc4fd5f5b3b36fd5f64e05055b3b35b5e07b57fd5f7b344fd5f8fd5f9440f,0xd5fafd5fb040040aa0b3b325fd17925fd2ba22fd3fc5fd5fcc7252055f1a5fd5b65b35f91565fc462fd5fd22fd5fe22fd5ff2b12fd5ea2b12fd6002f1a2fd601,0x2b32fc4262b3b352fd6025fd60325b3252b36262f1a02fd604fd605fd60620b3b3205025602bb6bb20b3fd607f1ab36fc4f1a66fc4fd608b36fd6095b3fd3870,0x554577b5440fd60a5040040a50b35b3fd5e5b3fd5e6435545b38fd60bb3833b7b3fd0f5fd60cb3b3b7fd60d4435b335b5fd60eb3fd60f544b3b330353535355b,0x1355fd610355308b235803550305b3305bb3bb50535335335383835353535335e0fd61138b2b28b3fd612fd613b3b7fd0f5fd0f5b738b235835535b335358b28,0xb28b28b7b7fd0f5fd614b3b7fd615]) c l7 n7
  have l8_4:=lSF2 rd8_4 1797 rx7 (dH rP 4775 48 [0xe07e2fd5f47fd60b40b347b30e17707fd0c0fd616770fd6174e0500fd618007e6fd61977fd5fa574e20040a7077fd23e77fd17afd2bbfd2f7fd412fd47d0cfe,0xfd5a407cfcf50e170e170fd0c0fd0c00fd61a7fd61b70cf77fd61c07fd61d7b17fd5ec7b170ce07ce07fd0c000cffd61ecf0cf75fd61ffd604fd62057fd6217,0x70fd0c0fd0c007b3b30b30e0b30e17b30e17500fd0c0bb7bb0e1fd62200fd6234aa4b37a4a7fd5e74b3b3fd5f54b3b3fd60c4b37fd6164b37f064b3e1f0ec2,0x474b54fd2f84fd47e4fd51f474fd624a4a4b34a4f0eb57b57e247fd62574b3b57b577fd626fd62774aa4f23aaf2347747a7f234ab34ab3b3f0eb3c10f0e04070,0xb50f0e0f0e0e3b30b30e14b37c44b37fd5e84b3b3fd5f64b3b3fd60d007fd6174b3004b3b3474b54fd2f94fd47f0fd520400fd6280e04b3b57b57077040fd629,0x4b30fd62afd62b040040e3411a35431001e040f01040a0e14b0b0545450e410540e241014004303440041010e7fd62c0e0fd62d0e4411b535431fd618414f01,0x5f010afd62440fd6281e13131e35501413151e4511ce01b511831311335301e201001014b0b074b3450e4500b30f0100a0e05b0ab00ef72b55425b55fd62e45b,0x35252b5b523b52fd5fd25358fd61ab5833b5b5af13b5b5b7f274545e035b535b5770fd62f50450fd630054b30a507557b5b5fd631fd632b0b0271b1172fd5ed7,0x22547b371b141be77fd6331771e067aa776c447fc67457fd6341b0b01757e317ce71b57e10cf7e0fd6350400407a07724b3b5b5fd6362b5fd5eab54b34554557,0x70fd637b504b50fd6380b54b30ab50b5b52b5b5b4b5b52fd5ee5b52fd5fe2b55fd611b5fd61bb5b1556b5c3dcc3b56f0fb5b55ab555775b5fd0dbb5fd639fd63,0xab5b5fd63bfd63c14be27fd63d17524b345747e05077040040a70b0b0211232231771e0b07aa77b0c41b0b017e05117e100771b1177fd5ef7fd6007b2177147b,0x371b141be77fd63e1107aa770c4474510017070e010ce01577fd63f77400407a07724b317b127fd5ec14b147540057b57e0410ce014b307b50e0271b1172fd5f,0x722b2177fd61c771b11107af2c770f3cb571001077010ce017fd6407e10047b3141b177fd6017fd6121001e070fd641070a0e14410e1140057fd6390070b301,0xb3407007500fd6421010e0cf0e1fd6430e2fd6440e0fd6450e47b3ce11b37ce7fd5f77fd60e17ce7ce17fd646ce0afd62570fd6291fd23f11ce1b51b51e4511,0x501b51b51ceb5fd63a1e0ce1ce11b3b301b511cece1ce11ce0aa01ce1e0ce1010010107c607040407070e3ce0e342b3b04b0be2722fd6130e170070a0e1440e0,0x77b50e170e014b3b3c6154b311b35151b31b3ce1b31b31e2ab31ab34aa4b31b317b3ce4b34b317ce4b314ab34b3b31e14141e24141b51b51e2b51b511cece1c4,0xaac41a1c4002b1b128fd5f82fd6022fd60f8b28fd619cffd61ecfcf8b248b2fd5fa2fd60442b3fd6478b2886fd626dae0fd62a6f24fd2fafd4804545800877b5,0x7b57cece5050e45540040aa0fd648fd6493455fd64afd64b35e04b34554557fd64c75b5fd64d005cf450fd64e054b30a50e0fd20bb1b1fd5f13fd5f95fd60355,0x358cfcf8330fd627cbf4fcbfd62b0f3d5e1300377cffd640cece0550e2fd64ffd650002b0b0252250e1505056a0a0060e1540050ab50070050e040edb3fd6510,0x504070b5040e9ab0b0a35538008330a0a0e130030a0e150e0fd6520e17b0b077fd6077b20e17070f60070a0e47400707700770070ee4b37b14b17fd5f24b3b3f,0xd6084b3b3fd614007fd6224b3004b3e1f23fd653474fd17e4fd2fd4fd4810fd521400fd62c0e04b3400f23fd6317fd63b7077040fd64404b3a0070fd648fd64f,0x4b300fd6524f2300f230b300fd0e60e3b3f0eb3f0eb3fd17f0f0e04070a0f0e0f0e0e2f0eb30e04b37ba4cd7fd5f34b3b3fd6094b3b3fd615007fd6234b3004,0xb3b3474fd1804fd2fe4fd4820fd522400fd62d0e04b3fd6327fd63c7077040fd64504b30fd649fd650040040e14114331e0fd654fd6551400424c6510210fd65,0x64fd6570aa0115fd5b75a5e1311388b6b6252b15252b155fd658b55aa6c3c361e331fd6551e00101e0f4e11011011b10101e0fd5231e001e601e2bcb21121011,0xb11e1fd659010e0101e08e0181808e11181fd6551282b13131e0088210810280338e208088b221081028fd65a8080080068064114411a0010013340fd65b040a,0xe1440040e04020243030420e220e5fd65c0060064343353535353353358358b2343030343355b15c63535538b2b2840040aa0300308b235803500304b3305bb,0x3bb003838300304353080808080e0fd65d00fd65e253525352c6252b12520020352fd65a302b3302035203bb2bb3023423252358383430363432e2a2820242a2,0x6323232030232328080608660fd65f06fd6601b41015101f4e101b11085108fd65a1010e110e010e010e0101e18181e051100101010181fd65811011fd659101,0x10101108851808080801001001010e443b03e2030e030fd62c0e0303b30e030303b0a30e2a0e2a30300b10e1303030030fd65c3fd65d30303fd65f3030e6303,0xec30e03009090e390090e69090e049b09e2090e090fd62d0e0909b309b0a90e6a90900ba909090909fd65e90909fd6600e39090e64b37b14be7f1145b3fd387,0x4b355007cf4b30045500ab3bbc14bb0b30c2474545450540050e045054057b57077040ce04b307b500cf5040040a50e8b300b32b3b05b0a2be2fc6b0b0a2b522,0xfd4830fd524b50b500a0ab50200252a2fd6612520b0a2fd662002a0a0c620b0ab120b0abbc12bb0a0c22e20b020020a020b0a2b0a2a002fd6632a20202a20e7a,0xa25a25fd2bc2fd2ff2fd4025fd484fd664f87252b35505fd5b80c700565a62fd6652a2fd6662a2fd6672b12fd6612b12a20202a2a2620e12fd6685fd669205,0xfd66a20e02fd394602a6a20e02fd66bfd66cfd66d205520e02b3602bb6bb20e2600660fd66e06fd66ffd240aafd181fd670fd2fffd671fd4840fd525fd5b90c7,0xf010aa0fd672afd673a0afd6740a00a0aa00fd675fd6760fd66a00fd3940aa0e8fd67700fd678535335353535353535358358b2353030353355b15fd679353,0x55a5fd67a358b2b28a00a0aa0300308b235803500305b33055bbc13bb050c2308b235803500305f21305a350080808080e0fd67b00fd67cfd2415a5e205fd526,0xfd5bafd5bb0c700505a05afd67d50afd67e0a00a0aa00b250500f210afd67f50fd6800e7fd68100fd682fd242aafd182fd2bdfd301fd413fd4850e1fd5ae0e15,0xb30e7fd683afd684a0e1fd6850e1b10fd6620e4de0e8fd66b050efd11e13131e00101050e01015001013151e201011a10101b10101183130303510103530301,0x10101010101010e910e010b55020b55fd6860505252b5b523b52fd66525358fd683b5833b5ab5b7454be5e0b5b53355b5b0b00fd68750450e054fd6880a50b0,0x55b0b5b5aa020b5b5fd6890b50b52fd661b5b52b5b525b52fd6662b55fd67ab5fd684b5b1556c3c3645be455b0b00fd68ab504b50e0b54fd68b0ab50b5b5fd52,0x7b5b555a5b0b05b6b6b5b6fd68cb6b5aa02001b101002fd662072112002fd67420b2fd67e100fd685001b1110e145be4005deb55b00010e010de0e1b50fd5280,0xe01100b00010e010fd68d0e3ce0010100a0e310e11001010e0c60e11fd24311a1b51b51e00101101011500101b51ab5fd68c1e001011a0010110010110e2101e,0x10100101b0aa4ab30fcf11b0a0aa0aa10de0a10e11151511001a1a1e2b0a10a1e14141e0de1de10141b51b51e201b011dede10aa010100cf2b102802fd6682,0x8b2800808002fd66b02008b2886006fd302fd4860045450880dedeb5b0b5b00de0050e550e83005fd68e0e135050b10fd663305fd66900358008330e1455455,0xb0ab05b5fd68f0050e350fd6900e1550050fd5bc0330b0b00fd68d0de050e64070a04fd65b305fd66a00358008330e14e30e03304b04ab54fd691b0040e34004,0xa0e4400fd6920e045042702002fd394205f210e360064e2b0b0b50e340040a0e1440e1400440e6b30e0b10e0a0e1fd66efd6770e1fd67bfd6810ef104b0b0a4,0xfd3054fd4870e8fd0f80e4ab0ab00e6a0e6fd6920efd0b30e0ba0e0a0e1fd66ffd6780e1fd67cfd6820efe04b0b0a4fd3064fd4880e8fd0f90ab0ab00e6a0e9b,0x45b15e2b15b45b3c75af015c45a55b1b45b1b4b1b1b4b1ab1ab1ab1ab15b45b15a5b35a5c4b1ab1b3b1ab1b4aafd693aafd69423523252353520253583835353,0x63532e252b12c6252fd695282fd6962b32fd1032625532fd69735235232b33232302fd69835203520302b3302bb3bb208fd6998b36fd103866fd103fd69ab36f,0xd69b35353035355b1355c6355308b235803550305b3305bb3bb505353e0533583835353535335538b2b28b3fd69cfd69db3b7fd104fd104b738b235835535b33,0x5358b28b28b28b7b7fd104fd69eb3b7fd69f1e18181e0511510101b415710e0101f06181fd6a01e3fd1361b11f4e1b1710101f061158851158fd698851fd6a18,0x878f06801551b3010b310101b300107b310f06bb1bb0e1fd6a200fd6a31e2b11e0f93121511511b111511fd6a41e2711aa116c411fd13f1e151e0b0131e4751,0xe2f601e0fd6a51410101a17721befd6a65fd6a725c65154114331e0fd6a8fd6a9140040aa05525b1b4552c652255fd6a05b15b565c3dcc356f0f115e0a311388,0xfd6aafd6abfd6acfd6ad1e2b11e0fd1831fd6951b21e3511b111511fd6ae1711aa110c41e401e40311fd6af11410101a17711be11b111f4e1151e331fd6a91e0,0x410101a1e3b11e0f4e121b211b11e0fd17411711af2c110f3c1e201e201bc17e01e2b11e0fd1571fd6961fd69c1e20ce11c6110a11001e201e2fd6aa1e001e13,0x11fd6b01e1f601e1fd6b1010e010107fd64101140437031001e00e327b0ab072f11722fd69d0e170070a0e14470e07fd6ab0e0110e0fd6b2008828b1b4882fd1,0x84882fd697288b28e118582fd69812588b28cf68dada886f241181818e001181fd6a913131e008803380848a80fd6b3fd6b40025b0ab052fd18552250e15050f,0xd651650a006050e04101a1010030304010103300fd6b50e3]) c l7 n7
  have l8_5:=lSF2 rd8_5 1797 rx7 (dH rP 5292 24 [0x77b0ab077fd1427fd6997b20e17070cf070a0e170e04101e0710130371010e01100fd6b60e33003b37b3b1fd6933b17b3f2ef2e3b33fd69a3b33fd69e307fd,0x6a23b3004b3e1fd186fd17f4343e203434b3300fd0f80430337fd6ac307704b300fd6b24a0073fd6b33030fd6b534b3303fd18600fd6b600b30e2b3fd186b7fd,0x187b3fd6530994070a9b7090e2fd186b39009cd7b3bafd6949ba7b3f2ff2f9b39fd69b9b39fd69f907fd6a39b3004b3b34949e209494b3900fd0f9097fd6ad90,0x77040049fd6b49090940e13554c6354be353be35535355b480358fd5be304b3304035403bb4bb304c63435353533558358fd5bf34343434335538c5b584c5b54,0xb5c5b5b73838353435358fd6b7848fd1888b74fd188fd6b84b7fd6b9232522b12b2282a2fd6ba2a2b7255223522522b12b22b12a2fd6bb2c32622b42252b2282,0xb42b42b426fd6bcfd6bd23252b45b42b452b2282fd6be2fd6bf2626233232523583835353635325525828b225fd6c025525263232323232328b28b26b2866fd1,0x9fd6c1fd1096fd6c22c6552beb5f102552b1b120b4b42b4b102b3a020fd6c3b3206bb2bb6025b5252fc125f29b55b55b55b556c3c36252b12b152b2b12b1b22,0xb1b42f46b12c326525252526262b1ab1b46c3c366c3dcc36f0fb48b18e0fd30888b28e2b2858fd5be85fd62f8fd6878ca8fd0fa88b1b1b28b18b2b1b1b488b2b,0x1b1b2b480b4b1b4b1cab1b4b1858858858b285808b28b28b28b28558b28b28b28b28b2b2080b2b380b2bb8bbb20cafd0fafd6c4fd0facafd6c52535352be2342,0x32523583834343434325fd6c6fd6c7255208b2258045b32055bbc12bb550c22e27282724272732323232323287848b28b74ab34b7b35e63535afd6c0b0b00b25,0x255200a5ab30a50b055b02e0b12b13e0232b2b28b28b222aafd6c8aab7aab7ab0b05e20e2fd6300e2c70e250e15b0aafd6c0b00e2a0e2a0e2b10e650e250e2b,0x30efb0fd6c90e95335a502b1b1232238b2b2822b7fd6caaf13afd6cbb7f274545e3fd6bb7e0b257245a25e0a5c475572233b2b2fd6ccfd10afd6cdfd10afd6ce,0x4b345454fd6cf4b3704b17fd6d045a04b355407fd6d14b37045540ab3bbc14bbb3b30c2474545fd30945fd48945474b344fd6884454557fd6bb7e24b377f464a,0x7a77b25745a5545a5c447fd6d274b37a7c44ab3fd10afd6d34b3ab3233232235b4223583835353635325525b4fd6d425828b125a255252625b43232323232328,0xb22b1b42a2a262628b28b26b2866afd6d5a6fd6d62b54223b522b522522a22022b32e2b420220a224b32a202e2a2e052a282b122af1322b7f272e2a22a2aa232,0xb522022fd6d02202252e2fd6d72e052b4282b12a2b72b5b522b52b522f462e0b4202200227f462a202e1a2e1ae025522552232e2b220202a22fd6d82a262e652,0x52e1822b232aab72a2232522a2e4b2282322af1322b7f272542252e2b22020242a262e4552fd6d9fd6dab2fd142fd6b7b2fd30ab2b53b53b2ab0b00b2b207b20,0xe0b27fd6d2275b200200b27fd6db0ab20b0b2b2b0b1b12b12b132328b28ab2a88aab7aab7b533b54250b204b2b30202b1b123223ab288b7fd6dcaf13afd6ddb7,0xf274fd15a4b2fd30bb2b2b4770b2b204b20e0b24b30ab207b2b27b2b4b1b18a8b2fd6defd6df3f513f2e3fd6b83f02fd2443b13e0fd30c33fd48ab83fd5c03fd,0x6313a3f133a3fd6bcfd6c1dc3b1b130b8fd6c43f1cb803b3afd6c80fd6c930fd6ccfd6cdb3fd6d33f13a030f13f13b1b1fd6d5fd6bcfd6c13b1b8b1b1b8ab1ab,0x1ab1ab13b83b83a3fd6d93f13a3f13f13b8ab8fd6deb8ab8f13af27f13b799b790b7f27b709f27b7baf27b7af279b7b79bfcab7bfaf13f139f3e9f2f9fd6b99c,0xdfd2459ba9e0fd30d99fd48bbf9fd5c19fd6329a9fd6bdfd6c2f0f9baba90bffd6c59f26bf09b3a090fd6ceb3babafd6d6fd6bdfd6c29babfbababfabaaba9bf,0x9bf9a9fd6dabfabffd6df1551be1b1151b415351be35101b415101550105b31055bbc11bb550c21b4151b115351535151b1151b4155fd634155a155c4155a153,0x515b41e2a1a1b71a118b4351353535351a1b41a1b7b7afd6e0ab7fd6e15b15b45e2b45b15a5fd6e25afd6e35c4fd6e45b4b1b4b45b1e1ab1ab1ab1ab15b4b45b,0x4b15a5fd6e55a5c4b1ab1b4b1ab1b4aafd6e6aafd6e72727252e052aa2b1727b1b0b1b12b02b0fd2bf22fd48caf11af1122beaa7b4b477b0b07b0aab02f46a72,0xb4e0272b02b02a27a2a7ab4fd6e82b0a2b02fcfb02b027b0b07b0a7b0e0ab0b0a71515547fd18934375217b127fd6e917373e08877b0b077fd6ea17712267aa7,0x76c457e02b0b0278b27e0fd6eb8400407a077211fd6ec221b1122fd6ed2e1b321021b122f1d172127226a226c42fd48d42fd18a2252fd6e52e4772e172e0b020,0xd8227fd6ee224b3220fd6ef2626276b4b1b4b1e0b4b1b1b4b4b1b4b1b4b1ab1b4b1ab1b4b1b1f4bfd2c0fd30ffd414fd48efd635aafd6a5c4aac4b4b1b4b1ab1,0xb4afd6e8b1ab1ab1fd6ebaafd6eec4aac4aafd6f0aafd6f14b0b0a4fd3104fd48f4b3b05b0a454b4474b0b04b0a4b0ab0ab0b0ab0b1ab4b00ab057b07b0e0b1a,0xb0ab0b1b0e145b0ab004b37b4b474b0ab04b3b0aab040b0a4b3b00b0b1b1b00b0abbc1b0bbb0a0c24b0b04b0a7b0e0aafd6f2b0ab0a0e050e0c70e0b10e0a0e0,0xf1d0e050ef10ab0b0afd2c1fd311fd415fd4900e9ab0ab00e6b10ecfd6ef0edfd6f30e1b1b0b0b1fbdfd312fd416fd491b1f2eb1f2eb0b1b0b1b1fd6e0b1fd6e,0x67b1b177b0b07ab0b0ab1b1fd6d5b1b1b0b1b0b1b17b1b07b0b1b0b0b1b0ab0e2b1dcb17b1e177b0b07ab0b0a7b10f03b0b17b1b1fd6f0b00b0b1afd6f2b00b0,0xb10fd6f3b0b1b0ab00b00b0b17b0b077b0b0b1b0baa6a6a6b06b06e206ba606a6ba67b0ab1bab0b0cdf8d66fd492baf2fbaf2f6ba6cdbafd6e1bafd6e77baba7,0x7b0b07babafd6d66bab0bab0baba7bab07b0bab0b0bab0ab06f0fba76bae0676b067ba0d96ba7babafd6f160b0a60b006ba7b0b0722be2b522522f612fd6f42b,0x12a2fd6f5262625c6224fd1cc2e2fd6f62c52fd6f724262622b52fd4a02e2fd111fd6f82fd6f9625c621be5b55f10331e0fd6fab51b5fd6fbb5fd6fcb5fd112b,0x5b72e112fd31c215b525b52512b1215f29b55b55b55b556c3c36311388fd6fdb5fd6fefd6ff5e024fd1cc525fd08055b5bdb5fd700b5bd4fd701b54b5fd115b5,0xfd1162e05b525b52b42b55f29b5fd702b5b1b5ab5fd7036c3c3622b52fd31d2b5fd52ab55b5b55b5fd113fd704b5fd705fd7064fd1ccc645e04beb5c645f10f1,0xb4b44be5fd4a1540fd707fd7084fd5c3bd04b340404b340fd115bb4bbfd11604f10545fd08045fd31efd3134fd3e85fd4a145fd52b4fd5c454e25455bdb55b5,0xbdb5bd4bdfd709b5fd70a4b5bdb5bd5fd70b5bd4fd70c545fd1155fd1164fd70dbd4bdfd115bdfd1164fd115fd70e4fd116fd70f2535352be235232523583835,0x353535325b4255208b225802550205b3205bb2bb502b1525252b1282b12b12b12b73232323232328b28b28b28b7b7af13ab7f27fd6f6fd6fafd0f0fd700b2b2b,0x1e02b1b42b4fd710b1e00fd711fd712fd713fd714f2bf20f20f2bfd31ffd4a2b5e05b55b2b1b1b22b2f312b22f31f31b12b1b2b2b4fd715225252e0fd716aafd,0x7176c3c36fd718fd719b4b1b1b4b2fd314fd320fd417b2fd4a3b1b4e0fd5c5b1fd71afd71bfd71c5fd71dfd5c3fd71e5fd637fd654fd68afd6a8f2bf20f20f2b,0xb2b1b1b4b1e0b4b2b1b1b4b1b2b4b4f31f0ab1b1b25b10b2b4b1b4b4fd71fb1b4b1b4b1b1b2fd720b2b1b4b10b1b1b25b4b4b2fd721b2fd722b2f20b2f2bb4b4,0xfd710b1b4b1b4b1b4b1b4fd723b3fd7240fd7250fd726b3f2b0f20bbf20bbf2b0f2bf20fd727f20f2bfd728220252b522b222b12b42a2fd72926262b52b52e1b,0x122b4fd7102b1b42fd72a2fd72b26262b52e2b2b42e0fd72c62f54b552beb5fd72d2b2b22b1b1b4fd710b42b3fd72e020fd72fb3206bb2bb602b5b52b52fd321,0x2b2fd4a4b5b4b5b1b5fd655b5fd6a96fd105b5622b122b12b2b12b1b22b1b42fd730b12b126b1b42b2f5f2b22b226262b1b4b1b46b4b166fd105fd731fd1056f,0xd732220252b522fd73322a2fd7342b12fd6c3226dc226f0f2b5242e2fd711272afd735224b326262b52e2fd118fd7362fd73762b3452be4fd7382b3fd6d02aa2,0x7fd7392b3704b3b3206b3bbc12bb6b30c2274242fd3222fd494fd4a54fd52e474e16a462e272727b32b34272672fd73a242a2626247746a766ab346b3fd6f7f,0xd6fbfd090fd701fd6beab0b00fd712fd72a02afd735200afd6c3ab30aa0fd323fd4a6b5e05b55fd6beb0b0ab6b62b62b6f462b1b6b42b65b1225252afd73bb1a,0xb1fd73c226aa6fd73d6c3c36ab0b0afd2c4fd315fd418fd4950e2fd6380e2c70e250e1ab0ab00e2a0e2a0e2b10eafd73e050e2b40eff0fd73f0e522b3252b522,0xfd74022fd7412fd7422b12a26262b52b52e2fd7132022002afd11926262b52e2b6b62a64fd6fcfd1104fd6bffd6ba77aa07fd714fd72b724b3a2afd119c4aac4,0xfd324fd4a7b55b55b5b5fd6bf77fd7432b1fd744b42fd745fd746b1f4df4d2fd7442fd747fd7485252e0b1fd749fd717b1226fd74ac3dcc3fd74b6f0ffd74cfd,0x74d6fd74efd74f6fd750474fd1104fd316fd3254fd496fd4a84b3454fd751454fd52f474b344fd68b44a4c4fd6ba7fd6c374570b37fd6c6b3fd6c74b17e14b37,0xb37fd119b34a7a745b3b4a04b17fd752fd75374afd754a4b3c4aac4407fd7554b3704b3b340ab3bbc14bbb3b30c247fd75674b37a7c44b3ab34ab3fd11bfd757,0x2fd7585fd6d423252b152b2282a2fd7432626323225535232b232fd759352323232238383535363533232323232328b28b26b2866afd75aa6fd75b2b52422b32,0x2a2202252e2b420220a224b32a2025b522b522f462e0a2e0a2a2b12b122c3dc226f0f2e2a2a22aafd6f8fcafd6fdfd102fd704fd709b1e0b6b4e1b6fd736b3b6,0xb6fd744b3b4fd75cb4b6aab6f5bfd317fd328fd419fd497fd4a9b6b4b4b6fd639fd63ab6b6fd68cfd6aab4b6b6b4b6aab6b6b4b4b6fd75db6b6fd75eb45b6b65,0xb4b6aab6e0b4b6b6b4b6b2b4f31b6b6b2b6b4b6e2f46b4b6b6fd75fb6b6fd760b6e122022fd6c622022b3252b52e2fd7412e0fd7612b42b12b12c3262b52b52e,0x2b4202200227fd1192a202b5b522b52e0a2e0a2b622b6b42a2a2b6aa22f46fd746fd6c7252b32b52b5252f4622f4652b2b62b6b2b6b4b42b62b62fcbb52b5fd7,0xa2aa2fd715fd71f2fd730b62b3b6f462fd747fd748b32a2b6b52fd3292fd498fd4aab6fd530b5b6b5b6b6fd6abb6ab5b6b62fd7622fd7632b62b62a2b6e7fd7,0x64b6b6fd765282fd70b2e1b122b2fd720228b222022b122b422b2202fd75226262b2b52252e2822b22e1b2b422b12e2b26252b22b226262fd76665b1b15e125b,0x1b4552f3155225a5fd7676c3c36533533b15b128b2b22b2f5f8fd73a00fd7530cbcb05e13b15328b228b4fd762522b1fd76855fd18bfd769fd76a433433a5a77,0x8b2b2840040aa05e32b15b425fd7465377388fd75dfd7635e0b25b12265c3dcc356f0f2a525c4fd76bfd76c252fd70c2e2fd72120220022afd75422b32202202,0x2b426262fd499b52252e2b6b62e0fd7402e1b42fd7682a2e1b122fd76d52a662625fd76efd6ea5e1325b135525e0b25b1226c3c36533533b0b08b2b28a00a0aa,0x553b0b0388b6b6b25522ae022b322b422022b125242e2fd72220220fd73e224b32626252b52e0b42e0fd7332e0fd76f2b125226dc226f0f2fd49a2e2b2fd75e,0x2e1a62fd7706fd1d6fd142fd142fd70db2b2b0b00b4b407a0e0fd74c7fd75627fd771a00200fd7727fd7730aa0fd32efd4abb55b55b2b0b0b2b6b6b1b6b4b6b1,0x2afd774b12b1ab45252b1ab1ab4ab1b1aa6c3c3642b30fd77504fd717b3020b555b52b6b1b4b1b62fd7765225aab1b16fd777c3dcc3fd7786f0f4fd15afd14e4,0xb2b2770b4b404fd73b0e0fd74d4b30aa0fd32ffd4acb277b2b4b6f31b4b6b1b6b4b6b1b1ab1afd779fd77afd6f9fd1d7fd6fef2ef6af02fd705fd70efd6bcfd6,0xc1f13b1e10fd718fd727fd72cfd731b10fd737b3a0a0fd74eb3dcdcc30c30dcdcfd246b1b1f6afd2c6fd31bfd330fd41afd49bfd4adb1fd532fd5c6b1fd63baa,0xfd6acdcc3c3dcfd6bcfd6c1b1e1fd75ab1f5eb1e0f5eab1fd75fafd764b1ac3c3b1b1fd766fd769b1fd76baafd770dcdcc3c3dcdcb1ab1fd779b1c3c3dcaf0fd,0xc606f0f606f0f6f0f6f0f6ba6a6e2f0f6baadcdc6f9cfd6fff2f6cdfd706fd70ffd6bdfd6c2f276baba60fd719fd7286fd732ba06b3afd73d0fd73f60fd74ffd,0x750b3fd757fd247babafd0dffd2c76fd3316fd49cfd4aebafd533fd5c7bafd63caafd6adfd6bdfd6c26bae0fd75bbaf3abae0f3aabafd760afd765baba6fd76a,0x6fd76c6a6baabafd77a1551151be13512151e1515151511b4151b11be2515251be10151b4105b3105015501bb5bb102512b41e22121212112b4351323232321a,0x1b41a1b7b7afd77bab7fd77c]) c l7 n7
  have l8_6:=lSF2 rd8_6 1797 rx7 (dH rP 5453 75 [0x2b0b0252250e6c72020050e122a2fd7592202020020b12a20202b12020020e020520022520202b302020e32020ef0020e0202b0b022b3b05b0a25422545474b0,0xb04b054b02a2b1202b12e2b02b02b0b12b0b12b02b025202b32520b0a2b3b00b05520b0abbc12bbb0a0c27252452b052b02524b0b04b0a7b0e0ab0b0a22fd6d8,0x21152112e017212322aa22b0c44272e2027242026272252e272e0b0773b13fd77b3b13f2eb0b1b13b1f1330b8b13b1b803b1b0030b0a3b1b0030b0ab13b03e2b,0x83b1373b03a3b033b1b0b1e0fd75ab8b07b0e63b8b13b1b83b0373b03ab8b0b07b8b0b0b1b0baa90b0ab009bab099b7b0b0bab0b0a9b7b09b0bab07b0ab19cd9,0xfd77c9ba9f2fb0baba9baf27907ba9ba709bab0090b0aba9b09e279ba979b099bab0bae0fd75b7b07b0e29bfba9ba79b0977b0b071551be1b1101b4153515351,0x1b41be101550105b3105bb1bb501151b113513151151b415151515131511b411b41a1a1b71a11831353535351a1b41a1b7b7afd77dab7fd77e0eda0e4fd2c9f,0xd33bfd41bfd4b00e1af11b0b0bea0e9ab0ab0afd77f0e7a0ef60535335353535335335838353535353355b15b43035b15358b2b1b1b48ab1ab1b7b1ab7355308,0xb235803550305b3305bb3bb5038b2358353535358b28b28b28b7b7afd780ab7fd7812c6fd782525fd783f102b42b120252b1b120b4b42b4b102b3a020fd784b3,0x206bb2bb602b1b12b22fd33c2b2fd4b1b1b4b4b1fd63faafd6af6aa622b122b12b2b12b1b22b1b42fd77fb12b126b12b4b2b42b22b226262b1ab1b46ab166afd,0x785a6fd78671fd7871fd33db24343717b177fd78817878e00e1177137571b131577fd7897707aa770c4373b2b2007e0400407a07e011fd78a771b1177fd78b00,0x177127b371b121b177fd78c7707aa770c4fd33efd4b247452020e2527270b2022400467a6774b0b0a4fd3414fd4b30b4404b3b05b0a4540040a40ab0ab00ab07,0xa0b0ab0b1ab40e2b00b10e0b0b10b0b000b4b4045b0ab054b340040aa0e0b0a004b300a00b30e1b0b1b100b0abbc1b0bb0a0c200aafd78d0a0a0e050e0c70e0b,0x10e0a0e0fd78e0e050ef10ab0b0afd2cafd342fd41cfd4b40e9ab0ab00e6b10efc0fd78f0e1b1b0b0b1fd2cbfd343fd41dfd4b50b1b10b1f2eb0b1b0b1b1fd77,0xd7007a00ab1b0b1b00b107b10e2b00e1b0b000b00b1b10b1fd780b0b1b0b1b1fd7857007a00a7b1b10e5b0b1afd78d0e0b10fd78fb0b1b0a0e1b0b10baa0a0a0,0xb00b00a0a0e3b0ba00b0a0ab1bab0b0bafd2ccfd344fd41efd4b60baba0baf2fb0bab0cdbafd77e7007bab0bab00ba07ba0e2b00e1b00baba0bafd781b0bab0b,0xabafd78670077baba0e1b0a0e1b0ba2b3452be4fd790200252fd7912b3257aa4b1b120ab3bbc12bb0b30c22742422fd4b70b44040040a402e272020b10204b12,0x72002b42420202a20e7b300b3220b1b4202020202e20e020e320202f7d727b422b42fd73020a020e020b102020b522fd4b800fd5350ea20fd7922020202020ed,0x2b1b1b4b42f5fbcb12fa3bc2b1b42b2b222b1b42f5f2b12b12b12b12b1bcbcfd793bcf5fbc2b1b4b1bcb12f5fbcb1b1bcf5ff5fbcf5ffd794bcfd0febcf6b2bc,0xb12bc2fd3452bcfd4b9fd640bcfd68dbcf6bbcfd0febc22b122b12b1b42fd792b12b12b1bc2fd795bcfd7962bcf6b2bc2f6bf6bfd0fefd797fd0fef6bfd79843,0x348823517b127fd79913537b2377400407a071b51fd346b2bcbc217b127fd79a187780e1bc1b17bc7f5f12207af2c770f3cbcbc20027e1252f922e40202022fd,0x79b12022012b12026fd5370b51212e000221212e00fd795202e10012b12102fd79c020e020232001b131002fd79d011b5211207100fd79e001b1220e1f7e33fd,0x18c883b2b23b00e6bc08b0080e1bc0fd7960220e222b312b122fd79f12b127242e4720242726211b5221b1122fd7a022127fd7a1221b12722af2c220f3c2fd4b,0xafd53872e0002e307e20b10b4007b1b47b470e0b47b4770b10e07b107a070fd7a27fd1740700b17b1007f5f070fd7a30b1b100fd7a400fd7a5b477b4fd2cdfd3,0x48fd41ffd4bb70070aa0b47b4770b10b4007b107a070070aa0e0fd7a600fd7a7b1f647b1b1f027b10e0b1f1c7b1b1fd7317b17b1b17b30e17b1b1f2c0e17b1b1,0x77b1fd2cefd349fd420fd4bc0b1fd53cb10b17007f2c00f2cb17b17007b10b1070e17b10070b1e0fd79707007f2c00f2c0b10e0fd7a60b10e0f2c0baf2c007ba,0xbaf3c0f3c0f3c070ba0f3c0f3c00f3c00ba0f2cb1baf577babacd7ba0e0baf267babafd7327ba7baba7b30e17baba77bafd2cffd34afd421fd4bd0bafd53db,0xa0ba7007ba7ba7007ba0ba070e170bae0fd798070070ba0e0fd7a74ab3b00b05b0beb0ab05aafd7a8fd7a9b0ae05fd7aab00afd7abb0aa0b0beb00b00b0ab00b,0xbbb0bbb004ab0b0bebe4fd34b4fd4bf4fd544fd5454fd5c8de4ab0b04ab0a4b0b5b0b5b0b5b0b5b0e0aab0ab0ab0e1defd7acfd7adde4b0b04b0aab04b0b04b,0xaab0e0ab0b0a2b0b02fd2d022fd4c0afd7ae252aa5f92fd546fd5c9f92ab0b0a6aa62a22a22a2b120252b02b02b0a2ab02b0262b3af922fd7affd7b0fd7b12a,0xa2b02a6262a02aafd7b220b0a20b002b1602bb6bb20ab0b0a6aa66b0ab06a35253525202b1252a255302b235203520302a302bb3bb2023b023223838353b03b0,0x3532522a22b0282b02b02b02b032b235235232a32328b08b28b28b0e0ab0b0aab0b0afd2d1fd34cfd422fd4c10b4b407fd7b3b05b0a7570070aa0ab0ab00ab07,0xa0b0ab0b10e1b00b10e0b0b10b0b000b4b4075b0ab057fd7b470070aa07b3a0a0e0a0e1b0a0e1b0b100b0bbb0bb0e1a00a2b3b0ab0a2b32b0b02422fd4c24fd5,0x48474b0b044b0b0a2aa2b32a2b32a2b1b0a2b3b0b1b0b1b1b0aac22e2b02b0b0b1a2ab0b12b02b072fd7b5242b02a2b024b0b047b0b0ab0b0ab0b0a0a04b0aac,0x12b002022a0e3a0a02b3b0ab0a2b32b0b02422fd4c30fd5494040042002b32a2b32a20b0a2b300b0baba2e2b0200ba020b0ba02fd7b6242020e14b3b0b0a44fd,0x34d4fd4c40e2b30e94b0a4b3b00e4b100a0d700a0ef81fd7b70e528fd7ac22fd4c5422fd7b82e2fd7af2e0b22b42822b222a22b322b22b122dada226f242e402,0xe002e2002b42420202a2fd7b9fd7ba4fd7bbfd1684325fd168b0a3b05fd1682b32b4b0ab0fd1682fd7bc002240040aa0fd20b3fd7ad3fd34efd4c6b4fd5ca003,0xb0fd7b0fd7b1fd73ab0358b4b48b1b10fd7b5cbf4fcbfd7b60f3db0b022b100b10220e2fd7bdfd7be4b3b0ab0a4b34b0b0a4fd3514fd4c70fd54b4040a04b340,0xa0e04b3b0a4b3b0a00b0a4b300b0b1b1b0aafd7bfab0ab00b0700b10fd7b700b0b1b000b00fd7b9fd7bd04b300a4a00a0b100b10e3aa0a04b0aafd18d0b00b0,0xa0a0e2aa4b3b0ab0a4cd4b0b0a4fd3524fd4c80fd54c4040040e04b3b0a4b3b0a00b0a4b300b0babaab0ab00b0700ba0e0b0ba0fd7bafd7be040040e11001be,0x15b1b41515b415351535101b4151015050c61055b31055bbc11bb050c2151515b113513151e1551005010015103151e2a10101a118313035353010101010e0fd,0x7c000fd7c14471fd7c21fd353fd4ca704303717b177fd7c317fd75d0070e040e010017070fd7c4070a0e47303fd7c50080b20800fd7c60e3fd7c70e1711fd7c8,0x47b3141b170010017070fd7c9070a0e144fd354fd4cb7040057fd75e0020204070e052020e1d80e1fd7ca2200fd7cb0060065353353535353353358383530303,0x53355b15b45b453535b15e0358b1b18a00b10b1a0300308b235803500305b3305bb3bb00383830030530530080808080e0fd7cc00fd7cd2c6fd7ce525fd7cff1,0x2b42b12b12520020b4b42b4002b30020fd7c55206bb2bb602b1b12fd2d42fd3552fd4ccfd4cd0b4b40fd64200fd6b06aa622b122b12b120202b12b12602b42f,0xd7c520e02602620e2600660fd7d006fd7d1b40b40b10b10b40b40e6b4b1b1b4fd2d5fd359fd423fd4cefd64300fd6b10aa0b4b1b4b1a00b10b1a0fd7c600fd7c,0xa0aa0e0fd7d200fd7d3b1fd248b0b0b1b1fd2d6fd35afd424fd4cf0e2fd6440e2f2e0e2fd7c00e1b1b0b1b1fd75fb00e4b10fd7b70e2b10edfd7cb0fd7cc0e2f,0xd7d00eaf030e4fd7d20efd1bafaeb0b0babafd2d7fd35bfd425fd4d00e2fd6450e2f2f0e2fd7c1bab0babafd760b00e4ba0e3ba0e3fd7c70e2fd7cd0e2fd7d10,0xe6d90e4fd7d30e34b3754be7f1145fd7d4fd7d54fd426fd7d65007fd7d74fd5cc004b30e14500abb4bb004fc674b5fc64fd35c4fd4d30fd54dfd54e4fd5cd040,0xe140a40b57b57077040ce04d707b500fd7d8fd7d9040040aa0e8fd7da00fd7db2b3b05b0a2be2b0b02422f660b44040040a40200252a2b32520b0a2b300b0b1b,0x120b0abbc12bb0a0c22e2b0200b1020b0b12b02002b42420202a20e7a00a2772fd2d92fd35d2fd4d4fd4d5fd7dcfd7dd252fd426fd7de50fd54ffd5ce070076a,0xa62fd6d722fd74122fd6d02b12b32527202027272620e02fd7dffd7e0fd7e12720e026262002fd7e27fd7e3207520e02b3602bb6bb20e2600660fd7e406fd7e5,0x237235252535325235838373030353252b152fd6c65fd6c72525252fd76152272820272720200302b235203520302b3302bb3bb2032b23523203023232808080,0x80e0fd7e600fd7e7b477b4fd2dafd35ffd427fd4d60e450fd5cc0e7b47b470e1b40e1b10b30e4b10e8fd7e2050efb1282fd7d82e2fd7df2e0b2202822022fd7e,0x222022b22020262b42fd4d7b522fd7e822b42202e1a22fd7302e10202e20020202020202002300fd169fd7e920e035033fd7d90b430fd7e0fd7e1003580080e3,0xb5fd7eafd169b52b4b0ab0fd1692fd7eb00220e5fd24ab4fd360fd4d80fd5cfb0b4b4fd762b02020fd79200b100220e53340407fd7c9370380080e3447fd7ecb,0x57fd361fd4d92b07a27f46b07fd7630e170e422070a0e1200200fd7ed0022fd7c427242e40202020262fd7ee2b522b32e0fcf2e102020220a2200242fd4da220,0x2e102e00e3f2e0e0fd7da00a0e0fd7e40e0fd7e60ef10afafb0b0aafd2dbfd364fd428fd4db0e6fd6b20e1ab0aafd764b00e8b10e9fd7ed0efe0f2f0e0fd7db0,0xa0e0fd7e50e0fd7e70efe0afd24cb0b0aafd2dcfd365fd429fd4dc0e5ab0aafd765b00e8ba0ea1551151b113513151151b4145b31451541411b4101b11be351,0x5351510151b41045b3c6104501be401bb4bb103151e241a1b71a11831353435351a141a1b74afd7ef4b7fd7f02b1b12fd2de2fd3662fd4defd4dffd7f1f10252,0xc6fd7f25b1b4b4b1b3aab36aa622b122b125202b42b12b12b12b1b42d7b12b1262b1e02b4e02b3b32a2b36262b102b4e020b3b320a02b3602bb6bb20b1ab1b36,0xab166afd7f3a6fd7f4353535355353e05335838353535353355b1305b4355308b235803550305b3305bb3bb5035b15358b1b18ab1ab1b7b1ab738b235835535b,0x335358b28b28b28b7b7afd7f5ab7fd7f6b0b14fd7efb0b14f2e0e0b0b1b1fd7f3b0b1b1fd7f5007b1b0b100b0b1ab0b1afd18d4b0b0b14fd3694fd4e00b1404b,0x300a4400ab1b0b1b00b070b0b10e0b10b000b00b1b1040a04b3a00a00b100b10e2baab0abafd7bf0a040b00b00a0a0e2ab1b0cd4fd7f0b0ba4f2f0e0b0babafd,0x7f4b0babafd7f6007bab0ba00b0baa4b0b0ba4fd36a4fd4e10ba404b300a4bab0bab00b070b0ba0e0ba00baba04b300a400ba00ba8b2d48b2b5b18beb5fd7f78,0x58b2b2b4808b25808b285808b240804b380b2bb8bbb204fd24d848fd18e88fd36eb28b28b288b28b28484848488b2b588b2b584bdb54b5bdb5ca8588588b2848,0xb28b28b2848b28b24fd123fd7f84cafd7f92112b282b22125821121212e2121e022d428623282fd36b22d482826262fd7fa2026262fd7fb6282e3c9285225282,0x826262282b282b2282b22e482e286282582826262fd7fc61551be1b1151c615351035101b215101550105b3105bb1bb501fd24e1e05315351e051b2151515151,0x3151e2fd7b81fd7e81b71fd12011831353535351b21b21b21b7b7fd120fd7fdfd120b7fd7fe]) c l7 n7
  have l8_7:=lSF2 rd8_7 1797 rx7 (dH rP 5428 44 [0x2b2858fd7ff2be28b5282fd36f28b28e1b58b58b58b582b2b4252b2b2b4202b15208b225802b2b2020b2b320b2bb2bbb2022b1b22b22b12b1b22b282b12b12b1,0x2b18b228b22828282828b28b28b28b2cafd126fd800fd126cafd801282fd8022e1b12b2fd72022b1202fd80326262b2b522b22e0822b22e0b2b422b12e2b262b,0x22f5fb22b226262fd8046b222b2b2225fd8052282ea020fd18f2e102002e062620282b22202fd80620b222002e0b222022022b36262820662622fd0cbfd0cb20,0xe1b222b20e22020fd807600620202e202022022b1202600fd18f0e4220e060060b20200202b20b42202062620e060e06060262088fd80880880b1800808e0080,0xb20e0800800f598fd0cb8e60808080880088b2b280e5805808080808008008080e4282fd8092e3022b2fd80a228b222022022b322b228226da226f242b242252,0xe402e40625224b2220b226262fd80b64848e0fd37388b28e2b2858fd80c854808084887b2887788b27b1b2b47fd80db2fd80e8b1400407f0608e258b2b2b4800,0x8080b20804b28b280808b2808580b280b280804b2b380b2b2bbc18bb0b20c200b300b32b2b222b2fd80f2282e802e2022d8620202fd80620b22002e0b3626282,0x662622b0b02b222b20e6c720200560062e202020202a20202b12026020202022d8062620e460060e060e060602060208085808c7800b1800a808b2808580808,0x80e180e080e0a8b08e6080808088b0b2880080e58e20080b280808008008080e4282fd8102e302b2fd80a22028226da226f242b2422b22e402e2062b2224b22,0x20b26262fd81162b345254fd8122b32b12b12fd8132007b3d84b2b2206b3bbc12bb6b30c2274242fd3742b2fd4e20d84040046f06462e27202024272602b2242,0xe0262620e1600660b306b3fd250b1b1fd107b8fd36dfd375fd42ab8fd4e30f03f030b8fd7f8fd7fbfd3a6fd7fcfd3f9b8fd7fdfd64800fd6b3da00dab8b1b1f,0xd766b8b10b1b10b8fd800b1b1fd804fd731b8b1fd7b900b1da00b10f030b8f1c0e2b80e1fd80bb8da00dadab8f1cf1c0e5b8b30e1fd811b3b8da0e1dada0d9da,0x6f246f246ba6f246066066060606f24606f240dadafb0babafd108bf6fd3766bffd4e40d9d90bffd7f96fd3a76fd3fabffd7fefd64900fd6b4bf6ba6bfba0bab,0xa0bffd8016ba6fd732bfbafd7ba00ba0d90bff2660600bf60e06bff26f260e1bfb360e06b31551e1351315151515c91515151511c6151b11be35153510150151,0x5c9fd3a2105b3105015501bb5bb1031511c911fd7931fd7bb1fd7ea1b71fd12111831353535351c91c91c91b7b7fd121fd814fd121b7fd8153554fd253354be3,0x53035535355b480358d4304b3304035403bb4bb304343353533558358d434343434335538c5b584c5b54b5c5b5b73838353435358d4848d48b74fd190fd8164b,0x7fd817b45b15e2b15b45fd64c5a5c45a55b1b45b1b4b1b1b4b1ab1ab1ab1ab15b25b15a5fd8185a5c4b1ab1b4b1ab1b4aafd819aafd81a2fd25355b5fd81b2be,0x2fd25455b5b42552fd37725fd4e5b55b55b55b55b5cbcb5255202b1b12b42b45b420b4b42b4b102b3fd81c020fd81db320cbbb2bbf160252b1b4b42f312b152b,0x2b1b42b4b1b22fd7bcb1b42fd7ebb1b42f16cbcb2cbb1b45252525252cb2b1b4b1b4b1cbcbb4f16cbfd81ecbf16fd81ffd8205fd8215e0fd37855fd4e6b25f31,0x5fd64d5fd68f5f16cbcb55b4b4f315f31b2f31f31b2fd822fd823fd824fd825f16cbcbf165b25b25fd8265fd8275cbcbf16b2f31b2f31b2cbcbf16f16cbfd828,0xcbf16fd829ab0b05e20e2fd64e0e2c70e250e15b0ab00e6a0e2b10e650e250e2b30efb0fd82a0e9474545fd37945fd4e705404b3454fd82b454b300fd6904054,0x57fd76770d877fd79404b37b17fd82c4b1400407f0600b250e355b3b44b3450e05040f0650e07d8004b300d800b30e145500b3b3bbc14bb0b30c200b3fd127f,0xd82d0b30b35e125b0ab052fd82600220e150d860065e10553035b0fd768b022fd82e00b1020fd18f203030e050e28080330e35e2b0fd18fb0fd18ffd18f0fd18,0xf0e5d80e2fb1b0b050e1fd5d00e750e5fd7950e7b10eff03305b4303033530330b13003080380e23003003e2b0535585030e03050303053b0380385303030303,0x80e0fd79680e580808080e74554257fd818752fd827002240046a565335fd73ab1b1fd82f0e08b2b28330fd830cbf4fcbfd8310f3d5e1772202203030e0fd832,0xfd8333f1c3fd8143f1c3fd8163f1cb1f1cb1fd8193b1f1cf1cfd81efd828300b8f1cda3b30f1c0fd82a30f1cf1cb3fd82d3f1c0030f1cf4ffb23b13e0fd37a33,0xfd4e80f033f03fd5d13fd64f303f4f3033b1b1fd7693b10f03b1b1fd7970fd7bd00b1f4f00b130b8f1c0f6c030030fd8323f4f03f4ff4f0e6f26f3d90b7f3d00,0x9f26099b70ba0f3d90b700900f3d00d90f3df1c9f269fd8159f269fd8179f26baf26bafd81a9baf26f26fd81ffd829900bff26d99b30090f26b3f819ba9e0fd3,0x7b99fd4e90d99d9fd5d29fd6509099babafd76a9ba0d9babafd7980fd7be00ba90bff260fd0ca090090fd8330e11e13513151551151fd5d514b3141541413151,0x1c6151be1b11e141fd7ec1b71fd19113515103518313534353510151fd834104b3104015401bb4bb101fd835141fd1911b74fd191fd8364b7fd8373554fd2593,0x54be353035535355c780358fd5d4304b3304035403bb4bb30434335353355fd4ea8358fd5d634b33435434335538fd787b584fd7c2b54b5fd192b5b738383534,0x35358fd838848fd1928b74fd192fd8394b7fd83a4343715155434373577fd83b1353753e087784774b77a7b0b077fd6c6177177b07aa77b0c437355b0b0778b2,0x7e0fd83c8400407a07735353535335335434383834343434335575fd83bfd6c7358b2358b145b335e0afd83d35e0c4fd83e3735383855a354535358b277fd83f,0x84774b77a787848b28b74ab34b7b35e1b45b15b15b45b35a5c45a55b15b45b25b15a5b35a5c4b1b4b1b1b4b1ab1ab1ab1ab1b1ab1b3b1ab1b4aafd840aafd841,0x43343377b137538778400407a0434375575523577fd83b735375387784774b77f6f7757e12277afd84277c4fd8432772772fd259752be7fd844255202b12b425,0x207fd8452fd799702b370207b3207bb2bb702fb3757fd10e2552fd37c25fd4eb75b5775b57b55b55252fd6e92fd746252b27fd7882fd79a7b22b37fd7c32f467,0xb32f6e7f6f2f6f7f6e7252725252527e2a7c47afd8467afd84743347fd83b5b4375387784774b77f6f735353535335335838343434343355358b2358b245b335,0xe0f6ffd84835e0f6efd849383855b33545353587848b28b74b3b34b7b3fd84a55fd84b5fd6e9fd7465b2fd84cfd84db2b3fd7c3f46b3f6ef6ff6ff6e55fd37d5,0x5fd4ecb25fd5d75b35fd6915f6e5f6f55b25b25fd84e5b35f6f5f6eb2fd84fb2b3b2f6fb2f6eb3f6ffd850b3f6efd8513353033030305b438380e0303043b03e,0x28383030303033b0575380080e538030805030530080808080e430353035300b1300a30530803080e130e030e053b03e28383030303033b05380080e53803083,0xe150303080808080e4fd25b878e0fd37e88b28858858b2858fd5d485780808f06887b2887788b27b17fd7998b1700707f060858858858b280808008078b2808,0x558b2080b380808b200807b380b2bb8bb0e1fd85200fd85323242e14b35b42b35272826b326b323423e225235838363432752532e27282726355383835536532,0x3232326b2862b345254f872b32b12b12fd6d0200207d82b300455206b3bbc12bb6b30c2274242fd37f25f330540400465462e272020242726025245200506262,0xe1600660b306b3434335353535335335838343434343357a5fd83d7fd8425fd84835375387784774b77a7355358b2358b245b355f94c2383855a35453535878,0x48b28b74ab34b7b30334070c45f945c13503800800b30b3043433535353533533583834303357c45fd83e7fd8435fd84935375387784004300308b2358045b33,0x838050304580805e14545530343032b05a25fd84eb05b0ab0202aa0070e32250f21650a0060e230020b340e28080808033600fd854006fd8550e123523e22238,0x383522363532552532e2b2282e2a26300383855f21f21355365323225b332328220608662624b0b054e10ea50e14b0a7b3b00ef50b300b30f2100a0efa07fd83,0x5fd8387fd380b243037b07a77fd84fb00770070e37070d8070a0e4730378080e08800fd8560e343433b33fd8363fd8393b333fd38133fd4ed03434b330fd6923,0x43033b37b1b3fd8407fd846b3fd8503b137fd76b307704b300fd7ed4a00730030b8fd8523b3004b3e1fd194fd8573b8300fd8540304b3303fd19400fd85600b3,0xe2b3f940994070ab7f94b3fd8589b7090e2f94b349499b39fd8379fd83a9b399fd38299fd4ee094949099b37bab3fd8417fd847b3fd8519ba97fd76c9077040,0xfd7c704b3900907fd8539b3004b3b39bf900fd8550904b30e12e0b0b0252250e550560062e10e220020500b500a0050e040ed4fb4b5b14beb5fd85945fd5fcfd,0x3874b35500fd85afd85b4fd5d8004b30e14500abb4bb004fb5545fd19545fd3834fd401505fd5574fd5da040e1405a4a05ab550ab5040040ab500fd805504004,0xa50e8fd85c00fd85d2e0b0b0252250e550c7650a00602e10e15120020e0a10100303050fd85e1010330e31001be1b1151c615351535101fd85f15101500105b,0x31055bbc11bb050c21f821e05315351e051fd5db1510e010155a13151e2a10101a118fd80735135035fd85e353010101010e0fd86000fd8612fb4b05b0a2be2b,0xb02b522fd4f00fd558b50b500a0ab50200252a2b32520b0a2fd79b002a0020b0b120b0bb2bb0022a2fd74022b02020020b02b0a2a002fd82e2a20202a20e7a0,0xa3e1203230538380e0b4303623b0232238383022363032e20282e20263203022503232822060866262252fd8622e2020205226a2260422fd4f142252e502022,0xb32006262022002506626224242e20020e0b302b30b426a2602b0b020e62020fd85e6006202020202e20260e222060060e060e06062620fd5d80e050e0fd79b,0xe0b10e050e0b30ef30fd260aafd196b2fd388fd42bb20e1fd5dc0e6b2afd76db20e1fd79c0e8fd8060efb0ab0b0afd2e1fd389fd42cfd4f20e6fd6b50fd85c0,0xe2fd8600e1ab0ab00e6a0a0e2b10e8fd8540e3b30ef51606060606606606060e160606060ab0b0afd2e266fd4f30e6fd85d60600fd861a66b00e6a60600ba060,0xe060fd8550e0606b30e46060e31001e13513151e1510e010015101c6151b11be3515351510151fd863105b310e015001bb5bb103151e2a10101a118fd8083513,0x5035f21353010101010e0fd86400fd8653004fd262354be353535353580358fd5de304b330e035003bb4bb304343353e058383430e0300343035538ab5840040,0xab5038383034353080808080e0fd86600fd8672fd262b05b0a2be2b0b02522505b50b500505b50200252b12b42520b0a2fd79d002a0020b0b120b0bb2bb00252,0xe0520b020020020b02b0200252520202520e7a00a434335353535335335838343030343357b15b47fd6c65fd6c73537538778400407a0300308b2358045b3305,0x5bbc13bb050c238380503045353080808080e0b300b3]) c l7 n7
  have l8_8:=lSF2 rd8_8 1797 rx7 (dH rP 2858 67 [0xfd2638a8e70858fd5de80080808088b2b2880e0fd79e8800b10fd79d80e6808858808b2858080808080800800800808080e080e080e080e62b0b0252250e6c72,0x200560062e202020202a20202b12026020e02050e0202b3062620e32020e060060e060e06060206020303fd864303fd866300b1300a30b330e030e330e030e0,0xa3b03e203030fd652300303033b0a30e2a0e530030030e1fd12a030030ec90e090e0909fd865909fd867900ba900a90b390e090e4990e290e090e5a9b09e2090,0x909099b0a90e6a90090090e1fd12b0e224b32154e0f87411fd868451fd869413344fd197fd86a44b7fd86b2e142fd3902454e027424420245f33054040046546,0x3434e01551fd2661e05315351e051fd5e114b3141541411c6151b11be3510351510151fd86c104b3104015401bb4bb103151e241fd7ee1b71fd1971183135343,0x5351fd86d141fd1971b74fd197fd86e4b7fd86f44524b3424b34fd8704b54fd8624fd8714f194e1fd12ffd87244fc5fd8732e0742442fd394245f330fd874404,0x46a462242fd39124fd55b4e254e1b3b34fd265b5b14beb5fd87545fd664fd670c7c7405fd4fd540fd876fd8774fd5e0f1904540404b340fd12fbb4bbfc504f,0x83545fd10f45fd392fd38a4fd3fb5fd4fd45fd55c4fd5e254b34e0b345455fd6ecb55b5fd78ab5f194fd7c8b54b5fd12fb5fc55fd8095f194fd862545fd12f5f,0xc54fd878f194f19fd12ff19fc54fd12ffd8794fc5fd87a211fd87022b321b12e0fd6d02217212722aa22b0c42427422fd4fe2e172242e2720202427262e0b077,0x2fd8682b522b122b32e0b32e07272722afd87b22c4fd87c2742242fd4ff2e4720202427262272242e07e02fd265757fd87d2be2fd26877fd10f2b52fd3932fd4,0xf5fd5007fd55db577ab57b5ab5c42b3b3252f1d2025207fd87e2fd79f702570207b3207bb2bb7022fd6ed2fd733227fd78b2fd7a072b3727b3272772fd82f272,0xa2c42a27e2a7c47afd87f7afd8807fd8697fd8717e10e020b327b30e17707f06fd881770fd882fd395fd5014e05472e072722025270b20224e00046a7677fd26,0x977fd198b2fd38bfd396fd42db2fd5020d8e0fd5e307fd883fd8845fd885fd5e07570070f06f060b27fd76f70d877fd7a107fd8867b17fd79f7b1700707f0600,0xb2fd80ab20d80e1b257d870e170f06b207b3b30b30e0b30e17b30e17500f06bb7bb0e1fd88700fd8882b34fd86a2b34fd8722b32a2a2fd87b2aa2b37fd8812b3,0x7f064b3b36b3f1fc2274242fd3972fd4f6fd5034fd560474e16a462e27272724272672fd83024b32aaf21a626247746a766ab346b32b34fd86b2b34fd8732b32,0xc42b32fd87c2006b3f1fc1207fd8822b3004b3b3274242fd3982fd4f7fd5046f4c460fd5614040042e272627202024626202fd83124b3200f210606060b36b30,0xe27fd86d7fd8787b0b070e37070b2070a0e1fd39ffd505400707202770e072020e760064b34fd86e4b34fd8794b37b14b17fd87f0e27fd8874b3004b3e1f1ffd,0x858474fd1994fd38ffd3a04fd4f8fd5060fd5634040fd65c04b3400f1ffd6d97fd7707077040fd7cb04b3a0070fd80bfd83204b30e0fd12a0f1f00f1f0b300fd,0x1220e3b3f1f6f4cb3fd8576f4c64676a6e20600f1fb36b34fd86f6b34fd87a6b37ba6ba7fd880600607fd8886b3004b3b3474fd19a46fd3a16fd4f9fd5070fd5,0x64404004fd6da6670770400406fd83364b3600fd12b0e47b0b077fd8897b20e57050eb707700770070ee4fb67b14be7fd88a45fd88bfd88c4fd42efd88d5007c,0xf4b3004b30e14500abb4bb00474b54fd3d94fd5090cfcf4cf040e140a40b57b57077040ce04ce07b500cfcf040040aa0e8fd88e00fd88f007b0b077fd8907b20,0xe570cf0e5710e211710130371010e0110e31001be1b1151c615351535101c715101500107b3105bb1bb001e13131e051f601710e0101513151e2710101a11831,0x3037353010101010e0fd89100fd8922fb6b05b0a2be2b0ab02fd19bb522fd50a0b4b5070070ab50200252a2fd7712520b0a2b3002a0a0b420b0b1b120b0abbc1,0x2bb0a0c222a2fd77422b0a2b4020b1020b0b12b0a2a002b42720202a20a0e0a0e3a00a7fd893fd8947fd3dab273037b07b00770070e770d80e830078080e0880,0xe3537335353535335335838373030353357b17fd8953537538778700707a0300308b235803500307b3305bb3bb0038b2358300307353080808080e0fd89600fd,0x8977fd8987fd8997b0b070e77050e1fd3dbfd50b70070720270e1720ec60062fd42efd89a525fd89bfd89c2fd7712b12b12fd89d200207d82b3002b300207520,0x6bb2bb602772b22fd3dc2b2fd50c0d8d8070076aa62e27202027272602d8b2d82720e0262620e1600660fd89e06fd89f0ef00b40e34b0b0a4fd3df4fd50d0e9a,0xb0ab00e2a0a0eff0ab0b0afd2e4fd3e0fd42ffd50e0e6fd6b60fd88e0e2fd8910e1ab0ab00e6b10a0e2b10e6fd8560e2fd8960e2fd89e0efd2ab0b0afd2e5fd3,0xe1fd430fd50f0e6fd88f0e2fd892ab0ab00e6ba0a0e2ba0e6fd8970e2fd89f0ea1501e13131e0010100101001011c6101b1103510351010101010e010e010e01,0xe01031511011fd7a210101010118313030303010101010e6b30e0b10e0fd8a00e1fd8a1fd8a20e15fd8a30ef604b54b54fd3e24fd5100edb5deb5de0e6de0ef,0xc020050fd8a4202fd26c77b42b522fd5110e920b3202fd8a5202520e020e020e120e1b420e020e022b42fd776220020020e020b1020200202020202020eb2f92,0xf922b222b20fd8a62020050e560062e2fd8a720202b12020202020262b30020e0200202062620020e020e020e02060206020e2600660e0605353303535303e18,0x38303030303300b10fd8a830355380e0fd7a380e53053080308030e030e030e030e0380308300300303080808080e5b30e0b30e0b30e0b10e0b30e0b30e8c247,0x4fd19c4fd3e44fd5120e9fd6dc7fd77770e1fd7a40e3b10ef01b30e0b30e0b30e0ba0e0b30e0b30e5c10e0474fd19d4fd3e54fd5130e9fd6dd7fd77870e1fd7a,0x50e7ba0efc0b30e0b30e0b30e0b10e0b30e0b30e8d9474fd19e4fd3e64fd5140e6b30e1fd6de7fd77970e1fd7a60e3b10e6b30ef70f030ef20b30e0b30e0b30e,0xba0e0b30e0b30e5474fd19f4fd3e74fd5150e5fd6df7fd77a70e1fd7a70e3ba0ec]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 (LNa l8_7 l8_8))))
  have n8:551=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 551 rx8 (dH rP 3288 55 [0xb4e0c6e0f95f50fc7fd1a7f51f3ef70fd1abb4b4fd1acf47f96f52b4b4f97f32f48f71fd1b4c7f72f61f12c2f05c1f05c1f12c2b4f28b4e0c6c6fd1b7f53f73f,0x98f74f75b4f76fc9b4f62f63f77f3ff12f05f05f12f40b4f78b4e2fd1c5b4fd1c6fd1c7fd1c8b4f12b4f05b4b4f99fd1cab4fd1cbfd1ccfd1cdfd1cef12f05f0,0x5f12b4f54b4f55b4f05b4f12f12f05f56f05f12f9ab4f28b4b1b45b45c6b45e1b15b4e05f9b5a5c45a5b1b4b45b1b45b1e1ab1ab1ab1ab15fca5b45fcb5b4b1b,0x45b4b1b45b4afd1d65b4afd1d75b4ac25b4ac15b45b45b15a5f9c5a5c4b1ab1b4b1ab1b4aafd1d9aafd1da5fccfd1dc5f50fd1ddb45b4fd1defd1df5f7afd1e1,0x5b4b2fd1e25f0ab2b45f9dfd1e4fcd5c7f9efd1e75c2f0bc15c1f17c2fd1b7f535f105f105fd1e8f9f5fcc5f7ab25fa0f7bfd1ec5f7c5fd1ee5f175f0b55fd1e,0xffd1f05b2fd1f1fd1f2b2fd1f3fd1f4fd1f5fd1f6f17f0bf0bf175b25b25fd1f75fd1f85f0b5f17b2fd1f9b2fceb2f0bb2f17f17f0bfd1fbf0bf17fd1fcf735f,0x9355fd1e8f9f5fa25f415fd1e1f41c95f7d5fa35f7e5f145df55f64f57fa4f585f7ff285b45c6fd207b4c9fd208fa5c9fd20afd20bfd20cfd20df14dfdff145f,0xd1dcfa25fd20efd20f5fd210c95fd211fd2125fd213fd2145df5f14c9fd215b4d15fd216fd217fd218fa6fd21a5b4fd21bfd21c5fd21dfd21efd21f5c7f14c25,0xc1dfc15c2c9fd220c9fd221c9dfc9f14f14dffa7dff14fd2235fccfd224fd225f3e5b4c6b45fd2265fa2fd227d4b45fd228fd229fd22a5b4fd22bfd22c5fd22d,0xfa8c75fa9f1bc25c1f07c15c2f985c655fcc5fa25f80faad45fd2325fab5fac5f1b5f0755fadfd2365d4fd237fd238d4fd239fd23afd23bfd23cf1bf07f07f1b,0x5fd23d5d45fd23e5fd23f5f075f1bd4fd240d4fd241d4f07d4f1bf1bf07fd242f07f1bfd2435f41fd2275c6fd244b45b4fd245f285f7afd2245b4b2fd2465f0a,0xb2b45c7fd247fd2485faefd24afaf5c2dbfd24cc1f0d5c1c2fd24dc2f15f74f755f3b5f3b5f7a5f415f80faab25fd24ef59fd2505fb05fd2525c25db55fd253f,0xd254fb1fb25b2f81fd258b2fd259fb3fd25bfb4c2dbdbc25b2f655fb5b25f82fd2605fd261fd2625db5c2b2fd263b2fd264b2dbb2c2c2dbfd265dbc2fd266f76,0x5b4e055fa05e0fd24eb4d1b4d1f835b45b4b4fd2685fd269fb6fd26b5f30f305c15f305b4fd26c5b4d1b4b4fd26db4fd26ef285b45c6b4b4fd26fb4fd270b4f3,0xb4c1b45d15b45fd2715fd2165f0a5fd2725f845f855c15f30d1d1f83b4d1b4d1b4c1b4f30fb7fd2765fd277fd278fd2795c7f30c25c1e05c2f30c1fb8c1f30f,0xd27bb4e0fd27cf52b4e1fd27dfd27efd27ff0afd280fd281fd282fd22afd283fd284d1f83d1fb9f86fd287fd288fd289c7fd28afd28bf0cc2f08c1f08c1f0cc2,0xfc9b4e1f4ef7bfd1ecf7dfd232f59fd250b4b4d1f83b4d1b4f49f5af29f66f33fd291f0cf0cf08f08f0cf0cfd292b4fd293b4e2fd294b4fd295b4f0cb4f08b4b,0x4d1e0fd296b4fd297fd298fd299fd29af0cf08f08f0cb4d1b4d1b4f08b4f0cf0cf08fd29bf08f0cfd29cc7e0b3f32fd29db4b3b4fd29efd29fb3f9df87fd2a1b,0x3fd22cfd2a2fd2a3b3b4fd2a4fd2a5b3f86cfb4b3c7c7b3c2f23fd2a6c1f0db3c1f0efbac2f15f62f9bfc6fc6f7cfa3fabfb0cffd268f49cffbbf88fd2aac7c7,0xb3c7f0ef23f23f0efd2abf89fd2adfd2aecff4af67cfb3f42f68f69b3fbcf0ef23f23f0ecffd2b5fd2b6cfb3fd2b7f8ab3f0ef23f23f0eb3f8bcfb3f0ef23f23,0xf0eb3f23fd2bab3f0efd2bbf635a5e205fd269f5af290fbbf88fd2aa0c75c75c7c705a05afd2bc50afd2bd0a00aaf280b40c6ab40aa00fd2be50500fd2bf5fd2,0xc00fd21d0fae5fd2c10a50e3b40fd2770b40fbd0e2c7c700f8d00fd2c40c20c10c10c2c7c7f5b0c7ab40b4afd2c60c7e0fd2c7fd2c80c7e0fd2c9fd2ca0b40fd,0x2cb0c70b40c7fd2cc0c20c10c10c2f77aaf11fd1eef7efacfd2520fb6fd26bf66f330c7c70c7f01e00aa0fd2cdafd2cea0afd2cf0a0fd2d00afd2d10aa00fd2d,0x2fd2d30fd2d400fd2d50aa0e8fd2d600fd2d75c7fd2cc5c6c7c7b4fd2d85b4c7c7f28f285c75fd2d95c75fd2da5b4c7fd2db5c7c7b4b3c7f5b5c2c7c7c1f0d5c,0x1c7c7c2f15f3f5fd13f5e2f605fd2915b3c75c7f01e0fd1875fd18655fd2dcfd2dd5f60fd2defd2dff60b3fd2e0fd2e1b3fd187fd186fd186fd1875fd2e25f60,0x5fd2e35b35fd1865fd187b3fd2e4f60b3f60fd186f60fd187b3fd186fd2e5b3fd187fbf5f505f285fd2e75c6f405b45e0f6455fd253b25fd2925fd2ab5fd2cd5,0xf275f135fc0f90fd2ea5b4b45b4b2fd2eb5f0ab2b45fd2ecfd2edfd2ee5f1dfd2effd2f05c2f13c15c1f27c2b4b4fd2f1fc0f905b4b2b4b4b2fd2f2b4fd2f3b4,0xf27b4f13b45b25b25fd2f45fd2f55f135f27b2fd2f6b2fd2f7b2f13b2f27f27f13fd2f8f13f27fd2f9b4b1b1b4fd1eff57fadfd254b4f28b4f28b1b4b1b4b4fd,0x2fab4fd2fbb1b4b4b1f89aafd2dcc4aac4b4b4fd2f1b4b4b1b4b1b4b4b1b4b1e0b4ab1b4afd2fcb1ab1ab1b4fd2eab4b1b4e1b1fd2fdaafd2fec4aac4b1b4b4d,0x1b1b4b1b4b4fd2ffb1b4afd300b1b4afd301b1b4ac2b1b4ac1b1b4b1ab1b4b1ab1b4aafd302aafd303fd304f3efd305f28c6c6fd306fc1fc0f90fd308b4e2fd3,0x9fd30afd30bfd30cb4b4fd30dfd30efd30ffd310fd311f1dfd312fd313f0fc2dcc1dcc1f0fc2f78b4b4c6fd1f0fa4f58fd236fb1fb2b4fd26cfd293b4fd2adf,0xd2bcfd2cefd2ddf0fdcdcf0ffc0f90b4e1fd314b4f31b4e0f31fd315b4fd316fd317fd318b4f0fb4dcb4b4fd319fd31ab4fd31bfd31cfd31dfd31ef0fdcdcf0f,0xb4fd31fb4fd320b4dcb4f0ff0fdcfd321dcf0ffd3225b45fd3235b45f28b1b4b45b4fd3085b4b1b45b4b1b45b4afd3245b4afd3255b4ac15b4ac2b45b15e2b15,0xb45fd2ae5a5c45a55b4b1b4e0fd314b1e1ab1ab1ab1ab15b2b45b4b15a5fd3265a5c4b1ab1b4b1ab1b4aafd327aafd328b4b1b1b4fd1f1fd208fd237f81b1b4b,0x4b1b4f28b1b4b1b4b4fd329f4aaafd2dec4aac4b4b1b4b1b1b4b4b1b4b1b4b1b4b4ab1b4afd32ab1ab1ab1b1b4b4b1b4fd32bb1b4b1b4b4fd32cfd32daafd32e,0xc4aac4b1b4b4b1ab1b4b1ab1b4afd32fb1b4afd330b1b4ac2b1b4ac1b1b4aafd331aafd332b4f52b1b4b4c6b1b4b1b4e0f0ab1b4b4fd30cb1b4b1b4e0fd333b1,0xb4b4f1db1b4b4c2b1b4b4c1b1b4b4b1b1b4fd1f2fa5fd238fd258b1b4fd26db4b1b4f67fd2bdfd2cffd2dff3cf2cf2cf3cb4b1b4b1b1b4b1b4b1b4e0b1b4b4fd,0x334b1b4b1b4b1b1b4e0fd335b1fd336fd337fd338fd339f3cf2cf2cf3cb1b4b4b1b4fd33ab1b4b1b4f3cf2cfd33bf2cf3cfd33cb3f32af28afd33db3c6fd1c5a,0xafc6fd1f3fd20afd239fd259b4fd26ffd294b4b3aab3c4aac4af1df1db3fd2ecafd33eb3fd30eafd33fb3b4afd340b3fd333ab4ab4b4ac2afd341c1f0dac1afd,0x342c2f15fd2f2afd315ab4ab4aab4fd343af1dab4ae1b4fd344fd345b4b3aab3c4aac4b3aab3b4aac4aafd346aafd347b4fd1c6b1b1b4b4fd1f4fd20bfd23afb,0x30b4b40f42f6800fd2d0fd2e0b4f280b40b4b4fd3480aa0b4b1b4b4fd316b10b1b4b1b40ab4fd3430b4b1b4b1b4b40b1a00b4b40fd34900fd34ab4fd34b0b40b,0x4b4fd34c0aa0e0b400b40b4b4d10b40b40b4b4fd34d0e2f1db400fd34e00fd34f0c20b40c10b40c7f1df280c6f1dfd350af1dfd3510f1df1dfd3520f1df1dfd3,0x530b40fd3540f1d0b40b4b40c20c10c10c2fd1c7fd1c8aaf11f11fd1f5fd20cfd23bfd25b0fd270fd2950f6900fd2e10aa0fd2f3afd2fcfd317fd318a0afd32a,0xb4fd3340af1d0b4ab4d70aa00fd355fd3560fd35700fd3580aa0e8fd35900fd35ab1b4b4fd35bb1b4b4f28b1b4b4b1b4b4fd35cb1b4b4fd35db1b4b1b4b1b4b1,0xb4ab4fd351b1b4ab4c1f0db1b4ab4c2f15b4b1b1b4fd1f6fd20dfd23cfb4b1b4b4b1b3fbcaafd2d1b3c4aac4b4b1b4b1e2ab4b1b4ab4d7ab1ab1b1b4b4b1b3aa,0xb3c4aac4b1ab4b1b3b4b1ab1b4aafd35eaafd35ff99b4b4fd184b2fd20efd20ffd23db2f65b2d1d1b2b2fd360fd361fd216fd362fd22ab2fd363fd2b5fd2befd,0x2d2fd2e2f24dadaf24b2b4b4fd319b2b4b2b4b4b2b2fd364b4b4fd365fd30cb2b4fd344b4fd355b4f24b4dab4b2d1b4b2f0ab2b4b2b4b4b2fd366fd367b2fd36,0x8fd369b2f24dab2f24f24b2f0af0ab2d1b2d1b2dab2f24b2fd36afd36bfd36cb2fd36dfd36efd36fb2c2dac1b2c1f24c2f24dafd370daf24fd3715f0a5fd3725,0xf0a5fd3735f0ab4f0ab4fd3745b4f0af0afd375fd3765b4b4b2f0ad15f0af0afd3775f0af0afd3785c2f0ac15c1f0ac2fd1ca5b45e0fd21055fb5b2d15d1fd29,0x65fd2b65fd2d35f3d5f4f55b4b4fd31a5b4b2d1b4b4fd335b2fd345b4fd356b4f3db4f4fb45b4b2f0ab2fd0e9b45fd379fd37a5fd37bfd37c5f3df4f5f3df3db,0x2d1b2d1b2f4fb2f3df3df4ffd37df4ff3dfd37efd1cb5fd18955f9d5fd37f5fd3805c755fd21155f82b25fd2975b35fd2d45f945fd19455fd2ecfd381b4fd382,0xfd383fd384fd385fd386fd3875b45fd2fdfd31b5b2fd32dfd336b2b3fd349fd357b3f94fd194fd194f945fd388fd3895b4b2fd38a5f0ab2b4b3fd38bfd38c5c2,0xfd194fd38dc1f0d5c1f94fd38ec2f155b25b2fd38ffd390fd3915fd388b3fd38b5fd1945f94b2fd392b2b3b2fd194b2f94b3fd194fd393b3f94fd394fd1ccaaf,0xd185fd1f7fd212fd23efd2600f84fd2980fd2b700fd2e3fd395fd3960fd21d0c7fd397fd3980aa0fd2f4afd31ca0afd3370a00aafd3990b40f1dab40aa00fd36,0x6fd367fd379fd37a0fd38ffd390fd3910fd39af44f45f44fd38cf450aa0e3b40fd36c0b40fd39d0e2fd389fd39a00fd39e00fd39f0c20c10c10c20c75fd3a00f,0xae5fd3a10f1dab40b4afd3a25fd388fd3a30b40fd3a40f0a0b40fd39afd3a50c20c10c10c2fd1cd5a5e205fd2990f8a00505a05afd31d50afd3380a00a0aa00b,0x2fd3685fd37b05fd3880fd39af21e00a50e8fd3a600fd3a7b3fd22cfd3a8fd3a9b3c7fd3aafd3abb3fd30efd3acb4b3b4fd3adfd3aef44f45fd3a5b3b4fd3aff,0xd3b0b3fd36fd8b4b3fd38bfd3a3b3c2f1ffd3b1c1f0db3c1f4cfd3b2c2f15fd1cef9cfd18afd18afd1f8fd213fd214fd23ffd261fd262d8f85fd29ad8b3fd2bf,0xfd2d5b3f4cf1ff1ff4cfd2f5fd2fefd31efd326d8fd32efd339d8b3fd34afd358b3f4cf1ff1ff4cd8fd369fd37cd8b3fd38bf44f45f21e0f4cf1ff1ff4cb3fd3,0xb3d8b3f4cf1ff1ff4cb3f1ffd3b4b3f4cfd3b5f54aafd142fd1f9fd220fd240fd2630d1d10f8b00fd2e4fd3b6fd3b70fd2770c7fd3b8fd3b90aa0fd2f6afd31f,0xa0ab40a0b40ab4afd3ba0b40f1dab40aa00d1d10fd39200fd3b3fd3bbfd3bc0fd36c0f0afd3bdfd3be0aa00b4d10b40fd3bf0d1fd3bf0e2b4b400fd3c000fd3c,0x10c20c10c10c2b3f860fd3c2b3c70fd3c3b3fd3330b4b3b40fd3c4b3f0a0fd3c5b3fd36f0fd3c60fd3bfd10b4b40c20fd3c7c1f0d0c10fd3c8c2f15f55b4b4fd,0x15afcefd221fd241fd2640d1d10b300b30f06f060fd2f7b4fd320b40d1b4b4fd33a0b30b40b3b40b4f0600d1d10b300b30f06f0600b40fd3bf0b4d10e3fd3c90,0xfd3caf56fd1d9f2ef2efd1fbfa7fd242fd265f03fb8fd29bf03fd2baf8dfd2d6fd2e5f0dc1c1f0dfd2f8fd302fd321fd327f03fd331fd33bf03fd346fd34efd,0x359fd35ef0dc1c1f0df03fd370fd37df03fd393fd39efd3a6fd3b4f0dc1c1f0df03fd3c0f03fd3c9f03c1c1f0df0df15f0dc2f15c2f15c2f15c2f15c2f15c2f1,0x5c2f15c2d9f0de0f9afd1daf2ff2ffd1fcfd223fd243fd266d9fd27bfd29cd9fd2bbfd2c4fd2d7fbffd2f9fd303fd322fd328d9fd332fd33cd9fd347fd34ffd3,0x5afd35fd9fd371fd37ed9fd394fd39ffd3a7fd3b5d9fd3c1d9fd3ca]) c l8 n8
  have n9:32=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 32 rx9 (dH rP 62 58 [0xf95f50f28f28fc7fd1a7f51f3ed1f70fd1abd1fd1acf47f96f52f15f0df0df15f97f32f48f71d1fd1b4f72d1f61fd1b7f53f73f15f0df0df15d1f98f74d1f75f,0x76fc9f62f15f0df0df15d1f63d1f77d1f0dd1f15f15f0df3ff0df15f40]) c l9 n9
  exact lSr2 rB l10

def T_raw:=18421956339969805316
def wit:Circuit:=⟨[⟨.and,[0,1]⟩,⟨.or,[6,2]⟩,⟨.not,[7]⟩,⟨.or,[8,3]⟩,⟨.or,[1,4]⟩,⟨.and,[9,10]⟩,⟨.or,[4,5]⟩,⟨.and,[0,2]⟩,⟨.or,[2,4]⟩,⟨.not,[14]⟩,⟨.or,[13,15]⟩,⟨.and,[16,12]⟩,⟨.or,[17,11]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=2) (p1:=3) (p2:=35) (p3:=51) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_128716__k13
theorem PEqualNP.Outside.V_meta_128716__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421956339969805316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18421956339969805316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128716__k13.upper, PEqualNP.Outside.V_meta_128716__k13.lower⟩
