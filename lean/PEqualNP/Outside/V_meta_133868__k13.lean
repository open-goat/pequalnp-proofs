import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133868__k13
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
def kl (T p0 p1:Nat):Bool :=
  Nat.blt p0 64&&Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tS1 {T Tp V p0 p1:Nat} {E} (hTp:Nat.beq (h9 T) Tp=true)
    (hnm:kl T p0 p1=true)
    (hB:bOK Tp [0,1,2,3,4,5] E=true)
    (hf:Lw true [0,1,2,3,4,5] Tp (V - 1))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T^^^full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':bOK (if T.testBit 0 then T^^^full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [kl,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0,hp1⟩,h01'⟩,ht0⟩,ht1⟩:=hnm
  have h01:p0&&&p1=p0:=Nat.eq_of_beq_eq_true h01'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have oneNot:1≤C.gates.countP el:=by
    by_contra hlt1
    have h0:C.gates.countP el=0:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct];unfold fO;have:=jm ⟨p,hp⟩;simp only at this;rw [this]
    have hno:∀ g ∈ C.gates,el g=false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw:(C.wires (x p1)).getD C.output false=true :=
      eG C.gates (f5 C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (fj p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0:C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fq C.gates
  have lt:C.gates.countP (fun q => !el q) < V - 1:=by omega
  obtain ⟨k,hk,run⟩:=gu hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gw hB hf k (by omega) (hTpEq ▸ run)
theorem tS0 {T Tp V:Nat} {E} (hTp:Nat.beq (h9 T) Tp=true)
    (hB:bOK Tp [0,1,2,3,4,5] E=true)
    (hf:Lw true [0,1,2,3,4,5] Tp V)
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T^^^full else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':bOK (if T.testBit 0 then T^^^full else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have hsum:=fq C.gates
  have lt:C.gates.countP (fun q => !el q) < V:=by omega
  obtain ⟨k,hk,run⟩:=gu hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gw hB hf k (by omega) (hTpEq ▸ run)

theorem zN {P:SD→Prop}:∀ s∈([] : List SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:List SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xffff0000ffff0000
def y2:=0xffffffff00000000
def y3:=0xaaaaaaaaaaaaaaaa
def y4:=0xcccccccccccccccc
def y5:=0xaa00aa00aa00aa00
def y6:=0xff00ff00ff00ff00
def y7:=0xfffffffff0f0f0f0
def y8:=0xa0a0a0a0a0a0a0a
def y9:=0xffffffffcccccccc
def ya:=0x3030303030303030
def yb:=0x55ff55ff50f050f0
def yc:=0xaaaaaaaa
def yd:=0xaaaa0000aaaa
def ye:=0xeecceecceecceecc
def yf:=0xffffffffe0c0e0c0
def yg:=0xff00ff00f000f000
def yh:=0xf0f0f0f0
def yi:=0xffffffffaa00aa00
def yj:=0xe0c0e0c0e0c0e0c0
def yk:=0xffff0a0affff0a0a
def yl:=0x50f050f050f050f0
def ym:=0xaa00aa00a000a000
def yn:=0xfafafafafafafafa
def yo:=0xa0a0a0a
def yp:=0xffffaaaaffffaaaa
def yq:=0xffffffff0a0a0a0a
def yr:=0xfaf0faf0faf0faf0
def yt:=0xf5f50000f5f50000
def yu:=0xf0f0f0f0fafafafa
def yv:=0xf0f00000f0f00000
def yw:=0xffffffffaaaaaaaa
def yx:=0x55ff55ff44cc44cc
def yy:=0xffffffff30303030
def yz:=0xa000a000a000a000
def yA:=0xfcfcfcfcfcfcfcfc
def yB:=0xf0f0f0f00000000
def yC:=0xaa00aa00
def yD:=0xfff0fff0fff0fff0
def yE:=0xffffffffa000a000
def yF:=0xf0f0f0f0c0c0c0c0
def yG:=0xffff0000
def yH:=0xf000f000f000f00
def yI:=0xf0f0a0a0f0f0a0a
def yJ:=0x3333333330303030
def yK:=0xa0a0a0a0a0a0a0a0
def yL:=0xba30ba30ba30ba30
def yM:=0xfafafafa
def yN:=0x3300330033003300
def yO:=0xffffffff50f050f0
def yP:=0xff00ff00aa00aa00
def yQ:=0x55ff55ff40c040c0
def yR:=0xfffffffffafafafa
def yS:=0xf0f00000f0f0000
def yT:=0xaa00aa0000000000
def yU:=0x55ff55ff00000000
def yV:=0xaaaaaaaaa0a0a0a0
def yW:=0x5afa5afa5afa5afa
def yX:=0xa000a000a000a00
def yY:=0xaf0f0000af0f0000
def yZ:=0xf5fff5fff0f0f0f0
def y10:=0xffff0000ffff0a0a
def y11:=0xcececececececece
def y12:=0xffff50f0ffff50f0
def y13:=0xeecceecc
def y14:=0xf0f0f0f0a0a0a0a
def y15:=0xf0f0fafaf0f0fafa
def y16:=0xaa000000aa000000
def y17:=0xeecceecce0c0e0c0
def y18:=0xffffffff0000aaaa
def y19:=0xaa00aa0aaa0aaa
def y1a:=0xf0f0f0f000000000
def y1b:=0xf000f000f000f0
def y1c:=0xfc00fc00fc00fc00
def y1d:=0xf000f000f000f000
def y1e:=0xa0aaaaa0a0aaaaa
def y1f:=0xaaaaaaaa0a0a0a0a
def y1g:=0xfa00fa00fa00fa00
def y1h:=0xa000a000b030b030
def y1i:=0x1030103010301030
def y1j:=0xffff0000f0f0
def y1k:=0x5fff5fff5afa5afa
def y1l:=0xaa000000af0f0000
def y1m:=0x8888888888888888
def y1n:=0xffffaaaa
def y1o:=0xff00ff00f500f500
def y1p:=0x55ff000055ff0000
def y1q:=0xaaaaaaaa00000000
def y1r:=0x1133113310301030
def y1s:=0x5fff5fff00000000
def y1t:=0x55ff55ff5afa5afa
def y1u:=0xf0faaaa0f0faaaa
def y1v:=0xa000a000f0f0f0f0
def y1w:=0xcc00cc00cc00cc00
def y1x:=0xa0a0a0a0aaaaaaaa
def y1y:=0xa0a0aaaaa0a0aaaa
def y1z:=0x2222222222222222
def y1A:=0xa2a0a2a0a2a0a2a
def y1B:=0xa2a0a2a
def y1C:=0xffff0000f0f00000
def y1D:=0xaaa0aaa0aaa0aaa
def y1E:=0xf5ff0000f5ff0000
def y1F:=0xaaaaaaaa0000aaaa
def y1G:=0xaa00aa00b030b030
def y1H:=0xba30ba30
def y1I:=0xffff55ffffff50f0
def y1J:=0xf0fffff0000f0f0
def y1K:=0xaa00aa00af00af00
def y1L:=0x30303030
def y1M:=0xf0f0f0f00000f0f0
def y1N:=0xffffffffa0a0a0a0
def y1O:=0xff00aa00ff00aa00
def y1P:=0xffffffffffff0000
def y1Q:=0x88aa88aa88aa88aa
def y1R:=0x1b3b1b3b1a3a1a3a
def y1S:=0xf0f0f0f0faf0faf0
def y1T:=0x1f3f1f3f00000000
def y1U:=0xfafafafaf0f0f0f0
def y1V:=0xffff0000f5f50000
def y1W:=0xaf00af00af00af00
def y1X:=0xf0f00000f0f0
def y1Y:=0xbbaabbaabbaabbaa
def y1Z:=0xfcf0fcf0fcf0fcf0
def y20:=0xcfcccfcccfcccfcc
def y21:=0xf3f0f3f0f3f0f3f0
def y22:=0xffff0a2affff0a2a
def y23:=0xf5f5f5f5c4c4c4c4
def y24:=0xa0a0a0aaaaaaaaa
def y25:=0xf0f00000ffff0000
def y26:=0x5050505050505050
def y27:=0x300030003000300
def y28:=0xffccffccffccffcc
def y29:=0xfaf0faf0eac0eac0
def y2a:=0xffffffff10301030
def y2b:=0xf0f0f0f0fffff0f0
def y2c:=0x5555555550505050
def y2d:=0xf0f0f0f050505050
def y2e:=0xffffffff0f0f0000
def y2f:=0xfffff0f0fffff0f0
def y2g:=0x1a3a1a3a1a3a1a3a
def y2h:=0xa0a0a0affff0a0a
def y2i:=0x50f0f0f050f0f0f0
def y2j:=0xfafafafa50fa50fa
def y2k:=0xfffffffff5f50000
def y2l:=0xfffffffff0f00000
def y2m:=0xcfcfcfcfc0c0c0c0
def y2n:=0xffff5555f0f05050
def y2o:=0xff00ff00a000a000
def y2p:=0xf5f5f5f500000000
def y2q:=0xffff000000000000
def y2r:=0xfffffffffffff0f0
def y2s:=0xccfcccfcccfcccfc
def y2t:=0x3330333033303330
def y2u:=0xfc00fc00fc00fc
def y2v:=0xc0c0c0c0c0c0c0c
def y2w:=0x1a3a1a3a
def y2x:=0x5afa5afa
def y2y:=0xaa00aaaaaaaaaa
def y2z:=0xffffffff0f0f0a0a
def y2A:=0xf0f00000fafa0a0a
def y2B:=0xf0f0f0f050f050f0
def y2C:=0xfaf0faf0
def y2D:=0x55ffaaaa55ffaaaa
def y2E:=0xa00aa000a00aa00
def y2F:=0xaaaaaaaaaaaa
def y2G:=0xffff5050ffff5050
def y2H:=0xf0c0f0c0f0c0f0c
def y2I:=0xcc00cc00cc00cc
def y2J:=0xf5ff55fff5f550f0
def y2K:=0xffff0000ffff0a2a
def y2L:=0xf0f0a0a
def y2M:=0xffffffffeaeaeaea
def y2N:=0xf0f0f0f0fffffafa
def y2O:=0xcececece
def y2P:=0xf5f50000ffff0a0a
def y2Q:=0xffffffff55ff0000
def y2R:=0x50f050f0fafafafa
def y2S:=0xfaf0faf0f0f0f0f0
def y2T:=0xa0a0a0afafafafa
def y2U:=0xa0a0a0a00000000
def y2V:=0xffffffff0000f0f0
def y2W:=0xaaaa0000aaaa0000
def y2X:=0xf5f5f5f5f0f0f0f0
def y2Y:=0xf0f0fffff0f0f0f0
def y2Z:=0xf2f2f2f2f2f2f2f2
def y30:=0x7700770077007700
def y31:=0xdd00dd00dd00dd00
def y32:=0xaa22aa22aa22aa22
def y33:=0xa0aaa0aaa0aaa0aa
def y34:=0xefcf40c0efcf40c0
def y35:=0x5fff5fff50f050f0
def y36:=0xffff5afaffff5afa
def y37:=0xaf0f0a0aaf0f0a0a
def y38:=0x55ff55ff10301030
def y39:=0xfaf0faf050f050f0
def y3a:=0xaa00aa00ba30ba30
def y3b:=0xeecceecceccceccc
def y3c:=0xcccccccccececece
def y3d:=0x50f050f0
def y3e:=0xaa00aa00ffffaa00
def y3f:=0xe0c0e0c0
def y3g:=0xeccceccceccceccc
def y3h:=0x5af05af05af05af0
def y3i:=0xf0c0f0c0e0c0e0c0
def y3j:=0xffff5555ffff5050
def y3k:=0xaa000000ffff0000
def y3l:=0xafaf0000afaf0000
def y3m:=0xaaaaaaaafafafafa
def y3n:=0xff000000f000
def y3o:=0xa0a0a0a0
def y3p:=0x5555000055550000
def y3q:=0x33cc33cc33cc33cc
def y3r:=0xf8f8f8f8f8f8f8f8
def y3s:=0xfcccfcccfcccfccc
def y3t:=0xcecccecccecccecc
def y3u:=0xba30ba3010301030
def y3v:=0xffff00aaffff0aaa
def y3w:=0x5fff5fff4ccc4ccc
def y3x:=0x55ff55ff4ccc4ccc
def y3y:=0xcccccccceecceecc
def y3z:=0xffff0aaaffff0aaa
def y3A:=0xaa0aaa0a
def y3B:=0xffffffffaa000000
def y3C:=0xf5fff0f0f5fff0f0
def y3D:=0xffffffffeecceecc
def y3E:=0xf0f0f0f30303030
def y3F:=0xa0a0a0a2a2a2a2a
def y3G:=0x5f5f5f5f50505050
def y3H:=0xa000a000aa00aa00
def y3I:=0x50505050f0f0f0f0
def y3J:=0xfffff0f0f0f0f0f0
def y3K:=0xf0f0f0f0f0f0
def y3L:=0xa000f0f0a000f0f0
def y3M:=0xaaaa0000
def y3N:=0xf0f0f0ff0f0f0f0
def y3O:=0xfa00fa00f000f000
def y3P:=0xffffffff50505050
def y3Q:=0xaa00ff00aa00ff00
def y3R:=0xa0a0a0a0f0f0f0f0
def y3S:=0xf0f00000f0f0f0f0
def y3T:=0x3f003f003f003f0
def y3U:=0xff22ff22ff22ff22
def y3V:=0xf500f500f500f500
def y3W:=0xf300f300f300f300
def y3X:=0xc0f0c0f0c0f0c0f0
def y3Y:=0xaa00aa00aa00aa
def y3Z:=0xfffcfffcfffcfffc
def y40:=0xaa000a00af0f0a0a
def y41:=0xa0000000a5050000
def y42:=0x303030303a3a3a3a
def y43:=0x1a301a301a301a30
def y44:=0xf5fff5ffe0c0e0c0
def y45:=0xa080a080aaaaaaaa
def y46:=0xffffffffeac0eac0
def y47:=0x55ffffff50f0f0f0
def y48:=0xe4c4e4c4e4c4e4c4
def y49:=0x5fff0a0a5fff0a0a
def y4a:=0xfffffffff0f0fafa
def y4b:=0xf0f0fafa
def y4c:=0xe0c0e0c0eac8eac8
def y4d:=0xaaa0aaa
def y4e:=0xffffffffba30ba30
def y4f:=0x3030303032323232
def y4g:=0xf0f0f0f0e0c0e0c0
def y4h:=0x8a8a8a8a
def y4i:=0x55ff55ff50fa50fa
def y4j:=0x30303030ba30ba30
def y4k:=0xaa00aa00aa00
def y4l:=0xaaaa0a0aaaaa
def y4m:=0x50fa50fa50fa50fa
def y4n:=0xa000a00aa00aa00
def y4o:=0x3230323032303230
def y4p:=0xfffffffffaf0faf0
def y4q:=0xfaf0aa00faf0aa00
def y4r:=0xaf0faa00af0faa00
def y4s:=0xaa00aa00faf0faf0
def y4t:=0xaa00aa000000aa00
def y4u:=0xffff0a00ffff0a00
def y4v:=0xa000aa00a000aa00
def y4w:=0xf0f05050f0f05050
def y4x:=0xffccffcceecceecc
def y4y:=0xff00ff00fa00fa00
def y4z:=0xff00ff00ff00f000
def y4A:=0xff550000f5550000
def y4B:=0xf5f5f0f0f5f5f0f0
def y4C:=0xa0a0f0f0a0a0f0f0
def y4D:=0xf0f0000
def y4E:=0xeeeeeeeeeeeeeeee
def y4F:=0x22f222f222f222f2
def y4G:=0x33f033f033f033f0
def y4H:=0xccf0ccf0ccf0ccf0
def y4I:=0x888a888a888a888a
def y4J:=0x3f0c3f0c3f0c3f0c
def y4K:=0xff88ff88ff88ff88
def y4L:=0xff0aff0aff0aff0a
def y4M:=0xccc0ccc0ccc0ccc0
def y4N:=0xff0cff0cff0cff0c
def y4O:=0xcf00cf00cf00cf00
def y4P:=0xf0fcf0fcf0fcf0fc
def y4Q:=0xff00ff00ff00ff0
def y4R:=0xc000c000c000c00
def y4S:=0xc0ccc0ccc0ccc0cc
def y4T:=0xaafeaafeaafeaafe
def y4U:=0xabaaabaaabaaabaa
def y4V:=0xe4c40000e5c50000
def y4W:=0xffffffffeacaeaca
def y4X:=0x5fff5fff4aca4aca
def y4Y:=0xffff5fffffff5afa
def y4Z:=0x1f3f0a2a
def y50:=0xffff55ffffff40c0
def y51:=0x1232123212321232
def y52:=0xaa0a0a0aaf0f0a0a
def y53:=0x1f3f1f3f0a2a0a2a
def y54:=0xe0c0e0c0eaeaeaea
def y55:=0xffffffff0a2a0a2a
def y56:=0xaaaaaaaaa0aaa0aa
def y57:=0xaaaaaaaaa080a080
def y58:=0xbfbfbfbfaaaaaaaa
def y59:=0xffff1f3fffff0000
def y5a:=0x113311331a3a1a3a
def y5b:=0xffff0000ffff0aaa
def y5c:=0xf5fff5ffe4cce4cc
def y5d:=0xaa000000af0f0a0a
def y5e:=0xc0c0c0c0cacacaca
def y5f:=0xf0f0f0f0eac0eac0
def y5g:=0x44cc44cceecceecc
def y5h:=0x50fa50fafafafafa
def y5i:=0xeecceecc44cc44cc
def y5j:=0xe0c0e0c0eecceecc
def y5k:=0x50fa50fa5afa5afa
def y5l:=0xf0f00000ffff0a0a
def y5m:=0x3333333310301030
def y5n:=0x5fff5fff0a0a0a0a
def y5o:=0xfafafafacacacaca
def y5p:=0xa0a0a0a3a3a3a3a
def y5q:=0xf0faf0fafafafafa
def y5r:=0xa000a00
def y5s:=0xffffffffb030b030
def y5t:=0xffff5af0ffff5af0
def y5u:=0xcac0cac0cac0cac0
def y5v:=0xfaf0faf0c8c0c8c0
def y5w:=0x3a303a303a303a30
def y5x:=0xa000a0aaaaaaaa
def y5y:=0x3f3f3f3f30303030
def y5z:=0xc0c0c0c0e0c0e0c0
def y5A:=0xa000a000a0a0a0a
def y5B:=0xf0faaaa
def y5C:=0xf0f0f0f05050fafa
def y5D:=0xf0f0f0f00000fafa
def y5E:=0xbabababa
def y5F:=0xffffffff8a8a8a8a
def y5G:=0xf5fff5fff4fcf4fc
def y5H:=0xaaaaaaaacacacaca
def y5I:=0xf0fffff0f0ff0f0
def y5J:=0xfafafafa0a0a0a0a
def y5K:=0x32323232
def y5L:=0xfafafafac8c8c8c8
def y5M:=0xf5f50000ffff0000
def y5N:=0xffffffffcececece
def y5O:=0xf5f50000
def y5P:=0xfaf00000faf00000
def y5Q:=0xfaf0f0f0faf0f0f0
def y5R:=0x50f050f0f0f0f0f0
def y5S:=0xffff0a0a0a0a0a0a
def y5T:=0xa0a0a0a0a0a
def y5U:=0xa0a0a0a00000a0a
def y5V:=0xffffffff0a000a00
def y5W:=0xaf0faf0f00000000
def y5X:=0xcfcfcececfcfcece
def y5Y:=0xf0f0a0affffaaaa
def y5Z:=0xffffaaaa0f0f0a0a
def y60:=0xf0f0a0a0ffffaaaa
def y61:=0x3030323230303232
def y62:=0xf0f0f0f00000a0a
def y63:=0xf0f0fafa0000aaaa
def y64:=0xaaaaf0f0fafa
def y65:=0xf0fafaf0000aaaa
def y66:=0xbabababa30303030
def y67:=0xcfcfcfcfcececece
def y68:=0xf0f00000f5f50000
def y69:=0x50f050f050fa50fa
def y6a:=0xf0f00000fafa0000
def y6b:=0xf0f0f0f05050f0f0
def y6c:=0xf0f00000fafaaaaa
def y6d:=0xa0aaaaa
def y6e:=0xf0f0000afafaaaa
def y6f:=0xa0a0aaaa
def y6g:=0xffffffffbabababa
def y6h:=0xffff303030303030
def y6i:=0xf0f0ffffc0c0cccc
def y6j:=0xfafafafaeaeaeaea
def y6k:=0xffffffff0a0aaaaa
def y6l:=0xffffffffa0a0aaaa
def y6m:=0xfaf0faf0aa00aa00
def y6n:=0xeeeeeeeecececece
def y6o:=0xf0f0fafafafafafa
def y6p:=0xaaaa0a0a0a0a0a0a
def y6q:=0xfafafafaf0f0fafa
def y6r:=0xa0a0a0aaaaa0a0a
def y6s:=0x3232323230303030
def y6t:=0xf000f000a000a000
def y6u:=0xaaaa0000afaf0000
def y6v:=0xaaaaaaaaafafaaaa
def y6w:=0xaaaaaaaaa0a0aaaa
def y6x:=0xffaaffaafaaafaaa
def y6y:=0xaa00aa00fa00fa00
def y6z:=0x5a5a5a5a5a5a5a5a
def y6A:=0xa0a00000a0a0000
def y6B:=0xffff000055550000
def y6C:=0xf0f0a0a0f0f0a0a0
def y6D:=0xffffffff55550000
def y6E:=0xf0f0f0f0a0a0a0a0
def y6F:=0x3131313130303030
def y6G:=0xaa00aa00ff00ff00
def y6H:=0xffff5555ffff0000
def y6I:=0xaaaa0000ffff0000
def y6J:=0xffff0f0fffff0000
def y6K:=0xff000000f0000000
def y6L:=0x3030333330303030
def y6M:=0x5555555500000000
def y6N:=0xffff00000000
def y6O:=0xb0b0b0b0b0b0b0b0
def y6P:=0xecececececececec
def y6Q:=0x2a2a2a2a2a2a2a2a
def y6R:=0xa8a8a8a8a8a8a8a8
def y6S:=0x3232323232323232
def y6T:=0xbbeebbeebbeebbee
def y6U:=0xbb22bb22bb22bb22
def y6V:=0xc3ccc3ccc3ccc3cc
def y6W:=0xf800f800f800f800
def y6X:=0x700070007000700
def y6Y:=0xf080f080f080f08
def y6Z:=0xf7f0f7f0f7f0f7f0
def y70:=0x7474747474747474
def y71:=0xbb88bb88bb88bb88
def y72:=0xf888f888f888f888
def y73:=0x7770777077707770
def y74:=0x88f888f888f888f8
def y75:=0x8f888f888f888f88
def y76:=0xf200f200f200f200
def y77:=0xd000d000d000d00
def y78:=0xf020f020f020f02
def y79:=0xfdf0fdf0fdf0fdf0
def y7a:=0xf222f222f222f222
def y7b:=0xddd0ddd0ddd0ddd0
def y7c:=0x2f222f222f222f22
def y7d:=0x3302330233023302
def y7e:=0x30fc30fc30fc30fc
def y7f:=0xfc0cfc0cfc0cfc0c
def y7g:=0xcfc0cfc0cfc0cfc0
def y7h:=0xfcc0fcc0fcc0fcc
def y7i:=0xf0ccf0ccf0ccf0cc
def y7j:=0x88a888a888a888a8
def y7k:=0xc4ccc4ccc4ccc4cc
def y7l:=0xa8aaa8aaa8aaa8aa
def y7m:=0xffa0ffa0ffa0ffa0
def y7n:=0x5f005f005f005f00
def y7o:=0xf0faf0faf0faf0fa
def y7p:=0xffc0ffc0ffc0ffc0
def y7q:=0x3f003f003f003f00
def y7r:=0x8a8a8a8a8a8a8a8a
def y7s:=0xff30ff30ff30ff30
def y7t:=0x30f030f030f030f0
def y7u:=0xf0c0f0c0f0c0f0c0
def y7v:=0xaaa0aaa0aaa0aaa0
def y7w:=0xaa0aaa0aaa0aaa0a
def y7x:=0xcc0ccc0ccc0ccc0c
def y7y:=0xc0c0c0c0c0c0c0c0
def y7z:=0xbbbabbbabbbabbba
def y7A:=0xffaaffaaffaaffaa
def y7B:=0x5500550055005500
def y7C:=0xafaaafaaafaaafaa
def y7D:=0xa0000000ffff5afa
def y7E:=0xefcf4acaefcf4aca
def y7F:=0xffff1b3bffff1a3a
def y7G:=0x1b3b1b3b00000000
def y7H:=0x55ff55ff4aea4aea
def y7I:=0x55ff55ff4aca4aca
def y7J:=0x103210321a3a1a3a
def y7K:=0xffff1a3affff1a3a
def y7L:=0x5fff5fff1a3a1a3a
def y7M:=0xf5f555f5f5f550f0
def y7N:=0xffffffffe0c0eaea
def y7O:=0x103010301a3a1a3a
def y7P:=0xffffffffeac8eac8
def y7Q:=0xeaeaeaea
def y7R:=0xaa000000bf3f0000
def y7S:=0x55ff55ff40ea40ea
def y7T:=0xffff0000f5d50000
def y7U:=0x1f3f1f3f1a3a1a3a
def y7V:=0xffff0022ffff0a2a
def y7W:=0x50f0f0f055fffafa
def y7X:=0x1133113312321232
def y7Y:=0xaa000000a5050000
def y7Z:=0xeac8eac8
def y80:=0xffffffff5afa5afa
def y81:=0x3232323210321032
def y82:=0xcacacacacacacaca
def y83:=0xcacacaca
def y84:=0x5afa5afa50fa50fa
def y85:=0xffff0000af050000
def y86:=0xffffffff50fa50fa
def y87:=0xaa00aa00ba32ba32
def y88:=0xaa000a00ffff0a0a
def y89:=0xffffffff5fff0a0a
def y8a:=0x55ff55ff0a0a0a0a
def y8b:=0x50f050f05afa5afa
def y8c:=0x55ff00005fff0a0a
def y8d:=0xa5050000a5050000
def y8e:=0x5fff0a0a
def y8f:=0xaa0a0a0affff0a0a
def y8g:=0xeac0eac0
def y8h:=0xeac0eac0e0c0e0c0
def y8i:=0xe0c0e0c0eac0eac0
def y8j:=0xe4cce4cce0c0e0c0
def y8k:=0xe0c0eac8e0c0eac8
def y8l:=0xeac8eac8e0c0e0c0
def y8m:=0xeaeaeaeae0c0e0c0
def y8n:=0xefcfefcfe0c0e0c0
def y8o:=0x2200220a2a0a2a
def y8p:=0x5fff5afa5fff5afa
def y8q:=0x50f0fafa
def y8r:=0x50f0a0a050f0a0a
def y8s:=0x55ffaaaa
def y8t:=0x50f0f0f050fafafa
def y8u:=0x1030ba301030ba30
def y8v:=0xffff55ffeecc44cc
def y8w:=0xa000f0f0aa00fafa
def y8x:=0x10301030ba30ba30
def y8y:=0xf0f0fafa50f050fa
def y8z:=0xffff0a00ffff0a0a
def y8A:=0xffff0aaaffff0a0a
def y8B:=0x55ffffff50f0fafa
def y8C:=0x10101010ba30ba30
def y8D:=0xaf0f0000af050000
def y8E:=0x8a008aaaaaaaaa
def y8F:=0xa000a00ba30ba30
def y8G:=0xba30ba30ba30
def y8H:=0xaaaaaa00a0aaaa
def y8I:=0xcccccccccacacaca
def y8J:=0xffccffcce0c0e0c0
def y8K:=0xf3f0f3f00000000
def y8L:=0x55ff55ff40cc40cc
def y8M:=0xffccffcceccceccc
def y8N:=0xaf00af00a000a000
def y8O:=0xaa00aa00fafafafa
def y8P:=0x50fa50fa
def y8Q:=0xfa00fa0afa0afa
def y8R:=0xfa000000ffff0000
def y8S:=0xfff5aa00fff5aa00
def y8T:=0xf5f5f5f50a0a0a0a
def y8U:=0xaa0aaa0a0a0a0a0a
def y8V:=0xa000a0a0a0a0a
def y8W:=0xefccefcc
def y8X:=0x4ecc4ecc4ecc4ecc
def y8Y:=0xe4cce4cce4cce4cc
def y8Z:=0x44444444eecceecc
def y90:=0xe0c0e0c
def y91:=0xf0f0f0f010301030
def y92:=0xe0c0eecce0c0eecc
def y93:=0xe0c0e0ceecceecc
def y94:=0xeecceecceecc
def y95:=0xffffffffeccceccc
def y96:=0xaaaaaaaa0aaa0aaa
def y97:=0x5fff0aaa5fff0aaa
def y98:=0x5fff5fff0aaa0aaa
def y99:=0x50f0faf050f0faf0
def y9a:=0xa00faf00a00faf0
def y9b:=0xfaf0faf00000faf0
def y9c:=0xf5fff5ffa0aaa0aa
def y9d:=0xf5fff5ffc4ccc4cc
def y9e:=0x50f0fafa50f0fafa
def y9f:=0xfafafafa50f050f0
def y9g:=0x50f050f040c040c0
def y9h:=0xffffffff50f0f0f0
def y9i:=0xba303030ba303030
def y9j:=0x55ffffff44cccccc
def y9k:=0xffffffffa000f0f0
def y9l:=0x55ff0000ffffaaaa
def y9m:=0xaa00ffffa000f0f0
def y9n:=0x55ff55ffaa00aa00
def y9o:=0x55ff00aaffffaaaa
def y9p:=0xba30ba3030303030
def y9q:=0x3133313330303030
def y9r:=0xaaa0aaa0a0a0a0a
def y9s:=0x2000200030303030
def y9t:=0x55ffffff0000aaaa
def y9u:=0x55ff55ffaaaaaaaa
def y9v:=0x75ff75ff30303030
def y9w:=0xaf0faa0aaf0faa0a
def y9x:=0xfaf0faf0fa50fa50
def y9y:=0xba300000ba300000
def y9z:=0xba30ba3000000000
def y9A:=0xa000a002a002a00
def y9B:=0xff00ff00f000a000
def y9C:=0xff00ff00f000f500
def y9D:=0xff00aa00f000a000
def y9E:=0xff00aa0fff0aaa
def y9F:=0xff00ff00f000fa00
def y9G:=0xff00ff00f500f000
def y9H:=0xff00ff00a000f000
def y9I:=0xaa00ff00a000f000
def y9J:=0xff55ff00f555f000
def y9K:=0xff30ff30ba30ba30
def y9L:=0xff00ff0aaa0aaa
def y9M:=0xff0f0000af0f0000
def y9N:=0xf0ff0000f5ff0000
def y9O:=0xf0f0f0f05a5a5a5a
def y9P:=0xff00ff00ba00ba00
def y9Q:=0xffffffffcfcfc0c0
def y9R:=0xfa00fa00ea00ea00
def y9S:=0xff00ff00a000aa00
def y9T:=0x555555555a5a5a5a
def y9U:=0xff00ff0afa0afa
def y9V:=0xff00ff00fa0afa0a
def y9W:=0xeecceeccefccefcc
def y9X:=0xffffffffaf00af00
def y9Y:=0xa0f0a0f0a0f0a0f0
def y9Z:=0xffff5500ffff5000
def ya0:=0xaaff0000afff0000
def ya1:=0xaaffaaaaafffaaaa
def ya2:=0xaa00aaaaa000aaaa
def ya3:=0xffff0f0ff0f0
def ya4:=0xfa00fa00f000fa00
def ya5:=0xafafafafa0a0a0a0
def ya6:=0xfa00fa0000000000
def ya7:=0xfffffffffa00fa00
def ya8:=0xfa00fa00
def ya9:=0x5ff05ff00000000
def yaa:=0xefccefccefccefcc
def yab:=0xaf00af0000000000
def yac:=0xaf00af00
def yad:=0xa000a000
def yae:=0xf0f0f0f0a000a000
def yaf:=0xf0f0f0f0a000a00
def yag:=0xaa00aa000a000a00
def yah:=0xaf0faf0faa00aa00
def yai:=0xffffaa00aa00aa00
def yaj:=0xfffffffff0f0a0a0
def yak:=0xffffaaaaf0f0a0a0
def yal:=0xfffffffff0f05050
def yam:=0xfffffffff5f5f0f0
def yan:=0xffffffffa0a0f0f0
def yao:=0xaaaaffffa0a0f0f0
def yap:=0xfff0fff0faf0faf0
def yaq:=0xf000f050f050f0
def yar:=0xf000f000a000a00
def yas:=0x2020202030303030
def yat:=0x7575757530303030
def yau:=0xcfcfc0c0cfcfc0c0
def yav:=0x3030ffff30303030
def yaw:=0xfffff0f0ccccc0c0
def yax:=0xf0ff0f00f0ff0f0
def yay:=0x5500550050005000
def yaz:=0xffffff00fffff000
def yaA:=0xff00000fff0000
def yaB:=0xf000f000
def yaC:=0xff00ff00f000ff00
def yaD:=0x3030000030303030
def yaE:=0x5f5f5f5f00000000
def yaF:=0xfffff0f0
def yaG:=0xf0f0f0f0f0f00000
def yaH:=0xf0f0f0f0f0f0000
def s0_T:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2:List (List Nat):=[[y1m,y4E,y0],[y3,y4,y2Z],[y3,y6O,y4],[y3,y6P,y0],[y6Q,y4,y0],[y6R,y4,y0],[y6S,y3,y0],[y8,y26,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:8=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[y1m,y3,y4,y0],[y3,y4,y4E,y0],[y1z,y3,y4,y0],[yK,y3,y4,y0],[y3,y4,y0,yn],[y8,y3,y4,y0],[ya,y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=8) (nx:=s0_x_2) (dH s0_P 10 10 [0x12345678]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3:=t16 s0_d_3
theorem s0_n_3:7=s0_d_3.length:=rfl
def s0_d_4:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4:LN true s0_T 4 s0_d_4:=lSF (nl:=7) (nx:=s0_x_3) (dH s0_P 12 15 [0x19a3b0b152b246]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 5:=lSr s0_B s0_l_4 (by decide +kernel)

def s1_T:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[]
def s1_d_2:List (List Nat):=[[y3,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 3:=lSr s1_B s1_l_2 (by decide +kernel)

def s2_T:=0x1a1a1a1a1a1a1a1a
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zC (mS (w:=0) s2_B s1_B s1_L (by decide +kernel)) zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,8,16]
def s2_QM:List Nat:=[1,4,32,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0]]
def s2_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=0) (nx:=[]) (dH s2_P 2 3 [0xe1]) s2_cfg (LN0 true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x3e3e3e3e3e3e3e3e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zC (mS (w:=0) s3_B s1_B s1_L (by decide +kernel)) zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,16,32]
def s3_QM:List Nat:=[1,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 1 1 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0]]
def s3_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=0) (nx:=[]) (dH s3_P 2 3 [0xe1]) s3_cfg (LN0 true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0x8e8e8e8e8e8e8e8e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,128]
def s4_QM:List Nat:=[1,16,32,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[]
def s4_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=lSr s4_B s4_l_3 (by decide +kernel)

def s5_T:=0xacacacacacacacac
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[4,8,32,128]
def s5_QM:List Nat:=[1,2,16,64]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[]
def s5_d_2:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2:LN true s5_T 2 s5_d_2:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 3:=lSr s5_B s5_l_2 (by decide +kernel)

def s6_T:=0x2e2e2e2e2e2e2e2e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,32]
def s6_QM:List Nat:=[1,16,64,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[]
def s6_d_2:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 3:=lSr s6_B s6_l_2 (by decide +kernel)

def s7_T:=0x8bf28bf28bf28bf2
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,5,[2,3,1],true),(0x5555555555555555,4,[2,1,3],false),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,3,1],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=1) s7_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s7_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s7_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s7_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) s7_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s7_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s7_B s1_B s1_L (by decide +kernel)) zN))))))
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(3,[]),(2,[]),(4,[]),(6,[]),(5,[]),(0,[(1,2,0)]),(0,[(3,2,0)]),(0,[(1,2,1)]),(0,[(3,2,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(2,2,0)]),(0,[(1,2,0),(0,3,1)]),(0,[(1,2,0),(2,3,1)]),(0,[(0,2,1)]),(0,[(1,2,1),(3,0,3)]),(0,[(0,0,1),(1,0,1)]),(0,[(2,0,1),(1,3,2)]),(0,[(3,0,1),(1,3,2)]),(0,[(0,2,1),(1,3,0)]),(0,[(3,0,1),(3,3,2)])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,4,5,6,7,8,9,11,15],[0,2,3,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,16,32,64,128,256,512,2048,32768]
def s7_QM:List Nat:=[1,4,8,1024,4096,8192,16384]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 25 25 127 9 7 128 0x102040810204081 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[5,2,4,6,0,1,10,38,14,12,40,92,29,30,33,41],[7,11,101,26,27,28,31,32,35,37,95,102,103,120,25,34],[39,42,44,90,93,119,46,62,63,75,13,80,97,98,111,114],[125,3,36,43,45,48,50,51,52,54,55,56,60,61,64,67],[70,71,73,74,76,77,79,82,83,84,85,86,87,88,89,91],[96,99,100,106,108,109,110,113,115,123,126,9,16,47,53,58],[59,65,72,81,104,105,117,118,121,122,124,127,128,129,130,131],[133,134,144,148,21,22,23,24,49,57,66,68,69,78,94,107],[112,116,132,135,136,137,138,139,140,141,142,143,145,146,151,154],[156,8,15,17,18,19,20,147,149,150,152,153,155]]
def s7_d_3:List (List Nat):=[[y30,y3,yA,yD],[y1m,y3,y1c,yD],[y1b,y3,y31,yA],[y1z,y3,y1c,yD],[y4F,y3,yA,y6],[y4G,y3,yA,y6],[y3,y4H,yA,y6],[y1Q,yA,y6,yD],[y1b,y1Q,yA,y6],[y4I,yA,y6,yD],[y3T,y3,y4,y6],[y3T,y3,y4,y1c],[y3T,y3,y4,yD],[y3,y4,y1c,yD],[y4J,y1Y,y0,y6],[y3,y2s,y1Z,y6],[y3,y20,y1Z,y6],[y3q,y6T,y0,y6],[yN,y6U,y0,y6],[yN,y32,y1d,y0],[y3q,y1Y,y0,y6],[y3,y6V,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3:=t16 s7_d_3
theorem s7_n_3:22=s7_d_3.length:=rfl
def s7_d_4_0:List (List Nat):=[[yN,y3,y0,y3r,y6],[y3,y4,y3r,y6,yD],[y1b,y3,y4,y3r,y6],[y3,y4,y0,y6W,y6],[y6X,y3,y4,y0,y6],[yH,y3,y4,y0,y4K],[y6Y,y3,y4,y0,y6],[y3,y4,y0,y6Z,y6],[y30,y3,y0,yA,y6],[y30,y3,y4,y0,yD],[yH,y30,y3,y4,y0],[y70,y3,y0,yA,y6],[y1m,y3,yA,y6,yD],[y1b,y1m,y3,yA,y6],[y1m,y3,y0,y1c,y6],[y27,y1m,y3,y0,y6],[yN,y3,y71,y0,y6],[y1m,y3,y0,y21,y6],[y3,y4,y0,y72,y6],[y1m,y3,y0,y3s,y6],[y73,y3,y4,y0,y6],[y2t,y1m,y3,y0,y6],[y74,y3,y4,y0,y6],[y1m,y3,y2s,y0,y6],[y75,y3,y4,y0,y6],[yN,y3,y0,y2Z,y6],[y3,y4,y1d,y2Z,y6],[yH,y3,y4,y2Z,y6],[y3,y4,y0,y76,y6],[y77,y3,y4,y0,y6],[yN,y3,y0,y3U],[y3,y4,y1d,y0,y3U],[y78,y3,y4,y0,y6],[y3,y31,y0,yA,y6],[y3,y4,y0,y79,y6],[y3,y4,y31,y1d,y0],[y1b,y3,y4,y31,y0],[y1z,y3,yA,y6,yD],[y1b,y1z,y3,yA,y6],[y1z,y3,y0,y1c,y6],[y1z,y3,y0,y21,y6],[y3,y4,y0,y7a,y6],[y3,y4,y7b,y0,y6],[y4F,y3,y4,y0,y6],[y7c,y3,y4,y0,y6],[y7d,y3,y0,y6],[yH,y3,y4,y0,y4L],[y3,y4,y0,y3V,yD]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0:LN true s7_T 4 s7_d_4_0:=lSF (nl:=22) (nx:=s7_x_3) (dH s7_P 50 75 [0x30e3c3c30e1c3b80f210b8f3af3a040441002e000331b90e02b9ba0b1b94f210ba11b12e203]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1:List (List Nat):=[[yH,y3,y4,y0,y3V],[y3,y4,y1d,yr,y6],[yH,y3,y4,yr,y6],[y5,y3,y2s,y0,y6],[y1b,yH,y5,y3,y4],[y7e,y3,y0,yA,y6],[y3,y1w,yA,y6,yD],[y1b,y3,y1w,yA,y6],[y1Q,y0,yA,y6],[yN,y3,yA,y6,yD],[y1b,yN,y3,yA,y6],[y2u,yN,y3,y0],[y3,y4,y0,y1c,yD],[y3,y4M,yA,y6,yD],[y2t,y3,yA,y6,yD],[y3,y4,y1c,yA,yD],[y3,y4,y1c,y6,yD],[y3,y4,y1c,yD],[y2u,y3,y4,yA,yD],[y27,y3,y4,y6,yD],[y3,y4,y1Z,y6,yD],[y3,y4,y7f,yA,y6],[y3,y4,yA,y6,yD],[y1b,y3,y4,y1c,y6],[y1b,y27,y3,y4,y6],[yH,y3,y4,y0,y1c],[y2u,yH,y3,y4,y0],[y3,y4,y1c,y1Z,y6],[y2H,y3,y4,y0,y6],[y3,y4,y0,y1c,y6],[y3,y4,y0,y21,y6],[yH,y3,y4,y0,y4N],[y3,y4,y0,y3W,yD],[yH,y3,y4,y0,y3W],[yN,y4J,y3,y0,y6],[y2v,yN,y1Y,y0,y6],[y2v,y2t,y3,y0,y6],[y2v,y3,y20,y0,y6],[y3,y4,y4O,y6,yD],[y3,y4,y7g,y6,yD],[y3,y4,y1d,y1Z,y6],[y1b,y3,y4,y1Z,y6],[yH,y3,y4,y1Z,y6],[y27,y3,y4,y1Z,y6],[y3q,y3,y0,y6],[y2H,y3,y1w,y0,y6],[y3,y1w,y0,y3s,y6],[y3,y1w,y4,y1d,yD]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1:LN true s7_T 4 s7_d_4_1:=lSF (nl:=22) (nx:=s7_x_3) (dH s7_P 60 85 [0x3300b2bb00bcb3bcbbb2b3323322c4bdb8bad7be770707007bd7070700c5c50e0f3b0a0b40f3b0b4c6017]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2:List (List Nat):=[[y4G,y3,y4,y0,y6],[y3,y4,y4H,y0,y6],[y3,y1w,y2s,y0,y6],[y3,y1w,y20,y0,y6],[y2H,yN,y3,y0,y6],[y7h,y3,y4,y0,y6],[y3,y4,y7i,y0,y6],[yN,y32,y0,y6],[y32,y4,y1d,y0,y6],[yH,y32,y4,y0,y6],[yN,y3,y0,y4P,y6],[yN,y3q,y3,y0,y6],[y2I,yN,y1Y,y0,y6],[y2I,yN,y3,y1d,y0],[y1Y,y4,y0,y21,y6],[y1Y,y3X,y4,y0,y6],[y1Q,y4,y0,y21,y6],[y1Q,y3X,y4,y0,y6],[y1Q,y4,y1d,y0,y6],[y1Q,y4,y0,y6,yD],[y1b,y1Q,y4,y0,y6],[yH,y1Q,y4,y0,y6],[y3,y4,y1d,y21,y6],[yH,y3,y4,y21,y6],[y3,y4,y3s,y6,yD],[y4Q,y3,y4,y6],[y4I,y4,y0,y6,yD],[y3,y4,y20,y6,yD],[y7j,y3,y2s,y0,y6],[yH,y4Q,y3,y4,y6],[y1b,y3,y4,y20,y6],[yH,y3,y3t,y0,y6],[yH,y3,y7k,y0,y6],[y4R,y3,y20,y0,y6],[yH,y7l,y4,y0,y6],[y27,y3,y4S,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2:LN true s7_T 4 s7_d_4_2:=lSF (nl:=22) (nx:=s7_x_3) (dH s7_P 47 70 [0x40e0b21bb0a1b4d80e2c73c73d900d9d8c722020220bc6020b3bd07c4f3c0cbb4f3ccb]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4:List (List Nat):=(s7_d_4_0 ++ (s7_d_4_1 ++ s7_d_4_2))
theorem s7_l_4:LN true s7_T 4 s7_d_4:=(LNa s7_l_4_0 (LNa s7_l_4_1 s7_l_4_2))
def s7_x_4:=t16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4:132=s7_d_4.length:=by decide +kernel
def s7_d_5_0:List (List Nat):=[[y3,y4,y0,y3r,y6],[y3,y4,y0,y6,y4K],[y30,y3,y4,y0,y6],[y1m,y3,y0,yA,y6],[yN,y1m,y3,y0,y6],[y1m,y3,y4,y1d,y0,y6],[y1m,y3,y4,y0,y6,yD],[y1b,y1m,y3,y4,y0,y6],[yH,y1m,y3,y4,y0,y6],[y3,y4,y0,y2Z,y6],[y3,y4,y0,y6,y3U],[y3,y4,y31,y0,y6],[y1z,y3,y0,yA,y6],[y1z,yN,y3,y0,y6],[y1z,y3,y4,y1d,y0,y6],[y1z,y3,y4,y0,y6,yD],[y1b,y1z,y3,y4,y0,y6],[yH,y1z,y3,y4,y0,y6],[y3,y4,y0,y6,y7m],[y7n,y3,y4,y0,y6],[y3,y4,y0,y6,y4L],[y3,y4,y0,y3V,y6],[y8,y3,y4,y0,y6,yD],[y8,yH,y3,y4,y0,y6],[y3,y4,y0,yr,y6],[y5,y3,y4,y1d,y0,y6],[y5,y3,y4,y0,y6,yD],[y1b,y5,y3,y4,y0,y6],[yH,y5,y3,y4,y0,y6],[y3,y4,y0,y7o,y6],[y3Y,y3,y4,y1d,y0,y6],[y3Y,yH,y3,y4,y0,y6],[y3,y4,y0,y6,y7p],[y7q,y3,y4,y0,y6],[y3,y1w,y0,yA,y6],[yN,y3,y0,yA,y6],[y3,y4,y0,yA,y6,yD],[y3,y4,yA,y6,yD],[y1b,y3,y4,yA,y6],[yH,y3,y4,y0,yA,y6],[y3,y4,y0,y1c,yA,y6],[y3,y4,y0,y1c,y6],[y3,y4,y0,y6,y3Z],[y2u,y3,y4,y0,yA,y6],[y2u,y3,y4,y0,y6],[y27,y3,y4,y0,y6],[y3,y4,y0,yA,y6],[y3,y4,y0,y6,y4N]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0:LN true s7_T 5 s7_d_5_0:=lSF (nl:=132) (nx:=s7_x_4) (dH s7_P 598 93 [0xeac300b8b9ba33b10e630e333b2133bb3306e00e41bcb110e1600660b30e0c4bd0e010d70b3b500220b50e0be7c5ab406e10c6a0e1c303360600d80140c70b8,0x13c4033d940be0cb0f221040da0b9170f3db10400ab2bd0e6f570e4db00dcddf2333de0e230e33e003df0e234f003133f3e330e7f240e01f25de100f01f020e2,0x1100110f240e0240b500cccdf032e040e1db003df3020e0f26220060f3f01dc1f00f0120033f0404cc022f401040203f02cd0f41de002dd10e91e50e51e50e11,0x10e330e330e53f053f0614140eb1414f27f07003f270404040404f06f074010ebf08ce41140401f08140b6cfcf0990f0903f0a014040ce1f0a0e680e53314418,0xb6330ea1e50e51e3001100110e4110f420200f0bd0330220f281221132210e3f0cf0d2e03f0e1021f0f30332becc11f0bf0c0f100f11f12f13c8f14b00c900b0,0x1e4001f431bf7cd11d0f0df15d120bf0320d2f1601201f12322c5f030404f21f2101012210f1701f150f0ff13c8f15d22204043322b7233b501010c02f142203,0x4e030e031e03010013e0f583323f0e3f16024e02002e0c12c0a2b0d10e61e00200bf1c03320e830e333f29133b733]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1:List (List Nat):=[[y3,y4,y0,y3W,y6],[y2v,yN,y3,y0,y6],[y2v,y3,y4,y0,y6,yD],[y2v,yH,y3,y4,y0,y6],[y7r,y4,y0,y6],[y3,y4,y0,y6,y7s],[y3,y4,y4O,y0,y6],[ya,y3,y4,y6,yD],[y3,y4,y0,y1Z,y6],[y3,y4,y1Z,y6],[y7t,y3,y4,y6],[yN,y3,y4,y0,y6],[y3,y1w,y0,y6,y28],[y3,y1w,y4,y1d,y0,y6],[y3,y1w,y4,y0,y6,yD],[y1b,y3,y1w,y4,y0,y6],[yH,y3,y1w,y4,y0,y6],[yN,y3,y0,y6,y28],[y3,y4,y1d,y0,y6,y28],[yH,y3,y4,y0,y6,y28],[y3,y4,y7u,y0,y6,y28],[y2H,y3,y4,y0,y6,y28],[y2H,y3,y4,y0,y6],[y32,y4,y0,y6],[y3,y4,y0,y4P,y6],[y3,y4,y0,y6,y28],[y2I,yN,y3,y0,y6],[y2I,y3,y4,y1d,y0,y6],[y2I,yH,y3,y4,y0,y6],[yN,y1Y,y4,y0,y6],[yN,y1Q,y4,y0,y6],[y1Q,y4,y0,y6],[yN,y3,y4,y0,y21,y6],[y3,y4,y0,y21,y6],[yN,y3,y3X,y4,y0,y6],[yN,y3,y4,y1d,y0,y6],[yN,y3,y4,y0,y6,yD],[y1b,yN,y3,y4,y0,y6],[yH,yN,y3,y4,y0,y6],[y3,y4,y0,y3s,y6],[yH,y3,y4,y0,y6],[y3,y4,y1d,y6,yD],[y7v,y3,y4,y0,y6,yD],[y3,y4M,y4,y0,y6,yD],[y2t,y3,y4,y0,y6,yD],[y2t,y3,y4,y0,y6],[yH,y3,y4,y0,y6,yD],[yH,y3,y4,y6,yD]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1:LN true s7_T 5 s7_d_5_1:=lSF (nl:=132) (nx:=s7_x_4) (dH s7_P 470 82 [0xeb1c112f2af180e0f440e02330f190e01100bf3f2a033c10f1a10b702f29f18f1b0ec1e10e11e104043203321e50404020211220d31e5d31e2bf1d31f450011,0xef20f1cc9d4f1dc01120ef40f17c9d4f46001eb0ea20440e0331c1210e120030e4303f2b3f2c330c001f1c1ca0c2c91f2df0b33c2f590f2ef1e0d41d00120f2,0xf0f1d12e00e33d533f1ff30b7331d53304400220331001f5af5a22f2cd5330ef30f31f3233f330e8f34003313310e4303133b73e0f47f2b3e00f31f34003f350,0xe2f363b6f32f30f363f1f8f330e02e0f482f4920662f192e0f352042e0f4a2f4b20e0200220ecf280e4f4cf4df4ef4ff48f4a221220c6f260404220302e0f50f,0x370110f49f4bc112202b6f4c1020f50120f369f4d1b0f2ef0c33f2d6020cff4e1d1f0d32001208f4ff371c7204041e1ca21e1f511c000204400220331e03113f,0x5bf511c231313f5233433c912f10339f5c1b00f1133024e0200330c1200110cb22f1a231e1f38b01e4]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2:List (List Nat):=[[y7w,y4,y0,y6],[y3,y4,y2s,y0,y6],[y3,y2s,y0,y6],[y3,y7x,y0,y6],[y3,y4,y0,y6,yD],[y1b,yH,y3,y4,y6],[yX,yH,y3,y4,y0,y6],[yH,y33,y3,y4,y0,y6],[y4R,yH,y3,y4,y0,y6],[yH,y3,y4,y20,y0,y6],[y3,y4,y20,y0,y6],[y27,yH,y3,y4,y0,y6],[yH,y3,y4S,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2:LN true s7_T 5 s7_d_5_2:=lSF (nl:=132) (nx:=s7_x_4) (dH s7_P 123 75 [0xef201e1da22f3902241e3f1e3321e10330f5d22f391e1f0933f391e1f1e3321e10ef401e10334bf103321e0313e1f5ef523e3f53d111f0a34f5ff60cef07804,0x82f1df18f540f5420f382f3a02242e0f1bf2f203b701001f38f5308f61f37d22f55b020f55]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5:List (List Nat):=(s7_d_5_0 ++ (s7_d_5_1 ++ s7_d_5_2))
theorem s7_l_5:LN true s7_T 5 s7_d_5:=(LNa s7_l_5_0 (LNa s7_l_5_1 s7_l_5_2))
def s7_x_5:=t16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5:109=s7_d_5.length:=by decide +kernel
def s7_d_6:List (List Nat):=[[y1m,y3,y4,y0,y6],[y1z,y3,y4,y0,y6],[yK,y3,y4,y0,y6],[y8,y3,y4,y0,y6],[y5,y3,y4,y0,y6],[y3Y,y3,y4,y0,y6],[y3,y7y,y4,y0,y6],[y3,y4,y0,yA,y6],[y2v,y3,y4,y0,y6],[ya,y3,y4,y0,y6],[y3,y1w,y4,y0,y6],[y3,y4,y0,y6,y28],[y2I,y3,y4,y0,y6],[yN,y3,y4,y0,y6],[y3,y4,y1d,y0,y6],[y3,y4,y0,y6,yD],[y1b,y3,y4,y0,y6],[yH,y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6:LN true s7_T 6 s7_d_6:=lSF (nl:=109) (nx:=s7_x_5) (dH s7_P 614 113 [0x45e145e0c35e015e0b85e0b955445e2445e14455d6d6bad6e5b1b2bbbcb3d6e05545e0c45e015e0bd5e0d75e34e35e14d62bed60e47c5ab4c60ea45e0d85e0c7,0x5e3445e41e10e11e45e00e445e0d95e0cb5e2445e2445e1410e41f221da5e30e5f3d0e01554e25e1445e1445e00e5dbdcddf230ebde0e0155445e14e35e240e5,0xdf33f000ef701e1f3e1e0f24101e20e11e10ba00be00b501002400b5b50b50b5001001e20f25202f010e01f02cc1cdf03f26f3f2f04f40f412f050eaf060e0f2,0x70e0f070ef2010e2f081ce1f091e1441e15f0a11f061e3f421e0f0b0e21e00f560f56001e001020211d01e00efb0f28f0c0e11f0d00f0e00f250e2f0f0e1f10f,0x11f12f130e2f200f20033f20002400f20f20020200f0f002c82f0ec8f1433b0c912f0421f43bf0e540e2f150e3d10e0100d20ef40f16f1733b7006c064240c10,0xf292c8d221f2af182f05f4410e1b100700606060602f010f082002c800f16f19f1af1bd3b2b6c5b61e04101e3dbb6dfb61e0f45101e3f10f14f17f191e2f1c11,0xd41e1bb9a919f229dc939f1d03430991f02ccce1d0f1133f1af4603f0430f2bf2c11d411cac2caf1cc21e4441e10f2d1e1f2ef1e1e10f2f1e2d5bccfb4cf1e1d,0xd33cf11cd1e0f1233f1b1e3f1ff3008e1f310f320f33f34f47f05f350cac2d51e0b38c6818da8f238f0081f03f091f13b0b7d311cac211f1f]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6:=t16 s7_d_6
theorem s7_n_6:18=s7_d_6.length:=rfl
def s7_d_7:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7:LN true s7_T 7 s7_d_7:=lSF (nl:=18) (nx:=s7_x_6) (dH s7_P 24 40 [0xc34b84b94ba4b14b24bbbcb3c4bdd7be7c5ab4c6]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 8:=lSr s7_B s7_l_7 (by decide +kernel)

def s8_T:=0x8bf2f3f28bf2f3f2
def s8_R:List Nat:=[0,1,2,3,4]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(0xffff0000ffff0000,8,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mS (w:=16) s8_B s7_B s7_L (by decide +kernel)) zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,4,5,6,7,8,9,12,13,14,15,17,20,21,22,23,24,25,27,31],[0,2,3,10,11,16,18,19,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[2,16,32,64,128,256,512,4096,8192,16384,32768,131072,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def s8_QM:List Nat:=[1,4,8,1024,2048,65536,262144,524288,0x4000000,0x10000000,0x20000000,0x40000000]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 25 25 4095 20 12 4096 (oL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24]]
def s8_d_8:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8:LN true s8_T 8 s8_d_8:=lSF (nl:=0) (nx:=[]) (dH s8_P 29 47 [0x123456789ab0e2b1b2b3b4b5b6b7b8e2b9babbbce3bde2]) s8_cfg (LN0 true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 9:=lSr s8_B s8_l_8 (by decide +kernel)

def s9_T:=0x88bbffe288bbffe2
def s9_R:List Nat:=[0,1,2,3,4]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[(0xf0f0f0f0f0f0f0f,8,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zC (mS (w:=0) s9_B s7_B s7_L (by decide +kernel)) zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,2,3,4,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s9_QM:List Nat:=[1,4,8,16,262144,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 13 13 4095 20 12 4096 (oL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12]]
def s9_d_8:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_8:LN true s9_T 8 s9_d_8:=lSF (nl:=0) (nx:=[]) (dH s9_P 16 23 [0x123e2456789ab0e2b1ef80]) s9_cfg (LN0 true s9_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 9:=lSr s9_B s9_l_8 (by decide +kernel)

def s10_T:=0x1e1e1e1e1e1e1e1e
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zC (mS (w:=0) s10_B s1_B s1_L (by decide +kernel)) zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,4,8,16]
def s10_QM:List Nat:=[1,32,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0]]
def s10_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=0) (nx:=[]) (dH s10_P 2 3 [0xe2]) s10_cfg (LN0 true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x8bfe8bfe8bfe8bfe
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x1111111111111111,3,[2,3],false),(0x505050505050505,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mS (w:=0) s11_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s11_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s11_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s11_B s1_B s1_L (by decide +kernel)) zN)))
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(3,[]),(1,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,15],[0,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,4,8,16,32,64,128,256,512,2048,32768]
def s11_QM:List Nat:=[1,1024,4096,8192,16384]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 4 4 31 11 5 32 0x4210842108421 0x7fffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[1,2,3,4,6,8,5,9,10,11,7,12,13,14,15,16],[17,18,19,0]]
def s11_d_2:List (List Nat):=[[yN,y4T,yA]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:1=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y2t,y3,yA,y6],[y3,y4,y1c,yD],[y3,y20,yA,y6],[y4U,y4,y0,y6],[yN,y1Y,yA,y6],[yN,y3,y1c,yA],[y2u,yN,y3,yA],[y3,y4,y1c,y3Z],[y4T,y4,yA,y6],[y4U,y4,yA,y6],[y7z,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=1) (nx:=s11_x_2) (dH s11_P 4 4 [0x33]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3:=t16 s11_d_3
theorem s11_n_3:11=s11_d_3.length:=rfl
def s11_d_4:List (List Nat):=[[yN,y3,y0,yA,y6],[y3,y4,yA,y6,yD],[yH,y3,y4,yA,y6],[y3,y4,y0,y1c,y6],[y27,y3,y4,y0,y6],[yN,y3,yA,y6],[y3,y4,y1c,yA,y6],[y3,y4,yA,y6,y3Z],[y2u,y3,y4,yA,y6],[y27,y3,y4,yA,y6],[y2H,y3,y4,y0,y6],[yN,y1Y,y4,y0,y6],[y1Y,y4,y0,y6],[y3,y4,y0,y21,y6],[y2t,y3,y4,y0,y6],[y3,y4,y20,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4:LN true s11_T 4 s11_d_4:=lSF (nl:=11) (nx:=s11_x_3) (dH s11_P 47 53 [0x1e0203604006a0050e0110e178017939b01108b1040500b200340]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4:=t16 s11_d_4
theorem s11_n_4:16=s11_d_4.length:=rfl
def s11_d_5:List (List Nat):=[[y3,y4,y0,y6,y7A],[y7B,y3,y4,y0,y6],[y3,y4,y0,yA,y6],[y3,y4,yA,y6],[ya,y3,y4,y6],[y3,y4,y0,y6,y28],[yN,y3,y4,y0,y6],[y3,y4,y0,y6,yD],[yH,y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5:LN true s11_T 5 s11_d_5:=lSF (nl:=16) (nx:=s11_x_4) (dH s11_P 121 24 [0x10e12020e51e5220e11e3001e020e31eb001e103001614a2250ed10e2789b0b1001e301eb0ec202122b2220b30b40e1221b5510e4370e020e01e061022b61e02,0x12e001e00b750221e1411211]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5:=t16 s11_d_5
theorem s11_n_5:9=s11_d_5.length:=rfl
def s11_d_6:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6:LN true s11_T 6 s11_d_6:=lSF (nl:=9) (nx:=s11_x_5) (dH s11_P 22 26 [0xb80e11e131614a0150708191b0]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 7:=lSr s11_B s11_l_6 (by decide +kernel)

def s12_T:=0x8bfefffe8bfefffe
def s12_R:List Nat:=[0,1,2,3,4]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(0xffff0000ffff0000,7,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=16) s12_B s11_B s11_L (by decide +kernel)) zN
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,27,31],[0,16,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def s12_QM:List Nat:=[1,65536,0x4000000,0x10000000,0x20000000,0x40000000]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 25 25 63 26 6 64 (oL [0x41041041041041,0x41041041041041,0x41041041]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffff]) s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24]]
def s12_d_7:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7:LN true s12_T 7 s12_d_7:=lSF (nl:=0) (nx:=[]) (dH s12_P 31 51 [0x123456789ab0e2b1b2b2b3b4b4b5b6b7b8e2b9babbbce3bde2]) s12_cfg (LN0 true s12_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 8:=lSr s12_B s12_l_7 (by decide +kernel)

def s13_T:=0x18b818b818b818b8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=8) s13_B s0_B s0_L (by decide +kernel)) zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[8,16,32,128,2048,4096]
def s13_QM:List Nat:=[1,2,4,64,256,512,1024,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8]]
def s13_d_5:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5:LN true s13_T 5 s13_d_5:=lSF (nl:=0) (nx:=[]) (dH s13_P 11 14 [0x123456778ef10]) s13_cfg (LN0 true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 6:=lSr s13_B s13_l_5 (by decide +kernel)

def s14_T:=0x188ab880188ab88
def s14_R:List Nat:=[0,1,2,3,4]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=0) s14_B s13_B s13_L (by decide +kernel)) zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,7,8,9,11,13,15,19,23,24],[0,1,2,4,5,6,10,12,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[8,128,256,512,2048,8192,32768,524288,0x800000,0x1000000]
def s14_QM:List Nat:=[1,2,4,16,32,64,1024,4096,16384,65536,131072,262144,0x100000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 5 5 0x3fffff 10 22 0x400000 (oL [0x100000400001,0x4000010000040,0x100000400001000,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,1,2,3,4]]
def s14_d_6:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6:LN true s14_T 6 s14_d_6:=lSF (nl:=0) (nx:=[]) (dH s14_P 7 11 [0x123e04efa1]) s14_cfg (LN0 true s14_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 7:=lSr s14_B s14_l_6 (by decide +kernel)

def s15_T:=0x2c2c2c2c2c2c2c2c
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mS (w:=1) s15_B s1_B s1_L (by decide +kernel)) zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[4,8,32]
def s15_QM:List Nat:=[1,2,16,64,128]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 1 1 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0]]
def s15_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=0) (nx:=[]) (dH s15_P 2 3 [0xe1]) s15_cfg (LN0 true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0x3ec03ec03ec03ec
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,4,[0,3,2],false),(0x505050505050505,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=0) s16_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s16_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s16_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s16_B s1_B s1_L (by decide +kernel)) zN)))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[4,8,32,64,128,256,512]
def s16_QM:List Nat:=[1,2,16,1024,2048,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0,1,2,3]]
def s16_d_5:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=0) (nx:=[]) (dH s16_P 14 18 [0x110e41e2002e73e1]) s16_cfg (LN0 true s16_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 6:=lSr s16_B s16_l_5 (by decide +kernel)

def s17_T:=0x3ecefec03ecefec
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(0xffff0000ffff0000,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=16) s17_B s16_B s16_L (by decide +kernel)) zN
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[2,3,5,6,7,8,9,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,12,16,17,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[4,8,32,64,128,256,512,1024,2048,8192,16384,32768,262144,524288,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def s17_QM:List Nat:=[1,2,16,4096,65536,131072,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 25 25 8191 19 13 8192 (oL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24]]
def s17_d_6:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6:LN true s17_T 6 s17_d_6:=lSF (nl:=0) (nx:=[]) (dH s17_P 35 55 [0x1122344567789ab0e2b1b2b2b3b4b4b5b6b7b8e2b9babbbce3bde2]) s17_cfg (LN0 true s17_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 7:=lSr s17_B s17_l_6 (by decide +kernel)

def s18_T:=0x188018801880188
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=0) s18_B s0_B s0_L (by decide +kernel)) zN
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[],[0]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[8,128,256]
def s18_QM:List Nat:=[1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[0,1,2,3,4]]
def s18_d_5:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=0) (nx:=[]) (dH s18_P 7 11 [0x123e04ef60]) s18_cfg (LN0 true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 6:=lSr s18_B s18_l_5 (by decide +kernel)

def s19_T:=0x7808000078080
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=1) s19_B s18_B s18_L (by decide +kernel)) zN
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[],[0]],[7,15,16,17,18],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[128,32768,65536,131072,262144]
def s19_QM:List Nat:=[1,2,4,8,16,32,64,256,512,1024,2048,4096,8192,16384,524288,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 1 1 0x7ffffff 5 27 0x8000000 (oL [0x40000008000001,0x1000000200000]) (oL [0xfffffffffffffff,0xfffffffffffffff,32767]) s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0]]
def s19_d_6:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6:LN true s19_T 6 s19_d_6:=lSF (nl:=0) (nx:=[]) (dH s19_P 2 5 [0xeff1]) s19_cfg (LN0 true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 7:=lSr s19_B s19_l_6 (by decide +kernel)

def s20_T:=0xbebebebebebebebe
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=0) s20_B s1_B s1_L (by decide +kernel)) zN
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,4,8,16,32,128]
def s20_QM:List Nat:=[1,64]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 1 1 3 6 2 4 1365 4095 s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[0]]
def s20_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=0) (nx:=[]) (dH s20_P 2 3 [0xe1]) s20_cfg (LN0 true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 4:=lSr s20_B s20_l_3 (by decide +kernel)

def s21_T:=0xacfaacfaacfaacfa
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[1,0,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zC (mS (w:=0) s21_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s21_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) s21_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) s21_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s21_B s5_B s5_L (by decide +kernel)) zN))))
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,3,4,5,6,7,10,11,13,15],[0,2,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[2,8,16,32,64,128,1024,2048,8192,32768]
def s21_QM:List Nat:=[1,4,256,512,4096,16384]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[1,2,5,0,3,4]]
def s21_d_3:List (List Nat):=[[y7C,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3:=t16 s21_d_3
theorem s21_n_3:1=s21_d_3.length:=rfl
def s21_d_4:List (List Nat):=[[yH,y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4:LN true s21_T 4 s21_d_4:=lSF (nl:=1) (nx:=s21_x_3) (dH s21_P 5 5 [0x23014]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4:=t16 s21_d_4
theorem s21_n_4:1=s21_d_4.length:=rfl
def s21_d_5:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5:LN true s21_T 5 s21_d_5:=lSF (nl:=1) (nx:=s21_x_4) (dH s21_P 13 15 [0x3e900110e414552]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 6:=lSr s21_B s21_l_5 (by decide +kernel)

def s22_T:=0xacccfafaacccfafa
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,16,18),(2,0,4),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=8) s22_B s21_B s21_L (by decide +kernel)) zN
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,18,19,22,23,26,27,29,31],[0,2,8,10,16,17,20,21,24,25,28,30])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[2,8,16,32,64,128,512,2048,4096,8192,16384,32768,262144,524288,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def s22_QM:List Nat:=[1,4,256,1024,65536,131072,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x40000000]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 21 21 4095 20 12 4096 (oL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20]]
def s22_d_6:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=lSF (nl:=0) (nx:=[]) (dH s22_P 26 41 [0x1234567e289ab0b1b2b3b4e2b5b5b6b7b8e0b9ec]) s22_cfg (LN0 true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 7:=lSr s22_B s22_l_6 (by decide +kernel)

def s23_T:=0x780078007800780
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=1) s23_B s0_B s0_L (by decide +kernel)) zN
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[],[0]],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[128,256,512,1024]
def s23_QM:List Nat:=[1,2,4,8,16,32,64,2048,4096,8192,16384,32768]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0]]
def s23_d_5:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5:LN true s23_T 5 s23_d_5:=lSF (nl:=0) (nx:=[]) (dH s23_P 2 5 [0xefb0]) s23_cfg (LN0 true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 6:=lSr s23_B s23_l_5 (by decide +kernel)

def s24_T:=0x6e6e6e6e6e6e6e6e
def s24_R:List Nat:=[0,1,2]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=4) s24_B s1_B s1_L (by decide +kernel)) zN
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[2,4,8,32,64]
def s24_QM:List Nat:=[1,16,128]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 1 1 7 5 3 8 4681 32767 s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0]]
def s24_d_3:List (List Nat):=[[y3,y4,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=lSF (nl:=0) (nx:=[]) (dH s24_P 2 3 [0xe1]) s24_cfg (LN0 true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 4:=lSr s24_B s24_l_3 (by decide +kernel)

def s25_T:=0x3efe3efe3efe3efe
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zC (mS (w:=0) s25_B s24_B s24_L (by decide +kernel)) zN
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s25_QM:List Nat:=[1,256,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[0]]
def s25_d_4:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4:LN true s25_T 4 s25_d_4:=lSF (nl:=0) (nx:=[]) (dH s25_P 2 3 [0xe5]) s25_cfg (LN0 true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 5:=lSr s25_B s25_l_4 (by decide +kernel)

def s26_T:=0xacccacccacccaccc
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=4) s26_B s5_B s5_L (by decide +kernel)) zN
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[],[2]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[4,8,64,128,1024,2048,8192,32768]
def s26_QM:List Nat:=[1,2,16,32,256,512,4096,16384]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[0]]
def s26_d_3:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3:LN true s26_T 3 s26_d_3:=lSF (nl:=0) (nx:=[]) (dH s26_P 1 1 [0x0]) s26_cfg (LN0 true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 4:=lSr s26_B s26_l_3 (by decide +kernel)

def s27_T:=0xaafcfcfcaafcfcfc
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,24,25),(1,0,2),(2,0,4),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(0x3333333333333333,4,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=0) s27_B s26_B s26_L (by decide +kernel)) zN
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[],[1],[3],[1,3]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,8,9,16,17,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s27_QM:List Nat:=[1,2,256,512,65536,131072,0x1000000,0x4000000,0x10000000,0x40000000]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 1 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,0x40100401]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[0]]
def s27_d_4:List (List Nat):=[[y3,y4,y0,y6,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=0) (nx:=[]) (dH s27_P 2 2 [0x0]) s27_cfg (LN0 true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 5:=lSr s27_B s27_l_4 (by decide +kernel)

def s28_T:=0x1efe1efe1efe1efe
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=0) s28_B s24_B s24_L (by decide +kernel)) zN
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048,4096]
def s28_QM:List Nat:=[1,256,8192,16384,32768]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0]]
def s28_d_4:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4:LN true s28_T 4 s28_d_4:=lSF (nl:=0) (nx:=[]) (dH s28_P 2 3 [0xe4]) s28_cfg (LN0 true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 5:=lSr s28_B s28_l_4 (by decide +kernel)

def s29_T:=0x80ee80ee80ee80ee
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zC (mS (w:=4) s29_B s4_B s4_L (by decide +kernel)) zN
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[],[0]],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,4,8,32,64,128,32768]
def s29_QM:List Nat:=[1,16,256,512,1024,2048,4096,8192,16384]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0]]
def s29_d_4:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4:LN true s29_T 4 s29_d_4:=lSF (nl:=0) (nx:=[]) (dH s29_P 2 3 [0xe3]) s29_cfg (LN0 true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 5:=lSr s29_B s29_l_4 (by decide +kernel)

def s30_T:=0xbefebefebefebefe
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=0) s30_B s24_B s24_L (by decide +kernel)) zN
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s30_QM:List Nat:=[1,256,16384]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0]]
def s30_d_4:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=0) (nx:=[]) (dH s30_P 2 3 [0xe7]) s30_cfg (LN0 true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 5:=lSr s30_B s30_l_4 (by decide +kernel)

def s31_T:=0x2acc2acc2acc2acc
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=1) s31_B s24_B s24_L (by decide +kernel)) zN
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[4,8,64,128,512,2048,8192]
def s31_QM:List Nat:=[1,2,16,32,256,1024,4096,16384,32768]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0]]
def s31_d_4:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=0) (nx:=[]) (dH s31_P 2 3 [0xe5]) s31_cfg (LN0 true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 5:=lSr s31_B s31_l_4 (by decide +kernel)

def s32_T:=0xeefaeefaeefaeefa
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[]
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zN
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s32_QM:List Nat:=[1,4,256,4096]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[]
def s32_d_3:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3:LN true s32_T 3 s32_d_3:=lSF (nl:=0) (nx:=[]) (dH s32_P 0 0 []) s32_cfg (LN0 true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 4:=lSr s32_B s32_l_3 (by decide +kernel)

def s33_T:=0xaafcaafcaafcaafc
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=0) s33_B s5_B s5_L (by decide +kernel)) zN
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[4,8,16,32,64,128,512,2048,8192,32768]
def s33_QM:List Nat:=[1,2,256,1024,4096,16384]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0]]
def s33_d_3:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3:LN true s33_T 3 s33_d_3:=lSF (nl:=0) (nx:=[]) (dH s33_P 1 1 [0x0]) s33_cfg (LN0 true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 4:=lSr s33_B s33_l_3 (by decide +kernel)

def s34_T:=0xa8aca8aca8aca8ac
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[]
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zN
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[4,8,32,128,2048,8192,32768]
def s34_QM:List Nat:=[1,2,16,64,256,512,1024,4096,16384]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[]
def s34_d_3:List (List Nat):=[[y3,y4,y0,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3:LN true s34_T 3 s34_d_3:=lSF (nl:=0) (nx:=[]) (dH s34_P 0 0 []) s34_cfg (LN0 true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 4:=lSr s34_B s34_l_3 (by decide +kernel)

def stop_T:=0xf5ff55ffefcf4aca
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,7,15),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0x3333333333333333,9,[4,2,5,0,3],false),(0xff00ff00ff00ff00,9,[4,2,1,5,0],false),(0xcccccccccccccccc,8,[4,2,5,0,3],false),(0x3300330033003300,8,[4,2,5,0],false),(0xaaaaaaaaaaaaaaaa,7,[3,5,1,2,4],true),(0xffff0000ffff,7,[1,5,2,0,3],false),(0xffff0000ffff0000,7,[0,3,5,1,2],true),(0xffffffff,7,[4,1,0,3,2],false),(0xcc00cc00cc00cc00,7,[4,2,5,0],false),(0x2222222222222222,6,[3,5,2,4],true),(0xaaaa0000aaaa0000,6,[3,5,1,2],true),(0x3333000033330000,6,[0,3,5,2],true),(0xff000000ff00,6,[1,5,2,0],false),(0xff000000ff000000,6,[0,5,1,2],true),(0xff00ff00,6,[4,1,0,2],false),(0xf0f0f0f0f0f0f0f,5,[4,0,5,3],false),(0xf0f0f0f0f0f0f0f0,5,[4,1,5,0,3],false),(0x303030303030303,5,[4,0,5,3],false),(0xc0c0c0c0c0c0c0c,5,[4,0,5,3],false),(0xcccc0000cccc,5,[2,5,0,3],false),(0x33333333,5,[0,4,3,2],false),(0xcccccccc,5,[4,0,2,3],false),(65535,5,[1,0,3,2],false),(0x5555555555555555,4,[5,1,4,2],false),(0xa0a0a0a0a0a0a0a0,4,[4,1,5,3],false),(0x55005500550055,4,[5,1,4,2],false),(0x5500550055005500,4,[5,1,4,2],false),(0xaaaa0000aaaa,4,[3,2,5,1],true),(0x3030303030303030,4,[4,5,0,3],false),(0xf000f000f000f00,4,[4,0,5],false),(0xf000f000f000f000,4,[4,1,5,0],false),(0xf0f00000f0f,4,[0,5,3],false),(0xf0f0f0f0,4,[4,1,0,3],false),(0xff000000ff,4,[5,1,0,2],false),(0xff00ff,4,[1,0,4,2],false),(0x300030003000300,4,[4,0,5],false),(0xc000c000c000c00,4,[4,0,5],false),(0x30300000303,4,[0,5,3],false),(0xc0c00000c0c,4,[0,5,3],false),(0x33003300,4,[0,4,2],false),(0xcc00cc00,4,[4,0,2],false),(52428,4,[0,2,3],false),(65280,4,[1,0,2],false),(0xaa00aa00aa00aa00,3,[5,2,4],true),(0x55555555,3,[1,4,2],false),(0x2020202020202020,3,[4,5,3],false),(0x2200220022002200,3,[5,2,4],true),(0x8800880088008800,3,[5,2,4],true),(0xa0a0a0a0,3,[4,1,3],false),(0x550055,3,[1,4,2],false),(0x3000300030003000,3,[4,5,0],false),(0xf000f000,3,[4,1,0],false),(255,3,[1,0,2],false),(0x30000000300,3,[0,5],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=2) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=8) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=1) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=16) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=10) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=1) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=17) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=16) stop_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=8) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=24) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=8) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) stop_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=4) stop_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=0) stop_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=2) stop_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=2) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=0) stop_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=2) stop_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=0) stop_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=0) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=5) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=0) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=8) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=1) stop_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=4) stop_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=8) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=12) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=0) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=4) stop_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=0) stop_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=0) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=8) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=10) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=2) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=8) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=10) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=2) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=8) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=9) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=5) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=9) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=11) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=5) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=12) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=12) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) stop_B s1_B s1_L (by decide +kernel)) zN)))))))))))))))))))))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,3,1)]),(4,[]),(1,[(0,4,1)]),(17,[]),(5,[]),(10,[]),(37,[]),(7,[]),(1,[(1,4,1)]),(0,[(1,3,1)]),(2,[]),(0,[(2,3,1)]),(1,[(2,4,1)]),(1,[(3,4,1)]),(0,[(3,3,1)]),(0,[(0,3,4)]),(0,[(0,3,0)]),(1,[(0,4,0)]),(22,[]),(1,[(1,4,0)]),(0,[(1,3,0)]),(1,[(2,4,0)]),(0,[(2,3,0)]),(1,[(3,4,0)]),(0,[(3,3,0)]),(1,[(0,4,3)]),(0,[(0,3,2)]),(1,[(1,4,3)]),(0,[(1,3,2)]),(0,[(2,3,2)]),(1,[(2,4,3)]),(1,[(3,4,3)]),(0,[(3,3,2)]),(1,[(3,2,1)]),(1,[(1,2,3)]),(0,[(0,1,0)]),(1,[(0,1,0)]),(0,[(1,1,0)]),(1,[(1,1,0)]),(1,[(2,1,0)]),(0,[(2,1,0)]),(1,[(3,1,0)]),(0,[(3,1,0)]),(0,[(0,1,2)]),(1,[(0,1,3)]),(0,[(1,1,2)]),(1,[(1,1,3)]),(0,[(2,1,2)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(0,[(3,1,2)]),(0,[(0,0,2)]),(1,[(0,0,3)]),(0,[(1,0,2)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(0,[(2,0,2)]),(1,[(3,0,3)]),(0,[(3,0,2)]),(18,[]),(1,[(0,4,1),(3,5,4)]),(7,[(0,2,4)]),(48,[]),(24,[]),(25,[]),(16,[]),(32,[]),(1,[(0,4,1),(1,5,3)]),(4,[(1,3,1)]),(0,[(0,3,1),(1,5,2)]),(10,[(1,3,1)]),(1,[(0,4,1),(2,5,3)]),(4,[(2,3,1)]),(2,[(0,3,1)]),(1,[(0,4,1),(3,5,3)]),(1,[(0,4,1),(1,4,1)]),(0,[(0,3,1),(0,3,4)]),(17,[(0,1,3)]),(7,[(0,2,3)]),(23,[]),(44,[]),(0,[(0,3,1),(0,3,2)]),(1,[(0,4,1),(0,4,3)]),(0,[(0,3,1),(2,3,2)]),(1,[(0,4,1),(2,4,3)]),(1,[(0,4,1),(3,2,1)]),(7,[(3,1,4)]),(4,[(3,2,3)]),(1,[(0,4,1),(1,2,3)]),(6,[(1,3,2)]),(4,[(1,2,1)]),(10,[(1,2,1)]),(0,[(0,3,1),(1,1,2)]),(1,[(0,4,1),(1,1,3)]),(1,[(0,4,1),(2,1,3)]),(0,[(1,3,1),(0,3,4)]),(2,[(1,3,1)]),(1,[(1,4,1),(3,2,1)]),(6,[(3,3,4)]),(10,[(3,2,3)]),(1,[(1,4,1),(1,2,3)]),(1,[(1,4,1),(0,1,3)]),(1,[(1,4,1),(1,1,3)]),(2,[(1,1,2)]),(6,[(1,4,2)]),(1,[(1,4,1),(2,1,3)]),(1,[(1,4,1),(3,1,3)]),(2,[(3,1,2)]),(6,[(3,4,2)]),(0,[(1,3,1),(0,5,4)]),(0,[(1,3,1),(2,5,2)]),(1,[(1,4,1),(2,5,3)]),(1,[(2,4,1),(1,5,2)]),(19,[]),(38,[]),(21,[]),(2,[(2,3,1)]),(0,[(2,3,1),(1,5,0)]),(1,[(2,4,1),(1,5,0)]),(1,[(2,4,1),(3,5,0)]),(0,[(2,3,1),(3,5,0)]),(0,[(2,3,1),(0,5,2)]),(10,[(3,3,1)]),(0,[(2,3,1),(1,5,2)]),(1,[(2,4,1),(1,5,3)]),(10,[(2,3,1)]),(0,[(2,3,1),(2,5,2)]),(1,[(2,4,1),(2,5,3)]),(0,[(2,3,1),(3,5,2)]),(1,[(2,4,1),(3,5,3)]),(10,[(0,3,1)]),(1,[(2,4,1),(3,4,1)]),(0,[(2,3,1),(0,3,4)]),(2,[(0,3,4)]),(0,[(2,3,1),(0,3,2)]),(2,[(0,3,2)]),(0,[(2,3,1),(2,3,2)]),(2,[(2,3,2)]),(9,[]),(1,[(2,4,1),(3,2,1)]),(1,[(2,4,1),(1,2,3)]),(1,[(2,4,1),(0,1,0)]),(0,[(2,3,1),(0,1,0)]),(2,[(3,1,0)]),(1,[(2,4,1),(3,1,0)]),(0,[(2,3,1),(3,1,0)]),(1,[(2,4,1),(0,1,3)]),(1,[(2,4,1),(1,1,3)]),(0,[(2,3,1),(1,1,2)]),(1,[(2,4,1),(2,1,3)]),(0,[(2,3,1),(2,1,2)]),(1,[(2,4,1),(3,1,3)]),(2,[(0,0,2)]),(1,[(2,4,1),(0,0,3)]),(1,[(2,4,1),(2,0,3)]),(0,[(3,3,1),(3,5,4)]),(35,[]),(0,[(3,3,1),(1,5,0)]),(1,[(3,4,1),(1,5,0)]),(0,[(3,3,1),(3,5,0)]),(1,[(3,4,1),(3,5,0)]),(0,[(3,3,1),(1,5,2)]),(1,[(3,4,1),(1,5,3)]),(1,[(3,4,1),(3,2,1)]),(1,[(3,4,1),(1,2,3)]),(1,[(3,4,1),(1,1,3)]),(1,[(3,4,1),(3,1,3)]),(1,[(1,4,2)]),(10,[(1,0,2)]),(4,[(1,0,2)]),(0,[(0,3,4),(0,5,1)]),(5,[(0,3,4)]),(10,[(0,0,3)]),(33,[]),(34,[]),(4,[(0,0,3)]),(0,[(0,3,4),(1,5,1)]),(46,[]),(10,[(1,0,3)]),(0,[(0,3,4),(2,5,1)]),(10,[(2,0,3)]),(4,[(3,0,3)]),(0,[(0,3,4),(3,5,1)]),(10,[(3,0,3)]),(37,[(0,0,2)]),(13,[]),(0,[(0,3,4),(0,5,0)]),(22,[(0,1,2)]),(0,[(0,3,4),(3,5,0)]),(0,[(0,3,4),(0,5,2)]),(10,[(0,0,1)]),(0,[(0,3,4),(1,5,2)]),(10,[(1,0,1)]),(4,[(1,0,1)]),(52,[]),(14,[]),(0,[(0,3,4),(2,5,2)]),(10,[(2,0,1)]),(4,[(2,0,1)]),(0,[(0,3,4),(3,5,2)]),(10,[(3,0,1)]),(0,[(0,3,4),(1,3,0)]),(12,[]),(0,[(0,3,4),(2,3,0)]),(0,[(0,3,4),(0,3,2)]),(0,[(0,3,4),(1,3,2)]),(0,[(0,3,4),(2,3,2)]),(0,[(0,3,4),(0,1,0)]),(0,[(0,3,4),(3,1,0)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,3,4),(2,1,2)]),(0,[(0,3,4),(3,1,2)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(2,0,2)]),(41,[]),(1,[(0,4,0),(3,2,1)]),(1,[(0,4,0),(1,2,3)]),(1,[(0,4,0),(1,1,3)]),(1,[(1,4,0),(3,2,1)]),(2,[(1,3,0)]),(1,[(1,4,0),(1,2,3)]),(1,[(1,4,0),(0,1,0)]),(0,[(1,3,0),(0,1,0)]),(0,[(1,3,0),(0,1,5)]),(1,[(1,4,0),(0,1,5)]),(0,[(1,3,0),(3,1,5)]),(1,[(1,4,0),(3,1,5)]),(1,[(1,4,0),(0,1,3)]),(1,[(1,4,0),(1,1,3)]),(1,[(1,4,0),(2,1,3)]),(1,[(1,4,0),(3,1,3)]),(0,[(1,3,0),(0,4,5)]),(0,[(1,3,0),(2,5,2)]),(1,[(1,4,0),(2,5,3)]),(1,[(2,4,0),(1,5,1)]),(0,[(2,3,0),(1,5,1)]),(1,[(2,4,0),(3,5,1)]),(1,[(2,4,0),(1,5,3)]),(0,[(2,3,0),(1,5,2)]),(49,[]),(27,[]),(2,[(2,3,0)]),(1,[(2,4,0),(3,2,1)]),(1,[(2,4,0),(1,2,3)]),(1,[(2,4,0),(3,1,0)]),(0,[(2,3,0),(3,1,0)]),(6,[(0,4,2)]),(1,[(2,4,0),(0,1,3)]),(1,[(2,4,0),(1,1,3)]),(0,[(2,3,0),(1,1,2)]),(6,[(2,4,2)]),(1,[(2,4,0),(2,1,3)]),(1,[(2,4,0),(3,1,3)]),(0,[(2,3,0),(3,1,2)]),(1,[(2,4,0),(2,0,3)]),(0,[(2,3,0),(2,0,2)]),(1,[(3,4,0),(1,5,1)]),(1,[(3,4,0),(3,5,1)]),(0,[(3,3,0),(3,5,4)]),(0,[(3,3,0),(1,5,2)]),(1,[(3,4,0),(1,5,3)]),(1,[(3,4,0),(3,2,1)]),(1,[(3,4,0),(1,2,3)]),(1,[(3,4,0),(1,1,3)]),(0,[(0,3,2),(1,5,1)]),(1,[(0,4,3),(1,5,1)]),(1,[(0,4,3),(3,5,1)]),(1,[(0,4,3),(3,2,1)]),(1,[(1,4,3),(3,2,1)]),(2,[(1,3,2)]),(1,[(1,4,3),(1,2,3)]),(1,[(1,4,3),(1,1,3)]),(0,[(1,3,2),(1,1,2)]),(1,[(1,4,3),(2,1,3)]),(1,[(1,4,3),(0,1,5)]),(0,[(1,3,2),(3,1,5)]),(1,[(1,4,3),(3,1,5)]),(0,[(1,3,2),(0,4,5)]),(0,[(2,3,2),(1,5,1)]),(1,[(2,4,3),(1,5,1)]),(1,[(2,4,3),(3,5,1)]),(0,[(2,3,2),(0,5,0)]),(1,[(2,4,3),(3,5,0)]),(1,[(2,4,3),(3,2,1)]),(1,[(2,4,3),(1,2,3)]),(1,[(2,4,3),(0,1,0)]),(0,[(2,3,2),(0,1,0)]),(1,[(2,4,3),(3,1,0)]),(1,[(2,4,3),(1,1,3)]),(0,[(2,3,2),(1,1,2)]),(1,[(2,4,3),(2,1,3)]),(1,[(2,4,3),(2,0,3)]),(0,[(2,3,2),(2,0,2)]),(0,[(3,3,2),(1,5,1)]),(1,[(3,4,3),(1,5,1)]),(1,[(3,4,3),(3,5,1)]),(0,[(3,3,2),(3,5,1)]),(0,[(3,3,2),(3,5,4)]),(0,[(3,3,2),(1,5,0)]),(1,[(3,4,3),(1,5,0)]),(0,[(3,3,2),(3,5,0)]),(1,[(3,4,3),(3,5,0)]),(1,[(3,4,3),(3,2,1)]),(1,[(3,2,1),(1,5,3)]),(1,[(3,2,1),(0,1,0)]),(1,[(3,2,1),(1,1,0)]),(1,[(3,2,1),(2,1,0)]),(11,[]),(1,[(3,2,1),(3,1,0)]),(1,[(3,2,1),(0,1,3)]),(1,[(3,2,1),(1,1,3)]),(1,[(3,2,1),(2,1,3)]),(1,[(3,2,1),(3,1,3)]),(1,[(3,2,1),(0,0,3)]),(1,[(3,2,1),(1,0,3)]),(1,[(3,2,1),(2,0,3)]),(1,[(3,2,1),(3,0,3)]),(1,[(1,2,3),(0,1,0)]),(1,[(1,2,3),(1,1,0)]),(1,[(1,2,3),(2,1,0)]),(1,[(1,2,3),(3,1,0)]),(1,[(1,2,3),(1,1,3)]),(1,[(1,2,3),(2,1,3)]),(1,[(1,2,3),(3,1,3)]),(1,[(1,2,3),(0,1,5)]),(7,[(0,4,1)]),(1,[(1,2,3),(1,0,3)]),(1,[(1,2,3),(2,0,3)]),(1,[(0,1,0),(2,4,5)]),(0,[(0,1,0),(2,3,5)]),(1,[(0,1,0),(1,5,3)]),(0,[(0,1,0),(1,5,2)]),(1,[(0,1,0),(1,1,0)]),(1,[(0,1,0),(1,1,3)]),(0,[(0,1,0),(1,1,2)]),(1,[(0,1,0),(2,1,3)]),(0,[(0,1,0),(1,0,2)]),(1,[(0,1,0),(1,0,3)]),(1,[(1,1,0),(1,1,3)]),(1,[(1,1,0),(3,1,3)]),(1,[(1,1,0),(2,5,3)]),(0,[(2,1,0),(1,5,2)]),(1,[(2,1,0),(1,5,3)]),(1,[(2,1,0),(3,1,0)]),(1,[(2,1,0),(1,1,3)]),(1,[(2,1,0),(3,1,3)]),(1,[(2,1,0),(2,0,3)]),(1,[(3,1,0),(3,5,4)]),(0,[(3,1,0),(3,5,3)]),(1,[(3,1,0),(1,5,3)]),(0,[(3,1,0),(1,5,2)]),(1,[(3,1,0),(1,1,3)]),(0,[(3,1,0),(1,1,2)]),(1,[(3,1,0),(2,1,3)]),(1,[(0,1,3),(2,4,5)]),(0,[(0,1,2),(2,3,5)]),(1,[(0,1,3),(1,1,3)]),(1,[(1,1,3),(0,4,5)]),(0,[(1,1,2),(0,3,5)]),(1,[(1,1,3),(1,4,5)]),(0,[(1,1,2),(1,3,5)]),(1,[(1,1,3),(2,4,5)]),(0,[(1,1,2),(2,3,5)]),(1,[(1,1,3),(3,4,5)]),(0,[(1,1,2),(3,3,5)]),(1,[(1,1,3),(3,2,5)]),(1,[(1,1,3),(2,1,3)]),(0,[(1,1,2),(0,4,5)]),(30,[]),(7,[(0,3,4)]),(51,[]),(0,[(1,1,2),(1,0,2)]),(1,[(1,1,3),(1,0,3)]),(1,[(1,1,3),(2,0,3)]),(1,[(1,1,3),(0,0,5)]),(0,[(1,1,2),(1,0,5)]),(1,[(1,1,3),(1,0,5)]),(1,[(1,1,3),(2,0,5)]),(1,[(1,1,3),(3,0,5)]),(0,[(1,1,2),(3,0,5)]),(0,[(2,1,2),(1,5,3)]),(1,[(2,1,3),(1,5,4)]),(0,[(2,1,2),(3,5,3)]),(1,[(2,1,3),(3,5,4)]),(1,[(2,1,3),(2,5,2)]),(1,[(2,1,3),(3,1,3)]),(1,[(2,1,3),(1,0,3)]),(1,[(3,1,3),(3,5,4)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,2),(1,5,0)]),(1,[(3,1,3),(1,5,0)]),(1,[(3,1,3),(3,5,0)]),(0,[(3,1,2),(3,5,0)]),(1,[(0,0,3),(2,4,5)]),(0,[(0,0,2),(2,3,5)]),(1,[(0,0,3),(1,1,5)]),(1,[(0,0,3),(2,1,5)]),(1,[(1,0,3),(0,1,5)]),(1,[(1,0,3),(3,1,5)]),(0,[(1,0,2),(3,1,5)]),(1,[(2,0,3),(3,5,4)]),(0,[(2,0,2),(3,5,3)]),(1,[(2,0,3),(1,5,1)]),(1,[(2,0,3),(3,5,1)]),(0,[(3,0,2),(1,5,1)]),(1,[(3,0,3),(1,5,1)]),(0,[(3,0,2),(3,5,1)]),(1,[(3,0,3),(3,5,1)]),(0,[(0,3,1),(1,5,2),(0,3,4)]),(1,[(0,4,1),(1,5,3),(3,2,1)]),(1,[(0,4,1),(1,5,3),(1,2,3)]),(0,[(0,3,1),(1,5,2),(0,4,6)]),(10,[(1,3,1),(0,0,4)]),(17,[(0,3,2)]),(1,[(0,4,1),(1,4,1),(3,5,6)]),(2,[(0,3,1),(0,3,4)]),(6,[(0,0,1),(1,5,3)]),(5,[(0,3,4),(1,5,0)]),(3,[(0,3,1)]),(0,[(0,3,1),(0,3,4),(3,6,1)]),(15,[(0,1,3)]),(45,[]),(0,[(0,3,1),(0,3,4),(1,1,2)]),(1,[(0,4,1),(1,2,3),(1,1,3)]),(1,[(0,4,1),(1,1,3),(3,5,6)]),(5,[(1,2,1),(0,4,5)]),(0,[(0,3,1),(1,1,2),(0,4,6)]),(18,[(0,1,3)]),(1,[(1,4,1),(1,4,2)]),(36,[]),(43,[]),(2,[(1,3,1),(0,3,4)]),(0,[(1,3,1),(0,3,4),(0,6,1)]),(5,[(1,3,2),(0,3,4)]),(6,[(0,0,1),(0,5,4)]),(0,[(1,3,1),(0,3,4),(2,6,1)]),(6,[(0,0,1),(2,5,4)]),(1,[(1,4,1),(3,4,1)]),(6,[(0,0,1),(3,5,4)]),(0,[(1,3,1),(0,3,4),(3,6,5)]),(29,[]),(0,[(1,3,1),(0,3,4),(0,6,2)]),(6,[(0,0,1),(0,5,2)]),(47,[]),(0,[(1,3,1),(0,3,4),(1,6,2)]),(6,[(0,0,1),(1,5,2)]),(0,[(1,3,1),(0,3,4),(2,6,2)]),(6,[(0,0,1),(2,5,2)]),(6,[(0,0,1),(3,5,2)]),(3,[(1,3,1)]),(6,[(0,0,1),(0,4,2)]),(0,[(1,3,1),(0,3,4),(1,1,2)]),(0,[(1,3,1),(0,3,4),(3,1,2)]),(6,[(0,0,1),(3,4,2)]),(0,[(1,3,1),(0,3,4),(2,5,2)]),(1,[(1,4,1),(3,2,1),(1,6,3)]),(6,[(3,3,4),(1,5,2)]),(28,[]),(2,[(1,3,1),(0,5,4)]),(1,[(1,4,1),(3,2,1),(2,5,3)]),(2,[(1,3,1),(2,5,2)]),(1,[(1,4,1),(1,2,3),(1,1,3)]),(1,[(1,4,1),(1,2,3),(3,1,3)]),(20,[]),(1,[(1,4,1),(1,2,3),(0,1,6)]),(1,[(1,4,1),(1,2,3),(2,5,3)]),(1,[(1,4,1),(1,2,3),(0,5,6)]),(1,[(1,4,1),(0,1,3),(3,6,5)]),(5,[(1,3,2),(0,5,4)]),(1,[(1,4,1),(1,1,3),(0,4,6)]),(0,[(1,3,1),(1,1,2),(0,5,4)]),(1,[(1,4,1),(1,1,3),(2,5,3)]),(0,[(1,3,1),(1,1,2),(0,4,6)]),(2,[(1,1,2),(0,4,5)]),(6,[(1,4,2),(0,1,5)]),(1,[(1,4,1),(2,1,3),(3,6,5)]),(1,[(1,4,1),(3,1,3),(3,6,4)]),(1,[(1,4,1),(3,1,3),(3,6,0)]),(0,[(1,3,1),(3,1,2),(0,5,4)]),(1,[(1,4,1),(3,1,3),(2,5,3)]),(0,[(1,3,1),(0,5,4),(3,1,6)]),(0,[(1,3,1),(0,5,4),(0,6,2)]),(0,[(1,3,1),(0,5,4),(2,6,2)]),(1,[(1,4,1),(2,5,3),(2,6,2)]),(1,[(2,4,1),(1,5,2),(1,5,0)]),(2,[(2,3,1),(1,5,0)]),(1,[(2,4,1),(1,5,2),(3,5,0)]),(1,[(2,4,1),(1,5,2),(1,5,3)]),(2,[(2,3,1),(1,5,2)]),(2,[(2,3,1),(2,5,2)]),(38,[(0,0,2)]),(2,[(2,3,1),(0,3,4)]),(3,[(2,3,1)]),(1,[(2,4,1),(1,5,2),(2,6,3)]),(10,[(2,3,2),(1,4,1)]),(1,[(2,4,1),(1,5,2),(1,1,3)]),(2,[(2,3,1),(1,1,2)]),(1,[(2,4,1),(1,5,2),(2,1,3)]),(0,[(2,3,1),(0,5,0),(0,3,4)]),(1,[(2,4,1),(1,5,0),(1,5,3)]),(1,[(2,4,1),(1,5,0),(3,5,3)]),(0,[(2,3,1),(1,5,0),(0,3,4)]),(9,[(2,2,3)]),(1,[(2,4,1),(1,5,0),(3,2,1)]),(1,[(2,4,1),(1,5,0),(1,2,3)]),(1,[(2,4,1),(1,5,0),(1,1,3)]),(0,[(2,3,1),(1,5,0),(1,1,2)]),(1,[(2,4,1),(1,5,0),(2,1,3)]),(1,[(2,4,1),(1,5,0),(0,1,3)]),(1,[(2,4,1),(1,5,0),(3,1,3)]),(0,[(2,3,1),(3,5,0),(0,3,4)]),(13,[(2,0,3)]),(5,[(2,3,2),(0,3,4)]),(31,[(0,0,2)]),(1,[(2,4,1),(3,5,0),(1,5,3)]),(9,[(0,2,3)]),(1,[(2,4,1),(3,5,0),(3,2,1)]),(1,[(2,4,1),(3,5,0),(1,2,3)]),(0,[(2,3,1),(3,5,0),(1,1,2)]),(1,[(2,4,1),(3,5,0),(1,1,3)]),(1,[(2,4,1),(3,5,0),(2,1,3)]),(0,[(2,3,1),(0,5,2),(0,3,4)]),(0,[(2,3,1),(1,5,2),(0,3,4)]),(1,[(2,4,1),(1,5,3),(1,1,3)]),(1,[(2,4,1),(1,5,3),(3,2,1)]),(1,[(2,4,1),(1,5,3),(1,2,3)]),(1,[(2,4,1),(1,5,3),(1,2,6)]),(10,[(2,3,1),(3,2,4)]),(0,[(2,3,1),(1,5,2),(0,1,0)]),(1,[(2,4,1),(1,5,3),(3,1,3)]),(0,[(2,3,1),(2,5,2),(3,6,4)]),(0,[(2,3,1),(2,5,2),(0,3,4)]),(1,[(2,4,1),(2,5,3),(1,6,2)]),(10,[(1,3,1),(2,4,2)]),(26,[]),(0,[(2,3,1),(2,5,2),(1,6,0)]),(1,[(2,4,1),(2,5,3),(1,6,0)]),(1,[(2,4,1),(2,5,3),(3,6,0)]),(1,[(2,4,1),(2,5,3),(3,2,1)]),(1,[(2,4,1),(2,5,3),(1,2,3)]),(10,[(1,3,1),(1,2,1)]),(0,[(2,3,1),(2,5,2),(0,1,0)]),(0,[(2,3,1),(3,5,2),(0,3,4)]),(1,[(2,4,1),(3,5,3),(1,1,3)]),(1,[(2,4,1),(3,4,1),(1,5,6)]),(2,[(0,3,4),(3,5,1)]),(0,[(2,3,1),(0,3,4),(0,3,2)]),(0,[(2,3,1),(0,3,4),(2,3,2)]),(2,[(0,3,4),(2,3,2)]),(0,[(2,3,1),(0,3,4),(1,1,2)]),(1,[(2,4,1),(1,4,2)]),(6,[(0,0,1),(1,5,4)]),(0,[(2,3,1),(0,3,4),(1,6,1)]),(1,[(2,4,1),(1,4,1)]),(0,[(2,3,1),(0,3,4),(3,6,1)]),(0,[(2,3,1),(0,3,4),(0,6,0)]),(1,[(2,4,1),(3,4,0)]),(0,[(2,3,1),(0,3,4),(3,6,0)]),(0,[(2,3,1),(0,3,4),(1,6,2)]),(0,[(2,3,1),(0,3,4),(2,6,2)]),(0,[(2,3,1),(0,3,4),(0,1,0)]),(0,[(2,3,1),(0,3,4),(3,1,0)]),(0,[(2,3,1),(0,3,4),(2,1,2)]),(0,[(2,3,1),(0,3,4),(3,1,2)]),(1,[(2,4,1),(3,2,1),(1,6,3)]),(9,[(1,2,1)]),(1,[(2,4,1),(3,2,1),(1,1,3)]),(1,[(2,4,1),(3,2,1),(2,1,3)]),(1,[(2,4,1),(1,2,3),(3,5,6)]),(10,[(1,2,1),(0,3,4)]),(1,[(2,4,1),(1,2,3),(1,1,3)]),(1,[(2,4,1),(1,2,3),(2,1,3)]),(1,[(2,4,1),(1,2,3),(3,1,3)]),(1,[(2,4,1),(1,2,3),(0,1,6)]),(0,[(2,3,1),(0,1,0),(1,6,2)]),(1,[(2,4,1),(1,1,3),(2,1,3)]),(0,[(2,3,1),(1,1,2),(0,4,6)]),(1,[(2,4,1),(1,1,3),(0,4,6)]),(0,[(2,3,1),(1,1,2),(0,3,6)]),(1,[(2,4,1),(1,1,3),(3,4,6)]),(0,[(2,3,1),(1,1,2),(3,3,6)]),(1,[(2,4,1),(1,1,3),(3,2,6)]),(1,[(2,4,1),(2,1,3),(1,6,5)]),(1,[(2,4,1),(2,1,3),(2,6,2)]),(1,[(2,4,1),(3,1,3),(3,6,0)]),(1,[(2,4,1),(0,0,3),(1,5,6)]),(1,[(2,4,1),(0,0,3),(1,1,6)]),(1,[(2,4,1),(0,0,3),(2,1,6)]),(1,[(2,4,1),(2,0,3),(1,6,5)]),(1,[(3,4,1),(2,5,2)]),(0,[(3,3,1),(3,5,4),(2,6,2)]),(3,[(3,3,1)]),(1,[(3,4,1),(1,5,0),(3,2,1)]),(1,[(3,4,1),(1,5,0),(1,2,3)]),(1,[(3,4,1),(1,5,0),(1,1,3)]),(1,[(3,4,1),(1,5,0),(3,1,3)]),(1,[(3,4,1),(3,5,0),(1,1,3)]),(1,[(3,4,1),(1,5,3),(3,2,1)]),(1,[(3,4,1),(1,5,3),(1,2,3)]),(1,[(3,4,1),(3,2,1),(1,6,3)]),(0,[(3,3,1),(1,1,2),(0,4,6)]),(2,[(0,3,4),(0,5,1)]),(10,[(1,0,2),(1,0,3)]),(2,[(0,3,4),(2,5,1)]),(10,[(1,0,2),(2,0,3)]),(13,[(1,0,2)]),(2,[(0,3,4),(0,5,0)]),(11,[(0,0,1)]),(41,[(0,0,2)]),(2,[(0,3,4),(0,5,2)]),(10,[(1,0,2),(0,0,1)]),(1,[(1,4,2),(1,4,3)]),(14,[(1,2,1)]),(2,[(0,3,4),(2,5,2)]),(12,[(1,3,0)]),(2,[(0,3,4),(1,3,0)]),(1,[(1,4,2),(2,4,0)]),(2,[(0,3,4),(2,3,0)]),(2,[(0,3,4),(0,3,2)]),(2,[(0,3,4),(1,3,2)]),(1,[(1,4,2),(2,4,3)]),(3,[(2,3,2)]),(1,[(1,4,2),(0,5,1)]),(10,[(1,0,2),(0,4,3)]),(4,[(1,0,2),(0,5,3)]),(21,[(0,1,3)]),(1,[(1,4,2),(2,5,3)]),(10,[(1,0,2),(2,4,1)]),(4,[(1,0,2),(2,5,1)]),(1,[(1,4,2),(0,1,0)]),(2,[(0,3,4),(0,1,0)]),(2,[(0,3,4),(3,1,0)]),(1,[(1,4,2),(3,1,0)]),(1,[(1,4,2),(1,1,3)]),(2,[(0,3,4),(1,1,2)]),(2,[(0,3,4),(2,1,2)]),(1,[(1,4,2),(2,1,3)]),(2,[(0,3,4),(3,1,2)]),(1,[(1,4,2),(2,0,3)]),(0,[(0,3,4),(0,5,1),(3,6,3)]),(0,[(0,3,4),(0,5,1),(1,6,2)]),(10,[(0,0,3),(1,4,1)]),(4,[(0,0,3),(1,5,1)]),(0,[(0,3,4),(0,5,1),(3,6,2)]),(10,[(0,0,3),(3,4,1)]),(2,[(0,3,4),(1,5,1)]),(12,[(0,3,2)]),(0,[(0,3,4),(0,5,1),(1,3,2)]),(0,[(0,3,4),(0,5,1),(2,3,2)]),(4,[(0,0,3),(3,2,3)]),(0,[(0,3,4),(0,5,1),(1,1,2)]),(13,[(1,0,3)]),(14,[(1,2,3)]),(1,[(1,4,1),(2,4,3)]),(1,[(1,4,1),(2,4,0)]),(0,[(0,3,4),(1,5,1),(2,3,0)]),(0,[(0,3,4),(1,5,1),(2,3,2)]),(1,[(1,4,1),(3,2,5)]),(10,[(1,0,3),(3,2,4)]),(1,[(1,4,1),(0,5,0)]),(0,[(0,3,4),(1,5,1),(2,6,2)]),(10,[(1,0,3),(2,4,1)]),(0,[(0,3,4),(2,5,1),(3,6,3)]),(53,[]),(10,[(2,0,3),(1,4,2)]),(0,[(0,3,4),(2,5,1),(1,6,0)]),(0,[(0,3,4),(2,5,1),(3,6,0)]),(0,[(0,3,4),(2,5,1),(2,3,0)]),(10,[(2,0,3),(3,2,3)]),(0,[(0,3,4),(2,5,1),(1,1,2)]),(0,[(0,3,4),(3,5,1),(1,6,0)]),(0,[(0,3,4),(3,5,1),(3,6,0)]),(0,[(0,3,4),(3,5,1),(1,6,2)]),(0,[(0,3,4),(3,5,1),(3,6,2)]),(0,[(0,3,4),(3,5,1),(0,5,2)]),(1,[(3,4,1),(0,4,3)]),(14,[(3,2,3)]),(1,[(3,4,1),(2,4,3)]),(0,[(0,3,4),(3,5,1),(2,3,2)]),(1,[(0,4,0),(1,5,1)]),(1,[(0,4,0),(3,5,1)]),(4,[(0,0,4),(3,5,3)]),(0,[(0,3,4),(0,5,0),(1,6,2)]),(0,[(0,3,4),(0,5,0),(1,3,0)]),(0,[(0,3,4),(0,5,0),(2,3,2)]),(13,[(3,2,3)]),(13,[(1,2,1)]),(13,[(1,3,1)]),(0,[(0,3,4),(3,5,0),(1,6,2)]),(0,[(0,3,4),(3,5,0),(2,3,0)]),(0,[(0,3,4),(3,5,0),(2,3,2)]),(0,[(0,3,4),(0,5,2),(1,6,1)]),(0,[(0,3,4),(0,5,2),(2,3,0)]),(0,[(0,3,4),(1,5,2),(2,3,0)]),(0,[(0,3,4),(1,5,2),(2,3,2)]),(1,[(1,4,3),(2,4,3)]),(2,[(0,3,4),(1,5,2)]),(1,[(1,4,3),(1,2,5)]),(0,[(0,3,4),(1,5,2),(1,1,2)]),(0,[(0,3,4),(1,5,2),(3,1,2)]),(0,[(0,3,4),(2,5,2),(1,6,1)]),(10,[(2,0,1),(1,4,3)]),(42,[]),(0,[(0,3,4),(2,5,2),(1,3,0)]),(0,[(0,3,4),(2,5,2),(2,3,0)]),(0,[(0,3,4),(2,5,2),(1,3,2)]),(14,[(3,1,3)]),(0,[(0,3,4),(3,5,2),(1,6,1)]),(10,[(3,0,1),(1,4,3)]),(0,[(0,3,4),(3,5,2),(3,6,1)]),(0,[(0,3,4),(3,5,2),(3,6,0)]),(0,[(0,3,4),(3,5,2),(2,3,0)]),(0,[(0,3,4),(3,5,2),(2,3,2)]),(1,[(3,4,3),(1,1,3)]),(0,[(0,3,4),(3,5,2),(1,1,2)]),(12,[(3,0,2)]),(12,[(1,0,1)]),(0,[(0,3,4),(1,3,0),(0,1,0)]),(0,[(0,3,4),(1,3,0),(3,1,6)]),(0,[(0,3,4),(1,3,0),(1,1,2)]),(12,[(1,2,1)]),(12,[(2,2,1)]),(12,[(2,3,1)]),(0,[(0,3,4),(1,3,0),(2,6,2)]),(0,[(0,3,4),(2,3,0),(1,6,1)]),(0,[(0,3,4),(2,3,0),(1,6,2)]),(0,[(0,3,4),(2,3,0),(3,1,0)]),(0,[(0,3,4),(2,3,0),(1,1,2)]),(0,[(0,3,4),(2,3,0),(3,1,2)]),(0,[(0,3,4),(2,3,0),(2,0,2)]),(0,[(0,3,4),(0,3,2),(1,6,1)]),(0,[(0,3,4),(1,3,2),(1,1,2)]),(0,[(0,3,4),(1,3,2),(2,1,2)]),(0,[(0,3,4),(1,3,2),(3,1,6)]),(0,[(0,3,4),(2,3,2),(1,6,1)]),(0,[(0,3,4),(2,3,2),(3,6,1)]),(0,[(0,3,4),(2,3,2),(0,6,0)]),(0,[(0,3,4),(2,3,2),(0,1,0)]),(0,[(0,3,4),(2,3,2),(1,1,2)]),(0,[(0,3,4),(2,3,2),(2,1,2)]),(0,[(0,3,4),(2,3,2),(2,0,2)]),(1,[(3,2,1),(1,5,4)]),(10,[(3,2,3),(1,4,0)]),(10,[(1,2,1),(3,0,4)]),(1,[(1,2,3),(3,4,5)]),(0,[(0,3,4),(0,1,0),(2,5,6)]),(0,[(0,3,4),(0,1,0),(2,3,6)]),(0,[(0,3,4),(0,1,0),(1,6,2)]),(0,[(0,3,4),(0,1,0),(1,1,2)]),(0,[(0,3,4),(3,1,0),(3,6,5)]),(0,[(0,3,4),(3,1,0),(3,6,3)]),(0,[(0,3,4),(0,1,2),(2,5,6)]),(0,[(0,3,4),(0,1,2),(2,3,6)]),(0,[(0,3,4),(1,1,2),(0,5,6)]),(0,[(0,3,4),(1,1,2),(3,5,6)]),(10,[(1,3,1),(3,0,4)]),(0,[(0,3,4),(1,1,2),(1,3,6)]),(0,[(0,3,4),(1,1,2),(2,3,6)]),(0,[(0,3,4),(2,1,2),(1,6,3)]),(0,[(0,3,4),(2,1,2),(3,6,3)]),(0,[(0,3,4),(3,1,2),(3,6,5)]),(0,[(0,3,4),(3,1,2),(3,6,3)]),(0,[(0,3,4),(3,1,2),(3,6,0)]),(0,[(0,3,4),(0,0,2),(2,5,6)]),(0,[(0,3,4),(0,0,2),(2,3,6)]),(0,[(0,3,4),(2,0,2),(3,6,5)]),(0,[(0,3,4),(2,0,2),(3,6,3)]),(38,[(0,2,1)]),(0,[(0,3,0),(1,1,2),(0,4,6)]),(31,[(0,2,1)]),(1,[(1,4,0),(3,2,1),(1,6,3)]),(1,[(1,4,0),(3,2,1),(0,1,0)]),(1,[(1,4,0),(3,2,1),(3,1,5)]),(2,[(1,3,0),(0,4,5)]),(1,[(1,4,0),(3,2,1),(2,5,3)]),(1,[(1,4,0),(1,2,3),(0,1,0)]),(1,[(1,4,0),(1,2,3),(3,1,5)]),(1,[(1,4,0),(1,2,3),(1,1,3)]),(1,[(1,4,0),(1,2,3),(3,1,3)]),(1,[(1,4,0),(1,2,3),(0,1,6)]),(1,[(1,4,0),(0,1,0),(3,6,5)]),(0,[(1,3,0),(0,1,0),(3,6,5)]),(1,[(1,4,0),(0,1,0),(3,1,5)]),(0,[(1,3,0),(0,1,0),(3,1,5)]),(1,[(1,4,0),(0,1,0),(1,1,3)]),(1,[(1,4,0),(0,1,0),(2,1,3)]),(1,[(1,4,0),(0,1,0),(2,5,3)]),(1,[(1,4,0),(3,1,5),(1,6,2)]),(1,[(1,4,0),(3,1,5),(1,6,3)]),(1,[(1,4,0),(3,1,5),(2,6,3)]),(1,[(1,4,0),(3,1,5),(1,1,3)]),(1,[(1,4,0),(3,1,5),(2,1,3)]),(1,[(1,4,0),(0,1,3),(3,6,5)]),(0,[(1,3,0),(1,1,2),(0,4,6)]),(1,[(1,4,0),(2,1,3),(3,6,5)]),(1,[(1,4,0),(3,1,3),(3,6,5)]),(1,[(1,4,0),(2,5,3),(1,6,1)]),(1,[(2,4,0),(1,5,1),(3,2,1)]),(1,[(2,4,0),(1,5,1),(3,2,6)]),(1,[(2,4,0),(1,5,1),(1,2,3)]),(1,[(2,4,0),(1,5,1),(1,1,3)]),(1,[(2,4,0),(1,5,1),(2,1,3)]),(1,[(2,4,0),(1,5,1),(1,6,3)]),(1,[(2,4,0),(1,5,1),(2,6,3)]),(1,[(2,4,0),(3,5,1),(1,1,3)]),(1,[(2,4,0),(1,5,3),(3,2,1)]),(1,[(2,4,0),(1,5,3),(1,2,3)]),(1,[(2,4,0),(1,5,3),(3,1,6)]),(1,[(2,4,0),(3,2,1),(1,6,3)]),(1,[(2,4,0),(3,2,1),(3,1,0)]),(1,[(2,4,0),(3,2,1),(2,0,3)]),(6,[(1,3,2),(1,4,2)]),(1,[(2,4,0),(1,2,3),(1,1,3)]),(1,[(2,4,0),(1,2,3),(0,1,6)]),(6,[(1,3,2),(0,4,5)]),(1,[(2,4,0),(3,1,0),(1,6,3)]),(0,[(2,3,0),(1,1,2),(3,5,6)]),(1,[(2,4,0),(1,1,3),(3,5,6)]),(0,[(2,3,0),(1,1,2),(0,3,6)]),(1,[(2,4,0),(1,1,3),(0,4,6)]),(6,[(1,4,2),(3,3,5)]),(1,[(2,4,0),(1,1,3),(3,2,6)]),(0,[(2,3,0),(1,1,2),(0,4,6)]),(1,[(2,4,0),(2,1,3),(1,6,5)]),(0,[(2,3,0),(3,1,2),(1,5,6)]),(1,[(2,4,0),(2,0,3),(1,6,1)]),(0,[(3,3,0),(1,1,2),(0,4,6)]),(1,[(0,4,3),(1,5,1),(3,2,1)]),(1,[(0,4,3),(1,5,1),(3,2,6)]),(0,[(0,3,2),(1,5,1),(0,6,4)]),(1,[(0,4,3),(3,2,1),(1,6,5)]),(1,[(1,4,3),(3,2,1),(1,6,3)]),(2,[(1,3,2),(3,1,5)]),(1,[(1,4,3),(3,2,1),(3,1,5)]),(2,[(1,3,2),(0,4,5)]),(1,[(1,4,3),(1,2,3),(1,1,3)]),(2,[(1,3,2),(1,1,2)]),(1,[(1,4,3),(1,2,3),(3,1,5)]),(1,[(1,4,3),(1,2,3),(0,1,6)]),(0,[(1,3,2),(0,1,2)]),(3,[(1,3,2)]),(0,[(1,3,2),(1,1,2),(0,3,6)]),(1,[(1,4,3),(1,1,3),(0,4,6)]),(1,[(1,4,3),(1,1,3),(3,1,5)]),(0,[(1,3,2),(1,1,2),(3,1,5)]),(0,[(1,3,2),(1,1,2),(0,4,5)]),(0,[(1,3,2),(1,1,2),(0,4,6)]),(1,[(1,4,3),(2,1,3),(3,1,5)]),(0,[(1,3,2),(2,1,2),(0,4,5)]),(1,[(1,4,3),(3,1,5),(1,6,2)]),(1,[(1,4,3),(3,1,5),(3,6,0)]),(0,[(1,3,2),(0,4,5),(0,1,6)]),(0,[(1,3,2),(0,4,5),(2,6,2)]),(1,[(2,4,3),(1,5,1),(3,2,1)]),(10,[(2,1,3),(3,2,3)]),(1,[(2,4,3),(1,5,1),(3,2,6)]),(10,[(2,1,3),(1,2,4)]),(1,[(2,4,3),(1,5,1),(1,2,3)]),(10,[(2,1,3),(1,2,1)]),(1,[(2,4,3),(1,5,1),(1,1,3)]),(0,[(2,3,2),(1,5,1),(1,1,2)]),(1,[(2,4,3),(1,5,1),(2,1,3)]),(10,[(2,1,3),(2,3,1)]),(0,[(2,3,2),(0,5,0),(3,6,3)]),(1,[(2,4,3),(3,2,1),(1,6,3)]),(1,[(2,4,3),(1,2,3),(1,1,3)]),(2,[(2,3,2),(1,1,2)]),(0,[(2,3,2),(0,1,2)]),(1,[(2,4,3),(1,2,3),(0,1,6)]),(0,[(2,3,2),(0,1,0),(2,5,6)]),(0,[(2,3,2),(0,1,0),(2,3,6)]),(1,[(2,4,3),(3,1,0),(1,5,6)]),(1,[(3,4,3),(1,5,1),(3,2,1)]),(1,[(3,4,3),(1,5,1),(3,2,6)]),(1,[(3,4,3),(1,5,0),(3,2,1)]),(1,[(3,4,3),(3,2,1),(1,6,5)]),(1,[(3,2,1),(1,5,3),(1,4,6)]),(1,[(3,2,1),(1,5,3),(2,4,6)]),(1,[(3,2,1),(1,5,3),(1,1,0)]),(1,[(3,2,1),(1,5,3),(2,1,0)]),(1,[(3,2,1),(1,5,3),(0,1,3)]),(1,[(3,2,1),(1,5,3),(2,1,3)]),(1,[(3,2,1),(0,1,0),(2,4,6)]),(1,[(3,2,1),(1,1,0),(3,5,6)]),(1,[(3,2,1),(2,1,0),(1,6,3)]),(1,[(3,2,1),(3,1,0),(3,6,4)]),(1,[(3,2,1),(0,1,3),(2,4,6)]),(1,[(3,2,1),(1,1,3),(3,5,6)]),(2,[(1,1,2),(0,3,5)]),(1,[(3,2,1),(1,1,3),(0,4,6)]),(41,[(0,2,1)]),(15,[(0,3,2)]),(1,[(3,2,1),(1,1,3),(3,0,6)]),(1,[(3,2,1),(2,1,3),(3,6,4)]),(1,[(3,2,1),(3,1,3),(3,6,4)]),(1,[(3,2,1),(3,1,3),(3,6,0)]),(1,[(3,2,1),(0,0,3),(1,5,6)]),(1,[(3,2,1),(0,0,3),(2,4,6)]),(1,[(3,2,1),(2,0,3),(3,6,4)]),(1,[(3,2,1),(2,0,3),(1,6,1)]),(1,[(3,2,1),(2,0,3),(3,6,1)]),(1,[(3,2,1),(3,0,3),(1,6,1)]),(1,[(1,2,3),(0,1,0),(1,6,3)]),(1,[(1,2,3),(0,1,0),(1,1,3)]),(1,[(1,2,3),(1,1,0),(0,6,5)]),(1,[(1,2,3),(2,1,0),(1,6,3)]),(1,[(1,2,3),(3,1,0),(3,6,5)]),(1,[(1,2,3),(3,1,0),(1,1,3)]),(1,[(1,2,3),(1,1,3),(0,1,5)]),(18,[(0,3,2)]),(1,[(1,2,3),(1,1,3),(1,0,3)]),(1,[(1,2,3),(1,1,3),(3,0,6)]),(1,[(1,2,3),(1,1,3),(0,4,6)]),(1,[(1,2,3),(1,1,3),(1,4,6)]),(2,[(1,1,2),(1,3,5)]),(1,[(1,2,3),(1,1,3),(2,4,6)]),(2,[(1,1,2),(2,3,5)]),(1,[(1,2,3),(1,1,3),(3,4,6)]),(2,[(1,1,2),(3,3,5)]),(30,[(1,1,2)]),(1,[(1,2,3),(1,1,3),(1,0,6)]),(1,[(1,2,3),(2,1,3),(3,6,4)]),(1,[(1,2,3),(2,1,3),(0,1,5)]),(1,[(1,2,3),(3,1,3),(0,1,5)]),(1,[(1,2,3),(0,1,5),(1,4,6)]),(0,[(0,1,2),(1,3,5)]),(1,[(1,2,3),(0,1,5),(2,4,6)]),(9,[(0,2,1)]),(1,[(1,2,3),(0,1,5),(1,0,3)]),(0,[(0,1,0),(2,3,5),(1,6,2)]),(0,[(0,1,0),(2,3,5),(1,1,2)]),(1,[(0,1,0),(2,4,5),(1,1,3)]),(1,[(0,1,0),(1,1,0),(3,5,6)]),(1,[(0,1,0),(1,1,0),(1,1,3)]),(0,[(0,1,0),(1,1,2),(0,3,6)]),(0,[(0,1,0),(1,1,2),(3,5,6)]),(1,[(0,1,0),(1,1,3),(3,5,6)]),(0,[(0,1,0),(1,1,2),(0,4,6)]),(1,[(0,1,0),(1,1,3),(1,0,6)]),(1,[(2,1,0),(3,1,0),(1,6,3)]),(0,[(2,1,0),(1,1,2),(0,4,6)]),(37,[(0,2,1)]),(1,[(3,1,0),(1,5,3),(1,1,3)]),(0,[(3,1,0),(1,1,2),(0,4,6)]),(1,[(0,1,3),(1,1,3),(3,5,6)]),(1,[(1,1,3),(0,4,5),(1,4,5)]),(0,[(1,1,2),(0,3,5),(1,3,5)]),(1,[(1,1,3),(0,4,5),(3,2,5)]),(0,[(1,1,2),(1,3,5),(0,4,5)]),(0,[(1,1,2),(1,3,5),(0,4,6)]),(0,[(1,1,2),(2,3,5),(3,6,4)]),(1,[(1,1,3),(2,4,5),(1,6,0)]),(0,[(1,1,2),(2,3,5),(1,6,0)]),(1,[(1,1,3),(2,4,5),(3,2,5)]),(0,[(1,1,2),(3,3,5),(3,6,4)]),(0,[(1,1,2),(3,3,5),(1,6,0)]),(1,[(1,1,3),(3,4,5),(1,6,0)]),(1,[(1,1,3),(3,4,5),(3,6,0)]),(0,[(1,1,2),(3,3,5),(0,4,5)]),(1,[(1,1,3),(3,2,5),(1,0,5)]),(1,[(1,1,3),(3,2,5),(3,0,5)]),(0,[(1,1,2),(0,4,5),(0,3,6)]),(0,[(1,1,2),(0,4,5),(2,3,6)]),(0,[(1,1,2),(0,4,5),(0,6,0)]),(0,[(1,1,2),(0,4,5),(2,6,0)]),(0,[(1,1,2),(0,4,5),(1,0,2)]),(0,[(1,1,2),(0,4,5),(2,0,2)]),(0,[(1,1,2),(0,4,5),(0,0,5)]),(0,[(1,1,2),(0,4,5),(1,0,5)]),(0,[(1,1,2),(0,4,5),(3,0,5)]),(0,[(1,1,2),(0,4,5),(2,6,2)]),(1,[(1,1,3),(2,0,3),(3,6,1)]),(1,[(1,1,3),(2,0,3),(3,0,5)]),(1,[(1,1,3),(0,0,5),(2,4,6)]),(0,[(1,1,2),(1,0,5),(0,4,6)]),(1,[(1,1,3),(2,0,5),(1,6,4)]),(1,[(1,1,3),(2,0,5),(3,6,4)]),(0,[(2,1,2),(1,5,3),(0,6,4)]),(1,[(2,1,3),(3,5,4),(2,5,2)]),(2,[(0,3,1),(1,5,2),(0,4,6)]),(6,[(0,0,1),(1,5,3),(2,6,2)]),(2,[(1,3,1),(0,3,4),(2,5,2)]),(35,[(3,1,0)]),(6,[(0,0,1),(2,5,4),(3,3,4)]),(0,[(1,3,1),(0,3,4),(0,6,2),(3,7,5)]),(0,[(1,3,1),(0,3,4),(2,6,2),(3,7,5)]),(28,[(0,2,3)]),(6,[(0,0,1),(3,5,2),(1,6,4)]),(6,[(0,0,1),(3,3,4),(1,6,2)]),(3,[(1,3,1),(2,4,2)]),(6,[(0,0,1),(1,3,2),(3,5,6)]),(0,[(1,3,1),(0,3,4),(1,1,2),(0,6,7)]),(6,[(0,0,1),(1,4,2),(0,5,6)]),(6,[(0,0,1),(1,4,2),(3,5,6)]),(0,[(1,3,1),(0,3,4),(1,1,2),(2,5,2)]),(35,[(3,2,0)]),(0,[(1,3,1),(0,3,4),(3,1,2),(2,5,2)]),(1,[(1,4,1),(3,2,1),(1,6,3),(2,5,3)]),(2,[(2,3,1),(1,5,0),(0,3,4)]),(3,[(2,3,1),(1,4,0)]),(2,[(2,3,1),(1,5,2),(0,3,4)]),(2,[(2,3,1),(2,5,2),(0,3,4)]),(2,[(2,3,1),(0,3,4),(1,1,2)]),(1,[(2,4,1),(1,5,0),(1,4,2)]),(0,[(2,3,1),(1,5,0),(0,3,4),(3,7,1)]),(0,[(2,3,1),(1,5,0),(0,3,4),(1,1,2)]),(2,[(2,3,1),(1,5,0),(1,1,2)]),(0,[(2,3,1),(1,5,0),(0,3,4),(1,7,1)]),(0,[(2,3,1),(1,5,0),(0,3,4),(1,7,2)]),(0,[(2,3,1),(1,5,0),(0,3,4),(2,7,2)]),(1,[(2,4,1),(1,5,0),(3,2,1),(1,7,3)]),(1,[(2,4,1),(1,5,0),(1,2,3),(1,1,3)]),(1,[(2,4,1),(1,5,0),(1,2,3),(0,1,7)]),(1,[(2,4,1),(3,5,0),(1,2,3),(1,1,3)]),(0,[(2,3,1),(3,5,0),(1,1,2),(0,4,7)]),(0,[(2,3,1),(1,5,2),(0,3,4),(2,7,2)]),(0,[(2,3,1),(1,5,2),(0,3,4),(0,1,0)]),(0,[(2,3,1),(1,5,2),(0,3,4),(1,1,2)]),(1,[(2,4,1),(1,5,3),(3,2,1),(1,7,3)]),(0,[(2,3,1),(2,5,2),(1,6,0),(0,3,4)]),(0,[(2,3,1),(2,5,2),(0,3,4),(1,7,2)]),(0,[(2,3,1),(2,5,2),(0,3,4),(0,1,0)]),(0,[(2,3,1),(0,3,4),(3,6,1),(1,5,7)]),(0,[(2,3,1),(0,3,4),(3,6,1),(3,7,0)]),(0,[(2,3,1),(0,3,4),(3,6,1),(1,7,2)]),(0,[(2,3,1),(0,3,4),(3,6,1),(0,6,2)]),(0,[(2,3,1),(0,3,4),(1,6,2),(1,1,2)]),(6,[(0,0,1),(2,5,2),(1,6,4)]),(9,[(2,0,1)]),(1,[(2,4,1),(3,2,1),(1,6,4)]),(6,[(0,0,1),(3,3,4),(1,6,5)]),(0,[(2,3,1),(0,3,4),(0,1,0),(1,7,2)]),(0,[(2,3,1),(0,3,4),(1,1,2),(3,6,7)]),(0,[(2,3,1),(0,3,4),(1,1,2),(0,6,7)]),(2,[(2,3,1),(1,1,2),(0,4,6)]),(0,[(2,3,1),(1,1,2),(3,3,6),(3,7,4)]),(1,[(1,4,2),(1,4,1),(2,5,3)]),(20,[(0,0,2)]),(1,[(1,4,2),(1,4,3),(0,5,1)]),(14,[(1,2,1),(0,4,3)]),(6,[(0,0,1),(1,5,3),(0,6,4)]),(12,[(1,3,0),(0,4,2)]),(2,[(0,3,4),(1,3,2),(1,1,2)]),(2,[(0,3,4),(1,3,2),(3,1,6)]),(2,[(0,3,4),(2,3,2),(1,6,1)]),(3,[(2,3,2),(1,4,1)]),(2,[(0,3,4),(2,3,2),(1,1,2)]),(4,[(1,0,2),(0,5,3),(1,6,1)]),(10,[(1,0,2),(0,4,3),(1,5,1)]),(1,[(1,4,2),(3,1,0),(3,6,5)]),(2,[(0,3,4),(1,1,2),(0,5,6)]),(2,[(0,3,4),(1,1,2),(3,5,6)]),(2,[(0,3,4),(1,1,2),(1,3,6)]),(2,[(0,3,4),(1,1,2),(2,3,6)]),(1,[(1,4,2),(1,1,3),(0,5,6)]),(0,[(0,3,4),(0,5,1),(3,6,3),(1,7,0)]),(0,[(0,3,4),(0,5,1),(1,6,2),(1,3,2)]),(0,[(0,3,4),(0,5,1),(1,6,2),(2,3,2)]),(0,[(0,3,4),(0,5,1),(1,6,2),(0,5,7)]),(0,[(0,3,4),(0,5,1),(1,6,2),(2,3,7)]),(0,[(0,3,4),(0,5,1),(1,3,2),(3,6,7)]),(50,[]),(6,[(0,0,1),(1,5,4),(2,6,2)]),(2,[(0,3,4),(2,5,1),(1,1,2)]),(1,[(3,4,1),(2,5,2),(1,6,3)]),(40,[]),(1,[(3,4,1),(1,5,0),(0,4,3)]),(1,[(3,4,1),(1,5,0),(2,4,3)]),(0,[(0,3,4),(3,5,1),(1,6,0),(2,3,2)]),(1,[(3,4,1),(3,5,0),(0,4,3)]),(0,[(0,3,4),(3,5,1),(3,6,0),(0,5,2)]),(1,[(3,4,1),(3,5,0),(2,4,3)]),(0,[(0,3,4),(3,5,1),(3,6,0),(2,3,2)]),(0,[(0,3,4),(3,5,1),(1,6,2),(2,3,7)]),(0,[(0,3,4),(3,5,1),(3,6,2),(2,3,7)]),(0,[(0,3,4),(0,5,2),(3,6,3)]),(1,[(3,4,1),(0,4,3),(1,5,6)]),(0,[(0,3,4),(3,5,1),(2,3,2),(1,7,6)]),(0,[(0,3,4),(0,5,0),(1,6,2),(2,3,2)]),(0,[(0,3,4),(0,5,0),(1,3,0),(3,6,7)]),(0,[(0,3,4),(0,5,0),(1,3,0),(3,1,7)]),(0,[(0,3,4),(0,5,0),(1,3,0),(2,7,2)]),(1,[(0,4,0),(3,2,1),(1,6,5)]),(13,[(3,2,3),(1,4,0)]),(13,[(1,3,1),(3,0,4)]),(0,[(0,3,4),(3,5,0),(1,6,2),(2,3,0)]),(0,[(0,3,4),(1,5,2),(2,3,2),(1,7,1)]),(1,[(1,4,3),(1,2,5),(1,1,3)]),(1,[(1,4,3),(1,2,5),(0,1,6)]),(0,[(0,3,4),(1,5,2),(1,1,2),(0,5,7)]),(0,[(0,3,4),(1,5,2),(3,1,2),(3,7,3)]),(42,[(3,0,2)]),(0,[(0,3,4),(2,5,2),(1,3,0),(3,1,7)]),(14,[(3,1,3),(1,2,4)]),(1,[(2,4,3),(3,2,1),(1,5,6)]),(14,[(0,3,1)]),(0,[(0,3,4),(3,5,2),(1,6,1),(2,3,0)]),(0,[(0,3,4),(3,5,2),(2,3,0),(1,7,6)]),(0,[(0,3,4),(3,5,2),(2,3,2),(1,7,1)]),(12,[(3,0,2),(1,4,1)]),(6,[(0,0,1),(1,3,2),(1,4,2)]),(12,[(1,0,1),(1,2,1)]),(6,[(0,0,1),(1,3,2),(0,4,6)]),(12,[(1,0,1),(0,2,4)]),(4,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(1,3,0),(0,1,0),(2,5,7)]),(0,[(0,3,4),(1,3,0),(0,1,0),(3,7,6)]),(0,[(0,3,4),(1,3,0),(0,1,0),(3,1,6)]),(0,[(0,3,4),(1,3,0),(3,1,6),(1,7,2)]),(0,[(0,3,4),(1,3,0),(3,1,6),(2,7,2)]),(0,[(0,3,4),(1,3,0),(3,1,6),(1,1,2)]),(0,[(0,3,4),(1,3,0),(2,6,2),(1,7,1)]),(0,[(0,3,4),(2,3,0),(1,6,1),(1,1,2)]),(0,[(0,3,4),(2,3,0),(1,6,1),(1,7,2)]),(0,[(0,3,4),(2,3,0),(1,6,1),(2,7,2)]),(0,[(0,3,4),(2,3,0),(1,1,2),(0,5,7)]),(0,[(0,3,4),(2,3,0),(1,1,2),(3,5,7)]),(1,[(2,4,0),(1,1,3),(3,4,6)]),(0,[(0,3,4),(2,3,0),(3,1,2),(1,6,7)]),(0,[(0,3,4),(1,3,2),(0,1,2)]),(0,[(0,3,4),(1,3,2),(1,1,2),(0,5,7)]),(0,[(0,3,4),(1,3,2),(1,1,2),(3,1,6)]),(0,[(0,3,4),(2,3,2),(1,6,1),(1,1,2)]),(0,[(0,3,4),(2,3,2),(1,6,1),(2,1,2)]),(8,[(2,3,2)]),(0,[(0,3,4),(2,3,2),(0,1,2)]),(0,[(0,3,4),(2,3,2),(0,1,0),(2,6,7)]),(0,[(0,3,4),(2,3,2),(1,1,2),(3,5,7)]),(1,[(2,4,3),(1,1,3),(3,4,6)]),(1,[(3,2,1),(1,5,4),(2,6,3)]),(10,[(3,2,3),(1,4,0),(2,5,1)]),(1,[(1,2,3),(3,4,5),(1,1,3)]),(0,[(0,3,4),(1,1,2),(0,1,2)]),(10,[(1,2,1),(1,3,1),(0,0,5)]),(10,[(1,2,1),(0,3,4),(1,0,5)]),(0,[(0,3,4),(0,1,2),(1,3,6)]),(0,[(0,3,4),(0,1,0),(2,3,6),(1,7,2)]),(0,[(0,3,4),(0,1,0),(2,3,6),(1,1,2)]),(0,[(0,3,4),(1,1,2),(0,5,6),(1,3,6)]),(0,[(0,3,4),(1,1,2),(3,5,6),(2,3,6)]),(1,[(1,1,3),(3,4,5),(2,6,2)]),(6,[(0,0,1),(1,4,2),(3,3,6)]),(0,[(0,3,4),(1,1,2),(2,3,6),(1,7,0)]),(1,[(1,4,0),(3,2,1),(0,1,0),(3,7,5)]),(1,[(1,4,0),(1,2,3),(3,1,5),(1,1,3)]),(1,[(1,4,0),(1,2,3),(3,1,5),(0,1,6)]),(1,[(2,4,0),(1,5,1),(1,2,3),(1,1,3)]),(1,[(2,4,0),(3,2,1),(2,0,3),(1,7,1)]),(2,[(1,3,2),(1,1,2),(0,4,5)]),(3,[(1,3,2),(1,1,2)]),(0,[(1,3,2),(0,1,2),(0,4,5)]),(0,[(1,3,2),(0,4,5),(0,1,6),(1,7,2)]),(1,[(2,4,3),(1,5,1),(1,2,3),(1,1,3)]),(1,[(3,2,1),(1,5,3),(1,4,6),(3,3,7)]),(1,[(3,2,1),(1,1,0),(3,5,6),(1,7,3)]),(2,[(1,1,2),(0,4,5),(3,0,5)]),(1,[(1,2,3),(0,1,0),(2,4,6),(1,1,3)]),(1,[(1,2,3),(0,1,0),(1,1,3),(3,6,7)]),(2,[(0,1,0),(1,1,2),(0,4,6)]),(1,[(1,2,3),(0,1,0),(1,1,3),(1,0,7)]),(2,[(3,1,0),(1,1,2),(0,4,6)]),(20,[(0,2,3)]),(6,[(1,3,2),(1,4,2),(0,1,6)]),(2,[(1,1,2),(0,4,5),(1,0,2)]),(1,[(1,2,3),(1,1,3),(0,4,6),(1,4,6)]),(6,[(1,3,2),(1,4,2),(0,0,6)]),(2,[(1,1,2),(1,3,5),(0,4,6)]),(2,[(1,1,2),(2,3,5),(3,6,4)]),(1,[(1,2,3),(1,1,3),(2,4,6),(1,7,0)]),(2,[(1,1,2),(2,3,5),(1,6,0)]),(2,[(1,1,2),(3,3,5),(3,6,4)]),(1,[(1,2,3),(1,1,3),(3,4,6),(1,7,0)]),(2,[(1,1,2),(3,3,5),(1,6,0)]),(2,[(1,1,2),(3,3,5),(0,4,5)]),(2,[(1,1,2),(0,4,5),(2,3,6)]),(2,[(1,1,2),(1,0,5),(0,4,6)]),(0,[(0,1,2),(1,3,5),(0,6,4)]),(0,[(1,1,2),(3,3,5),(1,6,0),(0,4,5)]),(12,[(1,2,1),(3,0,4)]),(9,[(0,0,2)]),(10,[(0,0,3),(3,2,3)]),(6,[(0,0,1),(0,5,4),(1,6,2)]),(0,[(2,3,1),(1,5,0),(0,3,4),(3,7,1),(3,8,6)]),(10,[(3,0,3),(2,4,2)]),(2,[(2,3,1),(1,5,0),(0,3,4),(1,1,2)]),(0,[(2,3,1),(1,5,0),(0,3,4),(1,1,2),(3,7,8)]),(12,[(2,3,2)]),(0,[(2,3,1),(3,5,0),(0,3,4),(1,1,2),(3,7,8)]),(39,[]),(2,[(2,3,1),(0,3,4),(1,1,2),(3,6,7)]),(0,[(2,3,1),(0,3,4),(3,6,1),(3,7,0),(0,6,2)]),(0,[(2,3,1),(0,3,4),(3,6,2),(1,1,2)]),(1,[(1,4,2),(1,4,3),(0,5,1),(1,7,3)]),(6,[(0,0,1),(1,5,3),(0,6,4),(1,7,2)]),(12,[(1,3,0),(0,4,2),(1,5,1)]),(4,[(1,0,2),(0,3,4),(2,0,6)]),(2,[(0,3,4),(2,3,2),(1,6,1),(1,1,2)]),(0,[(0,3,4),(0,5,1),(1,6,2),(3,5,7)]),(1,[(1,4,2),(0,5,1),(1,6,3),(1,4,7)]),(1,[(1,4,2),(0,5,1),(1,6,3),(3,4,7)]),(1,[(1,4,2),(0,5,1),(1,6,3),(0,4,7)]),(1,[(1,4,2),(0,5,1),(1,6,3),(2,4,7)]),(2,[(0,3,4),(1,1,2),(0,5,6),(1,3,6)]),(2,[(0,3,4),(1,1,2),(2,3,6),(1,7,0)]),(0,[(0,3,4),(0,5,1),(1,6,2),(2,3,7),(1,8,0)]),(0,[(0,3,4),(0,5,1),(3,6,2),(1,1,2)]),(0,[(0,3,4),(0,5,1),(3,5,2),(1,1,2)]),(1,[(3,4,1),(2,5,2),(0,4,3),(1,6,7)]),(0,[(0,3,4),(0,5,0),(1,3,0),(3,1,7),(1,8,6)]),(0,[(0,3,4),(1,3,0),(0,1,0),(2,5,7),(3,1,6)]),(6,[(0,0,1),(3,3,4),(1,6,5),(2,7,2)]),(0,[(0,3,4),(3,5,2),(1,1,2),(0,5,7)]),(0,[(0,3,4),(3,5,2),(1,1,2),(2,3,7)]),(6,[(0,0,1),(1,3,2),(1,4,2),(0,5,7)]),(1,[(1,2,3),(1,1,3),(3,4,6),(3,7,0)]),(1,[(1,2,3),(1,1,3),(3,4,6),(0,7,5)]),(0,[(0,3,4),(1,1,2),(0,5,6),(1,3,6),(3,7,8)]),(0,[(0,3,4),(1,1,2),(3,5,6),(2,3,6),(1,8,0)]),(1,[(1,1,3),(3,4,5),(3,6,0),(3,7,4)]),(0,[(1,1,2),(0,4,5),(0,3,6),(3,7,2)]),(1,[(1,4,2),(0,5,1),(1,6,3),(3,4,7),(1,8,1)]),(1,[(1,4,2),(0,5,1),(1,6,3),(3,4,7),(1,8,0)]),(1,[(1,4,2),(0,5,1),(1,6,3),(3,4,7),(3,8,0)]),(1,[(1,4,2),(0,5,1),(1,6,3),(2,4,7),(1,8,0)]),(1,[(1,4,2),(0,5,1),(1,6,3),(2,4,7),(3,8,0)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[1,3,6,7,9,11,14,16,17,18,19,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,42,44,46,48,49,50,51,52,53,54,55,56,58,60,61,62,63],[0,2,4,5,8,10,12,13,15,20,21,28,41,43,45,47,57,59])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[2,8,64,128,512,2048,16384,65536,131072,262144,524288,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,32,256,1024,4096,8192,32768,0x100000,0x200000,0x10000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x200000000000000,0x800000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 1228 1228 262143 46 18 262144 (oL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001,0x40001000]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[64,8,82,7,186,179,66,217,611,196,493,101,79,446,61,9],[93,72,80,116,134,158,65,173,14,135,20,371,170,6,242,324],[208,127,424,175,99,476,370,989,494,430,504,415,543,1228,1230,128],[47,124,197,637,1001,372,477,32,758,185,420,1050,1005,515,12,2],[198,434,105,551,1229,1196,756,149,1243,132,121,176,996,97,212,118],[419,119,620,1237,243,627,205,204,203,171,4,13,1267,200,207,912],[1242,441,737,140,50,814,618,120,513,92,1231,1051,282,180,1053,616],[102,189,1236,1239,1241,1342,1365,1040,552,280,69,15,63,89,1233,1240],[1244,1248,1260,457,922,1431,1457,177,274,306,368,466,488,1235,1249,1251],[1043,497,1318,1334,1337,1348,1399,1400,1401,1423,1103,169,534,125,29,622],[770,1234,1245,1246,1247,1253,1254,1257,1259,1265,1266,1268,1286,1289,1298,1319],[1324,1354,1372,1413,1414,1415,1417,1436,1439,1440,631,174,111,572,286,837],[1238,1250,1252,1255,1269,1270,1271,1035,1323,1330,1350,1054,1358,1370,1371,1390],[1391,1402,1403,1407,1408,1410,1412,1420,721,1429,1430,1432,1438,1456,984,525],[57,626,499,573,327,172,182,360,336,1232,1258,1264,1280,1281,1282,1287],[1296,1303,1336,1338,1341,1346,1347,1349,1375,1388,1392,1394,1409,1411,1441,1442],[1448,1449,1450,1453,1454,1455,536,1047,643,1768,461]]
def stop_d_1:List (List Nat):=[[y2w,y2J]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_1:LN true stop_T 1 stop_d_1:=lSF (nl:=0) (nx:=[]) (dH stop_P 0 0 []) stop_cfg (LN0 true stop_T 0) rfl rfl (by decide +kernel)
def stop_x_1:=t16 stop_d_1
theorem stop_n_1:1=stop_d_1.length:=rfl
def stop_d_2:List (List Nat):=[[y2x,y4,y2J],[y2w,yb,yt],[y1R,y2J,y2],[y1k,y1G,y1],[yb,y7D,y4],[y2w,yb,y4V]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2:LN true stop_T 2 stop_d_2:=lSF (nl:=1) (nx:=stop_x_1) (dH stop_P 2 4 [0xd2e0]) stop_cfg stop_l_1 stop_n_1 rfl (by decide +kernel)
def stop_x_2:=t16 stop_d_2
theorem stop_n_2:6=stop_d_2.length:=rfl
def stop_d_3:List (List Nat):=[[y1k,y40,y4,y2],[y1R,yb,yk,y2],[ym,y0,yk,yf],[yQ,y0,yk,yf],[yb,yj,yk,y2],[y1k,y4,y2J,y2],[y2x,yb,y4,yt],[y1R,yb,yt,y2],[y8,y1r,y2J,y2],[ym,y0,y1,y4W],[yW,y5,y7E,y2],[y8,yT,y34,y2],[y8,y3u,y12,y2],[y8,yb,y1G,y1],[yx,y1k,y1,y7],[y4X,y5,y1,y7],[yQ,y1k,y1,y7],[y8,yQ,y1l,y7],[yb,y4X,y1,y7],[yb,y1s,y4,y4Y],[y2x,yb,y41,y4],[y2w,y8,yb,y1],[y1R,yb,y7F,y2],[y1R,yb,y4V,y2],[y7G,y1R,yb,y1],[y2w,y1R,yb,y1],[yI,ym,y1,yf],[yI,yQ,y1,yf],[y4Z,yQ,y0,y1],[ym,y0,y22,yf],[yQ,y0,y22,yf],[yb,yj,y22,y2],[ym,y0,y3v,yf],[y7H,y0,y1,yf],[ym,y0,y2K,yf],[y3,yZ,y50,yf],[yQ,y0,y2K,yf],[yb,yj,y10,y2],[y35,y1G,y3,y1],[yz,y1G,y1,yR],[y1h,ym,y1,yR],[y1h,y5,y10,y7],[y7I,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=6) (nx:=stop_x_2) (dH stop_P 15 38 [0xd2d2f09d3d3f2fe0faefaed2f09f43d3f43f2f]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:43=stop_d_3.length:=rfl
def stop_d_4_0:List (List Nat):=[[yM,y5,y0,y1,yf],[y2w,y5,y0,y1,y2],[ym,y0,yn,y1,yf],[yQ,y0,yn,y1,yf],[y2w,y5,y0,y1,yf],[y2g,y5,y1,y2,y7],[yM,y5,yj,y1,y7],[y7J,y5,y0,y1,y2],[yW,y5,y1,y2,yy],[yM,yz,y5,y1,yy],[yM,y1h,y5,y1,y2],[yW,y5,y11,y36,y2],[y8,y5,y0,yk,yf],[ya,yW,y5,yk,y2],[y1i,yW,y5,yk,y2],[yW,y5,y37,y4,y2],[y2g,yl,y5,yk,y2],[yb,y1k,y4,yk,y2],[y8,y1r,yb,yk,y2],[y8,yb,y40,y4,y2],[y5,yj,yr,yk,y2],[y5,y0,yk,y2,yf],[y5,y0,yk,yf],[y5,yj,yk,y2,y7],[yb,ye,y0,yk,y2],[y5,y17,y0,yk,y2],[y5,y0,yk,yy,yi],[y1H,y5,y0,yk,y2],[y38,y5,y0,yk,y2],[yx,y5,y0,yk,y7],[y5,y0,y29,yk,y2],[y1r,yb,y0,yk,y2],[yb,y40,y4,y0,y2],[yb,y1k,y4,yt,y2],[y8,y1r,yb,yt,y2],[y8,yb,y4,y2J,y2],[y8,yb,y41,y4,y2],[y5,y0,y1,yq,yf],[y5,yj,y1,yq,y7],[y5,y17,y0,y1,yq],[y1H,y5,y0,y1,yq],[yo,y5,y0,y1,yf],[y42,y5,y0,y1,yi],[y8,y5,yr,y1,yf],[y5,y0,y1,yf,y4W],[y8,ym,y0,y1,yf],[y8,yQ,y0,y1,yf],[y8,yb,yj,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0:LN true stop_T 4 stop_d_4_0:=lSF (nl:=43) (nx:=stop_x_3) (dH stop_P 35 84 [0xbabaf0a5050d20f09d2d3f2f4f0afaefaef0a42faef43f66f52f37f43f37baf0af18d3f18f2ffaefd4a8]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1:List (List Nat):=[[y8,yb,y17,y1,y2],[y8,y51,y5,y36,y2],[yW,y5,y1,y2,y2a],[y1i,yW,y5,y36,y2],[y1i,yW,yT,y1,y2],[y8,y2g,y5,y12,y2],[y2g,yl,y5,y7K,y2],[y2g,y5,y1,y2,yO],[y2g,yl,yT,y1,y2],[y8,y5,y12,y2,y2a],[y8,y5,y34,y2],[y8,y1i,yT,y12,y2],[y8,yl,y3u,y1,y2],[y8,y4,y39,y12,y2],[y7L,y5,y0,y1,y2],[y8,y5,y1G,y1,y7],[y8,yx,yb,y1,y7],[y1k,y5,y1,y9,y7],[y8,yQ,y5,y1,y7],[yb,y1k,y1,y9,y7],[y8,yb,y1I,y9,y7],[y8,yb,y1l,y9,y7],[y8,yQ,yb,y1,y7],[y1R,yb,y0,y1,y2],[yb,y52,y4,y0,y2],[y1R,yb,y1,y2,y7],[y2x,y8,yb,y4,y1],[yb,y1k,y4,y4Y,y2],[yb,y1k,y41,y4,y2],[yb,y1s,y1k,y4,y1],[y2x,yb,y1k,y4,y1],[y8,y1R,yb,y1,y2],[y1R,yb,y1,y2],[y8,yb,y1,y2,y2a],[y8,yb,y4,y7M,y2],[y8,yb,y52,y4,y2],[y2h,yb,y4,y1,y2],[y8,y5,y3a,y1,y7],[y5,yj,yr,y22,y2],[y1A,y5,yr,y1,yf],[y43,y5,y3,y1,yf],[y2y,y5,y0,y1,yf],[y5,y3,y1S,y1,yf],[y5,y3,yZ,y1,yf],[yc,y5,y0,y44,y1],[y5,y3,y44,y1,y7],[yI,y5,y1,y2,yf],[y1n,y5,y0,y1,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1:LN true stop_T 4 stop_d_4_1:=lSF (nl:=43) (nx:=stop_x_3) (dH stop_P 47 114 [0xfd4a8455f854455fd4a24f385f44f38f44f39f25f39af25f0df4555f675f68f45f39f67f66d2f69f43f46f69f46f09f52f53f86f54f87f6a55]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2:List (List Nat):=[[ym,y0,y1,yp,yf],[yQ,y0,y1,yp,yf],[yI,y5,y1,yf],[y4Z,y5,y0,y1,yf],[y5,yj,y1,y2,y2z],[y2L,y5,yj,y1,y2],[y13,y5,y0,y1,y2z],[yI,y5,y17,y1,y2],[y5,y0,y1,y18,yf],[y5,y0,y1,yf,y7N],[yd,ym,y0,y1,yf],[yd,yQ,y0,y1,yf],[yd,yb,yj,y1,y2],[yc,y5,y0,y1,yf],[y53,y5,y0,y1,yf],[ym,y0,y1,yw,yf],[yQ,y0,y1,yw,yf],[y14,y5,y0,y1,yf],[y1B,y5,y0,y1,yf],[y7O,y5,y0,y1,y2],[y5,y0,yu,y1,yf],[y5,y0,yu,y1,y7P],[y5,y54,y0,y1,yf],[yc,ym,y0,y1,yf],[yc,yQ,y0,y1,yf],[yc,yb,yj,y1,y2],[y1A,y5,y0,y22,yf],[y5,y0,y22,y2,yf],[y5,y0,y22,yf],[y5,yj,y22,y2,y7],[y5,y0,y1,y55,yf],[y1A,ym,y0,y1,yf],[y1A,yQ,y0,y1,yf],[y1A,yb,yj,y1,y2],[y45,y5,y0,y1,yf],[y5,yj,y0,y2K,yf],[y7Q,y5,y0,y1,yf],[y5,y0,y2K,y2,yf],[y1x,y5,y0,y1,yf],[y19,y5,y0,y1,yf],[ym,y3,y0,y1,y46],[yQ,ym,y3,y0,y1],[y19,ym,y0,y1,yf],[y19,y3,y0,y1,yf],[yQ,y3,y0,y1,yf],[ym,y0,y1,yf,y2M],[y1B,ym,y0,y1,yf],[y1B,y5,y0,y1,y46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2:LN true stop_T 4 stop_d_4_2:=lSF (nl:=43) (nx:=stop_x_3) (dH stop_P 37 111 [0xf6bfd4adf88fd4e8f0a44f0af6bf884f0afd4adf0afd4e854f0abaf0abaf0af6cfaff0af0af6df6cfaff6dfd4a8f0af47bafd4edbafd4ee]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3:List (List Nat):=[[ym,y3,y0,y1,yf],[y5,y56,y0,y1,yf],[y1B,yQ,y5,y0,y1],[yQ,y0,y1,yf,y2M],[yQ,y3,yZ,y1,yf],[yQ,y1h,y3,y1,yf],[yQ,y3,y0,y50,yf],[yQ,y7R,y3,y0,yf],[yQ,y57,y3,y0,y1],[y1B,yQ,y3,y0,y1],[y1B,yQ,y0,y1,yf],[y7S,y5,y0,y1,yf],[y1B,y5,y0,y2K,yf],[y5,y0,y2K,yf],[y1B,y5,y0,y7T,yf],[y5,y0,y1,yf,y2M],[y1T,yb,y3,yj,y1],[y5,y58,y0,y1,yf],[y5,y3,y0,y59,yf],[yo,yb,yj,y1,y2],[y7U,y5,y1,y2,y7],[y5,yj,y10,y2,y7],[y1t,ye,y0,y1,y2],[yb,ye,y0,y10,y2],[y5a,y5,y0,y1,y2],[y5,y17,y0,y10,y2],[y5,y17,y0,y7V,y2],[ya,y5,yu,y1,yE],[y38,y3,y0,y1,yE],[ya,y5,y0,y5b,yE],[yb,y3w,y3,y1,y7],[y3w,y5,y1,y7,yR],[yx,y3,y5c,y1,y7],[yz,y1G,y3,y1,y7],[yx,y35,y3,y1,y7],[yx,yz,y1,y7,yR],[yQ,yz,y3,y1,y7],[yM,y5,y0,y1,y2a],[yT,y3,y34,y0,y2],[yc,y5,y34,y0,y2],[y3,y3u,y0,y12,y2],[y2i,y5,y4,y2N,y2],[y5d,y5,y4,y0,y2],[yI,y47,y5,y4,y2],[y7W,y5,y4,y0,y2],[yx,y0,yu,y1,yi],[y5,y5e,y0,y1,yi],[y1G,y3,y0,y1,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3:LN true stop_T 4 stop_d_4_3:=lSF (nl:=43) (nx:=stop_x_3) (dH stop_P 36 118 [0xbafd4c7fd4efbafd4c8fd4effd4c9fd4edfb0f0afd4cafd4eefd4eefb0f0af0afd4cbf0af6e5f6ef6efd4b6fd4b62f6ff21f6f292f21f25f385f44]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4:List (List Nat):=[[y1t,y4,y0,y1,yi],[y5,y5f,y0,y1,yw],[yI,yx,y5,y1,y7],[y1u,y5,y9,y7],[yx,y5,y15,y1,y7],[y1H,y5,y0,y1,y18],[y1h,y5,y1,yw,y7],[y5,y1G,y0,y1,yw],[y1h,y5,yu,y1,y2],[yx,y5,yu,y1,y7],[yc,y1h,y5,y1,y7],[y1h,ym,y3,y1,y7],[yb,y1h,y3,y1,y7],[y1h,y5,y1,y7,yR],[yo,y1h,y5,y1,y7],[yb,y1G,y3,y0,y1],[y5,y1G,y0,y1,yR],[yx,ym,y0,y1,yR],[yx,y5,y0,y10,y7],[y1e,yb,y1,y9,y7],[y1J,yb,y3,y1,y9],[y5,y2A,y1,y9,y7],[y1t,y5,y0,y1,y9],[y3x,ym,y0,y1,yR],[y1t,ym,y0,y1,y9],[yo,yQ,y5,y0,y1],[ym,y3,y0,y1I,y9],[yQ,y1l,y3,y0,y7],[yb,y4,y2A,y1,y2],[y1t,y3b,y0,y1,y2],[y1t,y4,y0,y1,yE],[y7X,y1t,y0,y1,y2],[y1t,y7Y,y4,y0,y2],[y5a,yb,y0,y1,y2],[y1r,y1t,y0,y1,y2],[y1r,yb,y0,y10,y2],[y1t,y4,y0,y1I,y2],[y1t,y1l,y4,y0,y2],[yb,y5d,y4,y0,y2],[y3,y0,yP,y1,yf],[y1h,y1K,y3,y1,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4:LN true stop_T 4 stop_d_4_4:=lSF (nl:=43) (nx:=stop_x_3) (dH stop_P 25 62 [0xaa990e0f70baf0df70fd42cbaf89f39f21f8af70f8920f70fd4c0f8af67f6e]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4:List (List Nat):=((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4)))
theorem stop_l_4:LN true stop_T 4 stop_d_4:=(LNa (LNa stop_l_4_0 stop_l_4_1) (LNa stop_l_4_2 (LNa stop_l_4_3 stop_l_4_4)))
def stop_x_4:=t16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4:233=stop_d_4.length:=by decide +kernel
def stop_d_5_0:List (List Nat):=[[y8,y5,y1,y9,y7],[y8,yb,y4,y1,y2],[y5g,y5,y0,yn,y1,y2],[y5h,y5,ye,y0,y1,y2],[y5,y5i,y0,yn,y1,y2],[y5,ye,y0,y2j,y1,y2],[y5,y0,yn,y1,y2,yf],[y5,y0,yn,y1,yf],[y5,yj,yn,y1,y2,y7],[yM,y5,yj,y0,y1,y2],[y13,yM,y5,y0,y1,y2],[ym,ye,y0,yn,y1,y2],[y5,y17,y0,yn,y1,y2],[yM,y5,ye,y0,y1,y7],[y5,y5j,y0,yn,y1,y2],[y5,ye,y0,yu,y1,y2],[yM,yB,y5,ye,y0,y1],[y7Z,yM,y5,y0,y1,y2],[y5,y4,y0,y1,y2,y80],[y2x,y5,y4,y0,y1,y2],[ya,yW,y5,y1,y2],[yW,y5,y4,y1,y2,y7],[yM,y5,y4,y0,y1,yE],[ym,y4,y0,yn,y1,yE],[y2x,y5,y4,y0,y1,yE],[yz,y5,yn,y1,y2,yy],[yM,ya,yz,y5,y1,y2],[yM,yz,y5,y4,y1,y7],[yM,y5,yY,y4,y0,y2],[yM,y5,y4,y0,y1,yO],[y5,y4,y0,y2j,y1,y2],[ym,y4,y0,yn,y1,yi],[y5,y4,y0,yu,y1,yi],[y5,y3y,y0,y2j,y1,y2],[ya,y5,y0,y2j,y1,y2],[y81,y5,y0,y2j,y1,y2],[y5,y0,y2j,y1,y2,y9],[yC,y5,y82,y0,y1,y2],[yC,yx,y0,yn,y1,y2],[yM,y5,y4,yZ,y1],[yM,y5,y0,y1,yy],[y83,y5,y0,y1,y2],[y1h,y5,yn,y1,y2],[yx,y5,y0,yn,y1,y7],[yB,yx,y5,y0,yn,y1],[yM,yx,y5,y0,y1,y2],[y5k,y5,y4,y0,y1,y2],[ym,y3b,y0,yn,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 100 50 [0xe12e00e0550e15e100f00d2f09babad3f2fbaf00f004f00fae5f43f66f09d2f66f524f66c1534e0fd49e4554f374fd49f4005aa00fd4a0f3705f180f48f180c,0xcb2b2ccb2005e000b2f1805e1b2e145445e045f854a24f8553]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[y5k,ym,y4,y0,y1,y2],[y84,y5,y4,y0,y1,y2],[yM,y5,y4,y0,y85,y2],[yM,y5,y4,y0,y1,y86],[yM,y5,y87,y0,y1,y2],[y2O,y5,y0,yk,y2],[y2O,y5,y0,y1,yq],[yW,y5,y11,y1,y2],[y8,yb,y11,y1,y2],[y5,y4,y0,y2P,y2],[ym,y4,y0,yk,y2],[y5,y4,y0,yk,yE],[y1s,y5,y4,y0,yk],[y5,y48,y0,yk,y2],[y8,y5,yj,y0,yk,y2],[yW,y5,y4,y0,yk,y2],[y8,y5,y37,y4,y0,y2],[y8,ya,yl,y5,yk,y2],[yl,yW,y5,y4,yk,y2],[y8,y1i,yl,y5,yk,y2],[y8,yl,y5,y37,y4,y2],[y5,y0,y23,yk,y2],[y8,y5,yk,y9,y7],[y8,yb,y4,yk,y2],[y5,ye,y0,yr,yk,y2],[y5,yj,y0,yk,y2],[y13,y5,y0,yk,y2],[y5,ye,y0,yk,y2,y7],[y5,y37,y4,y0,y2],[y5,y4,y0,yk,y2,yO],[ya,y5,y0,yk,y2,yi],[y5,y4,y0,yk,yi,y7],[y5,y4,y1S,yk,y2],[y5,y4,y2B,yk,y2],[yC,ya,y5,y0,yk,y2],[y5,y4,yZ,yk,y2],[y1v,y5,y4,yk,y2],[y88,y5,y4,y0,y2],[y5,yL,y0,yk,y2],[y5,y0,yk,y2,yy],[yx,y5,y0,yk,y2],[y5,y0,yk,y9,y7],[yB,y5,y0,yk,y9],[y5,yF,y0,yk,y2],[yb,y5,y4,y0,yk,y2],[yb,y4,y0,yk,y2],[y5,y4,y5l,y0,y2],[y5,y4,yt,y1,yq,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 254 66 [0xfd3e3fd3e3b2e0f85b22200aa2e1fd401fd401f38aa2e2b2b2050055b2e002e30e32e10e12e1442e9002e1442e1fd3eaf44fd3eaaaf39a4fd4a1f39ccb0f25f0,0xdf45f25ccfd4a2f0dfd4a102e00e622a0e0fd4a3002e00e0f670e1dd00fd4a4f68ddf6900f46cf4cfcff464e1f53f864e0f55f5442244aa2e0f87f54af6aaa4a,0x4e0a40a4aaf6bcc42aa2e10e12e14422cc4042e00e62e40e24e3ccf88f6b0ccfd4e8cce104ae12e0a2fd3e122f6c2e0af6c00a00ae10a0cfcf0e3402e000faf4,0x4e10cfcf040e24a03fd4a5f87fd4a422fd4a4f6d02f11f470e1f11f11002e30e3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y5,y4,y0,y1,yq,y2k],[y5,y4,y0,y2P,y1,y2],[y8,yb,y4,yt,y1,y2],[y5,y4,yt,yq,y7],[y5,y4,y0,yt,yq,y2k],[y5,y4,y0,yt,y2P,y2],[y8,y5,yt,y9,y7],[y8,yb,y4,yt,y2],[y5,y3,yt,y9,y7],[y3,yt,yg,y9,y7],[ym,y4,y0,y1,yq],[y5,yj,y0,y1,y2,yq],[y13,y5,y0,y1,yq],[y5,ye,y0,y1,yq,y7],[y5,yY,y4,y0,y2,yq],[y5,y4,y0,y1,yq,yO],[y5,y4,y0,y1,yq,y2Q],[y5,y4,y0,y1,y2,y89],[y8a,y5,y4,y0,y1],[yC,ya,y5,y0,y1,yq],[y5,yL,y0,y1,y2,yq],[y5,y0,y1,yq,yy],[y5,y4,y0,y1,yq,y2l],[y5,y4,yv,y1,yq,y7],[ym,y4,y0,y10,y2],[y5,y3c,y0,y10,y2],[yo,y5,yj,y0,y1,y2],[y8b,y5,y4,y0,y1,y2],[yo,y5,yY,y4,y0,y2],[y8c,y5,y4,y0,y1,y2],[yo,ya,y5,y0,y1,yi],[y42,y5,y0,y1,y2],[y5,y4,y2A,y0,y1,y2],[y8,y5,y3,y0,y1,yf],[y8,y5,yj,yr,y1,y2],[y8,y5,y0,y1,y2,yf],[y8,y5,y0,y1,yf],[y8,y5,yj,y1,y2,y7],[y8,yb,ye,y0,y1,y2],[y8,y5,y17,y0,y1,y2],[y8,yb,ye,y1,y2,y7],[y8,yb,ye,y1,y2],[y8,y5,y17,y1,y2,y7],[y2h,y5,y4,yr,y1,y2],[y8,ya,yW,y5,y1,y2],[y8,y5,yY,y4,y2,y7],[y8,ya,y5,y1,y2,yO],[y8,yl,yL,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 152 60 [0xdd2e20e22e0aa0e02e00e0fd4ed0e1dd00fd4a6fd4eefd4effb0002e20020e390e02e10e1f6e5f6f552f6ff212e700ccccf70ccb2b22e10e1220e1bafd4a7f5,0x5f89f555f26f26f8a5e00f8a00f304f004f46f8bf53f6ef895f0144baf00f00f444f8644fd4f8f89f8b4fd4f9fd4fa44f01f01f54f6ffd4fbf01f87fd4fb55f6,0xaf214fd4a8fd4fcfd4a85e02e05e22fd4fcf01f394ccb05a440cc4cccc44]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3:List (List Nat):=[[y8,yl,y5,y1,y2,yy],[y8,y1i,yW,y5,y1,y2],[y8,yW,y5,y4,y12,y2],[y8,yW,y5,yY,y4,y2],[y8,y51,yW,y5,y1,y2],[y8,yW,y5,y4,y36,y2],[y8,yW,y8d,y5,y4,y2],[y1i,yW,y5,y1,y2],[yW,y5,y4,y1,y2,yO],[yl,yW,y5,y4,y36,y2],[yl,yW,yT,y4,y1,y2],[y8,y2g,yl,y5,y1,y2],[y2g,yl,y5,y1,y2],[y8,yl,y5,y1,y2,y2a],[y8,y1i,y5,y12,y2],[y8,y1i,y5,y1,y2,yO],[y8,y1i,yl,yT,y1,y2],[y8,y5,y4,y12,y2,yO],[y8,yl,yT,y4,y12,y2],[y8,y5,yY,y4,y2,yO],[y8,yl,yT,yY,y4,y2],[y8,yb,y4,y1,y2,yO],[y8,y5,y1,yO,y9],[y8,y5m,y5,y1,y2,yO],[y8,yl,y4,y39,y1,y2],[y8,yl,yx,y1,y2],[y8e,y5,y4,y0,y1,y2],[y49,y5,y4,y1,y2,y7],[y8,y5,y0,y1,yy,yi],[y8,ya,y5,y1,yi,y7],[y8,yb,y4,y1,yi,y7],[y8,yJ,y5,y1,yi,y7],[y5n,y5,y4,y1,y7],[y5,y8f,y4,y0,y2],[y1H,y8,y5,y0,y1,y2],[yh,y8,y5,yL,y1,y2],[y8,y38,y5,y0,y1,y2],[yh,y8,y5,y1,yy],[y8,ya,yb,y1,y2],[y8,y5,y23,y1,y7],[y8,yx,y5,y0,y1,y7],[y8,yx,y5,y1,y7],[y8,yb,y1,y2,y9],[y8,ym,y1,y9,y7],[y8,yb,y5,y1,y9,y7],[y8,yb,y1,y9,y7],[y5,y0,y5o,y1,y2],[y8,y5,y0,y29,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3:LN true stop_T 5 stop_d_5_3:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 213 51 [0xf37f56405f254ccfd4a2ae0f0da44fd4fdf384fd4fdf0da44fd40145e0fd4fe5fd4ff4fb155aafd4fff0dfb1f45afb2fb3aa5e0fd5035fd5045fd4fefd5055e0,0xfb25fd4a244554f71fd5054fb45fd50355fd504fb1fd508fb45aaf72fb45a4fd4a9b25b22e2b2e2fd40344b2f7225225e02e15af6bb2b24fd4a8240e12e00e02,0x20e14f88f70ccfd50a5fd4e850e040e05b2b2005500b2b20a002e00e0af6cae12e2aafd4aafd50b2a2fd50cb2b20e3b2e3050e32e00e0fd50d0d1afd50eafd4a,0x8fd50c25fd50f0e4fb5fd511f73fd4a822f8ce10450e144faf4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4:List (List Nat):=[[y8,yb,y4,yv,y1,y2],[y1k,y5,y4,y0,y1,y2],[yb,y1k,y4,y0,y1,y2],[y8,y1r,yb,y0,y1,y2],[y8,yb,y4,y0,y1I,y2],[y8,yb,y1l,y4,y0,y2],[y1k,y5,y4,y1,y2,y7],[y8,y1l,y5,y4,y2,y7],[yb,y1k,y4,y1,y2,y7],[y8,y1r,yb,y1,y2,y7],[y8,yb,y4,y1I,y2,y7],[y8,yb,y1l,y4,y2,y7],[y3d,y8,yb,y4,y1,y7],[y8,yJ,yb,y1,y2],[y8,yb,y4,y1C,y1,y2],[y8,yb,y1k,y4,y1,y2],[yb,y1k,y4,y1,y2],[y8,y1r,yb,y1,y2],[y8,yb,y4,y1I,y2],[y8,yb,y1l,y4,y1,y2],[y8,yb,y1l,y4,y2],[yG,y8,yb,y4,y1,y2],[y2h,y5,y4,y1,y2,y7],[yh,y5p,y5,y1,y2],[yh,y8,y5,y3a,y1,y2],[y1L,y8,y5,y1,y7],[y8,y1K,y1,y9,y7],[yd,y5,yj,yr,y1,y2],[yc,y5,yj,yr,y1,y2],[y43,y5,y3,y0,y1,y2],[y5,y3,y0,yr,y1,yf],[y1A,y5,yj,yr,y1,y2],[y43,y5,y3,yj,y1,y2],[y5,y3,yj,yr,y1,yf],[y1T,y5,y3,yj,yr,y1],[y2C,y5,y3,yj,y1,y2],[y8g,y5,y3,y0,y1,y2],[yX,y5,y3,y0,y1,yf],[y5,y3,yj,y1,y2,yO],[yl,yT,y3,yj,y1,y2],[y2R,y5,ye,y0,y1,y2],[yc,yl,y5,yj,y1,y2],[y2D,y5,ye,y0,y2],[y5,ye,y0,y5q,y1,y2],[y2y,y5,yj,y0,y1,y2],[y5,y3,yj,y2S,y1,y2],[y5,y3,y8h,y0,y1,y2],[yT,y5,y3,y0,y1,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4:LN true stop_T 5 stop_d_5_4:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 151 93 [0xf11f11b200f115b2fd513f6db2fd4fbf115b2fd5145b2b2fd50db2b2a4fd50f5b2fd515fd4a8fd4fcfb55b2fd5115b2fd4a8200b2b2005500b2b20b25f67fd4e,0xd5b2ddfb00fd516005e2b2fb6fd518fd519fd51ab25fd51b5fd51c5e1f68fd4ee5e1fd51d5e2b25ddfd51e5e0dde0b25ddb25e0fd51ffb0b255dd55b25b25fd5,0x200fd520004fd52140fd521440e6c3e00e05f8b4bafd522fd5235fd524fd523fd5245baf3045e14422fd5254fd525]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5:List (List Nat):=[[y5,ye,y0,yu,y1,yi],[yc,y5,yj,y0,y1,yi],[y5,y3,y0,y1,yi,yf],[y5,y3,yj,y1,yi,y7],[y5,y3,y17,y0,y1,yi],[y5,y3,yj,y1S,y1,y2],[y5,y3,y8i,y0,y1,y2],[yC,y5,y3,y0,y1,yf],[y5,y3,yj,yZ,y1,y2],[y5,y3,y8j,yZ,y1,y2],[yU,y5,ye,y0,yu,y1],[yc,yU,y5,yj,y0,y1],[y5,y3,y0,y44,y1,y2],[yU,y5,y3,y0,y1,yf],[yU,y5,y3,yj,y1,y7],[yU,y5,y3,y17,y0,y1],[y5,y0,y1,yp,y2,yf],[y5,y0,y1,yp,yf],[yI,y5,yj,y1,y2],[y5,yj,y1,yp,y2,y7],[y1n,y5,yj,y0,y1,y2],[y13,yI,y5,y0,y1,y2],[y2E,ye,y0,yp,y2],[y1u,y5,ye,y0,y2],[y5,ye,y0,y1,y2,y2z],[y2L,y5,ye,y0,y1,y2],[yI,y5,ye,y1,y2,y7],[y5,y17,y0,y1,yp,y2],[y5,ye,y0,y2N,y1,y2],[y5,y8k,y0,y15,y1,y2],[y13,y5,y0,y15,y1,y2],[y5,ye,y15,y1,y2,y7],[y5,ye,y0,y1,y2,y4a],[y4b,y5,ye,y0,y1,y2],[y5,yj,y0,y1,y2,y18],[yd,y5,y0,y1,y2,yf],[yd,y5,y0,y1,yf],[yd,y5,yj,y1,y2,y7],[yd,yb,ye,y0,y1,y2],[yd,y5,y17,y0,y1,y2],[yd,y3e,ye,y0,y2],[y5,y3,yj,y1U,y1,y2],[y5,y3,y8l,y0,y1,y2],[yc,y5,yj,y0,y1,y2],[y5,y3,y8m,y0,y1,y2],[y5,y1q,y3,y0,y1,yf],[y5,yj,y0,y1,yw,yf],[y5,y0,y1,y2,yw,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5:LN true stop_T 5 stop_d_5_5:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 130 72 [0x5fd4abfd4abf57fd412f5745f745f74fd528fd528fd5294f00baf74baf304fd5294fd52af00f8d4f0afd4adfd4adf75fd52d4e2f00fd52e4f004f0af0afd52f4,0x5e0f554fd530fd531554f554e0fd52afd52e445fd531fd531f8d42f8e242fd4ae4422aa2e19fd2694e19e1fd530f8e52fd5315afd533afd533afd534fd534f0a,0xf0a44ba44f00f00fd535f0af0a4f58fd53744f0a4fb7fb74e02254f594f59fd423fb8f59]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6:List (List Nat):=[[y5,y0,y1,yw,yf],[y3f,y5,y0,y1,y2,yw],[y1T,y5,yj,y0,y1,yw],[y53,y5,yj,y0,y1,y2],[y5,yj,y1,y2,yw,y7],[yh,y5,yj,y1,y2,yw],[y14,y5,yj,y0,y1,y2],[y13,yh,y5,y0,y1,yw],[y5,y17,y0,y1,y2,yw],[y5,y3,y4c,y0,y1,y2],[yc,y5,y3,y0,y1,yf],[yc,y5,y4c,y0,y1,y2],[y5,yj,y0,yu,y1,y2],[y5,y4c,y0,yu,y1,y2],[y5,ye,yu,y1,y2,y7],[yh,y5,ye,yu,y1,y2],[y5,yj,y54,y0,y1,y2],[y1B,y5,yj,y0,y1,y2],[yc,y5,yj,y0,y1,yf],[yc,y5,y0,y1,y2,yf],[yc,y5,y0,y1,yf],[yc,y3f,y5,y0,y1,y2],[yc,y1T,y5,yj,y0,y1],[yc,y5,yj,y1,y2,y7],[yc,yh,y5,yj,y1,y2],[yc,yb,ye,y0,y1,y2],[yc,y5,y17,y0,y1,y2],[y1A,y5,y3,y0,y1,yf],[y1A,y5,yj,y0,y22,y2],[y5,yj,y0,y22,y2],[y5,yj,y0,y1,y2,y55],[y1A,y5,y0,y1,y2,yf],[y1A,y5,y0,y1,yf],[y1A,y5,yj,y1,y2,y7],[ym,y3,yj,y0,y1,y2],[yQ,y3,yj,y0,y1,y2],[y1T,y5,y3,y0,y1,yf],[ym,y3,yj,y0,y1,yf],[yQ,y3,yj,y0,y1,yf],[y5,yj,y0,y1,yf,y2M],[y1B,y5,yj,y0,y1,yf],[ym,y3,y0,y1,y2,yf],[yQ,y3,y0,y1,y2,yf],[y5,y0,y1,y2,yf,y2M],[y1B,y5,y0,y1,y2,yf],[yB,y5,y3,y0,y1,yf],[ym,y5,y3,y0,y1,yf],[ym,y3,y0,y1,yf]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6:LN true stop_T 5 stop_d_5_6:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 134 59 [0xfd412fd412fd53bfd53cf00fb9f00f0afd423f3afd423fd423f55fb855f55fb92fd4155fd53ffd540fd541fd4affbabaf55f3afbaf3af00babafd540f89f0af0,0xaf00f3afbb55f5af59f59fbcfbcfd419f304f8ffd422fd422fd5224e1fd547fd5484e0f55fd5494f76fd547f76f3af0144bae0f8f4fd54844f00f3afd5234fd5,0x4bfd54cf01f01fd549fd54df01fd425bafd4b0f90f00f914f304fd425fd54bbafd4b0fd54cf90fb8bafbafd54ffd53bfbbbafd53cf5afd550bafd551f76f00fd,0x552f304fd553fd554f3bfd556fd557f3bfd558d3fd4f9f75f58fd559f92]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7:List (List Nat):=[[y5,y3,y0,y1,yf,y46],[y5r,y5,y3,y0,y1,yf],[yQ,y5,y3,y0,y1,yf],[yQ,y3,y0,y1,yf],[y5,y57,y3,y0,y1,yf],[y5,y0,y1,yf,y2M],[y1B,y5,y3,y0,y1,yf],[y1B,y5,y0,y1,yf],[y5,y3,y0,y1,y2,yf],[y5,y3,y0,y1,yf],[y45,y5,yj,y0,y1,y2],[y5,y3,yj,y1,y2,y7],[y1T,y5,y3,yj,y1,y7],[y1T,y5,y58,yj,y0,y1],[y1T,y45,y5,yj,y0,y1],[y1T,y5,y3,yj,y0,y59],[yb,y3,yj,y0,y1,y2],[ym,y3,yj,y1,y2,y7],[yb,y3,yj,y1,y2,y7],[yb,y3,yj,y1,y2],[y5,yj,y1,y2,y7,yR],[yo,y5,yj,y1,y2,y7],[y1x,y5,yj,y0,y1,y2],[y5,y3,y8n,y0,y1,y2],[y13,y5,y3,y0,y1,yf],[y13,yb,y3,y0,y1,y2],[ym,ye,y0,y1,y2,yR],[yo,yb,ye,y0,y1,y2],[yb,y3,y17,y0,y1,y2],[y5,y17,y0,y1,y2,yR],[y5,ye,y0,y10,y2,y7],[yo,y5,y17,y0,y1,y2],[y8o,y5,y17,y0,y1,y2],[y5,y3,y17,y0,y1,y2],[y5,y3g,y0,y3z,y2],[y5,y4,y0,y3z,yE],[y1s,y5,y4,y0,y3z],[ya,y5,y0,y1,yE,yw],[y5,y4,y0,yu,y1,yE],[yc,ya,y5,y0,y1,yE],[y5,y3,y0,y1,yy,yE],[yx,y3,y0,y1,yE],[yb,y3,y4,y0,y1,yE],[ya,ym,y3,y0,y1,yE],[y5,y4,y0,y5b,yE],[y4d,ya,y5,y0,y1,yE],[y5,y3,yL,y0,y1,yE],[y5,y3,y0,y1,yE,y5s]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7:LN true stop_T 5 stop_d_5_7:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 173 35 [0xfd554fd558f93fd4b1fd4b1f77fd55df57f304f00baf74baf304f3bfd55ebafbdfd4b2e0fd560fd561fd562fd563f3bf77f2ffd4fafd52dfd537fd564fbdfd56,0x5fd566fd4b3fd4b3fd564f3afd559fbdfd567f00f00fb9f00f0af3af00baf77f304fd565f00fd4b4e1f92fd540fd4b4fd568f0afd569f0afd56af00f00f92f93,0xfd55efd566f00f59babaf77fd558baba44fd56bf3af915fbefd56df91f94ba5fd4fbf90f90ba5f955e2fd54d5fb75fbcf90fbe5fbff66bafd4a7fd571f6ff95f,0xd552422fc0fd4b5fc0fd573f95fd421fd4fc5f90fd41ffd5742fd573fd571fd4b6fd575fd4b6fd4215fd575f21fd420f0bfd576fd420fd42022442e3442e944f,0x5b0f5bf5cae12e5fd4b7f5d220f5bf5df5c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8:List (List Nat):=[[y1s,y5,y3,yL,y0,y1],[y3h,y5,y3,y4,y5t,y2],[y3h,y3,y4,y0,y5t,y2],[ya,yz,y5,yu,y1,y2],[yc,yz,yL,y0,y1,y2],[y38,yz,y3,y0,y1,y2],[y1D,y5,y1,y9,y7],[y3w,y5,y3,y1,y7],[yx,y3,y0,y5c,y1,y2],[yx,yz,y3,y1,y7],[y35,y5,y3,y1,y9,y7],[yb,yz,y3,y1,y9,y7],[yz,y5,y1,y9,y7,yR],[y1D,yb,y4,y1,y2],[y2C,y5,y4,y0,y1,y18],[yd,y5,y5u,y0,y1,y2],[yd,y5,y0,y5v,y1,y2],[yd,yb,y4,y0,y1,y2],[y5,y3,y1E,y9,y7],[yd,y5w,y5,y0,y1,y2],[yc,yl,yL,y0,y1,y2],[y5,y0,yn,y1,y2,y2a],[y5,y3,y0,y12,y2,y2a],[y5,y3,y34,y0,y2],[y1i,yT,y3,y0,y12,y2],[yc,y1i,y5,y0,y12,y2],[yl,y3,y3u,y0,y1,y2],[y1i,y2R,y5,y0,y1,y2],[y3A,y5,y4,y0,y12,y2],[y5x,y5,y4,y0,y12,y2],[y3,y4,y0,y39,y12,y2],[y2R,y5,y4,y0,y12,y2],[y2R,y5,yY,y4,y0,y2],[y14,y5,yY,y4,y0,y2],[y5,yY,y4,y0,yu,y2],[yx,y3,yY,y0,y2],[yI,y5,y4,y1,y2,yO],[yc,y5,y0,y1,yO,y9],[y3A,y5,y0,y1,yO,y9],[yx,y3,y0,y1,y2,yO],[yI,y8p,y5,y4,y1,y2],[y8q,y5,y4,y0,y1,y2],[yc,yl,yx,y0,y1,y2],[yI,y2i,y5,y4,y2],[y1n,y2i,y5,y4,y0,y2],[y2i,y5,y4,yu,y1,y2],[y5,y4,y0,yu,y1,y3B],[y8r,y2D,y5,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8:LN true stop_T 5 stop_d_5_8:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 119 113 [0xf27f5bf5c52e2f49e0fd4b842e0f9699f972fd57cfd57c2fd4b9fd57d2e099fd57e99f98229f3cfd57e2e0f99f49f965f97fd50df9855225e12e50020e1fc1fd,0x4a75fd50555f9a554e054f715fc2f9bf9afb45fc2fd4baf9bfd508fd2705f72f265595a59aa0a4c5b2fd43422a4329f19f19a4e0a4a4f7884]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9:List (List Nat):=[[y8s,y2D,y5,y4,y0,y2],[ya,y2D,y5,y0,y2],[y2D,y5,y0,y2,y9],[y2D,y5,y4,y0,y2,y7],[yx,y16,y0,yp,y2],[yI,y5,y37,y4,y0,y2],[y16,y5,y4,y0,y2,y2z],[y2L,y16,y5,y4,y0,y2],[yI,y16,y5,y4,y2,y7],[y47,y5,y4,y0,yp,y2],[y16,y5,y4,y0,y2N,y2],[y8t,y5,y4,y0,y1,y2],[y8u,y5,y3,y0,y1,y2],[yx,y3,y0,y1,y8v,y2],[yd,ya,y5,y3C,y2],[yd,y5,y0,y2Q,y9],[y8w,y5,y4,y0,y1,y2],[y5,y4,y0,y5q,y1,yi],[y2y,y5,yL,y0,y1,y2],[y8x,y5,y3,y0,y1,y2],[y2L,y5,y4,y0,y1,yi],[yI,y5,y4,y1,yi,y7],[y5,y4,y0,y2N,y1,yi],[y5,y4,y15,y1,yi,y7],[yd,y5,y0,y1,yy,yi],[yd,y5,y0,y1,y2,y4e],[y5,y0,yu,y1,yi,y9],[y5,y4,yu,y1,yi,y7],[yc,y5,y0,y1,yy,yi],[yc,y5,y0,y1,y2,y4e],[yc,yx,y0,y1,yi],[yc,y5,yF,y0,y1,yi],[ya,y5,y0,yu,y1,yi],[y4f,y5,y0,yu,y1,yi],[y5,y0,yu,y1,yi,y3D],[yc,y5,y4g,y0,y1,yi],[y4h,y5,y0,y1,yy,yi],[y1H,y5,y3,y0,y1,y2],[y5,y3,y2m,y0,y1,yi],[ya,ym,y3,y0,y1,yi],[y5y,y5,y3,y0,y1,yi],[ya,y1x,y5,y0,y1,yi],[yx,y3,y0,y1,yi,y7],[y5,y3,y4g,y1,yi,y7],[ym,y4,y0,y1,yi,yR],[yJ,ym,y3,y0,y1,yi],[yo,yb,y4,y0,y1,yi],[y4i,y4,y0,y1,yi,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9:LN true stop_T 5 stop_d_5_9:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 68 119 [0x5e18e02ae124a48522aa55ae022a44fd4bbf795f7a5a4f79f7af78fd5885e300220044aaf7bfd4af05f7b25fd58af7b58e05fd58b2e1f9cfd4b5f9c]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10:List (List Nat):=[[y5,y4,y0,y1,yE,yR],[y5,y4,y0,y10,yi,y7],[yo,yJ,y5,y0,y1,yi],[y5,y3,y5z,y1S,y1,y2],[yC,y5,y4,y0,y1,y2z],[y5,y4,y0,y8y,y1,y2],[yd,y4j,y5,y0,y1,y2],[yC,y5,yF,y0,y1,yw],[y5,y3,y5f,y0,y1,y2],[y5A,yb,y4,y1,y2],[yd,yb,y4,yZ,y1,y2],[y5,y4,yZ,y8z,y2],[y1v,y5,y3,y1,yy],[y1v,y5,y4,y8A,y2],[y1H,y5,y0,y1,yp,y2],[y1n,y5,yL,y0,y1,y2],[y2E,ya,y5,y0,yp,y2],[y1u,ya,y5,y0,y2],[yI,yx,y5,y0,y1,y2],[yx,y5,y0,y1,yp,y7],[y1u,y5,y0,y2,y9],[y5,yv,yp,y9,y7],[yI,y5,y1,y9,y7],[yI,y5,yF,y1,y2],[y2E,yI,y5,y4,y0,y2],[y5B,y1u,y5,y4,y0,y2],[y1u,y5,y4,y2,y7],[yh,y1u,y5,y4,y2],[yI,yb,y4,y1,y2],[yx,y5,y0,y15,y1,y2],[y5,y15,y1,y9,y7],[y5,yL,y0,y1,y2,y18],[y5,y0,y1,y18,y9,y7],[y5,yF,y0,y1,y2,y18],[yb,y4,y0,y1,y2,y18],[y1H,yd,y5,y0,y1,y2],[yG,yd,y5,yL,y0,y2],[yd,y5,y2m,y0,y1,y2],[yd,ya,ym,y0,y1,y2],[yd,ya,yb,y0,y1,y2],[yd,ya,y5,y2b,y2],[yd,yx,y5,y0,y1,y7],[yd,yS,y5,y9,y7],[yd,yb,y0,y1,y2,y9],[yd,y5,yF,y1,y2,y7],[yd,ym,y0,y1,y9,y7],[yd,yb,y0,y1,y9,y7],[yd,y5,y0,y29,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10:LN true stop_T 5 stop_d_5_10:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 158 26 [0x2fd4b62f570fd58dbafd58d050e15e1002e00e4b2e04080e12e15c04c74e00e15245afd58eae09fd58e9900f5e0e2422909e0090f5e90e6af5fafd58e0e1a0f9,0xdf9d0040e1554fd45140f9df9d0334afd4bc9e2088f5e880e59e1550e15e1004fd590afd5900e3fd59122fd2d8fd2d80fd591fd4bdc740c74e000afd590aa9f5,0xf0f5e009e00e4fd45e00fd45f5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11:List (List Nat):=[[yd,yJ,ym,y0,y1,y2],[yd,yJ,yb,y0,y1,y2],[yb,y8B,y4,y0,y1,y2],[yd,y1r,yb,y0,y1,y2],[yd,yb,y1l,y4,y0,y2],[yG,yd,yb,y4,y0,y2],[yc,y5,yL,y0,y1,y2],[y8C,y5,y3,y0,y1,y2],[y1H,y5,y0,y1,y2,yw],[y1H,y5,y0,y1,yw],[y1h,y5,y0,y1,y2,yw],[yx,y5,y0,y1,yw,y7],[ym,y0,y1,yw,y9],[y14,y5,y1,y9,y7],[y14,yb,y4,y1,y2],[y5,y4,y5C,y0,y1,y2],[y5,y8D,y4,y0,yu,y2],[y5,y5e,y0,y1,y2],[yx,y5,y0,yu,y1,y2],[y5,yu,y1,y9,y7],[y5,y4,y5D,y0,y1,y2],[yc,y1h,y5,y0,y1,y2],[yc,yx,y5,y0,y1,y7],[yc,y5,y0,y29,y1,y2],[yc,y1r,yb,y0,y1,y2],[yc,yb,y4,y0,y1I,y2],[yc,yb,y1l,y4,y0,y2],[y8E,y5,yL,y0,y1,y2],[y1e,y5,yL,y0,y1,y2],[y24,y5,yL,y0,y1,y2],[y8F,y5,y3,y0,y1,y2],[y5,y1f,yL,y0,y1,y2],[y4k,y3,yL,y0,y1,y2],[y2F,y5,yL,y0,y1,y2],[y8G,y5,y3,y0,y1,y2],[y5,y1F,yL,y0,y1,y2],[y5,y3,yL,y1M,y1,y2],[y5E,y5,y0,y1,yy],[y5,y0,y1,yy,y5F],[y3E,y5,y3,y0,y1],[yx,y5,y3,y5G,y1,y7],[yx,y5,y3,y0,y1,y5s],[yx,y1h,y5,y3,y1,y7],[y1h,y5,y3,y1,y2,y7],[y1h,y5,y3,y1,y7],[y5,y1G,y3,y0,y1,y2],[y5,y1G,y3,y0,y1,y7],[yx,ym,y3,y0,y1,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11:LN true stop_T 5 stop_d_5_11:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 94 93 [0xf11fb7f1105fd46c5e0cc5fd4bdfd5925fd592fd5932e40e22e50e0550e15e10055fd58a0cc0e0fd594f7bf9efd4aff9e0e3fd594f9ff9ef9f525fbc50b2e20,0x8bae10442e05fd592f9f54e0f3cbabaf4afa044fd599fd59afd58bfd593fd57dfd59b4fd50bf7cf4afd4be22fd59d]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12:List (List Nat):=[[yx,yb,y3,y0,y1,y7],[yx,y5,y0,y1,y7,yR],[yo,yx,y5,y0,y1,y7],[yx,y5,y3,y0,y1,y7],[y1e,y5,y1,y9,y7],[yb,y3,yv,y1,y9,y7],[yo,y5,yv,y1,y9,y7],[y1J,y5,y3,y1,y9,y7],[y1y,y5,y1,y9,y7],[y3x,y5,y3,y0,y1,y7],[yb,ym,y3,y0,y1,y9],[ym,y5,y0,y1,y9,yR],[y3x,ym,y3,y0,y1,y7],[ym,y0,y1,y9,yR],[yQ,y5,y3,y0,y1,y7],[yo,yb,y5,y0,y1,y9],[yb,y3,y0,y1I,y9,y7],[yb,y1l,y3,y0,y9,y7],[yQ,yb,y3,y0,y1,y7],[y4i,y5,y0,y1,y9,y7],[y5,y0,y10,y9,y7],[y5,y3,y0,y29,y1,y7],[yB,y5,y3,y0,y29,y1],[y3F,y5,y0,y29,y1,y2],[y1e,yb,y4,y0,y1,y2],[y1e,yb,y4,y1,y2,y7],[yo,yb,y4,yv,y1,y2],[y1J,yb,y3,y4,y1,y2],[y5,y4,y2A,y1,y2,y7],[y1t,y5,y4,y0,y1,y2],[ym,y3b,y0,y1,y2,yR],[ym,y4,y0,y1,yE,yR],[yJ,ym,y3,y0,y1,yE],[y1t,ym,y4,y0,y1,y2],[y1t,y4,y0,y1,y2],[ym,y4,y0,y3v,y2],[yo,y1l,y5,y4,y0,y2],[yb,y5,y4,y0,y10,y2],[y1r,ym,y3,y0,y1,y2],[yo,y1r,yb,y0,y1,y2],[ym,y3,y4,y0,y1I,y2],[yo,yb,y4,y0,y1I,y2],[yo,yb,y1l,y4,y0,y2],[yb,y1t,y4,y0,y1,y2],[yb,y4,y0,y10,y2],[y4l,yb,y4,y0,y1,y2],[yb,y3,y0,y1,y2,y2a],[y8H,yb,y1l,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12:LN true stop_T 5 stop_d_5_12:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 189 17 [0xfa0fd59bfd46e2afd50cfd599f7cf98fd59d2fd46ef9efa1fd59afd4bf242e6f7d00fd4744baf7d0f7ebafc3f5ffd40022f7e042e00e042200fd470f3b2fc4fd,0x4b5fd59df4afd4be22fd5a3fd4b5fd5a3fd5a40e3fd4c0004f99f3bfd50efd5a5fc40d1fd5a50fd496fd5a6fb55fd4c1fd5a7fd5115fa0fd59bfd4c2f99fd5a7,0xf3bf730f5f00522fd4b6fa100f5ff5f0fd4b6e000fd479e1040f7dfc5f1120f7efc5fc33fc0fd4c3f9cfc4fc6fd4b5fc7fd4b5fd3e3fc6fd4c3fc7fd5a4fd4c3,0xfd5abd0fd5ac0e12e1c0c022f795fd479fd4b603f79fd573fd4c422fc8fc9fcaf95fd5a6fa2f11f4bfd5b2fd4c3fc90fa2f4bf11fd4c4fca02f11fd5b20e1f11,0xf1100bafd51dfd4c5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13:List (List Nat):=[[yb,y1F,y4,y0,y1,y2],[yb,y3,y4,y1M,y1,y2],[y5,y8I,y0,y1,y2],[yJ,y5,y0,y10,y2],[y5,y5H,y0,y1,y2],[y5,y3a,y1f,y0,y1,y2],[y5,y3a,y3,y0,y1,y7],[y1u,y3,y6,y9,y7],[y3,y0,yg,y1,y2n,y9],[y1H,y3,y0,yP,y1,y2],[ya,y3,y0,yP,y1,yE],[y3,y3i,yP,y1,y2,y7],[y3,y0,yP,y8J,y1,y2],[y3f,y3,y0,yP,y1,y2],[yh,y3,y3i,yP,y1,y2],[y3,y3i,y0,yP,y1,yf],[y3,y0,yP,y1,y2,yf],[y3,y0,yP,y1,yf],[y8K,y3,y3i,y0,yP,y1],[y3,y2A,y6,y1,y9,y7],[y1J,y3,yg,y1,y9,y7],[y19,y3,yv,y1,y9,y7],[y5I,y3,y6,y9,y7],[y8L,y1K,y3,y0,y1,y7],[y3,y0,yg,y3j,y9],[y3E,y3,y0,yg,y1],[y3x,y3,y0,yg,y1,y7],[yb,y3,y0,yg,y1,y9],[y1K,y3,yj,y1,y2,y7],[y1K,y3,y17,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13:LN true stop_T 5 stop_d_5_13:=lSF (nl:=233) (nx:=stop_x_4) (dH stop_P 48 105 [0x25500ccfd4b6fd4b60e045004e1fd52109f5e0e65fd4abe1babafd5b3fc30ba0e3fd5b49c30e3bafd4c699fd48dfd48cc35fd495]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ ((stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)) ++ ((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ stop_d_5_13))))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa (LNa (LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2)) (LNa (LNa stop_l_5_3 stop_l_5_4) (LNa stop_l_5_5 stop_l_5_6))) (LNa (LNa stop_l_5_7 (LNa stop_l_5_8 stop_l_5_9)) (LNa (LNa stop_l_5_10 stop_l_5_11) (LNa stop_l_5_12 stop_l_5_13))))
def stop_x_5:=t16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5:654=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[ym,y3,y4,y0,y1,y2],[yc,y5,y4,y0,y1,y1N],[yo,y5,y4,y0,y1,y2],[y5,y3,y0,y1,y1N,y9],[ya,y3,y0,y2o,y1,y2],[y3,y0,y2o,y1,y2,y9],[y3,y0,y2o,y1,y1N,y9],[y19,y3,y4,y0,y1,y2],[y3,y0,y2o,y8M,y1,y2],[y5,y1f,y4,y0,y1,y2],[y8,y5,y4,yr,y1,y2],[y8,yl,y5,y4,y1,y2],[yK,y5,y3,y1,y9,y7],[yb,yK,y3,y4,y1,y2],[yh,y8,y5,y4,y1,y2],[y8,y3,y6,y1,y9,y7],[y3G,y3,y6,y1,y9,y7],[yK,y3,yg,y1,y9,y7],[y3,y8N,y4,y0,y1,y2],[yX,y5,ye,y0,yn,y1,y2],[yT,y5,ye,y0,yn,y1,y2],[yC,y5,ye,y0,yn,y1,y2],[y5,yj,y0,yn,y1,y2],[y13,y5,y0,yn,y1,y2],[y5,ye,y0,yn,y1,y2,y7],[yB,y5,ye,y0,yn,y1,y2],[yM,y5,ye,y0,y1,y2],[yW,y5,y4,y0,y1,y2],[y5,y4,y0,yn,y1,y2,yE],[y5,y4,y0,yn,y1,yE],[y1s,y5,y4,y0,yn,y1],[ya,yz,y5,yn,y1,y2],[yz,y5,y4,yn,y1,y2,y7],[yM,yz,y5,y4,y0,y1,y2],[y5,y4,y0,y1E,yn,y2],[yX,ya,y5,yn,y1,y2],[y5,yY,y4,y0,yn,y2],[y5,y4,y0,yn,y1,y2,yO],[yM,yl,y5,y4,y0,y1,y2],[yC,y5,y4,y0,yn,y1,y2],[y5h,y5,y4,y0,y1,y2],[y4m,yT,y5,y4,y0,y1,y2],[y5,y4,y0,yn,y1,yi,y7],[yB,y5,y4,y0,yn,y1,yi],[yM,y5,y4,y0,y1,y2,yi],[yM,y5,y4,y0,y1,yi],[yC,y5,y3y,y0,yn,y1,y2],[yC,y5,y4,y0,y2j,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 468 60 [0x2e30e02e00e22e80e02bdbd0e33e00e02e10e12e30e02e00e120fd19efd19ec7fd3d60e1fd19cfd19c0e52e19e0fd19e0e52e102202e10e122fd37efd37e2fd1,0x9e2e700330eb2e00e4252e1005e12e9d22020e02e20020e22025e100f0902e20e020e52e10e09900170e0b30e0c3d2c3e00e599001701e00e79e1c30e4c30e42,0xe10e14f60c1aba5d3f2ffaef435e1fd1bbe2f1acd4f66f524e0f1af374e0f1af185544fd1c1f7f55fd1b0fd1b05522f7ffd3d7f7ff85f385f37af44a2f39525f,0x255f0dc1aaf4555f67fa3f0d2c1e1f48f4855f18fa3fa3f85f39f45c1c100f4cf4c4ae022f80e14f68f69a45005004e1f46a4f53400a4a5fd285f86fd285f69a,0x4babaf5404e0aa44244fd285f870e5a4bae20e14e0f125545544b2f6ab2004b2f4644b2b20044b2f6bf5305aaf880f690fa3f48f860f6bf88a4fd3d9fd3d90e8,0x40e050400c90055b2b200b2e0fd3da005e14e45a5455fd4e85a5a2f6c02020f48fa33fd4e8f6c0a5faf550e23e0f2ffd3db550e1faffd1bdb255f6da2ba24f47,0xaba00500b25fa3f48005b2f472005e2b2e10335fd4edfd4edfd3dcfd3dc5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[y5,y4,y0,y2j,y1,y2],[yC,y4m,y5,y4,y0,y1,y2],[yC,ya,y5,y0,yn,y1,y2],[yC,y5,y0,yn,y1,y2,y9],[yC,yM,y5,y4,y0,y1,y2],[y5,y4,yZ,yn,y1,y2],[y1v,y5,y4,yn,y1,y2],[y5,y8O,y4,y0,y1,y2],[y3k,y5,y4,y0,yn,y2],[yM,yU,y5,y4,y0,y1],[y5,y0,yn,y1,y2,yy],[yM,ya,y5,y0,y1,y2],[yx,y5,y0,yn,y1,y2],[y5,y0,yn,y1,y9,y7],[yB,y5,y0,yn,y1,y9],[y5,yF,y0,yn,y1,y2],[yM,y5,y0,y1,y2,y9],[y4n,y5,y4,y0,yn,y1,y2],[y2T,y5,y4,y0,y1,y2],[ym,y5,y4,y0,yn,y1,y2],[ym,y4,y0,yn,y1,y2],[yb,y4,y0,yn,y1,y2],[yM,y5,y4,y0,y1,y7],[y5,y4,y0,y5J,y1,y2],[y3H,y5,y4,y0,yn,y1,y2],[y5,y4,y0,yu,y1,y2],[y5,y4,y25,y0,yn,y2],[yM,yB,y5,y4,y0,y1],[y8P,yM,y5,y4,y0,y1,y2],[y5K,yM,y5,y0,y1,y2],[y3,y0,y1g,y1,y2,yy],[yM,y3,y0,y6,y1,yy],[y3,y0,y1g,y1,y9,y7],[y3,y0,y5L,y6,y1,y7],[yB,y3,y0,y1g,y1,y9],[y3,yF,y0,y1g,y1,y2],[y8Q,y3,y4,y0,y1,y2],[y1x,y4,y0,y1g,y1,y2],[y3,y4,y25,y0,y1g,y2],[y3,y4,y0,y1E,y1g,y2],[y3,y4,yZ,y1g,y1,y2],[y3,y4,y0,y8R,y1g,y2],[y8,y5,y11,y0,yk,y2],[y5,y11,y0,yk,y2],[y2O,y3,y0,y6,yk,y2],[y8,y5,y11,y0,yt,y2],[y5,y3,y11,y0,yt,y2],[y5,y11,y0,y1,y2,yq]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 473 4 [0xf43fd3dcfd3dc355fd3dcfd4eefd3dcfd4effb0fd3dc0033f2250b25fd1c2cc4fd4eef6efb05f12f6fb2b2fa3f485055005e00e7fd3de0e1f210e35e30e04005,0xe10e83e00e445e20ed5e10f210e03e005e00f6a0fd1bbfd1bbb2e10e4fd3df0e1f700e0ccf89040e0fa3f890b20e0b0e0fd3e0fa3fa30fa30f7000f6b0b2b200,0xb0b05e24f8a55f12f12aa55aa5f6f22f8bfd4f85fd3e15fd4f9a0babaaf8b0e1d2ae400a0e1a0f12f120e54babaafd4f8a0e1a0055bae20cd40f12f120e540e0,0xb20e0b5e000b2b2fa3fd4f90e1b5b50f48a5bae20e33e0a4e00e3a5fd4fa4f38fd3e2f6d0fd4fbfd3e2fd4fc0f540e7fd3e3005e5bd5e00e4f090f110e2ba0e3,0xf39fd3e5f880e050e2b6b60e032e10e73300a5fd4fd0f31ef20a4fd3e6fd3e60e4440e5ba00550e23e00f45fd3e7fd3e70f48fa33fd4fefd4ff05b2f48f48fb1,0xfa3fa30fa30f280b20e0b5e0b2b200b5b50e44e10e1fd3e8f70fd3e8e10e19e10ae10e0a0f81f810ef0040e34e00f81f810e4c00c0e10ef312e1cfcf0e0b00e1,0x2e10e32ad9e0fd3ea200a2b0e002e0acf00b0e30ad9d9fb2d9b0e10e2b0e000b8b80c3fb2c3e240e0b0b0002e10e32e20e12e00e32e30e1fd3eb0fb30040e2b0,0xb000]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[y2O,y3,y0,y6,y1,yq],[y3,y11,y0,y1o,y1,y2],[yo,y5,y11,y0,y1,y2],[y8,y5,y11,yr,y1,y2],[y8,yl,y5,y11,y1,y2],[y2O,y8,y5,y0,y1,y2],[y8,y5,y11,y1,y2,y7],[yh,y8,y5,y11,y1,y2],[y8,y5,y4,y0,yt,y2],[y3,y4,y0,y2P,y6,y2],[y2U,y5,y4,y0,yk,y2],[y5,y4,y0,yk,y2,yq],[yV,y4,y0,y6,yk,y2],[y3,y4,y0,y1o,yk,y2],[yo,y5,y4,y0,yk,y2],[y5,y4,y0,y2p,yk,y2],[yz,y5,y4,y0,yk,y2],[y8,y5,ye,y0,yk,y2],[y8,y5,y4,yr,yk,y2],[y8,yl,y5,y4,y0,yk,y2],[y8,yl,y5,y4,yk,y2],[y8,ya,y5,y0,yk,y2],[y8,y5,y0,yk,y2,y9],[y8,y5,y4,yk,y2,y7],[yh,y8,y5,y4,yk,y2],[y3,y0,y23,y6,yk,y2],[y8,y3,y6,yk,y9,y7],[y5,ye,y0,yk,y2],[y5,y4,y0,yr,yk,y2],[yl,y5,y4,y0,yk,y2],[yT,y5,y4,y0,yk,y2],[y5,y4,y0,yk,y2,yi],[yC,y5,y4,y0,yk,y2],[yU,y5,y4,y0,yk,y2],[ya,y5,y0,yk,y2],[y5,y0,yk,y2,y9],[y5,y4,y1a,y0,yk,y2],[y5,y4,y0,yk,y2,y7],[yh,y5,y4,y0,yk,y2],[yB,y5,y4,y0,yk,y2],[y3,y0,y6,yk,y2,yy],[y3,y0,y6,yk,y9,y7],[yB,y3,y0,y6,yk,y9],[y3,yF,y0,y6,yk,y2],[y3,y4,y0,yg,yk,y2],[y3,y4,y5l,y0,y6,y2],[y5,y4,y0,yt,y1,y2,yq],[y3,y4,yt,y6,y1,yq,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 804 41 [0x770c3fb3c3e10e22fd072fd07200fd3ec0e0b0e00e02e10e450e12e00e42afd50325220055aa2e7f61f612200aa2e000f56fb2f560e0fb30e02e3f3d0e32e40f,0xd504a0f010e620e24002e60033002e10e46fd505660e42e2ad9d904cf0e0d6fd505002e30e32e50e2a0d940cf0e5c6e20e06f71660e26f71660e32f2cf2c02f7,0x122ad9d904cf0e0b6002e10e12e70e0a0d940cf0e330e533f0e0e0f0e00224d9d924cf24433f80022fb42e0fd5082e00022f8000442e7afd3eefd3ee2d9f722c,0x12a2e2cf22fd50ad9d92e9030f32002e00e4fd50b0a4cfd93fd50c0fd3effd50d2fd50e2e242200fd3effd50fdefb52e50d9fd1f90fd1fafd1fa40e0b00e1ccd,0x9d90e1fd50d0b00e02e100b50e3ad9d90d9fd51102e000f730e2cf02e1b60e532e40fd513fd3f00f730e620e22e14002e10e0c3fd511c3c30e8c3c3b8b80e0fd,0x3f10e0c3f73c3e00e2cfe02fd5142a2c1e02e1afd515ae0d9e6fd516d9ac1e02fb6a22c1e0fd514fd3f220e0440040cf00a0d90e1fd22afd22a00fd22ae10e34,0x4cf4e0d94e23e04f26fd5180fd51940a4e0204f260044a44f262e3ad9d904cf0e233fd1bd002e002e10e12e5fd3f3fd51a2e0a2d942cf2fd51b220402fd1c0e2,0x2e3ad9d924cf220fd51c024fd51d233fd1c22e5fd3f4fd51e2e3ad9d904cf0e0fd51f0e0fd520003e00fd1c3fd521002e00e0220e4fd1c34d9fd522d9e2cfb0e,0x10d9fd523d9e04004b0e10fd51afd51e0b0e10e2b0e0200a2b5e002e1ad9e0fd524b5e100fd52500f57af74aad9d90b5e4cfe02e644d944cf0e533fd1c50e3fb,0x6fd3f022fd51b020f7100fd5280fd52900a0fd5250040cf00a0d9b6b60e3b6e100204004cf004d90e04030e0a440e240e32e2ad9d904cf0e13e00fd1c8fd52a0,0x2e300a0f570e4fd3f5fd523fd3f5fd3f50e210e0fd3f6fd525fd3f6fd3f600b80b800b8e10e0b80cfcf0e310c3f57c3c30e0fd3f7f74fd3f7fd3f71e00cfcf0,0x10e36f71660e2c0fd52ac0e10e1f8df7503e0f8d7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[y3,y4,y0,y6,y1,yq,y2k],[y3,y4,y0,y2P,y6,y1,y2],[yo,y5,y4,y0,yt,y1,y2],[y8,y5,y4,yt,yr,y1,y2],[y8,y5,y4,yt,y1,y2,y7],[y8,y5,y4,y0,y1,y2,y2k],[y5,y4,y0,yt,y2,yq],[y3,y4,yt,y6,yq,y7],[y3,y4,y0,yt,y6,yq,y2k],[y3,y4,y0,yt,y2P,y6,y2],[y3,y4,y0,yt,y1o,y2],[yo,y5,y4,y0,yt,y2],[y8,y5,ye,y0,yt,y2],[y8,y5,y4,yt,yr,y2],[y8,yl,y5,y4,yt,y2],[y8,y5,y4,y0,yt,y8S,y2],[y8,ya,y5,y0,yt,y2],[y8,y5,y0,yt,y2,y9],[y8,y5,y4,yt,y2,y7],[yh,y8,y5,y4,yt,y2],[y8,y5,y4,y0,yt,y2,y2k],[y3,y0,yt,y23,y6,y2],[y8,y3,yt,y6,y9,y7],[y5,y3,ye,y0,yt,y2],[yc,y5,y4,y0,yt,y2],[ya,y5,y3,y0,yt,y2],[y5,y3,y0,yt,y2,y9],[y5,y3,y4,yt,y2,y7],[yh,y5,y3,y4,yt,y2],[y3,yt,y6,y9,y7],[y3,y4,y0,yt,yg,y2],[y3,y4,yt,yg,y2,y7],[y8,y5,y4,y1U,y1,y2],[y8,y5,y4,y0,y5M,y2],[y3,y4,y0,y8T,y6,y1],[y2U,y5,y4,y0,y1,yq],[yV,y4,y0,y6,y1,yq],[y3,y4,y0,y1o,y1,yq],[yo,y5,y4,y0,y1,yq],[y8,y5,y4,y1,yq,y7],[y5,y1q,y4,y0,y1,yq],[yc,y5,y4,y0,y1,yq],[y5,ye,y0,y1,y2,yq],[yl,y5,y4,y0,y1,y2,yq],[y1p,y5,y4,y0,y1,y2,yq],[yT,y5,y4,y0,y1,yq],[yC,y5,y4,y0,y1,yq],[ya,y5,y0,y1,y2,yq]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 470 61 [0xf7577fd52d70f0ffd52d3f32b6f8dfd52eab6f75b6b6ae02e50e5fd52f0e3fd5300330e0c0fd52fc0e17070e5fd5307e0fd5310e62f0ff0f0e3fd531fd505002,0xe30e32e2a2ac12e0422ae22e5f32f320e02e00e4242e0422004e12e14400224f32f320aa04fd20640e1b0b000cc4e00e04e0002e000b5b50e22e000f8e0e1aa0,0x42e2b600fd52f0e32e40fd533a0f8e0e620e12e24002e144b6fd530b60aa0e5b8b80e2b80c3e27e00b80e2c3f8ec3e00e22e0499ae122442e30e02e40e3c74e2,0xc0e1040e0b0002e10e02e000fd5340e19e042e4002e00088fd534880e72e102e24410779fd5340c3fd3f8fd3f87e10e117ec9fd53500fd3f8fd3f87fd209e0,0x110e460e1fd3f90fd5350e190e82e20220e32e200430e12e10ea2e10e22e10e26f58660e26f58660e42f582e00e22e10e22e3f8dfd52f2e002e20a0f010e42e4,0xe52e00e42e10e12fa42e1fd537fd3ebe12fb722f59252c1c122fa4fd3ebc6fb8fd53b0f68002fd53c2fb92e20e1f3a2e002e10e32e0002e2bd2e3fd3fafd53f,0x22fd540fd3ebfd3eb0fd3eb0fd54100fd3eb0f280e0fd53fb2b20e1b0b000]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[y5,y0,y1,y2,yq,y9],[y5,y0,y1,y2,yq,y5N],[y5,y4,yv,y0,y1,y2,yq],[y5,y4,y0,y1,yq,y7],[yB,y5,y4,y0,y1,yq],[yG,y5,y4,y0,y1,y2,yq],[y5O,y5,y4,y0,y1,y2,yq],[y3,y0,y6,y1,yq,yy],[y3,y4,y0,y6,y1,yq,y2l],[y3,y4,yv,y6,y1,yq,y7],[y3,y4,y0,yg,y1,yq],[y8,ym,y4,y0,y1,y2],[y8,y5,y4,yu,y1,y2],[y3,y4,y0,y2p,y1o,y1],[y8,y5,y4,y0,y1V,y2],[yV,y4,y0,y6,y10,y2],[yo,ym,y4,y0,y1,y2],[y3,y3c,y0,y1o,y1,y2],[y3,y3c,y0,y6,y10,y2],[yo,y5,y3c,y0,y1,y2],[yo,y5,y4,yu,y1,y2],[y3,y4,y0,y1o,y10,y2],[y3,y4,y0,y1o,y1V,y2],[ya,y3,y0,y1o,y1,y2],[y3,y0,y1o,y1,y2,y9],[yo,y5,y4,y0,y10,y2],[yo,y5,y4,y0,y1V,y1,y2],[yo,y5,y4,y0,y1V,y2],[y5,y4,y0,y1,y2,yq],[yo,y5,ye,y0,y1,y2],[yo,yl,y5,y4,y0,y1,y2],[yo,y1p,y5,y4,y0,y1,y2],[yo,y5,y4,y0,y1,yi],[yo,yU,y5,y4,y0,y1],[yo,ya,y5,y0,y1,y2],[yo,y5,y0,y1,y2,y9],[yo,y5,y4,yv,y0,y1,y2],[yo,yG,y5,y4,y0,y1,y2],[y42,y3,y0,y6,y1,y2],[y3,y4,y2A,y0,y6,y1,y2],[y8,y5,y4,y2p,y1,y7],[y5,y3,y48,y0,y1,y2],[y8,y5,y3,yj,y0,y1,y2],[yW,y5,y3,y4,y0,y1,y2],[y8,y5,y3,yY,y4,y0,y2],[y8,y3I,y5,y4,y1,y2],[y5,y3,y0,y23,y1,y2],[y8,y5,y3,y1,y9,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 395 116 [0x2e20e3b5b50e0fa4e002e20e3fd212fd2120e0fd3ebfb30fa4fd3fbfba033fbb3f59fd3fc22d7d720f580e5fbb0e52e10e22e10e13e0f7530fd3fdfd541fd3f,0xdfd3fd0e01fba77fbb706f58660e12e200d0f71d00e0f58002e30ef002e30eb2e200430e12e10e46f5a660e22bd0e2d0f5ad00e0f582e10e86fbc660e22fd217,0xfd21700f610e0fcbfbcfcb0e02e10eb2e10e26f5a660e7fd215fd2150e99e0fd215002fd21bfd21b02f5a22fd3fefbcfd3fee10e0b6002e10e1fd21c3b602fd2,0x1cfd21c0e3b6b6002e10e12e30e7330022f60f602e1f0d2c1e02e1f6122f8ffd3ecfd3ec2fd5475f26f61fd3ecb6fd548fd5490532e2f472e5fd3fff762e1f3a,0x2e20e12e60e0fd3ecfd54b0b2c9c90e1b0e00e0ccfd3ecfd3ec0e0f76002c4c40e1b5e00e22e10e1d1d10f61bafd54c3fd40033fa530e2c0fd54bc0c0fd54cc0,0xe10e02e20a0f010e32e34e322442e15fa64f1afd54df1a205834c02b2de485e00e420e12e50e0202e00e62e39fd5340e0f01002e2020202020e4]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[y8,yb,y3,y4,y1,y2],[y8,y5,y4,y0,y1,yE],[y8,y1s,y5,y4,y0,y1],[y8,yz,y4,yr,y1,y2],[y8,y5,y48,y0,y1,y2],[y8,y5,ye,y0,yr,y1,y2],[y8,y5,ye,yr,y1,y2],[y8,yl,y5,ye,y1,y2],[y8,y5,yj,y0,y1,y2],[y13,y8,y5,y0,y1,y2],[y8,y5,ye,y0,y1,y2,y7],[y8,y5,ye,y1,y2,y7],[yh,y8,y5,ye,y1,y2],[y8,yl,y4,yr,y1,y2],[y8,ya,y5,yr,y1,y2],[y8,y5,y4,yv,yr,y1,y2],[y8,y4o,y5,yr,y1,y2],[y8,y5,yr,y1,y2,y9],[y8,y5,y4,y5P,yr,y1,y2],[y8,y5,y4,y1,y2,y4p],[y2C,y8,y5,y4,y1,y2],[yG,y8,y5,y4,yr,y1,y2],[y8,yW,y5,y4,y0,y1,y2],[y8,y5,yY,y4,y0,y2],[y8,y5,y4,y0,y1,y2,yO],[y8,ya,yl,y5,y1,y2],[y8,yl,y5,y4,y1,y2,y7],[y8,yl,yW,y5,y4,y1,y2],[y8,yW,y5,y4,y1,y2],[yl,yW,y5,y4,y1,y2],[y8,y1i,yl,y5,y1,y2],[y8,yl,y5,y4,y12,y2],[y8,yl,y5,yY,y4,y2],[y8,yl,y5,y4,y1,y2,yO],[y8,y5,y4,y1,y2,yO],[y3d,y8,y5,y4,y1,y2],[y8,yl,yT,y4,y1,y2],[y8,yl,yU,y4,y1,y2],[y8,yl,y5,y1,y2,y9],[y8,y5,y4,y5Q,y1,y2],[y8,y2i,y5,y4,y1,y2],[y8,y49,y5,y4,y0,y1,y2],[y49,y5,y4,y0,y1,y2],[y8,y5,y4,y0,y1,y2,y2Q],[y8,y1p,y5,y4,y1,y2,y7],[y5,y8U,y4,y0,y1,y2],[y8V,y5,y4,y0,y1,y2],[y8,y5,y4,y2S,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 591 86 [0x550e320025e52020e42e2424fb4442e5442e8004fd508440e32e10e02e50220e12e042424f72442e3442e15e0fd51425f915b942e65e125e02e1552e05e32e05,0x2e14bafd1ef4fd1a5f1af1afd50a4fd51544fd537f8fb9b9f914e1fd54ffd5504e1fd55142e144aa2e0f7f2fd3d7fd516fd3d72e0fb72e5fb6f59522fd552fd5,0x51f01f01fd553f01a2e6f3d2e2fd554f3ba2f0122fd556f012aa2e044a2e3422050e15e50e250e355b2b200440b000fd22a40e55e205e0fd2950e7202e10e054,0xe32e00f090e620e72e3fd298fd298fd5570e0a4fd50b404aa0340fd401fd55855fd50c4fd51844a455fb8fd548a4554e3fd402fd4024a4fd5594fd519fd53bf,0x6800fd403f92a4ae0055fd5584f46fd50d4e35f9354f7744044b0b04f92400f53f3df01b6fd5594025a5aa5fd50e40fd401fd55dfd55efbdfd401ade4e02e0af,0xd503a2e4fd401fd560fd561fd5622e75e3fd56355fd56455afd565aa5fd5665a5fd5675fd568fd55d5fd563fd50f4e15f9355fd5695e14fd56a44fd56b4fbe5f,0xd55e5a5de445e2fd56a54fd56d455f94554a5fbd5fb54a5e14e0fd40255f955e0fbf544a5fd564fd403fd56bfd56df955505a5a2eefd571f09a2fc022fd403fd,0x5732552005e22e9fd5662e3fd5742fd404fbef94fbf0e65e00e355f095e40e82a2e100ae02fc02255002e0afd575250e32e10e3242e34e12e7a4f80403e1f80e,0x12fb9fd576a4552244a4e0f5b4fd1c2fd53cfb90aaf5b05aa02e100330e42e3003e00e22e10eb2e20220e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y8,y5R,y5,y4,y1,y2],[y8,ya,y5,y0,y1,y2,yi],[y8,y5,y4,y0,y1,yi,y7],[y8,y5,y4,y1,yi,y7],[y8,y5,y4,y1S,y1,y2],[y8,y5,y4,y2B,y1,y2],[yC,y8,ya,y5,y0,y1,y2],[y5n,y5,y4,y0,y1,y2],[y8,y5,y4,yZ,y1,y2],[y8,y1v,y5,y4,y1,y2],[y8,y3k,y5,y4,y0,y2],[y8,yU,y5,y4,y1,y7],[y8,y5,yL,y0,y1,y2],[y8,y5,y0,y1,y2,yy],[y8,ya,y5,y1,y2,y7],[yh,y8,ya,y5,y1,y2],[y8,y5,y0,y23,y1,y2],[y8,yx,y5,y0,y1,y2],[y8,y5,y0,y1,y9,y7],[y8,y5,y1,y2,y9,y7],[y8,y5,y1,y9,y7],[yh,y8,y5,y1,y2,y9],[y8,yB,y5,y0,y1,y9],[y8,y5,yF,y0,y1,y2],[y8,y5,y4,y0,y4q,y1,y2],[y8,y5,y4,y0,y1,y2,y2l],[y8,y5,y4,yv,y1,y2,y7],[y8,y5,y4r,y4,y0,y1,y2],[y8,yb,y5,y4,y0,y1,y2],[y8,yb,y4,y0,y1,y2],[yh,y8,y5,y4,y1,y7],[y8,ym,y4,y1,y2,y7],[y8,yb,y5,y4,y1,y2,y7],[y8,yb,y5,y4,y1,y2],[y8,yb,y4,y1,y2,y7],[y8,yb,y4,y1,y2],[y8,yJ,y5,y1,y2,y7],[yG,y8,y5,y4,y1,y2,y7],[y8,y5,y4,y1C,y1,y2,y7],[yh,y2T,y5,y4,y1,y2],[y8,y2T,y5,y4,y1,y2],[y8,y5,y4s,y4,y1,y2],[y1L,yh,y8,y5,y1,y2],[y8,y5,y4,y25,y0,y2],[y5,y4,y0,y1,y5S,y2],[y5T,y5,y4,y0,y1,y2],[y8,y5,y4,y1,y3J,y2],[y3K,y8,y5,y4,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 736 6 [0xe420e12e15fd51af76b2b2f5ccc4f5d04fd51bf4d22fd405f5dae02e8f96a2f0122fd405f97240e2fd406fd51cfd4060e22e30e32e0424fd51d442e5442e140,0xcc404fd407fd51efd53f2e20e13e00e22e30e3fd57c0e02e30e1fd3defd51ffd3de0e02e20f090e52e24fd520440e020e32e24fd57d4e00e42e10e5fd57c0e62,0x2af01f010e22e00e0fd408e14fd408e1455ccfd409fd522fd409ccfd540cc4e0554f934554ccfd57eccfd2e9ccf98f4ef4e0e0fd3dffd523fd3df0e0fd5410e0,0xfd238fd2380e0f77f5c0ccf99ccf560e1fc10e0f3d040f010e3ccf01f01040f01f010f5d0e0b20f9a0b00e4404e100400f98440fc1002e000a0f82fd511f820e,0x12e00e1fc20e12e1fd2ebfd2eb2252fd3e1fd524fd3e12e0ae12e2afd575aa22f9b2f7822a0e1afd525ae00e0200aaf9b00ae6f01f0100a0b9b90e92e50f790d,0x1a00f3d0e22e1d1f73d1af8e0af01e0fc20e12d1d1a2af01e0f782f7a00fd588f7bae200d1f3de1af010e0200d20e32e04002e000af57ae00e0d20e0402e0004,0x4fd58a0e04f744400fd58b404e10b9b904e00e05e0fd22aaa55b6fbab6b6fd40aaa0b6fbbf9ca440f260a4e05fd58d05fd5284aa034fd552f8c20055b2fd58,0xe0e3f11fd529f110e0f8cf5e5002fd590fd59150f8ce10f9a00f9c0dd0e54e2f010e3a40e92e20f09fd40c0f7a0e3fd5920f3df01b6fd59304fd554f8cf96020,0xfd5885b225e002e4005e12e15f3b5e0f8c252502e2fd5940e8f8cf9ef9ff4a0fa022f8c0f7b0050f8ce10fd599fd59a00dd0e0fd59bf7c0fd246fd2460b2fd5,0x4b25f8c0ddfd513ddfd52efd5330e15f8ce0fd59df8c5ddfa1ddf7df7e0fd571505b25b20b2f795f8cf8c0ddfc3dd0e5ccf01f010a0f01f010f970e0b20fd59,0x90fcb00fc40fc3afd59aa440e4a40e820e12ea02e10e34e00fd5a3fd5a4440fc10e04e10fd5a5002e2430e32e10e32e10e53030e32e2003e00e0220e72e10e62,0xe52e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7:List (List Nat):=[[y8,y2h,y5,y4,y0,y1,y2],[y2h,y5,y4,y0,y1,y2],[y5U,y5,y4,y0,y1,y2],[y8,y5,y3e,y4,y0,y1,y2],[yh,y8,y3,y6,y1,yy],[y8,y3,y23,y6,y1,y7],[y3,y0,y23,y6,y1,y7],[y8,yV,y6,y1,y9,y7],[y8,y2c,y6,y1,y9,y7],[y8,y3,yg,y1,y9,y7],[y3,y0,y5o,y6,y1,y2],[y8,y1K,y4,y1,y2,y7],[y2h,y3,y4,y6,y1,y2,y7],[yh,y5p,y3,y6,y1,y2],[y1L,y8,y3,y6,y1,y7],[y8W,y3,y1W,y0,y1,y2],[y3,y1W,y0,y1,y2,yy],[y3,y0,y6,y2G,y2,yy],[y3,y4,y0,yg,y2G,y2],[y3,y3l,y4,y0,yg,y2],[y1D,y5,ye,y0,y1,y2],[y8X,y5,y3,y0,y1,y2],[y5,y3,ye,y0,y1,yE],[y1s,y5,y3,ye,y0,y1],[yd,y5,ye,y0,yr,y1,y2],[yc,y5,ye,y0,yr,y1,y2],[y5,y3,yj,y0,yr,y1,y2],[y5,y3,yj,yr,y1,y2],[y13,y5,y3,y0,yr,y1,y2],[y2C,y5,y3,ye,y0,y1,y2],[y5,y3,y8Y,y0,y1,y2],[y5,y3,ye,y0,y1E,y2],[yX,y5,y3,yj,y0,y1,y2],[y5,y3,yY,ye,y0,y2],[y5,y3,ye,y0,y1,y2,yO],[yl,yT,y3,ye,y0,y1,y2],[yc,yl,y5,ye,y0,y1,y2],[yl,y5,y3,yj,y1,y2],[y13,yl,y5,y3,y0,y1,y2],[y16,y5,ye,y0,yp,y2],[yd,y1p,y5,ye,y0,y2],[y2y,y5,ye,y0,y1,y2],[y5g,y5,y3,y0,y1,y2],[y5,y3,ye,y0,y2S,y1,y2],[yT,y5,y3,yj,y0,y1,y2],[yc,y5,ye,y0,y1,yi],[y5,y3,yj,y0,y1,y2,yi],[y13,y5,y3,y0,y1,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7:LN true stop_T 6 stop_d_6_7:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 427 4 [0xa4f0e405e00f0ee1033a4fd55744244a4e0fc44402e2003e00e02e10e35e0fd1c3ae00e2ba0e011070bafc1baba0e0b30e2c3fc2c3e00e9b3b30ebc3f7ac3e00,0xebc3fd5a60e899009fd5350e0fd40d0e1da0c3f7ac3e20c30e3b2fd58ab2b20ebc3e40fd246fd40e0fd5a60e3fc40e0bafd5a3bae0010e1ba0e0110e0bafd5a5,0xbaba0e11e1559c3b3b3550e1b2e10e2110e010e310e9225229c1c12e1422442e3542e3ae12e4422ae122442ea4ae425fd5a7f1b45e1fc5c5855f914bafc6fc7b,0xae15fd5ab5e0fd5a75fc5fd5ac5fc8fc95fcaf0582fd40ffd40f52fa2525fca2e34e122442e4499ae122442e1ba55fa644f4b5e295a59e044595252fd5b25f3c,0x52fd2652fd5b3fd5b425c58c19fd5b55e14e1fd5b245e04fd5b3554e05fd5b54e2f7f2fd27692e15fd2622aa5fd5b65e144225a2e05fd5b655aa2e05442e1fd5,0xb729e2822fd5b88e12442e3d329e2252fd5b9fd5ba5fd5b8fd5ba4fd5b94fd5b3fd5bb22fd5bc2e15e0fd5bd5e0fd5bdfd411fd411fd5be55fd5bf5e0252e252,0x52e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8:List (List Nat):=[[y5,y3,ye,y0,y1,yi,y7],[y5,y3,y5i,y0,y1,y2],[y5,y3,ye,y0,y1S,y1,y2],[yC,y5,y3,yj,y0,y1,y2],[y5,y3,ye,y0,yZ,y1,y2],[y5,y3,ye,yZ,y1,y2],[y1v,y5,y3,ye,y1,y2],[y3k,y5,y3,ye,y0,y2],[yc,yU,y5,ye,y0,y1],[yU,y5,y3,yj,y0,y1,y2],[y13,yU,y5,y3,y0,y1],[yU,y5,y3,ye,y0,y1,y7],[y5,yj,y0,y1,yp,y2],[y13,y5,y0,y1,yp,y2],[y5,ye,yv,y0,yp,y2],[yI,y5,ye,y0,y1,y2],[y5,ye,y0,y1,yp,y2,y7],[y1n,y5,ye,y0,y1,y2],[y5,ye,y0,y15,y1,y2],[y5,ye,y0,y1,y2,y18],[yd,y5,yj,y0,y1,y2],[y13,yd,y5,y0,y1,y2],[yd,yS,y5,ye,y0,y2],[yd,y5,ye,y0,y1,y2,y7],[yG,yd,y5,ye,y0,y2],[y8Z,y5,y3,y0,y1,y2],[y5,y3,ye,y0,y1U,y1,y2],[y5,y1q,y3,yj,y0,y1,y2],[y5,yj,y0,y1,y2,yw],[y13,y5,y0,y1,y2,yw],[y5,ye,y0,y1,y2,yw,y7],[yh,y5,ye,y0,y1,y2,yw],[y14,y5,ye,y0,y1,y2],[y5,y3,ye,y0,yu,y1,y2],[yc,y5,y3,yj,y0,y1,y2],[yc,y5,ye,y0,yu,y1,y2],[y5,ye,y0,yu,y1,y2],[yc,y5,ye,y2d,y0,y1,y2],[yc,y5,yj,y0,y1,y2],[yc,y5,ye,y0,y1,y2,y7],[yc,yh,y5,ye,y0,y1,y2],[y1A,y5,y3,yj,y0,y1,y2],[y1A,y5,yj,y0,y1,y2],[y5,y3,yj,y0,y1,y2,yf],[y5,y3,yj,y0,y1,yf],[y5,y3,y0,y1,y2,yf],[y5,y3,y0,y1,yf],[y3f,y5,y3,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8:LN true stop_T 6 stop_d_6_8:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 647 114 [0x2e0fd5bfafd5c0a2e3fae29e1442e052fd5c1fd5c25fd412fd5c24fd5c14fd5c3255252fd5c4545e225525252e0fd5c55525244aa2e0552e25252e1552e0442e,0x1fd5c62e75fd5c75f1abafd5c8bafd5c4bafa645fd5c7fd5c9fd5ca8e02e65252aa2e0fd5cafd5cb5e14f55fd414fd414554e2fd5ccfd5cd4e4f1afd5cefd5cf,0x44f1af1afd5d0554455229f7f559fd3d7fd3d7fd5d1fd3d7e099429e0fd5d29c198449e0aac1fd5d3c1a9e155a455c1e1afd5d4fd5d54455ac1aafd5ceae2fd5,0xd1ae1fd5d6a95fd5cfafd5d7a9fd5d69c1c1fd5d555fd5d8fd5d59955988255fd5d08e3c1e0445544fd5d9aafd5daa2aafd5dbae0fd5dcfd5dd28e022fd5de8e,0xfd5dc29e224ba4e1f1af1afd5def55f1bf1bfd5a74f554e3fd5dffd5e04e1fd5e14f55422448e02fd5da229e4fd3d79e0c19fd5d39e2a9e04e09e1fd5dbfd5d,0xc22fd5e2fd5e1afd5e3a9c199299fd5e499ae0224e02e1442e3f7f29e25252fd5e5fd5e65fd5e7fd5e84fd5e54fd5e95e1fd412fd41255fd5eafd5ebfd5ecfd5,0xedfd5eefd28afd5effd5f0fd5f1f1afd5f2f1af55fd5e7f1a22fd5ed8e02e2fd5f3f7f29e0225fd5f0fd415fd5f4fd415252fd5ed552fd5f1fd5f32e352c1e02,0xe1fd2e022fd5f2fd416fd4162e25fd5f55f1afd5f62fd5f78f27f2755fd5bcfd5c6fd5f8fccfd5f9fccfccfd41822fd5fafd5fbc1e1f0dbabafd5fcfd5fdfd5f,0x8f8ff55f55f1af1ac5c5fc5fd5b5fd5bdfd5c788fd5fefd5fffd600fd601fd602fd603fd604fd5fa522fd605fd603fd419fd606fd419c12fd5fbfd6018fd604f,0xa64fd282fd607fd282bafd282fd28244fd6084fd60944fd60afd5fdfd282fd282fd5ab4e1fd60bfd60c44fd60d4fd60efd60ffcdfd60bfd5eafd5fef1afd5fd4,0x4fd610d84d8d8bae0fcdf4bfcdfc84fd611fd6124fcde0fd6074fd60c4e2fd613fd6144e4fd610d8d8babafd5bbfd5befd5c3fd5c9fd61555fd616f66fd54ffd,0x5ccfd5dffd5e9f00fd5ebfd5ecfd5f6fd5fffd600f00fd617fd6184d84fd6194e0f304f3044bae1fc7f4bba4f30f304fd61afd61bfd61cfd61dfd61efd61f4f0,0xf52fd54dfd550f004f00fd5cdf30fd5e0f30fd620f30fd621fd622fd623f304e2d8d8fd6194f304f30554e2fd624fd625bae144fd5edfd601]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9:List (List Nat):=[[y1T,y5,y3,yj,y0,y1,y2],[y1T,y5,y3,yj,y0,y1],[y5,y3,yj,y0,y1,y2,y7],[y5,y3,yj,y1,y2,y7],[yh,y5,y3,yj,y1,y2],[yB,y5,y3,yj,y0,y1,y2],[y3f,y13,y5,y3,y0,y1,y2],[y90,y13,y5,y3,y0,y1,y2],[y5,y3,y91,y0,y1,y2],[y13,y5,y3,y0,y1,y2,y7],[y13,yh,y5,y3,y0,y1,y2],[y3,ye,y0,y4q,y1,y2],[y2E,y3,ye,y0,y1,y2],[y1e,y5,ye,y0,y1,y2],[y1y,y5,ye,y0,y1,y2],[y5,y3,y92,y0,y1,y2],[y24,y5,ye,y0,y1,y2],[y93,y5,y3,y0,y1,y2],[ym,y3,ye,y0,y1,y2,y7],[ym,y3,ye,y0,y1,y2],[yb,y3,ye,y0,y1,y2,y7],[yb,y3,ye,y0,y1,y2],[y5,ye,y0,y1,y2,y7,yR],[yo,y5,ye,y0,y1,y2,y7],[y5,y3,y17,y0,y1,y2,y7],[y5,y3,y17,y0,y1,y2],[y5,y1f,ye,y0,y1,y2],[y5,y3,ye,y0,y1,y2,y7],[y1x,y5,ye,y0,y1,y2],[y5,y3,y5j,y0,y1,y2],[y5,y3,ye,y25,y0,y2],[y2F,y5,ye,y0,y1,y2],[y94,y5,y3,y0,y1,y2],[y3e,y3,ye,y0,y1,y2],[y4t,y3,ye,y0,y1,y2],[y5,y1F,ye,y0,y1,y2],[yz,y5,y4,y0,y3z,y2],[y1D,y5,y3g,y0,y1,y2],[y1D,yl,y5,y4,y1,y2],[y1D,y5,y4,y0,y1,yE],[y1D,y1s,y5,y4,y0,y1],[y5,y3,y3g,y0,y1,yE],[y1s,y5,y3,y3g,y0,y1],[yU,y3,y4,y0,y1,yE],[y5,y4,y0,y1,yE,yw],[yc,y5,y4,y0,y1,yE],[y4d,y5,y4,y0,y1,y2],[ya,y5,y3,y0,y1,y2,yE]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9:LN true stop_T 6 stop_d_6_9:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 551 121 [0xf1afd626fd624fd6274fa64fd5eefd602fd610fd6284fd629fd62afd6104fd625fd6284fd62b4babafd286fd286fc94e6fd60efd62cf37fd551f1af8fd884bab,0xafd5bffd5cafd62d55fd62efd62ffd28dfd60dfd5cffd5e1fd5f0fd603fd630fd631d8fd6288844554e2fd627bae144fd5f1fd60444f1afd632fd633fd627fa6,0x4fd619f052fd63444f052aababa554e38e048e4aa82fd6352f7f24e0f7f22fd5f35ae02559e0445e09922422aa29fd5d29e14422aa2e552252e24224422aa2e3,0xae12e04e02e19fd41c55ae199449e3529e24e02e3442e1ae12e152fd6362fd62df33f0bf332e0f3322f3829e1fd60ef33f332fd27c2fd5545fd637fd62ef90fd,0x638f9025e0f605e8fd552f3b5fd5e25fd6055fd62cfd62f5e0fd635fd6365fd630fd41ffd639fd41f2f392fd27cfd5fafd63af5952fd637fd631fd420fd63bfd,0x420f0bfd638fd556fd639fd63bd8e0fd421fd421f0be1fd5c0fd5cbf0bfd63cf44fd553fd5d7fd5e3fd5f4fd60644d8e04aa2242252aa22442e05252fd627afd,0x63da22f0d29e2822fd6328e22e3f2529e1448e32e049e1aa22442e3ae12e04e02e3442e1ae12e25e5ae029fd5e499445e099a2e04ae122442e44ae122442e34f,0xd63e4e0fd42224433fd1b52e0fd63f2e0fd6402e04e1fd1b522442e34424fd63e442e3442e155225e32e74424fd63f442e5442e50024fd640442e7442e34e122,0x442eb4e30e1ba0e420e02e2002e5fd423fd64122fd28529e02e0baba0fd64229902e6fd424fd6432e30023e02e4c0c022fd6444c7400fd641fd6430c0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10:List (List Nat):=[[y5,y3,y0,y1,yE,y9],[y5,y3,y4,y0,y1,yE,y7],[y5,y3,y4,y0,yr,y1,yE],[ym,y3,y4,y0,y1,yE],[y5,y4,y0,y1,yp,yE],[yd,y5,y4,y0,y1,yE],[y4d,y5,y4,y0,y1,yE],[ya,y5,y3,y0,y1,yE],[y5,y3,y0,y1,yE,y95],[y5,y96,y4,y0,y1,y2],[y5,y3,y4,y0,y1,yE],[y1s,y5,y4,y0,y1,yp],[yd,y1s,y5,y4,y0,y1],[ya,y1s,y5,y3,y0,y1],[y3h,y5,y3,y4,y0,y1,y2],[y1D,y5,y4,yr,y1,y2],[y3h,y5,y3,y4,y1,y2],[y3h,y3,y4,y0,y1,y2],[yz,y3,y4,yZ,y1,y2],[y97,y5,y4,y0,y1,y2],[y98,y5,y4,y0,y1,y2],[ya,yz,y5,y0,y1,y2,yw],[yz,y5,y4,y0,yu,y1,y2],[yc,yl,y5,y4,y0,y1,y2],[yc,ya,yz,y5,y0,y1,y2],[yz,y5,y3,yL,y0,y1,y2],[yz,y3,yL,y0,y1,y2],[yz,y5,y3,y0,y1,y2,yy],[y1D,ya,y5,y3,y0,y1,y2],[y1D,ya,y5,y0,y1,y2],[ya,yz,y5,y3,y1,y2,y7],[y1D,y5,y0,y1,y2,y9],[y3w,y5,y3,y0,y1,y2],[yx,yz,y3,y0,y1,y2],[yz,y5,y3,y1,y9,y7],[y35,y5,y3,y4,y0,y1,y2],[yb,yz,y3,y4,y0,y1,y2],[y35,y5,y3,y4,y1,y2,y7],[yb,yz,y3,y4,y1,y2,y7],[yb,yz,y3,y4,y1,y2],[yz,y5,y4,y1,y2,y7,yR],[yJ,yz,y5,y3,y1,y2,y7],[yh,y1D,y5,y4,y1,y2],[y33,y5,y4,yr,y1,y2],[y99,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y39,y1,y2],[yI,y5,y4,yr,y1,y2],[y5,y4,y0,yr,y1,y2,y18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10:LN true stop_T 6 stop_d_6_10:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 498 120 [0x2e4afd645ae12200442e042fd6462fd2852a4a2424a2e3f5429e1fd425fd647229e2fd28599449e04e12e09e144242e54422442e1baba2fd642229fd648992e5,0xfd426fd64922fd64a4e2fd64b4babafd64704e1fd641fd6492e4afd645ae122ae1244322003322442e54e12244220e59e20e42e30e12e74e100fd64c4e20e3ba,0xe104e124834c0a4525b22e24552e1525b2fd64d992e052e30bae0afd64eae00e040e32e20220e02e00e23e0fd1b5e129e5449e049e10023e02e6fd427fd175e2,0xf235c7fd6410fd175b2fccf27fd547fd64200fd64f020c58390c00fd64fc58fd650fd6438fd428fc6fd64afd64cfd428454c74c74e2bae044c7fd650fd428fd6,0x440f1380fd651f6a404b04c7b2b24e0b0b2b204c04b0b04fd175fd175fd4284e0fd4284b2b244c04f134c00b2e202b5e02e4a2fd652224e12244224422ae122a,0x2fd65322fd6542e1529e0fd64599ae122a2fd6552e3fd65229e1afd653afd6562e2afd6552fd65799fd6582fd28d40024834402a22c0b25fd6460525b229e02f,0xd6562c0052fd6575b2b205e322fd6592e152e20fd5925fd658b2f884c00b2b200224e02e70e5248825202480e55e5f9df9d0e3300fd2d8802fd65a00]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11:List (List Nat):=[[yd,ya,y5,y0,yr,y1,y2],[yd,y4o,y5,y0,yr,y1,y2],[yd,y5,y0,yr,y1,y2,y9],[yd,y5,y4,y0,y1,y2,y4p],[y2C,yd,y5,y4,y0,y1,y2],[yG,yd,y5,y4,y0,yr,y2],[y14,y5,y4,yr,y1,y2],[y2C,y5,y4,y0,y1,yw],[y5,y3,y5u,y0,y1,y2],[y5,y3,y0,y5v,y1,y2],[y1e,y5,y4,y0,yr,y1,y2],[y9a,y5,y3,y4,y0,y1,y2],[yb,y3,y4,y0,y1,y2],[y5,y1F,y4,y0,yr,y1,y2],[y5,y3,y4,y1M,yr,y1,y2],[y5,y3,y4,y0,y9b,y1,y2],[y33,y5,y4,y0,y4u,y2],[y5,y3,y3t,y0,y4u,y2],[y5,y3,y3t,y0,y1E,y2],[y5,y4,y0,y1E,y2,yw],[yc,y5,y4,y0,y1E,y2],[ya,y5,y3,y0,y1E,y2],[y5,y3,y0,y1E,y2,y9],[y5,y3,y4,y1E,y2,y7],[yh,y5,y3,y4,y1E,y2],[yc,y5,y4,y0,y1,y5V],[y5,y56,y4,y0,y1,y2],[yd,y5,y4,y0,yr,y1,y2],[yd,yX,ya,y5,y0,y1,y2],[y5,y4,y0,y9c,y1,y2],[y5w,y5,y3,y0,y1,y2],[y5,y3,y0,y9d,y1,y2],[yX,y5,y3,y1,y9,y7],[y33,y5,y4,y1,y2,y7],[yl,y3,yL,y0,y1,y2],[yl,y5,y3,y0,y1,y2,y2a],[y1i,y5,y3,y0,y12,y2],[y1i,y5,y3,yY,y0,y2],[y1i,y5,y3,y0,y1,y2,yO],[y1i,yl,yT,y3,y0,y1,y2],[yc,y1i,yl,y5,y0,y1,y2],[y5,y3,y4,y0,y12,y2,yO],[y5,y3,y5W,y4,y0,y12,y2],[yl,yT,y3,y4,y0,y12,y2],[yc,yl,y5,y4,y0,y12,y2],[y5,y3,yY,y4,y0,y2,yO],[yl,yT,y3,yY,y4,y0,y2],[yc,yl,y5,yY,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11:LN true stop_T 6 stop_d_6_11:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 377 85 [0xfd65b0e140e3fd65c800fd65d480e14800fd65afd4290e0480e52e00ecbd5e40e3fd429b2e10e0b2b200fd65b0e3b2b200550e0b2b2fd65cb20e7480e0220e,0x55bd5e60f090fd65d0e6482802e00e03002e10e32e10e02e00e12e10e02e00e32e10e62e20e02e40e3c74e200c0e1040e04002e10e02e000fd65e0e19e042e4,0x2e00088fd65e880e72e102e2440e12e10e232e10e030e548004b00fd65fb0402e30e63005e10e1550e2fd65f002e00220e02e00e62e0fd1b00e09fd65e9e0f,0xd42a002e20020e12e3ba0fd1b00e34e05fd2e84554e15e14f93445fd66055fd661fd42bfd662884e055fd5695e24e0fd663fd66245e24fd6645e14fd56a445fd,0x6655e24fd26244885e04e058fd5b24f3c5fd56b5fd42cfd666fd5b3fd42cfd664fbefd667fd42c5c5fd660fd5b5fd66585fd56d5fd668a4a3fd669a4afd66afd,0x42dfd664f94fd66bfd42efd42efd42ffd66595f955fd2c1a48fd430fd431fbffd66cfd432fd4323fd4338]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12:List (List Nat):=[[y5,yY,y4,y0,y2,yw],[yc,y5,y3,yY,y4,y0,y2],[yc,y5,yY,y4,y0,y2],[ya,y5,y3,yY,y0,y2],[y5,y3,yY,y0,y2,y9],[y5,y3,yY,y4,y0,y2,y7],[y3A,yl,y5,y4,y0,y1,y2],[yb,y3,y4,y0,y1,y2,yO],[y5,y4,y0,y1,yp,y2,yO],[yd,y5,y4,y0,y1,y2,yO],[y5,y4,y0,y1,y2,yO,yw],[yc,y5,y4,y0,y1,y2,yO],[y5,y4,y0,y1,y2,yO,yR],[y3A,y5,y4,y0,y1,y2,yO],[ya,y5,y3,y0,y1,y2,yO],[y5,y3,y0,y1,y2,yO,y9],[y5,y3,y0,y1,yO,y9],[y5m,y5,y3,y0,y1,y2,yO],[y5,y3,y4,y0,y1,y2,yO],[y3d,yc,y5,y4,y0,y1,y2],[y5x,yl,y5,y4,y0,y1,y2],[y2y,yl,y5,y4,y0,y1,y2],[yl,y3,y4,y0,y39,y1,y2],[yd,yl,yT,y4,y0,y1,y2],[yd,yl,yU,y4,y0,y1,y2],[yI,yl,y5,y4,y1,y2],[y1n,yl,y5,y4,y0,y1,y2],[y9e,y5,y4,y0,y1,y2],[yl,y5,y4,y0,y1,y2,y18],[y5,y3,y4,y0,y9f,y1,y2],[y14,yl,y5,y4,y0,y1,y2],[y14,yl,y5,y4,y1,y2],[yl,y2R,y5,y4,y0,y1,y2],[y2R,y5,y4,y0,y1,y2],[yl,y5,y4,y0,yu,y1,y2],[yc,ya,yl,y5,y0,y1,y2],[yc,yl,y5,y0,y1,y2,y9],[yl,y5,y3,y0,y1,y2,yy],[y9g,y5,y3,y0,y1,y2],[yl,yx,y3,y0,y1,y2],[yl,ym,y3,y4,y0,y1,y2],[yl,y1x,y5,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y2,y9h],[y2i,y5,y4,y0,yp,y2],[yc,y2i,y5,y4,y0,y1,y2],[yc,y5,y4,y0,y1,y3B],[y5,y3,y4,y0,y1,y3B,y7],[y2D,y5,y4,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12:LN true stop_T 6 stop_d_6_12:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 462 24 [0x85e09e158e05fd66d95e199fd66efd548559e5fd4338e0554e388b2e04e0889b2e2fd66fb29aa9e1ae14495fd5595fd548a4805fd434fd42cfd668fd2c1bafd5,0x710fd2a7b25b2e048fd6700fd2c1f193fd65da48340b2582020020fd671c580b25b22f6c2ba550fd2a7fd672fd434fd42c44f3c0f920fd2c500fd6732b2fd671,0xb22b94b2e10b2e5afc0aab2fd6720044fd2a3e04e1b2fd573b2fd42c0202a4802c58390020fd4358fd669802fd4368fd0c09fd437fd66afd574fd65dfd6744a4,0xf2644044f9d4e1334fd67045e100a40fd2d50fd2d68390054ae05534f19fd675a45544a4e0f264fd2d8839f1922020248fd58df26fd2e0fd4163fd66d005b225,0x2e1005e12e6fd438fd667fd66bfd66c0050e23e0fd5b4fd438550e1f27fcc2d6fd66e00f8308c5fd660b08020b59fd6719f3c8fd6760f4ef56884e005f775e,0x24e1b9e045e04e05f3c445e3fd2eb225e09fd66f5fd6735e4afd575aa5fd676aa02f0bf33d09202fd2fc8d6900202a488334e4fd2acfd518a442f1cf1c44a4e1,0xfd2acfd67722fd2acfd67802fd679f26c588fd67a2e6fd4398e02e0aa3e148844f19fd67bf192f19fd67cf1925fd5b655fd43a25242e14fd43ae1fd67dfd43af,0xd43afd67efd43ae02fd67f42]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13:List (List Nat):=[[ya,y16,y5,y0,yp,y2],[y16,y5,y0,yp,y2,y9],[yI,y16,y5,y4,y0,y2],[y16,y5,y4,y0,yp,y2,y7],[y1n,y16,y5,y4,y0,y2],[y16,y5,y4,y0,yu,y1,y2],[y5,y3,y9i,y0,y1,y2],[y16,y5,y3,yL,y0,y1,y2],[y9j,y5,y3,y0,y1,y2],[yx,y16,y3,y0,y1,y2],[y47,y5,y3,y4,y0,y1,y2],[yb,y16,y3,y4,y0,y1,y2],[yd,y5,y4,y0,y3C,y2],[ya,y5,y3,y3C,y1,y2],[y5,y3,y4,y0,y1,y2,y9k],[yc,y3L,y5,y4,y0,y1,y2],[ya,y3L,y5,y3,y1,y2],[y3L,y5,y3,y4,y1,y2,y7],[yd,y5,y4,y0,y2,y2Q],[y5,y3,y0,y1,y2Q,y9],[yd,ya,y1p,y5,y0,y2],[yd,y1p,y5,y0,y2,y9],[yd,y1p,y5,y4,y0,y2,y7],[y9l,y5,y4,y0,y1,y2],[y1p,y5,y4,y0,yu,y1,y2],[y1p,yx,y3,y0,y1,y2],[y5,y9m,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y2S,y1,yi],[yd,y5,y4,y0,y2S,y1,y2],[y2y,y5,y4,y0,y1,yi],[y9n,y5,y3,y4,y0,y1],[y9o,y5,y4,y0,y1,y2],[y5,y3,y9p,y0,y1,y2],[yT,y5,y3,yL,y0,y1,y2],[yC,ya,y5,y3,y0,y1,y2],[y2y,ya,y5,y0,y1,y2],[y5,y3,y4,y0,y1S,y1,yi],[yI,y5,y4,y0,y1,y2,yi],[y5,y4,y0,y1,yp,yi,y7],[y1n,y5,y4,y0,y1,yi],[y5,y4,y0,y15,y1,y2,yi],[yd,ya,y5,y0,y1,y2,yi],[yd,y5,y4,y0,y1,yi,y7],[yc,y5,y4,y0,y1,yi],[y5,y3,y4,y0,y1U,y1,yi],[y5,y3,y4,y0,yu,y1,yi],[y5,y4,y0,yu,y1,y2,yi],[yc,ya,y5,y0,y1,y2,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13:LN true stop_T 6 stop_d_6_13:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 463 74 [0x445e1448e0b04e0b0fd67db2e04b08822aab5fd67e2e0b52e08fd680b5ae22e04fd6814fd5184e05a433fd682fd683334e3fd677a45e04fd43bfd43b4a4fd684,0x42fd67f2fd68525a48fd6843fd6832e1fd686fd6833e12e0fd6782e3fd43c8e0fccf270fd6790fd687fd67a03fd43dfd43d554e38e0488fd43efd6885e0442e1,0xae122aa22fd6892e1ae022aa29fd6809e1ae12200248e02fd685923fd43fb25250404a404030044fd68a440e55504e000b2e20e14fd68a0e32a028e055448844,0xb2e048825aa2e7fd4408e0fd68b8e0400249b2e5ae029fd68b9e0ae4b04fd67d445e18e0b044fd68a448829fd67e990099fd68b9e1ae124fd67f0e0a48830e03,0xe09e30e4fd68c35e3fd2eb5ae19e05e0ae029e1ae0002a2e00e0248800fd68d2e25b2e12e452525b2e00e03e09e30e3fd341fd3415500b2b2080e08e10e0fd68,0xefd68fc74fd10e088b00e0b0e0fd68e880e0b2b22e0fd6905e0a4fd69104439a9fd691fd690900fd692fd690005e4b2e09fd1c02332a4fd693058b0fd694fd69,0x54b04fd6932a9900f472e45b2e02e20fd696fd441fccf27fd6975e000b2fd698b2fd6998e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14:List (List Nat):=[[yc,y5,y0,y1,yi,y9],[yc,y5,y4,y0,y1,yi,y7],[yc,yh,y5,y4,y0,y1,yi],[yc,y5,y4,y0,yu,y1,yi],[y5,y4,y0,yu,y1,yi],[yc,y5,y4,y2d,y0,y1,yi],[yc,ya,y5,y0,y1,yi],[yc,y5,y0,y1,yi,y3D],[y5,y3,y0,y1,y2,yy,yi],[y5,y3,y0,y1,yy,yi],[y5,y3,y0,y1,y2,y4e],[ya,y5,y3,y0,y1,yi,y7],[yB,ya,y5,y3,y0,y1,yi],[yx,y3,y0,y1,y2,yi],[y5,y3,y0,y1,yi,y9,y7],[y5,y3,yF,y0,y1,y2,yi],[y5,y3,y0,y1,yi,y3D,y7],[y5,y3,y4g,y0,y1,y2,yi],[ym,y3,y4,y0,y1,yi,y7],[ym,y3,y4,y0,y1,yi],[yb,y3,y4,y0,y1,yi,y7],[y5,y4,y0,y1,yi,y7,yR],[yo,y5,y4,y0,y1,yi,y7],[yJ,y5,y3,y0,y1,yi,y7],[y5,y3,y4,y0,y1,yi,y7],[y1x,y5,y4,y0,y1,yi],[y5,y3,y3y,y0,y1S,y1,y2],[yC,y5,y3,y5z,y0,y1,y2],[yd,y5,y4,y0,y1S,y1,y2],[y5,y4,y2B,y0,y1,y2,yw],[y5,y3,y4,y2B,y1,y2,y7],[yC,ya,y5,y0,y1,yp,y2],[yC,yI,y5,y4,y0,y1,y2],[yC,y5,y4,y0,y15,y1,y2],[yC,yd,ya,y5,y0,y1,y2],[yC,ya,y5,y0,y1,y2,yw],[yC,y5,y0,y1,yw,y9],[yC,yh,y5,y4,y0,y1,yw],[yC,y4j,y5,y3,y0,y1,y2],[y4j,y5,y3,y0,y1,y2],[yC,y5,y3,yL,y0,y1,y2],[yC,y5,y3,y0,y1,y2,yy],[yC,yx,y3,y0,y1,y2],[yC,y5,y3,y0,y1,y9,y7],[yC,y5,y3,yF,y0,y1,y2],[yC,yb,y3,y4,y0,y1,y2],[yd,y5,y4,y0,yZ,y1,y2],[ya,y5,y3,yZ,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14:LN true stop_T 6 stop_d_6_14:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 377 86 [0xfd6962e5b2fd69ab20fd69bb2b22e1b20fd697225fd4195b2252005b200205b2fd5bcfd44100fd441fd69cfd441fd69dfd69efd44122f47b2e00fd69cf7600,0x5e30022fd69e2e35fd69a52fd69f5522505b2fd6980ba55b2b28e1b2f5cb2fd694b2fd6a0b2b244885e2cc5fd6955fd6995544fd6a154fd6a2fd6a3f5df7644f,0xd6a4fd6a545e2252e2fd69a2e1fd6a62252522fd6a6220c42e0aa5fd69b0ba5e0fd6a622fd442fd4422e0fd6a72fd5befd69ffd443fd443fd5be55fd6a7552fd,0x6a82f33fd444fd6a92e4f6d29e1fd444fd6a322f4d2f96fd6aaf90fd646fd6a8fd6abfd41f2fd6acba2f4dfd697fd6adf4d2fd6aafd420fd3fffd6ae24fd6a9f,0x97fd6aea2e0aaf472e2fd445fd6a52e0a2fd6aff054fd412f05f05fd6af4fd5c30e0480e05802e2c74fd44640a4042fd6b0fd447a44fd6b14b0fd6b24b04c78b,0xab2fd2c5e00022c42e0b2f232e2b2b22fd6b3b2b220f29b224fd448b2e0f34fd448445f34fd449fd449b2b2ccccc7fd6b2c7fd449fd4488fd2c5b2b28e12e0ae,0x22f6f29e1d70af13a2b2f05fd44afd6b44fd6b3f05b25220e12fd65dfd44b8480e1550880e0b2b20e28e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15:List (List Nat):=[[yb,y3,y4,yZ,y1,y2],[y5,y4,yZ,y1,y2,yR],[y5A,y5,y4,yZ,y1,y2],[y5,y4,yZ,y1,yp,y2],[yd,y5,y4,yZ,y1,y2],[y9q,y5,y3,yZ,y1,y2],[ya,y1v,y5,y3,y1,y2],[y1v,y5,y3,y4,y1,y7],[y1v,y5,y3m,y4,y1,y2],[y9r,y1v,y5,y4,y1,y2],[y9s,y1v,y5,y3,y1,y2],[y1v,y5,y4,y1,yp,y2],[yd,y1v,y5,y4,y1,y2],[ya,y3k,y5,y3,y0,y2],[y1n,yU,y5,y4,y0,y1],[y9t,y5,y4,y0,y1,y2],[yd,yU,y5,y4,y0,y1,y7],[yc,y9u,y5,y4,y0,y1],[yU,y5,y4,y0,yu,y1],[yc,ya,yU,y5,y0,y1],[y9v,y5,y3,y0,y1,y2],[yU,y5,y3,y0,y1,yy],[yU,ym,y3,y4,y0,y1],[y5,yL,y0,y1,yp,y2],[y5,y0,y1,yp,y2,yy],[ya,y5,yv,y0,yp,y2],[yI,ya,y5,y0,y1,y2],[y1n,ya,y5,y0,y1,y2],[yx,y5,y0,y1,yp,y2],[y5,yv,y0,yp,y2,y9],[yI,y5,y0,y1,y2,y9],[y5,y0,y1,yp,y9,y7],[yB,y5,y0,y1,yp,y9],[y5,yF,y0,y1,yp,y2],[y1n,y5,y0,y1,y2,y9],[y2E,y5,y4,y0,yp,y2],[y1u,y5,y4,y0,y2],[yI,y5,y4,yv,y0,y2],[y5,y4,yv,yp,y2,y7],[yh,y5,y4,yv,yp,y2],[y1n,y5,y4,yv,y0,y2],[yI,y5,y9w,y4,y0,y1,y2],[yI,y5,y5X,y0,y1,y2],[y5,y4,y0,y1,y2,y2z],[y2L,y5,y4,y0,y1,y2],[yI,y5,y4,y1,y2,y7],[yh,yI,y5,y4,y1,y2],[y5Y,y5,y4,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15:LN true stop_T 6 stop_d_6_15:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 743 45 [0x55fd1295e005e20fd6b50fd6b60e355005e00e5fd3de00f2102fd129fd1290e3fd3defd6b7fd3de0e02e20fd6b50e35500225e00e42200220e12e2fd6b622f,0xd44b8e00022550880e0b2b20e28e30550440fd6b80e3b2e040e5babaa40e040e75e440e32e24fd6b9440e020e32e144550440fd6b80e3b2e040e75e300220e12,0xe00224e32e55504e00e04b2e00e55e33e005500220e1220e132e4fd44c8e000220aa20e12022003220e0f470e5fd5c6fd44dfd44d0e380e35e10b2e90e0b2b20,0xe28e1b2e30fd6b80e08b2b20e28e002ea0e02004e15e1445e2fd6bac7e1fd409e0fd6bb8fd3dffd44efd44eb2e10e580e18e0c74e2004fd6bcfd2cee0040fd6b,0xd0e44f2840e14b0b00e0cc4e0f9d0e044b00e040e088b20e0b0e0fd6bb880e08b0b2b200b0b05e04559e0559fd6809e05599fd3e1fd3e1fd6befd6bf99259e10,0x9e0090fd6c0990e1fd6c10e44a0e1b5e00e3aab5afd6beae20fd6c20e0afd6c3aa0499af5ffd450fd450afd6bf0e09fd6c10e3fd6c20ae10a0e2a0f1df1d0e54,0x22909e00e222554fd451fd452fd4524e20f1df1d0e4fd6c30e140e190e0200229e20e29e08e02e032fd453f1c28fd5d282242fd45322fd454fd6bc22fd453fd6,0xc42e19bcf1cf1c488440030f19fd6c5f1948fd5d384fd455400409e04fd455e1fd6bdfd455fd455fd6c0fd455e000fd6c60fd6c7040e13e100a44fd6c404e0fd,0x456fd4560e033009e209e0088fd6c1880090fd6c690e730e19e20e040fd6c7440e09e00e19e30e1339e100a4f2640a404435a0040e0b0e00e0accccaab0aaf9d,0xe00e2b000fd5d4fd457fd682c60fd6b0550e9330e05f1cf1c0e33e00e0fd5d5fd458fd683b6fd6900ecfd5d6fd459fd684b6fd6910e050fd6c8a0fd6c20040f9,0xdf9d0e030e34e0f9d0e030e3a44c60e055003e09e10e5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16:List (List Nat):=[[ym,y4,y0,y1,yp,y2],[yb,y4,y0,y1,yp,y2],[y5,y4,y0,y1,y5Z,y2],[y5,y4,y60,y0,y1,y2],[y5,y4,y0,y2N,y1,y2],[y4v,y5,y4,y0,y15,y1,y2],[ya,y5,y0,y15,y1,y2],[y61,y5,y0,y15,y1,y2],[y5,y0,y15,y1,y2,y9],[y5,y4,y15,y1,y2,y7],[yh,y5,y4,y15,y1,y2],[y5,y4,y0,y1,y2,y4a],[y4b,y5,y4,y0,y1,y2],[ya,y5,y0,y1,y2,y18],[y5,y0,y1,y2,y18,y9],[y5,y4,y0,y1,y2,y18,y7],[yh,y5,y4,y0,y1,y2,y18],[y62,y5,y4,y0,y1,y2],[yd,y5,yL,y0,y1,y2],[yd,y5,y0,y1,y2,yy],[yd,yS,ya,y5,y0,y2],[yd,ya,y5,y0,y1,y2,y7],[yG,yd,ya,y5,y0,y2],[yd,yx,y5,y0,y1,y2],[yd,yS,y5,y0,y2,y9],[yd,y5,y0,y1,y2,y9,y7],[yd,y5,y0,y1,y9,y7],[yd,yB,y5,y0,y1,y9],[yd,y5,yF,y0,y1,y2],[yG,yd,y5,y0,y2,y9],[yd,y5,y4r,y4,y0,y2],[yd,y5,y4,y0,y2,y2e],[yd,yS,y5,y4,y2,y7],[yh,yd,yS,y5,y4,y2],[y5,y4,y0,y63,y1,y2],[yd,ym,y4,y0,y1,y2,y7],[yd,ym,y4,y0,y1,y2],[yd,yb,y5,y4,y0,y1,y2],[yd,yb,y4,y0,y1,y2,y7],[yd,yb,y4,y0,y1,y2],[yd,yJ,y5,y0,y1,y2,y7],[yG,yd,y5,y4,y0,y2,y7],[y64,y5,y4,y0,y1,y2],[yd,y5,y4s,y4,y0,y1,y2],[y65,y5,y4,y0,y1,y2],[yd,y5,y3e,y4,y0,y2],[yd,y5,y4,y0,y2b,y2],[y5,y1q,y3,yL,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16:LN true stop_T 6 stop_d_6_16:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 603 8 [0x9e20990e522005e7f1c0e7fd6c8f11e00a44c640e833009e50e63e00e1fd5d8fd45a05fd686fd1c8fd6920ed3e0a450cc4e10fd26200400b20e040e0400ccae1,0xe1b20e0b00e0b00e0b2afd6c9a00b500fd6ca0e2b50e24fd5dbfd45bfd6930e2a0fd6ca0e630e4300a440e0fd5dcfd45c0050e730e050e2300fd5ddfd45dfd4,0x5d0e2fd6cb88fd2d88e2b200b0e32e3fd6cc200fd6cd8e32282fd6cefd6ccfd2d880e0fd2d880e22e2003e00e02e10e35e1cccc55fd6cbfd4094e1554455fd69,0x5fd6cffd409c7fd409fd6d08ba0e18e1fd3df8fd6948fd6958004e18e3b00fd6bd04fd262b2b20e1c74e00e44fd6d1fd6d2fd6d30e244b2b244fd6d44e0b0fd6,0xd04e08822fd2ebfd2eb2fd6c92252288442e0aa229e0fd3e19fd6d59e0b50fd6c09e00e29900fd6d60e240fd6ccf5f002fd6d702fd6d8f5fa00f1b4ac4f5f0fd,0x6ca0a0e122f5faafd6d5fd6d9fd6daae1fd6d6ae2200afd2dae042e10e12a2e042e1004e0ba4e100fd6cdfd451fd6db4fd4514e3f1be04e1fd6d844fd4514002,0x2009e1ae1245454e05e00e05e00595b2b25c6e19e30e9b60fd6c60e39e2088fd6d6880e7c60fd6c7009e54422002203e00e0fd65dfd6d9fd45efd6dc0e0220e1,0x2e5fd45efd6d2220022f193548834fd5e2fd45f250e02fd6dafd45ffd6dd0e0fd6defd4600e1fd6cef11fd45ffd6dffd6b62f11fd6e0fd45ffd6d3fd6d7fd45f,0xf11fd6e10e044fd6dcfd6dd0e32fd6e1a48050e2300a4e00e348800220e132e4fd4618e0002e6425fd5e455242200335b2b220404a40404e2fd6d4440e5fd6,0xe25fd6e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17:List (List Nat):=[[y5,y3,y66,y0,y1,y2],[y5,yL,y0,y1,y2,yw],[y5,y0,y1,y2,yy,yw],[y14,ya,y5,y0,y1,y2],[yx,y5,y0,y1,y2,yw],[y5,y0,y1,yw,y9,y7],[y14,y5,y0,y1,y2,y9],[y5,yF,y0,y1,y2,yw],[ym,y4,y0,y1,y2,yw],[yb,y4,y0,y1,y2,yw],[y14,y5,y4,y1,y2,y7],[yh,y14,y5,y4,y1,y2],[y14,y5,y67,y0,y1,y2],[y14,y5,y4,y68,y0,y2],[yc,y5,y3,yL,y0,y1,y2],[y3M,y5,y4,y0,yu,y1,y2],[yc,y69,y5,y4,y0,y1,y2],[y3H,y5,y4,y0,yu,y1,y2],[y69,y5,y4,y0,yu,y1,y2],[ya,y5,y0,yu,y1,y2],[y4f,y5,y0,yu,y1,y2],[y5,y0,yu,y1,y2,y9],[y5,y4,yv,y0,yu,y1,y2],[y5,y4,yu,y1,y2,y7],[yh,y5,y4,yu,y1,y2],[y5,y4,y6a,y0,yu,y1,y2],[yG,y5,y4,y0,yu,y1,y2],[yc,ym,y4,y0,y1,y2],[yc,y5,y4,y0,y1V,y2],[yc,y5,y4,y0,y9x,y1,y2],[yc,y5,y4,y6b,y0,y1,y2],[yc,y5,yL,y0,y1,y2],[yc,y5,y0,y1,y2,yy],[yc,yx,y5,y0,y1,y2],[yc,y5,y0,y1,y9,y7],[yc,y5,yF,y0,y1,y2],[y5,y4,y6c,y0,y1,y2],[y6d,y5,y4,y0,y1,y2],[y6e,y5,y4,y0,y1,y2],[y6f,y5,y4,y0,y1,y2],[yc,y5,y4,y0,y1,y2e],[yc,yb,y5,y4,y0,y1,y2],[yc,yb,y4,y0,y1,y2],[yc,y5,y4,y1M,y0,y1,y2],[y5,y3,y9y,yL,y0,y1,y2],[y5,y3,y9z,yL,y0,y1,y2],[y1H,y5,y3,yL,y0,y1,y2],[y1H,y5,y3,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17:LN true stop_T 6 stop_d_6_17:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 540 8 [0xfd341fd34155b2b2080e08e10e055c7c755f23f235e0fd6e4fd6e55e0cc5fd409fd6e25b2e1fd2c5e00e38e10080fd416f28b2e10b0e00e0ccfd416fd4160e1b,0x20b0005e0fd6e652f23f2322525e12e0fd6e725252e2d7d7fd415fd6e720fce00990e1fd6e90fd415e00e0f5f0e1f230f23f2302e000b5e00e52e200fd6e90e2,0xfd2e0550fd6b3fd44afd44a88fd462e100f3c0e4fd451002e300fd4630fce0e42e05e7bd0e5fd6ea0f110e72e40fd6eafd4640fd6e90e620e52e4fd2e00e0b0e,0xe02e10e32e23e1002e10e35fd6eb500c5839fccf275f4700f27fccd6fd6ec05b2ccfccfcc0fcc0fd6ed00fd64f00b2fd69c0e1fd3590e0b0e0ccfccfcc0f27,0xf270e0b2fd69d0e3fd35bfd35b00b2fd6960fccfd6ee0e1fd6ef0e2b50e3fd35dfd35d0f27b6b6fd5fafd465fd6970e2fd4650fd6ef0edfd5fbfd466fd4660e0,0xfd361e000fd6f03020e02e40e220e02e40e3203085e1ccccfd409fd4095588fd650fd66055c5c5fd699fd467e00e080e08fd6988fd699880e182e1fd6ee29922,0x88f3cfd6f1f3ce12fd67629e0fd69a99fd6f29e00c400fd6ef0e0f5f0e122fd419fd6f200b20990fd419e00e0b5c50c5c500ba0fd4680e0fd45100fd6f3f3cfd,0x69bf3cf3c0fd468e10e2f82f829e30e43e00e1220e132e4fd4698e150e03e09e10e620e0300220e59e30e420c588399fd605fd46a25b20fd46b0e0f1100fd46a,0xfd6f402fd6f5fd6f60e23085fd43e55fd6f75fd6a15fd448fd46cfd46c5e2f34fd4484455fd46cfd46c55fd3e0fd57efd6bafd6cf5fd6e4fd6e5fd4675c7c7fd,0x46dfd46d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18:List (List Nat):=[[y5,y3,yL,yv,y0,y1,y2],[y5,y3,yL,y1a,y0,y1,y2],[yh,y5,y3,yL,y0,y1,y2],[y5,y3,yL,y0,y2q,y1,y2],[yG,y5,y3,yL,y0,y1,y2],[y38,y5,y3,y0,y1,y2],[y5,y0,y1,y2,yy,y6g],[y4h,y5,y0,y1,y2,yy],[y5,y3,y1a,y0,y1,yy],[yh,y5,y3,y0,y1,yy],[y2E,ya,y5,y3,y0,y1,y2],[y1e,ya,y5,y0,y1,y2],[ya,y4v,y5,y3,y0,y1,y2],[ya,y1y,y5,y0,y1,y2],[y4n,ya,y5,y3,y0,y1,y2],[y24,ya,y5,y0,y1,y2],[y5,y3,y2m,y0,y1,y2],[ya,ym,y5,y3,y0,y1,y2],[ya,ym,y3,y0,y1,y2],[ya,yb,y3,y0,y1,y2],[ya,y5,y1f,y0,y1,y2],[y5y,y5,y3,y0,y1,y2],[ya,y3H,y5,y3,y0,y1,y2],[ya,y1x,y5,y0,y1,y2],[ya,y5,y3,y25,y0,y2],[y5,y3,y0,y1,y6h,y2],[y4k,ya,y5,y3,y0,y1,y2],[y2F,ya,y5,y0,y1,y2],[ya,y4t,y5,y3,y0,y1,y2],[ya,y5,y1F,y0,y1,y2],[ya,y5,y3,y2b,y1,y2],[ya,y5,y3,y1M,y1,y2],[yx,y5,y3,y0,y5G,y1,y2],[yx,y1h,y5,y3,y0,y1,y2],[y1h,y5,y3,y0,y1,y2],[yx,y5,y3,y0,y1,y2,y7],[yx,y5,y3,y0,y1,y7],[yh,yx,y5,y3,y0,y1,y2],[yB,yx,y5,y3,y0,y1],[y1e,y5,y0,y1,y2,y9],[y5,y3,y0,y1,y9,y2l],[y5,y3,yv,y1,y9,y7],[y1y,y5,y0,y1,y2,y9],[y5,y3,y0,y6i,y1,y2],[yS,y5,y3,y1,y9,y7],[ym,y3,y0,y1,y2,y9],[yb,y3,y0,y1,y2,y9],[y5,y3,yF,y1,y2,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18:LN true stop_T 6 stop_d_6_18:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 622 4 [0x5fd6f8c7c7fd6f9c7fd6fac7fd6fb44f9845fd6fc5fd6fd5fd6fe5fd6ffc7fd700fd6d0c7c75e24558855fd651558e05f9958e0b2e1fd42ce00e38e10fd70180,0x8ba0088cc8fd70200fd6a08cc88cce088babab2b20e24088008fd70304e30bae00e2fc1040cc4e0054ba04fd6bc4e0b2b20e04488fd6f8884e088b04e28e1fd2,0x624c7c004c74e00e0b20e040e040054bae40400fd6f94e00e0400baba55fd6a200f3c0e0fd6d10e1fd0d6e4c74c7f33c04fd6a30c7f33e10e0c0c0fd6470e1fd,0x6d200550b2b20e2b2b2ba0b2e30f9a0fd6d300fd6fb440f2800440040e04400550880e044babafd6a40e18e10c74c7c0008c7880e1b20e0b0e0fd6a5008e0c74,0xe200c0c004e00e0400fd383fd383550e04e00e3c74fd2cefd6fc044b20e0400fd6fd4e00e1c744fd2cefd6ff4e28e0b20e04b0b0c74e200c0c04fd359fd3590e,0x14fd6d40e1fd7004e288bae1448845255fd70452552fd705255fd706554e2c744baba5e04f8a4e1fd6e6fd6f14e0fd707fd70844fd707f135fd7092fd6a6252f,0xd6e7fd6f2522ae0fd704fd706afd708fd2cdfd70afd46efd46e2afd6552ae0fd70bfd70c2f8b2f9bf78fd6bffd6d5fd70dfd70e9e1442552fd70f42e6fd70f22,0x88442e0ae0fd4f829e10e12e500a2fd71022442e049ba99ae1994400949ba229e2fd7119929fd71009fd6c199d1fd71200988fd71300fd2ef4020e02e200fd71,0x40e2490550e09e00e6220e0fd71409e1880909e20e19fd6d60e32e30e02e0fce220e19e0f0b00b2b2c402b2e60f790fd6d70e65baba0e0f3c0fd6d80e1fd46f0,0x8800]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19:List (List Nat):=[[ym,y5,y3,y0,y1,y9,y7],[ym,y3,y0,y1,y9,y7],[yb,y5,y3,y0,y1,y9,y7],[yb,y3,y0,y1,y9,y7],[y5,y0,y1,y9,y7,yR],[yo,y5,y0,y1,y9,y7],[y5,y3,yF,y0,y1,y7],[y5,y1f,y0,y1,y2,y9],[yh,y5,y3,yF,y1,y2],[yB,y5,y3,yF,y0,y1],[y5,y3,yF,y0,y29,y1,y2],[y5,y3,y0,y29,y1,y2],[y9A,y5,y3,yF,y0,y1,y2],[y5,yF,y0,y6j,y1,y2],[y3F,y5,y3,yF,y0,y1,y2],[y3F,y5,yF,y0,y1,y2],[y5,y1F,y0,y1,y2,y9],[y5,y4,y0,y1,y2,y6k],[y1e,y5,y4,y0,y1,y2,y7],[y1e,y5,y4,y1,y2,y7],[yh,y1e,y5,y4,y1,y2],[yb,y3,y4,yv,y0,y1,y2],[y1J,y5,y3,y4,y0,y1,y2],[yb,y3,y4,yv,y1,y2,y7],[yo,y5,y4,yv,y1,y2,y7],[y1J,y5,y3,y4,y1,y2,y7],[y5,y4,y0,y1,y2,y6l],[y1y,y5,y4,y1,y2,y7],[yh,y1y,y5,y4,y1,y2],[y5,y3,y4,y0,y6m,y1,y7],[y3N,y5,y3,y4,y0,y1],[yb,ym,y3,y4,y0,y1,y2],[ym,y5,y4,y0,y1,y2,yR],[yJ,ym,y5,y3,y0,y1,y2],[y19,y5,y4,y0,y1,y2],[ym,y3,y3b,y0,y1,y2,y7],[ym,y3,y4,y0,y1,yE,y7],[ym,y4,y0,y1,y2,yR],[yJ,ym,y3,y0,y1,y2],[y19,ym,y4,y0,y1,y2],[ym,y3,y3b,y0,y1,y2],[y1l,y5,y3,y4,y0,y2,y7],[yo,yb,y5,y4,y0,y1,y2],[y1r,yb,y3,y0,y1,y2,y7],[yb,y3,y4,y0,y1I,y2,y7],[yb,y1l,y3,y4,y0,y2,y7],[y3d,yb,y3,y4,y0,y1,y7],[yb,y4,y0,y1,y2,yR]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19:LN true stop_T 6 stop_d_6_19:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 532 101 [0xf4922afd71522f33fd70b0fd7162fd717f0bf49f4922f33fd718fd7160e2f7a0fd6d900fd71900990f33e00e0fd470f0be100c402d1afd71aafd6570f90fd70c,0xfd716fd588fd71b500fd398e00fd657fd71cfd71dfd71ef90fd7160e2f7b0fd6da0e1fd71100f90e000fd2f5e10fd6580fd41ffd70dfd7170fd71900fd71f0d1,0xd10fd41fe00e1fd6e90f5ffd2f7e10e3c4e00e0fd6ef0f5ffd720f5f0e222fd420fd70e00fd71b0fd71200fd420e00e0d1fd2f8e10babafd721ba0e04e2004e0,0xfd703002e100b5b50e64e30bae10400440e04b90e1babafd722bae204e15fd7230ba5fd722554e15fd4715fd58b5e0fd6db5fd6f344fd721fd7225fa2ba5fd2,0xf255bae2040fd472fd4720e540e0fd2f34ba0e144fd3a2f3cfd723f3cf3c44fd2f3e044f3ce02e10e02e0ae3242e1fd4738e00e032e0002fd724fd4748a48004,0xe02e5fd72588fd71088fd4748e00024e52e8ba0fd724f9c002208aabafd7250fd726fd711fd727bafd728b6fbbfd726fd712fd40022fd7270fd713842e30e42,0xe5088fd714880e72e1a0e1babaa4e402f0bf330d099c0b255fd6462fd716b25fd6acfd729fd636fd475fd6a80fd717f135c7f33c0afd6a90e0220023e02e4c0c,0x22b22fd72a2fd62df33f0bf33fd6462fd72b2f33fd425fd72cfd72afd475fd72b0fd72d0fd72e00fd4750fd7190e6fd3e300f0bf33e10e0c0c0fd72c0e1fd6d,0xc0e329fd72f9e5c0c02e2f0b22fd4fb29e1fd60ef33f33295fd5935fd730a48fd7295fd731fd2f8fd4200b6fd7300fd637fd47622fd6aafd71bfd62ef90fd638,0xfd477fd732f9e5fd733fd3bffd734f9f5fd735fd71c5b2fd3c09f4a5fd736fd71d5b2f90fd646bafa05e5bd0e5fd6ea0f1100]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20:List (List Nat):=[[yo,yb,y4,y0,y1,y2],[yJ,yb,y3,y0,y1,y2],[yb,y3,y4,y0,y1C,y1,y2],[y1r,yb,y3,y0,y1,y2],[yb,y3,y4,y0,y1I,y2],[yb,y1l,y3,y4,y0,y1,y2],[yb,y1l,y3,y4,y0,y2],[yG,yb,y3,y4,y0,y1,y2],[y4i,y5,y4,y0,y1,y2,y7],[yJ,y5,y0,y1,y2,yR],[y5,y4,y0,y10,y2,y7],[yo,yJ,y5,y0,y1,y2],[yo,y5,y4,y0,y1C,y1,y2],[y5,y1F,y4,y0,y1,y2,y7],[y5,y3,y4,y1M,y1,y2,y7],[y4l,y5,y4,y0,y1,y2,y7],[y1L,y5,y3m,y0,y1,y2],[y1L,y5,y1f,y0,y1,y2],[y5,y1f,y6n,y0,y1,y2],[yh,y5,y3a,y3,y0,y1,y2],[y1L,y5,y3,y0,y1,y7],[y5,y4,y0,y6o,y1,y2],[y5,y6p,y4,y0,y1,y2],[y5,y4,y0,y6q,y1,y2],[y6r,y5,y4,y0,y1,y2],[y3,y0,y1O,y1,y2,yy],[y1u,ya,y3,y0,y6,y2],[y1u,y3,y0,y6,y2,y9],[y3,yv,y6,yp,y9,y7],[yI,y3,y6,y1,y9,y7],[yI,y3,yF,y6,y1,y2],[y3,y0,y1O,y1,y9,y7],[yB,y3,y0,y1O,y1,y9],[y3,yF,y0,y1O,y1,y2],[y5B,y1u,y3,y4,y0,y6,y2],[y1u,y3,y4,y6,y2,y7],[yh,y1u,y3,y4,y6,y2],[y3,y4,y0,y9B,y1,y2],[y3,y4,y0,y9C,y1,y2],[y24,y4,y0,y1O,y1,y2],[y3,y4,y0,y9D,y1,y2],[y9E,y3,y4,y0,y1,y2],[y3,y15,y6,y1,y9,y7],[y3,y4,y0,y9F,y1,y2],[y3,y4,y4w,yg,y1,y2,y7],[y3,y0,y6,y1,y18,y9,y7],[y3,yF,y0,y6,y1,y2,y18],[ya,y3,y0,y6,y1,y2n,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20:LN true stop_T 6 stop_d_6_20:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 471 11 [0xfd737fd72e0e2f11fd738f110e0fd476fd73302fd735fd7360e1fd7260e0550b2b20e2b2b2f4f0b2e30fd5990fd6dd00fd179fd59a0fd73905e4fd62cfd62f5,0x5fd73a5e2fd4775e4f5efd59d5fd6df5fd6f45e1fd3bf5e2dde1fd590fa1dde0fd6f55b25b2b25fd3c0ddddfd43fb25f7d5fd6e05dd5e1fd3c05e2fd73bb25e1,0xfd591f7e5fd6f65b2b255fd73c0fd73dfa5fc3fd6e10b6bae00fd6ab00fd71f5b2e10e0b2b2fd73eb2e10e0fd47800fd63afd47922fd6ad020f5a00fd7310fd7,0x3800fd4790fd72000fd479e30fd73fb6b60e3b6e10e0fd420f280b2f4ff4f0e1fd478fd73ffd4780e0ccfd420fd4200e0fd6ae0fd1793b62fd73c200a48fd73d,0x280e02fd739a488005540fd7404e00b2e40040e1fd741440f284e0040e0440e12e2400aa0e34e15fd741fd74244fd5a4fd7424e30b9bae00e4fd5a504004e00a,0x4450e83e02e30e03e00e6a4e050e7300220023e002e3442e10e44110e0fd47afd6bdfd47afd47a0e09fd6c00e1fd7430e210e09fd6c10e37c370fd74370e9990,0x10e0b80e0fd47bfd6c2fd47bfd47b0e1b8fd47b0e1b80fd0e4fd0e40010e2fd47cfd6c3fd47cfd47c0010fd0e4fd0e401fd47c0e19e10ae10e0a0fd0eafd0ea,0xe340e24404e00fd0eafd0ea0e37fd6c509fd6c60e177fd743770e89fd6c70efc099c0c00e8fd47dfd6cafd47dfd47d009e10b8e00e9f24f24fd6ccc3e1fd0f1,0xfd6cdfd0f10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21:List (List Nat):=[[yd,y3,y2m,y0,y6,y1,y2],[yd,ya,yV,y0,y6,y1,y2],[yd,ya,y3,y0,yg,y1,y2],[yd,ya,y3,y2b,y6,y2],[yd,yS,y3,y6,y9,y7],[y3,y0,y6,y1,y2n,y2,y9],[yd,y3,yF,y6,y1,y2,y7],[y3,y0,y6,y1,y2n,y9,y7],[yd,yV,y0,y6,y1,y9,y7],[yd,y3,y0,yg,y1,y9,y7],[yJ,y3,y0,y6,y1,y2n,y2],[y3,y4,y0,yg,y1,y2n,y2],[yd,yJ,yV,y0,y6,y1,y2],[yd,yJ,y3,y0,yg,y1,y2],[y3,y4,y0,y9G,y1,y2],[y3,y4,y0,y9H,y1,y2],[y9I,y3,y4,y0,y1,y2],[y3,y4,y0,y9J,y1,y2],[ya,y3,y0,y3O,y1,y2],[y6s,y3,y0,y3O,y1,y2],[y3,y0,yP,y1,y2,yy],[y3,y0,yP,y9K,y1,y2],[ya,y3,y6t,y0,yP,y1,y2],[yC,ya,y3,y0,yP,y1,y2],[yV,y0,y6,y1,yw,y9],[y14,y3,y6,y1,y9,y7],[y3,y0,yP,y1,y9,y7],[y3,y0,yg,y1,yw,y9],[y3,yF,y0,yP,y1,y2],[y3,y0,yP,y4x,y1,y2,y7],[y3,y4,y0,y2o,y1,y2],[y9L,y3,y4,y0,y1,y2],[y1f,y4,y0,yP,y1,y2],[yh,y3,y0,yP,y4x,y1,y2],[y3,y3i,y0,yP,y1,y2],[y13,y3,y0,yP,y1,y2],[y3,y4,y0,yP,y1,yE],[y3,y4,y0,yP,y9M,y2],[y3,y4,y0,yP,y1,y2,yO],[y3,y4,y0,y9N,yP,y2],[y3,y4,y2B,y0,yP,y1,y2],[y3,y4,y9O,y6,y1,y2],[y3,y4,y5C,y0,y6,y1,y2],[y3,yu,y6,y1,y9,y7],[y3,y4,y5D,y0,y6,y1,y2],[y3,y0,y9P,y1,y2,yy],[y5E,y3,y0,y6,y1,yy],[y3,y0,y6,y1,yy,y5F]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21:LN true stop_T 6 stop_d_6_21:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 263 66 [0xfd6d1110fd6d20bafd6d21e1fd47efd47e110e0fd47efd6d4fd47efd47ef2a0fd74311990e29fd6d60e61fd6d8010fd7440fd3330e0fd6d900fd3350f240fd74,0x4fd6d9fd47000fd3390fd7440e0fd6dc0f24fd6dc0ec60eb99fd340fd3400edb2e5c7e15e0fd745f3e5c7fd7460c78fd2c509fce0e1c30e5c3e5170e010e0c3f,0xd6e9c3e00e622990fd47fe000fd47ffd48000f3e0f3ef3e009fce0e1c30e4c3c30c3c30e08855fd481e10e2fd74725fd442fd74850e12e90e52e152fd7495fd7,0x4a4ba5e1fd74bfd74cfd74dfd749fd74e55fd747fd74afd749882552e3fd482fd7462e34558859e1b258002e0002e3580e1fd6eb0e0fd483fd6effd483fd4830,0x9e1010e5fd6f00e3550800110fd484fd701fd484fd48477b2b2fd702b2b2771e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22:List (List Nat):=[[y3E,y3,y0,y6,y1],[y3,y0,y6,y1,y2,y9Q],[y3,y2m,y0,yg,y1,y2],[y1j,y3,y2m,y0,y6,y1,y2],[y1j,ya,y3,y0,yg,y1,y2],[ya,ym,y3,y0,yg,y1,y2],[y19,ya,y3,y0,y1,y2],[y3n,ya,y3,y0,yg,y1,y2],[y1e,y3,y6,y1,y9,y7],[yV,y3,yv,y6,y1,y9,y7],[yo,y3,yv,y6,y1,y9,y7],[y1J,y3,y6,y1,y9,y7],[y3,yv,yg,y1,y9,y7],[y3,yv,y6,y9,y7,y2r],[y1y,y3,y6,y1,y9,y7],[yS,y3,yg,y1,y9,y7],[y1j,yS,y3,y6,y9,y7],[y3,yF,y0,yg,y1,y2],[y3,yF,yg,y1,y2,y7],[y1j,y3,yF,y6,y1,y2,y7],[y3,y0,yg,y1,y9,y7,y1P],[y1j,y3,y0,yg,y1,y2,y9],[y19,y3,y0,y1,y2,y9],[y3,y0,yg,y1,y9,y1P],[yV,y0,y6,y1,y9,yR],[y3,y0,yg,y1,y9,yR],[y3,y0,y4y,y1,y9,y7],[y3,y0,y1o,y1,y9,y7],[y3,y0,y6,y10,y9,y7],[y1K,y3,y0,y1,y9,y7],[y3,y0,y6,y3j,y9,y7],[y2c,y3,y0,yg,y1,y9],[y3E,y3,y0,y6,y1,y7],[y3,yF,y0,yg,y1,y7],[ym,y3,y0,yg,y1,y9,y7],[y19,y3,y0,y1,y9,y7],[y3n,y3,y0,yg,y1,y9,y7],[y3,y0,yg,y1,y9,y2r],[y1j,y3,y0,yg,y1,y9,y7],[y1j,y3,y0,yg,y1,y9],[y3,y0,y4z,y1,y9,y7],[y3,yF,y0,y9R,y1,y2],[y1J,y3,y4,y0,yg,y1,y2],[y19,y3,y4,yv,y0,y1,y2],[y3,y4,y2A,y6,y1,y2,y7],[y1J,y3,y4,yg,y1,y2,y7],[y19,y3,y4,yv,y1,y2,y7],[y5I,y3,y4,y6,y2,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22:LN true stop_T 6 stop_d_6_22:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 513 6 [0x7ed0e1bafd703bae11ee0ea1fd485e001e00e1cae00e210fd486fd1ccbaba00c0c000c0e0fd3c5e000bae09e007e2c3d1d19fd71029900177c3d1c3fd48700fd,0x3a511c39ba00c30fd3a9fd74fba9f2a171fd712fd220c3e207e4fd713fd48800fd750fd4881010fd3aafd3aa1e09c39fd751009e2fd4899fd7509e0ba9009fd3,0xacba0e37fd48a7070fd7520e99e1770e09fd7140011770e69e3fd48b0e1da0e19e00e090e0f2a0fd752009e10e9bae00ca0e0baba0e0babafd304fd30400ca0f,0xd48c0bae179e1fd48dfd3c8fd48e90e0f24fd48d2e50e1fd470fd4700fd3c59fd470e29fd48dfd304fd304009e2fd48e009ba0fd48ffd719fd48ffd48f0e6fd4,0x900e2f49fd719f49f490e3f49e0fd48dcb0cbcb0e29e10fd491e00e1fd3b8e10e49e10fd492e00e2fd470fd3b9e10e1fd493fd720fd493fd49300c3c3f2af2a0,0xfd494e00e1fd3bbe10e099fd495fd7530e3fd5a60d1d10990fd495e000fd3bde10e4fd496fd496f2af2a0fd497e000fd4960fd75400fd3bee10e2dada00c4e00,0xfd48dfd754fd48d00fd4980e4f490fd470001100110e5ba0fd75500bae01e10e1bae00fd75500baba0fd30499cafd756fd757c30f49f4999fd3c4f4900fd396,0xf49e3c40e3fd75100fd499e00e0fd470fd3c5e100fd450fd4509fd48dfd3c70e490e3f49e1fd48dfd48dcb0cbcb00900fd3ccfd48600fd48d0dada9c4c400fd4,0x86fd486fd470e309fd304fd304fd48df490e19e10fd49ae00e1fd3d1e10e14e05540fd49bfd49b0e3fd37df24f24fd728fd74f0fd750fd37dbafd7510077fd75,0x2770e3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23:List (List Nat):=[[y3,y4,y0,yg,y1,y2,y2V],[y3,y4,y0,y9S,y1,y2],[y3,y4,y0,yg,y1,y2e],[y3N,y3,y4,y0,yg,y1],[y9T,y4,y0,y6,y1,y2],[y19,yV,y4,y0,y1,y2],[yJ,y3,y0,y4y,y1,y2],[y9U,y3,y4,y0,y1,y2],[yJ,y3,y0,y1o,y1,y2],[yJ,y3,y0,y6,y10,y2],[y3,y4,y0,yg,y10,y2],[y3,y4,y0,yg,y1V,y2],[yo,y1K,y4,y0,y1,y2],[y3,y4,y0,y9V,y1,y2],[y1K,y3,y9W,y0,y1,y2,y7],[y1K,y3,y4,y0,y1,y9X,y7],[yJ,y1K,y3,y0,y1,y2],[yJ,y3,y0,y6,y3j,y2],[y3,y4,y0,yg,y3j,y2],[y6u,y3,y4,y0,yg,y2],[y19,y2c,y4,y0,y1,y2],[y1j,yJ,y3,y0,yg,y1,y2],[yJ,ym,y3,y0,yg,y1,y2],[y19,yJ,y3,y0,y1,y2],[y3n,yJ,y3,y0,yg,y1,y2],[yJ,y3,y0,y4z,y1,y2],[y3,y4,y0,yg,y1,yE,y7],[yb,y3,y4,y0,yg,y1,y2],[y19,y3,y4,y0,y1C,y1,y2],[y3,y4,y1M,yg,y1,y2,y7],[yG,y1j,y3,y4,y0,yg,y2],[y6v,y4,y0,yg,y1,y2],[y6w,y4,y0,yg,y1,y2],[y3,y4,y0,yg,y1,yE],[ym,y4,y0,y6x,y1,y2],[y3,y4,y0,yg,y3v,y2],[y3,y4,y0,yg,y4A,y2],[y19,y3,y4,y0,y3v,y2],[y19,y3,y4,y0,y4A,y1,y2],[y19,y3,y4,y0,y4A,y2],[yG,y19,y3,y4,y0,y1,y2],[y9Y,y3,y4,yg,y1,y2],[y3,y4,y0,yg,y9Z,y2],[y3,ya0,y4,y0,yg,y2],[ya1,y4,y0,yg,y1,y2],[ya2,y4,y0,yg,y1,y2],[ya3,y3,y4,y0,y6,y2],[y3,y5H,y0,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23:LN true stop_T 6 stop_d_6_23:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 194 99 [0xf240e12e10e7990ec2e20e9c00c0e10eac0fd73fc0c006f5a660ee3e00e0660e25bdbd0e265c356fd758fd495fd759fd495c3fd4956550b2b20e5fcbfcb0e6b2,0xb20e1fd49c0fd7540e2990e2c00fd72ec0e00e5fd486cbcaf2400c0c000c0e20e0fd49d0e3cabaf24bae0ca0e0db99c0e0fd7575f240e79e00e222baba9e4066,0xe460026fd72f66c0c0c3e0c022c0c09e122fd72f2d0c0c022d02e0d0c0c0220e86e00eb6e1c0c09e10e6b2fd740b2e00e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24:List (List Nat):=[[y1L,y6y,y3,y0,y1,y2],[y3,y4,y0,ya4,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24:LN true stop_T 6 stop_d_6_24:=lSF (nl:=654) (nx:=stop_x_5) (dH stop_P 4 6 [0x4e00ea]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24)))))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa (LNa (LNa stop_l_6_0 (LNa stop_l_6_1 stop_l_6_2)) (LNa stop_l_6_3 (LNa stop_l_6_4 stop_l_6_5))) (LNa (LNa stop_l_6_6 (LNa stop_l_6_7 stop_l_6_8)) (LNa stop_l_6_9 (LNa stop_l_6_10 stop_l_6_11)))) (LNa (LNa (LNa stop_l_6_12 (LNa stop_l_6_13 stop_l_6_14)) (LNa stop_l_6_15 (LNa stop_l_6_16 stop_l_6_17))) (LNa (LNa stop_l_6_18 (LNa stop_l_6_19 stop_l_6_20)) (LNa (LNa stop_l_6_21 stop_l_6_22) (LNa stop_l_6_23 stop_l_6_24)))))
def stop_x_6:=t16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6:1154=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[y8,yK,y5,y4,y0,y1,y2],[y8,yK,y4,y0,y6,yk,y2],[y8,yK,y4,y6,y1,y2,y7],[yK,y3,y4,y6,y1,y2,y7],[yK,y3,y4,y0,y2o,y1,y2],[y5,y3,y4,y0,y1,y2,y1N],[y1q,y3,y4,y0,y6,y1,y1N],[yc,y3,y4,y0,y6,y1,y1N],[yV,y3,y4,y0,y6,y1,y2],[yo,y3,y4,y0,y6,y1,y2],[ya,y3,y0,y6,y1,y2,y1N],[y3,y0,y6,y1,y2,y1N,y9],[y3,y0,y6,y1,y1N,y9],[y3,y4,y0,y2o,y1,y2,y1N],[y3,y4,y0,y2o,y1,y2],[y1f,y3,y4,y0,y6,y1,y2],[y3o,y5,y3,y4,y0,y1,y2],[y6z,y4,y0,y6,y1,y2],[yK,y5,y3,ye,y0,y1,y2],[yK,y5,y3,y4,yr,y1,y2],[yl,yK,y5,y3,y4,y1,y2],[yc,yK,y5,y4,y0,y1,y2],[ya,yK,y5,y3,y0,y1,y2],[yK,y5,y3,y0,y1,y2,y9],[yK,y5,y3,y4,y1,y2,y7],[yh,yK,y5,y3,y4,y1,y2],[yK,y3,y4,y1U,y6,y1,y2],[yK,y3,y4,yu,y6,y1,y2],[yK,y3,y0,y6,y1,y2,yy],[ya,yK,y3,y6,y1,y2,y7],[yK,y3,y6,y1,y2,y9,y7],[yK,y3,y6,y1,y9,y7],[y3G,y3,y4,y0,y6,y1,y2],[yK,y3,y4,y0,yg,y1,y2],[y8,y3,y4,y6,y1,y2,y7],[y3G,yK,y3,y4,y6,y1,y2],[y3G,y3,y4,y6,y1,y2,y7],[yJ,yK,y3,y6,y1,y2,y7],[yK,y3,y4,yg,y1,y2,y7],[yh,y8,y3,y4,y6,y1,y2],[y3,ya5,y4,y0,y6,y1,y2],[y5,ye,y0,yn,y1,y2],[yz,y5,y4,y0,yn,y1,y2],[yX,y5,y4,y0,yn,y1,y2],[yl,y5,y4,y0,yn,y1,y2],[y4m,y5,y4,y0,y1,y2],[yT,y5,y4,y0,yn,y1,y2],[y5,y4,y0,yn,y1,y2,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1044 94 [0x3e06e23e20e06e2060e03e10e16e10e530e26610e110ee10e010b31e00e4101e00e410b31e00e46060e06e2060ea660e060066f3ff3f2e3d22e1d70e0b6e10f0,0x90e0300d30e0fd19b0f2f00b900be0e3b6e10e2b3e00e06e00e9b3b30e16e11106f096e20e4107110e16d26e0bd0133131130e260e77e00110e16bdbd06d4ef2,0x1e001e40ebfd19ce00fae00c90c91e30ef30fd19de10f4300c40c41b8e611b3e5fd19df2ffd19de110b8b80e1b3ef601b8e0fd19df66fd19de5100b8e80e722,0xfd19e0f6600fd19ee10e3f3fe2c800d0006060e26d266f5266060e2fd19ee2faefd19efd19ef37fd19ee6f43fd19ee060fd1a00fd1a00d00e26d0d0c8c8f3ff3,0xf60f3f0d0c80e21771e406e11e030e36f18660e36e3f186060e06330e06e10e060e41e40fd1a1e0113e010e11edb3b31ef000fd1a1e01e16e3b96bebefd1a26f,0x1e6f15f15df62e3fd04e6e0f1e66f1e6f1e6fd1a5fd1a2fd1a22e6f85206e20e360e5fd0b83e0600fd0b7e06fd1a6fd1a7deb12e5f382e3fd0b762e4b700d300,0x660e13e06e2060e03e10e0f090e06e30e3b0e0b9c7fd1a2e10e0fd057e00e0b900b0e10e1fd057fd0570fd1a700b00e0b0b000b0002e3b900b5e10e0f2f0e0b7,0x20be02e40e1b5b50e0f440e2fd04e2e1f0cb6b60e12e60f390b6b60e2fd1a90f440e5330020e52e1f2520e22e102e20e16e00ef1110101e20e01010e5110e011,0x1e501e10e0101e00e71e000b307710e27b3e00e7fd1aae00e0b8e01e10e0b3f0db3e2fd1aa171e071b3e4f45fd1aaf44fd1aae110b8e30e11b8e4fd1aaf67f,0xd1aae11b3e0100b8b8fd05ee0110e21e10e3bdbd6101331e60e310b31e00e26060e06e2060ed60e4f0cef110eb10b3110e0fd1ab10017e0110e1b30f450e71e2,0xb307e10e6b8e000fd05f0fd1acfd1ac0e5fd1ad0f670e1fd05ffd05f0ecfd097ec0e51e506f6800bdbd01e80b31e1f12e0cefd1aff69cef1efd1b0fd1b0c1e,0x1f46fd1b1f53fd1b1f06f86f06e2f12e0f06e7f54f06f1eb9f1ec1e1cef87cef6af1ee1f15f1ee2f6bf1ec1e100f12b1b1f06f06fd1b3e0b1e0f4cf88b133fd1,0xb40b1fd4e8f6cb1b10fafceb1fd04dfd04d0b1baba00b1e1f6db1f4cceb1b16f47b1f4cfd1b5f4cfd4ed0b1b10fd1b6f06f060b1f120e1bd003e00fd1b4fd4ee,0xe1f69fd1b60050bae000fd1b60fd4ef0e6fd1b70e1b1b1f12b1e0f06b1e1c9c9b1b13e0b1fd1b4fb00f6eb10ceb1e050f40fd1b800b1e0fd0b7ceb1b1fd0b7f,0x38fd0b7f26fd0b7f6ffd0b7e0fd1bae1fd1bbfd1baf40ef330f2100fd1bcf06f060b1f120e3f70033fd1b400f46fd1bc00f89050e9fd1bd00fd1b1fd1b15e005,0xe2b2e1fd1bfe0fd1b1f06b1fd1bfe022f8af8bb10b10fd0c3fd1c0fd0c3e0fd4f8fd4f9fd0c3e25ba3fd1b4353f215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[yC,y5,y4,y0,yn,y1,y2],[yU,y5,y4,y0,yn,y1,y2],[ya,y5,y0,yn,y1,y2],[y5,y0,yn,y1,y2,y9],[y5,y4,y1a,y0,yn,y1,y2],[y5,y4,y0,yn,y1,y2,y7],[yh,y5,y4,y0,yn,y1,y2],[yB,y5,y4,y0,yn,y1,y2],[yM,y5,y4,y0,y1,y2],[y3,y0,yn,y6,y1,y2,yy],[ya,y3,y0,y1g,y1,y2],[yM,ya,y3,y0,y6,y1,y2],[y3,y0,yn,y6,y1,y9,y7],[yB,y3,y0,yn,y6,y1,y9],[y3,yF,y0,yn,y6,y1,y2],[y3,y0,y1g,y1,y2,y9],[yM,y3,y0,y6,y1,y2,y9],[y3,y0,y5L,y6,y1,y2],[y2T,y3,y4,y0,y6,y1,y2],[y3,y4,y1a,y0,y1g,y1,y2],[yV,y4,y0,yn,y6,y1,y2],[y3,y4,y0,y1g,y1,y2,y7],[yM,y3,y4,y0,y6,y1,y7],[y3,y4,y0,yn,yg,y1,y2],[y3,y4,y0,y5J,y6,y1,y2],[yh,y3,y4,y0,y1g,y1,y2],[y1x,y4,y0,yn,y6,y1,y2],[y3,y4,y0,yu,y6,y1,y2],[y3,y4,y25,y0,yn,y6,y2],[yB,y3,y4,y0,y1g,y1,y2],[yM,yB,y3,y4,y0,y6,y1],[yX,y3,y4,y0,y1g,y1,y2],[y3,y4,y0,ya6,y1g,y1,y2],[y3,y4,y0,y1g,y1,y2,ya7],[ya8,y3,y4,y0,y1g,y1,y2],[ya9,y3,y4,y0,y1g,y1,y2],[y5K,yM,y3,y0,y6,y1,y2],[y8,y3,y11,y0,y6,yk,y2],[y3,y11,y0,y6,yk,y2],[y8,y3,y11,y0,yt,y6,y2],[y3,y11,y0,yt,y6,y2],[y3,y11,y0,y6,y1,y2,yq],[yo,y3,y11,y0,y6,y1,y2],[y8,y5,y3,y11,y0,y1,y2],[y8,y5,y11,y0,y1,y2],[y2O,y8,y3,y0,y6,y1,y2],[y8,y3,y11,y6,y1,y2,y7],[yh,y8,y3,y11,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1375 33 [0xb1fd4fafd1c1f06f06fd1c1e0b100b1fd4fbf22fd4fcfd1b433fd1b455f53fd1c1fd4fdf220550fd1c1fd4fefd1c1f22fd4fffd1c166f22fd1c2f22fb105e1,0xf06f060b1f120e0fb20e0fb30e03300fd503003e00fd1b4fd5040055005e20e9fd1c30e1fd505b1f06fd1c4b1f06e1f12b0b9b0b9b0e10f06f71f06e0b1f6d00,0xfd4efb1b0fd1bbfd1bbb0e10b2fd4feb20b9b0e20e1b0e7fb4b0e2ce00ceb5fd1b0fd1b0b5e10b2fd4ffb2e0f06e0fd5080b9b5e200f7200fd50af06fd50bf06,0xe1b5e7fd50cb5ecf06f12f12ceb1b15fd50d5bae2f06b1b1f120e8fd50e033fd1b40e6fd1c500f87fd1c6f470babaf8a0fd50f0fb50050fd5110e1fd1c60f720,0xb10f1200f060f0600f0cb6b60e4b6e10f730e0300d30b6e100b10b100b1f1200b1f060e2fd513b1330e0ceb1b10bae20e2f25b10e3c6c60055fd51450f06e00,0xb1f120e23300fd515003e00fd1b4fd51600f6afd1c7babaf8b0e2fd1c70fd50a0e6fd1c80e1fb6fb10fd503fd518ba0f48e1fd519f4800fd5150d303e6f48f48,0xf6bf48e0fd4ed00f6f3e10fd4f8fd4f9fb10fd505f48e2fb4f48e3fd50cf48e03e100f7300fb603e20e4fd1caf71fd1cafd1ca00fd1cafd1ca1e10fd1cafd51a,0xfd1cae210fd1cb10070e0fd51b007700fd1ccd4001b0e1b1f81f81b1c9c9fcfe4fd51afcfe00e1b0ebb10b10b0e10e1b0e10c0fd175e0b0e001100d4d410e5fd,0x1cee110b0e1fd070fd070fd1cf0fd51b0e2fd1cefb4fd1cefd1ce00fd1cefd1ce00b0b00e4fd1d0f72fd1d0fd1d00e1f0db30b300b3e100fd1d0fd51cfd1d0e2,0x10b8b80b3fd51db3e20e3b30fd00bfd00b10e810e4fd1d1fd50afd1d1fd1d10e2fd1d1fd51efd1d1e210b8b80b3f5000770e5fd1d3fd50bfd1d3fd1d31e00f14,0x10fd00bfd00b110e3fd1d3fd51ffd1d3e21e10e5b5ef00f35e00b5e100fd51c00fd51efcffd51ffcfe1b5e10f10e1fcfe00b5e4f81e00e5fd1d4e110b5e10110,0x770e1fd1d4fd50cfd1d4fd1d40e3b5b50fd0700e1b5ef00b3b30b3b30b30b30b5e100fd51d00f50ecb5e10fd1d5e00b5e01e50171e10e060bd01e10e6fd1d6f,0xd50efd1d6fd1d6110eab1b1fcfb1b1f810e5c9c96033fd1d70e8fd1d8fb5fd1d8fd1d80e8b6b60e8fd1d90fd51c00b10f8100fd1d90fcffd0680b6b60e360d70,0x50d7b6e10e27b3b30e410e0fd1daf73fd1dafd1da0e5fd1dafd1dab6b60e230e4c0fb5c0e1cb0cb00fd1db0ca0e26da00c0fd520c0fd1ac0db0e9fd1defd513,0xfd1defd1de1e1071e10e6bdbd61e10e6b1f8100b1fcf0e060b10b1030e8b10b10e6fd1dffd1df0e66fd5210e8f31efe0110e2fd1e0fd516fd1e0fd1e01e50700,0x1e20e1fd1e0fd522fd1e0e20e43300fd52100fd1e1fcffcf0b1f810e0556003e00fd1d7fd5220e3fd1e10fd51e0e87e10e43e000fd1e2fb6fd1e2fd1e20e1bab,0xa0fd1e3fcffcf0b1f810e06e03e00fd1d7fd5230ea60e8fd1e40fcfb10f810e76633fd1d70060e05e4c0f10e05e0b10b106060e0fd1d73536e4fd1e5e0600b10,0x633fd1d76566fd1e5fd175e603300c9005fcffcf0b1f810e0fd5240e0c905e03e00fd1d7fd5250e960fd070e000fd1cf0f28e20e1fd1e6e170b5e4fd1e6fd51,0x9fd1e6fd1e60e1b5b50e0f16f160e06e1b070e66f57660e3b0e7fd1e7f74fd1e7e2b0e5b8f1600b0b06b8fd1e7fd1e7b0e10b8f51f51fd528f5160b80b0e10e1,0xb0e10fd1e7e00b0e01e20e0b0b006e10e56fd52966110e17e110e010776fd52a66fd1e9fd1e90e111001e07ee1010e07ed0fd1eaf8dfd1eafd1ea0e7fd1eb0f7,0x507071010e566fd072600b010e3fd1ecf500e16fd072fd07206fd52d66b0e00170e06fd52e660e26e3b9b90e1b0e00b0fd52a0e16e4060e1b0e40e86fd072e06,0xb9e00b0b00b0f57b0f74b0b0afd52900f8d0fd52e06cde1fd1ef60fd52f0cefd5306b0b0a02e0b9b900b9b9cde5fd531cdce0b00e0f8e0fd53300b0a00707d4e,0xe0b3e10e0fd1f0e000f56fd528f5607e000f750e070e2fd1f0fd531fd1f0fd1f00e2fd0960fd1f20e07e00e470fd1f2f8efd1f2fd1f20e1b30fa70ef1010fd,0x1f410017e00fd1f4fd533fd1f4fd1f400]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y8,y1y,y4,y0,y6,y1,y2],[y8,y3,y4,y0,yt,y6,y2],[y6A,y8,y5,y4,y0,y1,y2],[y2U,y3,y4,y0,y6,yk,y2],[y3,y4,y0,y6,yk,y2,yq],[yo,y3,y4,y0,y6,yk,y2],[y3,y4,y0,y2p,y6,yk,y2],[y8,y5,y4,y0,yk,y2],[y8,ya,y3,y0,y6,yk,y2],[y8,y3,y0,y6,yk,y2,y9],[y8,y3,y4,y6,yk,y2,y7],[yh,y8,y3,y4,y6,yk,y2],[y5,y4,y0,yk,y2],[ya,y3,y0,y6,yk,y2],[y3,y0,y6,yk,y2,y9],[y3,y4,y1a,y0,y6,yk,y2],[y3,y4,y0,y6,yk,y2,y7],[yh,y3,y4,y0,y6,yk,y2],[yB,y3,y4,y0,y6,yk,y2],[y3,y4,y0,yt,y6,y1,y2,yq],[yo,y3,y4,y0,yt,y6,y1,y2],[y8,y5,y4,y0,yt,y1,y2],[y8,y3,y4,yt,y6,y1,y2,y7],[y8,y3,y4,y0,y6,y1,y2,y2k],[y3,y4,y0,yt,y6,y2,yq],[yo,y3,y4,y0,yt,y6,y2],[y8,y5,y3,y4,y0,yt,y2],[y8,y5,y4,y0,yt,y2],[y8,ya,y3,y0,yt,y6,y2],[y8,y3,y0,yt,y6,y2,y9],[y8,y3,y4,yt,y6,y2,y7],[yh,y8,y3,y4,yt,y6,y2],[y8,y3,y4,y0,yt,y6,y2,y2k],[y5,y3,y4,y0,yt,y2],[yc,y3,y4,y0,yt,y6,y2],[ya,y3,y0,yt,y6,y2],[y3,y0,yt,y6,y2,y9],[y3,y4,y0,yt,y6,y2,y7],[y3,y4,yt,y6,y2,y7],[yh,y3,y4,yt,y6,y2],[y8,y1x,y4,y0,y6,y1,y2],[y8,y3,y4,y1U,y6,y1,y2],[y8,y3,y4,y0,y5M,y6,y2],[y2U,y3,y4,y0,y6,y1,yq],[y2U,y8,y5,y4,y0,y1,y2],[yo,y3,y4,y0,y6,y1,yq],[y8,y5,y4,y0,y1,y2,yq],[y8,y3,y4,y6,y1,yq,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1292 58 [0x1e00e26e110e366110e51771e00e01306e10e56fd07ae600306e2fd1f5cdcd0b9b900303fd5340e16e2003e00e06e10e7b8f51f5101f160e06e1d6fd5350e2,0x6f58660e4fd1f6fd537fd1f6fd1f60e8b80f5110f160e566f2c600c6e20e1fb700b8f51f5101f160e16f2cf2c06f596b670e06fb8660e8fd1f7fd53bfd1f7fd1,0xf70e2b80f5110f160e3310e4f2cf2c6133f0e0e060f0e0f2ce26fd53c6cfcff57cff74cfe303e0fd53430f580fd5370fb80fd53b6cffb9cfe060f3a0fd53ffd5,0x403e102e0cfe2fd541cfe3fbacfe03e100fbb0f5a003e00f51fd1f9110e0fd1fae01e00e1f16f160e4fd1fafd541fd1fafd1fa0b00e4fd1fbe00b570e3b8f51f,0x510f51fbc0e2fd1fbfbafd1fbfd1fb00f8f0e2f160e2fd1fc0b670e530fd1fcfbbfd1fcfd1fc0e1fd1fd0f8f0ef30fd1fe1e00e0fd1fef5afd1fefd1fe00cfcf,0xfd547cfe0fd53cfd548f2cfd5493e1f76fd54bfd54cfd54dcfe2f91cfe3fd54fcfe03e1fd550fd551fd552fd5533e1100b01f16f161fd1fae01b0e01f51fd554,0xf51e010e0b0b0fd1faf91fd1fae2b0e510101010e2b0e10fd1fae00b0e00e1b5b5fd1fbfd54ffd1fbe2b5e9b80b80b5e100f3b00fd556b8fd557b8b8f51f51b5,0xe10fd1fbe40b5e4f16e010e1fd1fffd550fd1fffd1ff1e0f5111f161e00e2f2cf2c6133fd0f910e5fd1fcfd551fd1fcfd1fc00fb70e1300b80f3b0010f1600b8,0xf51fd1fcfd1fcb6b610e260fd55800f2c0f2cb6e11e00e11f161e0f511e10101010e3fd1fefd552fd1fefd1fe11001010e8b8f51f5101f160e0f2cf2c6003e0,0xfd06efd559110fd200fd553fd200fd20000b80fd5560e3f9271f931f7700310031071fd55df0fc8c8331fd55ef0ff0faf2d3e203e2f92fd55eaf2dfbd44fd20,0x26f02f0233f02f2dfd204b9f2de4af2d3e1f02030fd5604e1fd5614003f020711b6b6f93b6fd560b8b81b61f7777303fd561b8e00e0fd205fd562fd205fd2050,0xe87071010e0fd5630e410fd56400310066f0f60e47e00110e0fd565fd535006f0ff0f06fd56660e16fd567660e46e4f2dfd52af2de10e0330e16e4060e13e060,0x60e96f0fe066f2dfd529f2de003e300fd5620fd56706f2dfd568f2de060fd56904fd56a4fd56b6f0202e0f2de2fbef2de3fd56df2de0f0203300f940f9500fbf,0xf02001fd206110e01b00fd207e00e1110e4fd207fbefd207fd207110e4b5b50fd208e00e37e00b8fd571b80e1fd208fd56dfd208fd20800fc00e1b8b81e207e0,0x1fd2090b60fd20ae00e0fd5630e630fd20af94fd20afd20a0e1b80fc00ef201771e0010fd20be00e2fd20bf95fd20bfd20b001171b6fd56477303fbfb8b83f0,0xff0f6f2dfd573f2de060044bce002e103e3f0f03e1bcbc0033fd5743f2de2fd575f2de3fd576f2de03e100f5b0f5c00bce000107710e010776e200706fd5746e,0x20e41ee7e11e5fd207fd575fd207e10e11e97ed10e01077fd208fd576fd208e10e17e51010e0b87f5d7e21011017ef6010e611fd209e117e0b81e507e21010e2,0x10e01e160f9600f0f0f0f1e007e3fd20af5bfd20ae10e51e27e4f5d7e2fd209e17eefd20af97fd20ae11ef507e6fd20bf5cfd20be10e11e77ef001010e46e30e,0x2660eb106e17e00e56fd57c660e91771e00e1131e106e10e56fd57d66110e86e10fd57e0e06f98660e3d306e2fd20ccdcd0b9b900fd57c003e00f02fd57d006e,0x200d6f58d60e0f98006e30e5f990e46fc16e00106f9a660e22e2fa4f8dfa4e10e1c6fd537c60f92fd56200f9800f9a0e02e70e2fa40cdb90b90e0fc20e2300f2,0x5003f020e5fd20e0e0f93fd5630e2fd20efc2fd20efd20e00b30fa70e5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y5,y3,y4,y0,y1,y2,yq],[y5,y4,y0,y1,y2,yq],[y1q,y3,y4,y0,y6,y1,yq],[yc,y3,y4,y0,y6,y1,yq],[ya,y3,y0,y6,y1,y2,yq],[y3,y0,y6,y1,y2,yq,y9],[y3,y0,y6,y1,y2,yq,y5N],[y3,y4,yv,y0,y6,y1,y2,yq],[y3,y4,y0,y6,y1,yq,y7],[yB,y3,y4,y0,y6,y1,yq],[yG,y3,y4,y0,y6,y1,y2,yq],[y5O,y3,y4,y0,y6,y1,y2,yq],[y8,yV,y4,y0,y6,y1,y2],[y8,y3,y4,yu,y6,y1,y2],[y8,y3,y4,y0,y1o,y1,y2],[y8,y3,y4,y0,y6,y1V,y2],[yo,y3,y4,y0,y2p,y6,y1],[yo,y8,y5,y4,y0,y1,y2],[yo,yV,y4,y0,y6,y1,y2],[yo,y3,y3c,y0,y6,y1,y2],[yo,y3,y4,yu,y6,y1,y2],[yo,y3,y4,y0,y1o,y1,y2],[y3,y4,y0,y1o,y1,y2],[yo,y3,y4,y0,y6,y10,y2],[yo,y3,y4,y0,y6,y1V,y1,y2],[yo,y3,y4,y0,y6,y1V,y2],[yo,y5,y3,y4,y0,y1,y2],[yo,y5,y4,y0,y1,y2],[yo,ya,y3,y0,y6,y1,y2],[yo,y3,y0,y6,y1,y2,y9],[yo,y3,y4,yv,y0,y6,y1,y2],[yo,yG,y3,y4,y0,y6,y1,y2],[y8,y5,y4,y0,y2p,y1,y2],[y8,y3,y4,y2p,y6,y1,y7],[y8,y6z,y4,y0,y6,y1,y2],[y8,y1W,y4,y0,y1,y2],[y8,y5,y3,ye,y0,y1,y2],[y8,y5,y3,y4,yr,y1,y2],[y8,yl,y5,y3,y4,y0,y1,y2],[y8,yl,y5,y3,y4,y1,y2],[y8,y5,y1q,y4,y0,y1,y2],[yc,y8,y5,y4,y0,y1,y2],[y8,ya,y5,y3,y0,y1,y2],[y8,y5,y3,y0,y1,y2,y9],[y8,y5,y3,y4,y1,y2,y7],[yh,y8,y5,y3,y4,y1,y2],[y8,yz,y5,y4,y0,y1,y2],[y8,y5,ye,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1259 37 [0x2e8020e22020e0f9b0e0f780e0f180030e6be0beb90b90e53bc0e02fa4f79fa4e0200f7a2c6c6fd5880f7b22fd58a2e0d722d7fa4e2fd58bfa4e3f9cfa4e2fd5,0x8dfa4e0fd58e0c60e0f5e00fd5900030030c6fd591c60c6c6fd592c6c60d3f9a0e4660e16f9b6e00ea6e20106f786e20e2f62f62fd1eb0fd5930e0fd1eb0f281,0x100fd20ffd58bfd20ffd20f0eafd20fe21b010e1fd210f9cfd210fd2100ecfd210e21b510e1f62e200110fd211fd58dfd211fd2110ecfd211e20fd21270e1fd,0x1ebf750f62f62fd58efd21371fd59400310f9e1310e0fd20ef5efd20efd20e00f990e170b30e1fd20efd20ef9e0e460f9f0e110e660e2fd214fd590fd214fd21,0x4007070e2310fd5917110f773fd5927110e010e4b6fb7b60e0f990e46f4a660eb10e86fa0660e7fd215fd52dfd215e10e06e2d0f59d00c8fd5660e0fc10e0fd5,0x990e26f4a660e71771e00e06e2131e10e66fd59a66110e9fd57e0e06fd5996e10e76bdbd06f4a66f61cdcd0b9b900fa0003e00f02fd59a0e06e2f61fd52ef61e,0x10e1b6fb8b60fd55efd5670e0f9a006e30e510e4b6fd59bb60e0f9906f7c660e4d4d40e16fd217fd21706fd59d66fcbfa1fcb0770e06f7d660e710e46f7e660e,0x5fd215fd59dfd215e10e06bd00d0fc3d00c8fc400fc106f7c660e16060e26d266fd081fd0816060e2fd215e2fd5a3fd215e7fd5a4fd215e060fd0810c80d00e2,0x6d0d0fd2190fd081600d0c80e0fd59b00fd21afa1fd21ae10e16fd21bfd21b06fc36b610e06fd5a5660e171fd21cc830b6b6fd5a60e17e00110e16fd21cfd21c,0x6fc46b6b60e06fd5a7660e36bdbd06d26e1bee00b9b90e13e00b6bc006e4060e26060e76fd081e26f7c6f61f7df61e00f7ef310b6fd5a5b6303fd5a6fd5a70f,0x9afc56f61fc6f61e0600fc76b6b6fd5ab02fd5ac22fc8f61e2fc9f61e3fcaf61e0fa20b60e3b6f4bb60fd1ecfd5b20e3c9e00fd21dfd5a300b0e001100d4d40e,0xfd21dfc9fd21dfd21d0e3c4e00fd21efd5a400b5e00170e17e00b9b90fd21efcafd21efd21e0e3d1d10d471fd5b3fd026c831fa2fd220033171fa5c831f4b2e,0x20e0fc50f0efd53bf0e0e22e70e0fd2210cdb90b90e3300f250e0fd5b40e033f020eafd222fd5b4fd222fd22200b30fa70e91b3b30110e0fd1a1fd1a1fd22300,0x1330110e660e46e11b3e0113e410e111b3e01e60baecb3b31eb6e5bee06cdfd5b56566f15c1c16dffd57362e3b96e0b96b966f1ee16f1e6f1e62e0fd5b6cdcd2,0xeb03006e206060e130e06060e8fd5b700fd224b1de44006b9cd3fd5b8fd0850065e0b26506e6006553b1065e12e65e0656562e7f1822d32e1003e00e0f9b0e06,0xe8fd225cdcd0b9b90e0fd57c0e0fd5b903e20e5d300b70e16e2060e1fa00e03e306e2fd226f08f080c5c50e13e003fd5740e0f780e06e30e4cdf280c9c9b1e00,0xe1b0e00b0fd5750e1c7cde30e0fd08dfd08d0b20e0b0e40e2b00e02e30e0b5e00b5fd5760e3bee00cdfd5ba2e50b5e40e12020e0fd5bb0e2b902e5b6f5b0e532,0xe60fd5bc2020b6e10e430e0f3d0fd5bb0e6220030e52e5c6f5c002e20202020e466bd06e3b16f80fd53cf8062e3b1cdcd6b9b96b1f38b133f02062fd5bd2e0fd,0x5be2e00fd5bf0660b1b12e3f606f6066fd229e0cdfd5c0f1ee06c1fb9c1fd547c1c1afd56862f792fc62b9e06fd5c1fd5c26cefd5c36c1c1a62e0cdfd5c4cde9,0xfd5c5cdcec1c1aafd5c6fd5c7afd5c822c1a2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y8,y5,y4,y0,yr,y1,y2],[y8,y5,y4,yr,y1,y2],[y8,yl,y5,y4,y0,y1,y2],[y8,yl,y5,y4,y1,y2],[y8,y16,y5,y4,y0,y1,y2],[y8,y1p,y5,y4,y0,y1,y2],[y8,yT,y5,y4,y0,y1,y2],[y8,y5,y4,y0,y1,y2,yi],[yC,y8,y5,y4,y0,y1,y2],[y8,yU,y5,y4,y0,y1,y2],[y8,ya,y5,y0,y1,y2],[y8,y5,y0,y1,y2,y9],[y8,y5,y4,yv,y0,y1,y2],[y8,yS,y5,y4,y0,y1,y2],[y8,y5,y4,y1a,y0,y1,y2],[y8,y5,y4,y0,y1,y2,y7],[y8,y5,y4,y1,y2,y7],[yh,y8,y5,y4,y0,y1,y2],[yh,y8,y5,y4,y1,y2],[y8,yB,y5,y4,y0,y1,y2],[y8,y5,y4,y0,y2q,y1,y2],[yG,y8,y5,y4,y0,y1,y2],[y8,y3I,y3,y4,y6,y1,y2],[y8,y3,y4,y2d,y6,y1,y2],[y8,y3,y0,y6,y1,y2,yy],[y8,ya,y3,y6,y1,y2,y7],[yh,y8,ya,y3,y6,y1,y2],[y8,y3,y0,y23,y6,y1,y2],[y3,y0,y23,y6,y1,y2],[y8,y3,y0,y6,y1,y9,y7],[y8,y3,y6,y1,y2,y9,y7],[y8,y3,y6,y1,y9,y7],[yh,y8,y3,y6,y1,y2,y9],[y8,yB,y3,y0,y6,y1,y9],[y8,y3,yF,y0,y6,y1,y2],[y8,y3,y4,y0,y6,y1,y2,y2l],[y8,y3,y4,yv,y6,y1,y2,y7],[yh,y8,y3,y4,y6,y1,y7],[y8,y3,y4,y0,yg,y1,y2],[y8,yV,y4,y6,y1,y2,y7],[y8,y2c,y4,y6,y1,y2,y7],[y8,yJ,y3,y6,y1,y2,y7],[y8,y3,y4,yg,y1,y2,y7],[yG,y8,y3,y4,y6,y1,y2,y7],[y8,y3,y4,y6,y1C,y1,y2,y7],[yh,y2T,y3,y4,y6,y1,y2],[y8,y2T,y3,y4,y6,y1,y2],[y1L,yh,y8,y3,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1730 79 [0x5c9c90e5300bd0fd22afd548fd22a0e0fd5c1fd22b60fd5bf050fd5c9b1b150fd22be10fd5cab90b900cd0cd0e1fd5cb0f320e2f02030e36fd22cfd22c6fd5b,0xf6fd22bfd52ffd22be00030030f32f3af32fbdfd5690e165fd5c255fd22b5f38fd5c9656502e05fd22be1fd5ccfd22be3fd5cdfd22be0fd5ce0f320e0fd5cf0f,0xd5d000f32fd5d1f32fd5d2b1f88b1b105ceb155fd53ff26fd549f264f7afc740b1b1b9b1e0cdb966b1b13e0b1f02fd5d30fd5d4b10ceb1b150fd5c960e0b1b1f,0xd22de1b1fd5d5ceb1b1dede44fd5d642fd5d7fd5d8fd5d92e2fd22dfd530fd22de06defd540de4fd56a62e05fd5c9f855fd22de0fd5dafd22db1defd5dbde4fd,0x5dc4fd5ddfd5de4fd5df225fd5c355fd22d65656fd5e02e0fd5e1b1fd22de2fd5e2fd22de02de42e1fd0bb06fd0bb6e33e262e3cde06b1b9660fd5e306b1fd5e,0x46302e5336fd22efd204223f022e2fd5e5f02fd5e60fd22fe2afd2303e3f02fd588fd5abf023b1cdcdb1b100b1660fd5e7f020afd2305563e0fd230fd204afd2,0x30f023fd5e840e0fd5e900fd5ea006fd01bfd01b0e3fd1bdf76fd1bd0e0f7b0e06e0cde00b1b90e0fd5eb0e0fd5ec033f02006e20fd5e060e62e252fd1c0fd54,0xbfd1c02e2fd5ac2e0f6302bd2e8fd231fd5ed2e0cd2cdb12b92fd5ee2fd5ef2e002fd5cfb12fd5df223f0236e2d76e0d70066cde06b1b9660fd5f006b1fd5f16,0x33f0262e3f226fd1c2fd54cfd1c2662fd58a2e7fd232fd5f22e4fd5f322bd002fd021fd0210e3fd1c3fd54dfd1c30e2fc802e0cde00b1b90e0fd5f40e0fd5f50,0x3e00f02fd5f6002e20fd5e10060e4fd5f700cdf28e00fd08de1b10b0b00b0fd541b0f91b0b0fd204fbe00fd58b0fc90b1cdfd5f8cde2b9b1b0b0cde0fd5f9cd,0xe0b10fd5ca0b1fd5d5fd204b0b0fd2040fd5edfd5f20b10b0e00e0fd5fa0fd5fb00b0fd204002c40c420b5b50b5fbab5fd54fb5b5afd56d00f9c0fca00cde1fd,0x5fc20fd5cd0cefd5e22b5b5a02e1cde1fd5fdce0b50e0fd5fefd5fffd6000fd6010fd602cdfd603cde10b5a0cde2b9b9b1fd026ceb13e6f02fd58efa2ceb1b1f,0xd6046b1fd5cbb13f02f02b1e2fd233fd233b1ceb1e100fd605b100330fd606b13f02f02003e2fd02bfd02b0e23e00e1fd6070600cde00b1b90e030e1afd23404,0x43fd234e10e33002e3fd513200fd1c5fd550fd1c50e02e6b1b1cdb1b1b90e4f25033f020e3c4c40e2b6fd551b60e0f5e0e2300d30fd5c6f3d200fd5d6fd5ee06,0xf4a00fd6080fd609f3de30fd5faf3d0fd5fe00b10b900cd0cdfd6060b60e2fd60a0e0f020030e02e1f3df8ef3de00b6fbbb6fd560f9400fc200fd5b40030032,0xf3dfd5c7f3de02b6b6fd5e802fd5ef22fd5f72fd60b0fd5cf0fd60cfd60dfd60efd60ff3de4fd5fffd600f3de6fd6100b6fd611b6fd612b60b60f25fd60a00fd,0x50e60b100b1b900b1cd0e0b1030e0b10e3c6fd552c60e0ceb1b100b1e0fd235e10fd5fb00b10b10e1fd60a0e0fd613fd61420fd615b1fd5df0b1fd235e0fd616,0xfd235b10b100fd60af0c02e1fd235fd533fd235e00c6f5ac64f950e12fd235fd5c8fd235e02c6c6402e0b1c6c6fd235e0fd601fd235e00c640e1300d302e200f,0xd1c8fd553fd1c80e0fd5900e02e2cde00b1b900f0c003e004fd617442e300fd2360fd6020e32e20e1fd61800fd619003e00e02e50e0cd0cdb10b90e3fd61a00f,0xd61b0e13e20e04fd61cfd61d440fd61e6fd61f46b1cdcdb1b100b100334fa5a43e34fd591f4ba4fd5d144344a4e0fd6114e10e56e1110e66fd5b9660ef70f4ef,0x4efd23700fd1cbfd554fd1cb017700fd5930e0770fd238fd23800770e2fd237fd5f9fd237fd2370f560e1fd6200e0fd096010fa70e0fd2390e01770e470010fa,0x7fa700fd239fd5fafd239fd2390e4b00e410e011001e00fd23a0e0110010fd6200e0fd23afd5fbfd23afd23a0e2b3b30fd23be000f82fbcf820b8fd5710e6fd2,0x3bfd5fcfd23bfd23b0e1fd6210e5b3b3f14f14fd23bfd5bafd23be1b80f82f820e1b3b30b3b30b30b30b30b30e0fd622f50ef10b8fd23be40f82b80e3c4c4fa8,0xb8f3bb8e60b3fd6220e3b30e1fa8fd5fefa8fa800b30b30b30b300b3e1fa7fa70e1b30b9b90e1fa80e0770070e4fa7f50f500e070fa8fd5fffa8fa80e6fa8e,0xe0d1b800fd0960e2b3b30fa8e207d1f8fd1b8fc0b8f5d0fa7e2fd621fa7070e0b4fa8fd5bbfa8fd600fa8e2b80d1d1fa7e10fd6230e0fd624b8fa8e5fd625f,0xa8e1b8e200d1fd096e1b3fa70e3f0d0e2fd23e0e017e00e0b3f500fd23efd601fd23efd23e010e6fd146fd146fd23f00b8fd556b8e60b3f500e1f0d0e0110e1f,0xd23ffd602fd23ffd23f0e21fd6260e0fa9fa9fd240001fd5571e10e6fd240fd603fd240fd2401e00b9b901e00e071b61fd59477303fd605fd241b3b3071b61f9,0xe3fd606b3110e11fa70e4fd2420e0110e0fd242fd60afd242fd2420e7fd243caca0cbcb0e06e2dbfd558db0fd1acf960e0f9f0e0da0e26f4a660e260eafd244f,0xd60bfd244fd24400fd2450fd6230ef30fd246fd6270e1fd2470fd6240e350fd2460e4fd2480e07e00e4700b30fa7fa700fd248fd610fd248fd2480e4fcb0e4da,0xe0fd1acf970e5da0c0fd60bc0e100fd2430fd6250e1f0cf0c00fd628013fd611b8e17fd612b8110e8fd249fd249110e0fd249fd613fd249fd2490ef10fd249f,0xd614fd249fd249001e00fd62910fd6200e2110fd62a0e0fd24a0e0110e0fd24afd616fd24afd24a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y8,y3,y4,y25,y0,y6,y2],[y3,y4,y0,y6,y1,y5S,y2],[y5T,y3,y4,y0,y6,y1,y2],[y2F,y8,y4,y0,y6,y1,y2],[y8,y3,y4,y6,y1,y3J,y2],[y3K,y8,y3,y4,y6,y1,y2],[y8,y2h,y3,y4,y0,y6,y1,y2],[y2h,y3,y4,y0,y6,y1,y2],[y5U,y3,y4,y0,y6,y1,y2],[y3,y1W,yaa,y0,y1,y2],[y3,yab,y1W,y4,y0,y1,y2],[yac,y3,y1W,y4,y0,y1,y2],[ya,y3,y1W,y0,y1,y2],[y3,y1W,y0,y1,y2,y9],[y3,y1W,y4,y0,y1,y2,y7],[yB,y3,y1W,y4,y0,y1,y2],[ya,y3,y0,y6,y2G,y2],[y3,y0,y6,y2G,y2,y9],[y3,y4,y0,y6,y2G,y2,y7],[yB,y3,y4,y0,y6,y2G,y2],[ya,y3,y3l,y0,y6,y2],[y3,y3l,y0,y6,y2,y9],[y3,y3l,y4,y0,y6,y2,y7],[ya,y3,y0,y6,y1,y2,y3P],[y3,y0,y6,y1,y2,y3P,y9],[y3,y0,y6,y1,y3P,y9],[y26,y3,y0,y6,y1,y2,yy],[y26,y3,y4,y0,yg,y1,y2],[yz,y5,y3,ye,y0,y1,y2],[y5,y3,ye,y0,yr,y1,y2],[yX,y5,y3,ye,y0,y1,y2],[yl,y5,y3,ye,y0,y1,y2],[y16,y5,y3,ye,y0,y1,y2],[y1p,y5,y3,ye,y0,y1,y2],[yT,y5,y3,ye,y0,y1,y2],[y5,y3,ye,y0,y1,y2,yi],[yC,y5,y3,ye,y0,y1,y2],[yU,y5,y3,ye,y0,y1,y2],[y5,ye,y0,y1,yp,y2],[yd,y5,ye,y0,y1,y2],[y5,y1q,y3,ye,y0,y1,y2],[y5,ye,y0,y1,y2,yw],[yc,y5,y3,ye,y0,y1,y2],[yc,y5,ye,y0,y1,y2],[y5,y3,yj,y0,y1,y2],[y13,y5,y3,y0,y1,y2],[y5,y3,ye,yv,y0,y1,y2],[yS,y5,y3,ye,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1496 73 [0xe117701e001300110e0fd18afd18afd24b0e6fd24bfd617fd24bfd24b0e4fd24cfd618fd24cfd24c0e41071e10e4bd6001031e00e71770110e06e21330110e2,0x6fd619660e31e10e06e2006e110ecfd24d0e01e00e010e0fd24dfd61afd24dfd24d0ef70fd24e0e0110e0fd24efd61bfd24efd24e0e111b81f0e10fd61c1e96b,0xdbd61f0ee10e033011f0efd24ffd61dfd24ffd24f1f0e11b81e0fd62811fd24f0e31770110e06e21330110e46fd61e660e36be66fd25066b3e61b8e0656551e0,0xb3e01b8e0656511b3e9fd62bb3e61b8e00e66e0b3e001e00e1331006e0060e46e5b3e061e000113316566f226e30fd251fd1bbf10f101e5fd252e41e3fd62c1e,0xb0e71e30e11e50fd1bbe801e0b5e7b3b310b5e710011b5e00f10e1b3e1fd1bb1e20b3e70b5e41e00e7b3110bae00f680050f400010b3001e30b3b30e41e30e2,0x556001b3b30110e113301e10e1b31f10f100010b30e31eefd62d1e4b0ed1e2fd2531e90fd253e001e10e0b5ef0010101e20b3e71b5e00fd254e40b5e41e10e61,0xb3001e30b3b301e20e0fd2550fd62e0050fd0a01e30e31b3b30110e055fd2560013301e10e110b30e31ee7e50e1b0ef401e507e40e1b5efc01010e0b3e707e7,0xe51e60b3001e30710e4fd2570fd62f0050fd0a2001e001e50e610e5c9fd258fd25801e20ef50fd259e40b5e60107711b5ef5010101e20b40071101101b5e00f,0xd259e40b5e81e00e2f4ee00fd25afd62c001fd62d1e0770e1d5d570e310e310e0fd25be00e1c4e006f6800dbfd62edb0fd1acfd62f0eb6e1fd6306fd25cfd631,0x656f15f15df662fd6322e0fd6332e0b16cee062cecec8c822b1b12e15e2ce65e1fd25d655fd5c1fd5c25e0f0665f6055fd6345fd6355fd636fd6375e1b95e1be,0x5fd63866df5f15525fd63956e1fd1b06fd25efd63a6566f15c1c16dffd63b62e3fd0b56e0cefd25ffd25ff696c8c822fd63cfd25efd25e2e05e2f065e0f60b1b,0x9b95e0beb96655f15c1c15dffd63d2fd63e525e4cefd63f5e1cefd5c35a5fd6405b1fd6415e0fd6426e1fd2606fd261fd2626ae32e346dfe0c166dffd643dfdf,0x224422c1df225e2f1ef1e55f605e2ae38e05e4df5ae06dffd64458445e088c16e1fd6456fd264fd6466fd6476ce6f15f15df62e1fd0bf6fd63ffd265fd26562e,0xf462c8c822fd648fd264fd2642e1552e25252e2fd6492e0fd266e12fd64a5e12fd64b255be55b92fd64c225522552e4fd2676f34fd64d6fd64e6ce6f15f15df,0x62e1f056e02f532c8c822fd64ff34f342e3f1ef1e22f60225bebe25b922fd650fd65122cefd65222f15c1c12dffd653662e052552e25252e2fd654fd6555e12f,0xd656fd65725f1df1dc85c85dffd6435f15e1fd269fd269c85c85f2bfd658f2bef00fd659f2bdffd65af15e6fd65bafd65ca8f1ef15e7fd65df15e0f606f6066f,0xd26bfd26bf176f15fd65ef15e5fd65ff15e0f1be06fd6346aaf15e1fd64462e0f17fd660f17e9fd661f17f15e2fd6622fd663a22f15e0fd664f156e4fd0ce6e1,0xc5665bebe6fd26dfd6656fd6666ce6f15f15df62f1e6f1e662e0fd667fd26dfd26d25f23f23252525252e2fd267fd267f64fd668f64e9fd669f64e2c1e12fd66,0xafd66b225f1ee0fd66c2c1e7c5c16e455f086fd66d6ce6f15f15c1e06e0c56e0c56c56c16c1e2662c1e0fd66ef08f082e0f606f6066fd26ffd26ff086fd66ffd,0x6706fc6fd6716c1e182c1c1c5e06fd6356fd6406c1c1882fd64922fd654f08fd672f08e9fd27028c1c188fd673fd6748e2fd271e0b1faafaafd63cfaae0fd636,0xfd637fd63cb1fd6414fa6fa64fd648fd64afd64ffd6554faafaafd675fd676faab1f1af86fd5b6fd5c4f1a4f1afd658fa6fd660fa6fd667fa6fd668fd66efd67,0x2fa6b1bebeb14e1fd677fd678fd679fd67a4fd67bfd67cfd67d4e2fd67efd67f4fd680fd6814fa64fa62f05e122f05f052fd682fd67bfd274fd683fd274fd684,0x8e2bebe2fd275fd2752fd6382fd6422fd276fd276882fd64b22fd6562f7ff542fd5c5f7f2f7ffd6592fd661f7f22fd6692fd27028fd276fd27688fd685fd6868,0xe2fd278fd278b1b165dffd6876dffd688dfc1dfdf5c1e0dffd689dfc1cec1c1fd65ac1e08e2b1b1fd27988c1dfe08e0c1e0df8e25566c1e1df6fd68afd27ae2d,0xffd27afd68bc1c1dfe08e0fd27bfd27b44dfc1c1ae0c1c1fd662c1844fd27ae08e0c1c188]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[y5,y3,ye,y1a,y0,y1,y2],[y5,y3,ye,y0,y1,y2,y7],[yh,y5,y3,ye,y0,y1,y2],[yB,y5,y3,ye,y0,y1,y2],[y5,y3,ye,y0,y2q,y1,y2],[yG,y5,y3,ye,y0,y1,y2],[yX,yz,y3,y4,y0,y1,y2],[y1D,yz,y5,y4,y0,y1,y2],[yz,y5,y3,y3g,y0,y1,y2],[yl,yz,y5,y3,y4,y1,y2],[yl,y5,y3,y4,y0,y1,y2],[yz,y5,y3,y4,y0,y1,yE],[y5,y3,y4,y0,y1,y2,yE],[y5,y3,y4,y0,y1,yE],[yad,y5,y3,y4,y0,y1,y2],[y1s,yz,y5,y3,y4,y0,y1],[y1s,y5,y3,y4,y0,y1],[yz,y5,y3,y4,y0,yr,y1,y2],[yz,y5,y3,y4,yr,y1,y2],[yz,y3,y4,y0,yr,y1,y2],[yz,yT,y3,y4,y0,y1,y2],[yU,yz,y3,y4,y0,y1,y2],[yz,y5,y4,y0,y1,yp,y2],[yd,yz,y5,y4,y0,y1,y2],[yz,y5,y4,y0,y1,y2,yw],[yc,yz,y5,y4,y0,y1,y2],[ya,yz,y5,y3,y0,y1,y2],[yz,y5,y3,y0,y1,y2,y9],[yz,y5,y3,y4,y0,y1,y2,y7],[yz,y5,y3,y4,y1,y2,y7],[yh,yz,y5,y3,y4,y1,y2],[yX,y5,y3,y4,yr,y1,y2],[yl,y3,y4,y0,yr,y1,y2],[y16,y5,y3,y4,y0,yr,y1,y2],[yC,y5,y3,y4,y0,yr,y1,y2],[y5,y4,y0,yr,y1,yp,y2],[yd,y5,y4,y0,yr,y1,y2],[y5,y4,y0,yr,y1,y2,yw],[yc,y5,y4,y0,yr,y1,y2],[ya,y5,y3,y0,yr,y1,y2],[y4o,y5,y3,y0,yr,y1,y2],[y5,y3,y0,yr,y1,y2,y9],[y5,y3,y4,yv,y0,yr,y1,y2],[y5,y3,y4,y0,y5P,yr,y1,y2],[y5,y3,y4,y0,y1,y2,y4p],[y2C,y5,y3,y4,y0,y1,y2],[yG,y5,y3,y4,y0,yr,y1,y2],[yX,y33,y5,y4,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1540 128 [0x2e0b162e3c162fd68c2cece8e4be88fd68d8b1b12e0cecec1c18e0ce2e0fd27cfd27cf13f1322fd64cfd6572fd68efd68f565fd690fd6912f872fd5c6fd5c7fd,0x65cfd663fd66afd67325fd692c16fd693fc65d8fd67efd67fd8e2fd685d8d8fd694fd695d8e288ce2ce2e08c18c1cee05566ce5c1c1ce6fd696b1fd27efd67bf,0xd27ee2228c1c18cefd697fd27ffd27fb1b12e0ce2cefd5c8aafd66bfd674aafd680ae0fd686ae22e5c1c122fd698225bebe28fd6998fd6978e0c1c128fd69a88,0x2e0822f6a28e1fd6818e0fd2802e1a2e1462e0c12e1c1c12fd69b2c1e0244252be88fd69c8e1ae32c1c12e085fd69d586fd69e6c1e186fd69f8e2ae3c1fd281f,0xd2814422c1ae02c1fd664c18448e2c12c1e00630e76e20660e060e56636e1b1b164fd6a0442e3b1fd6a1b1e0fd2826b1fd6a2b14e22fd6a32e0fd6a42e0b1e06,0x2b1b12e5fd6a12b1b96b1b14e22fd6a52e0fd6a62e2b1e062b1b14422b1b12e15635e52e3fd6a22e7562e1006553355bd55b95e0be556553e05bcbc0f40ef806,0xe1fd6a366b1fd6a5b1e0fcd6b1b14e12b76e2b1e062b1b14422b1b12ebfd6a722d22e1fd4e829e022fd6a822fd6a92e1362fd6aa2fcdfd6abfcdfcd2fd6acb12,0xfcde12be52b922fd6adb1220502fd2844223bc36e0f3ff3f6afd632ab1fcdfcdfd6ae6b16fd284fd28446fd6af2e0fd6a72aab1b1fd285f6c6fd5bdb16fd285f,0xd6b06fd6b1462fd6a82fd6b22b1fcde1fd6b3fcde3fd6b4fcde0b14e1fd6ad422fd28442e2fd6b522b1bebe65b96b1b133bc62fd6b62e3b1b14422b1b12e1fd6,0xb62ebfd6a422b1fd6a6b1e0fd2866b1b14e06e2006b1b14e102e2b7ef406fd04cfd04c68fd6338b1fd286fd28600b16fd287fd28744060e0faf0fd5be060fd6b,0x76fd6b80b1fd286e1fd6b9fd286e1b10b10c0fd2885fd6bafd6ae0fd04dab10b156b165b2b1a0066fd6bb6e05fd6bc6e4b15e0622552e1b10b1e20fd6bdb1e10,0xfd5bf0e240e966d26e4060ed60e62e2f1f0e1fd6be0e32e2022fd6a7220e02e20e7544f2bf2b44f1d556bcbc3633bc4f4cfd6bf049fd6b09e0fd6b79e000566,0xfd289fd2890044a4e29e06f4c9966bc3636e044642e34f17f1764f1b64e1336bcbc662fd6b12e0fd6b82e04e06e024422442e58f64f6425f23252338822fd6a8,0x2e0b722fd6c02e0002e2fd28afd6c12e1f4c2f4c2e3b766fd6aa6e0f1ff1f0fd6c26fd1b5fd1b562e28f08f086c5c56fd6c36338862fd6a92e0b76e0006e10fd,0x28bfd6c42e1b1e0b9b1b1beb1b1fd6c5fd6c6b1e3fd6c7b1b10b1fd6c8fd6c9b1e0b0b04e0fd6abfd6b3440fd6b9fd057fd057b200b100fd28cb1f6db1b144fd,0x6c1fd6c444fd6ca40022fd6cb2ae42fd6ac2e0b722bee02afd6cc2e0002e3afd6cdae122a2fd6ce22b1e1f0cd8f13fd6ad0fd6cf006fd6d0f472f4c6fd28dfd6,0xcaab1aa0022f0c2e0882e0b72fd6d12e8fd6d2fd6d39e1fd6d42a2fd6ce22fd28dfd6d52b1e0b72202e0b1e22e2fd6d62e04e102e3442e5fd6d72e003006e20e,0x160e7b10c9b1e203b1e100fd5c90e240e9fd28efd2885fd6d863654835fd28ffd2885fd6d96fd290fd290f05f345e00e05e4055f1d0055f2b0e7fd6da04bc003,0x30e13300f1c0e1fd22ae0055003fd291e3400fd6dbfd22afd634fd2926464e055fd292fd6dcfd292e3fd6ddf17fd6defd2926600403e004bc2fd6dffd6e02fd2,0x2afd6e15e00e05e2055f230055f640e5fd6e28030e0b70e0fd6e30e13300d70fd22a0e050e2c900bd00fd22a00fd635fd29360e0fd6c305500c50c50080f080e,0x18030e2550fd288fd2880fd2880fd6e400c9c9b20e0b1b10e1fd5ca0e0b000c900fd6dc0e140b00e25e10055b9005e00e05e20fd5cc0e0f0600fd29400fd6dd0,0xe180fd2950e2f35f3520e0aa550e1fd5cd0e0b500c400fd6de0e580b50e3fd288fd6e5fd288e2055fd6e6fd5cb3fd0260b18fd6e700fd5ce0fd28e4fd2960483,0x5e5fce5e00fd5cf0fd6df0e2300bd0e255b90055be004003006050e13300d705b900bebe0e24030e0fd071fd071fd639fd29722550e1fd5d00fd6e000fd6e3,0xe5fd298fd2980fd6e90fd6ea400fd6ebfd5d13fa5fd6e1488300306e0fd299fd1b0fd1b00fd299fd29900fd6d700fabfd6ecfab0c8fd29a0e460e06006e20e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[yX,y5,y3,y3t,y0,y1,y2],[yX,y5,y3,y4,y0,y4u,y2],[yX,y5,y3,y4,y0,y1E,y2],[y5,y3,y4,y0,y1E,y2],[y5,y3,y4,y0,y1,y2,y5V],[y5r,y5,y3,y4,y0,y1,y2],[yX,yl,y5,y3,y4,y0,y1,y2],[yX,yl,y5,y3,y4,y1,y2],[yX,yl,y3,y4,y0,y1,y2],[yX,y5,y4,y0,y1,yp,y2],[yd,yX,y5,y4,y0,y1,y2],[yX,y5,y4,y0,y1,y2,yw],[yc,yX,y5,y4,y0,y1,y2],[yX,ya,y5,y3,y0,y1,y2],[yX,y5,y3,y0,y1,y2,y9],[yX,y5,y3,y4,y1,y2,y7],[yh,yX,y5,y3,y4,y1,y2],[y1i,yl,y5,y3,y0,y1,y2],[yl,y5,y3,y4,y0,y12,y2],[yl,y5,y3,yY,y4,y0,y2],[y5,y3,yY,y4,y0,y2],[yl,y5,y3,y4,y0,y1,y2,yO],[y5,y3,y4,y0,y1,y2,yO],[y3d,y5,y3,y4,y0,y1,y2],[yl,y5,y3,y5W,y4,y0,y1,y2],[yl,yT,y5,y3,y4,y0,y1,y2],[yl,yT,y3,y4,y0,y1,y2],[yC,yl,y5,y3,y4,y0,y1,y2],[yl,yU,y3,y4,y0,y1,y2],[yl,y5,y4,y0,y1,yp,y2],[yd,yl,y5,y4,y0,y1,y2],[yl,y5,y1q,y3,y4,y0,y1,y2],[yl,y5,y4,y0,y1,y2,yw],[yc,yl,y5,y3,y4,y0,y1,y2],[yc,yl,y5,y4,y0,y1,y2],[ya,yl,y5,y3,y0,y1,y2],[yl,y5,y3,y0,y1,y2,y9],[yl,y5,y3,y4,y0,y1,y2,y7],[yB,yl,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y5Q,y1,y2],[y2i,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y2,y3B],[y16,y5,y4,y0,yp,y2],[yc,y16,y5,y4,y0,y1,y2],[ya,y16,y5,y3,y0,y1,y2],[y16,y5,y3,y0,y1,y2,y9],[y16,y5,y3,y4,y0,y1,y2,y7],[y5,y3,y4,y0,y3C,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1635 48 [0x6e0fd1b00fd0b5fd0b50e1fd29bfd6edfd29b08fd6ee80e06e40e160e66e0fd6ec66fd29cfd6edfd29ce10e0fabbc0e16e40e160e66e0fd29afd29a08fd6ee8,0x4fd29d0e0fabfab0e16e40e160e56f0ff0f68fd63b84fd29d60044bce002e1060e0fd4ee0f0f060bce100fd6ef0fd6f004fd29de1fd6f1fd29de3fd6f2fd29d,0xe04e20fd6f30fd6f400bce02e70e02e2fd6f52e0300ba0e3be0be50b90e5340e16d266fd6f666bee005b90e13e004bc006e30e060e3fd6babaa5de406fd0b5fd,0x25efabc8fd085ab1b10565b265fd6bc6e1ba6e1005e32e356562e10b1fd6bd0e9b10bdb1e50e040e4b104408f2bf2b05f1d0e13e004bc00fd29a0e1c8e2066c8,0xe86600366bc3636e00e12e38f17f1764f1b6fd6f7663e064bc62e5466fd29efd6f822002e58f64f6405f230e13e008fd6ef80e2fd6f92e20220e62e3b700ba0,0x60e066006e08f08f080c5c50e13e008fd6f0800fd6f50e0b76e20660e4fd25efd6fa0b100fd1bb0e1b0e004fd6f10e1c7fd25ee10e0fd08dfd08d00b20e0fd4,0xef0e0fd6f80e0fd29f0e02e0fd1b00e1b5e008fd6f280e2bee00fd25efd6fb2e20220e02e000fd6fc0e2fd0b502e0fd6fd2e28fd6f380e4b72e6002e000fd2a0,0xfd6fc0e620e42e0ba0e24fd6f4002e102e255b955fd6fe5e0b1fd641b1b1fd6ffb1b15e1f065e0fd2505b1e04fd7004e0fd7014fd702485e2b1fd7035e1b1fd,0x5da545fd7045e23355fd0a055fd2a1fd2a155fd70055b1b14bc5fd7055fd7065e4b1fd7075e1b1fd5db545fd7085b1b14a5e3fb05e0fd0a254355fd2a2fd2a25,0x5fd70155b1b1fd709b185e4b1fd70a554e05b1fd5dc5fd70b4e1a55fd0a2fd0a245bcbc55fd63d55fd2a2b15c8585c8545bce15e1b15fb0fd5b8fd5d3585fd70,0xcfd70dfd70e554bce95fd2a2e1fd70ffd2a2fd2a2fd710fd2a2e0b1fd711b18f6efd0a4fd2a3fd7022fd705fd709550505fd5dd5fd712a5afd0a4fd0a4fd63ef,0xd2a3220550e165fd713fce2f6e2fd5d4fd5defd714fd715fd716fd71720fd71836fd719dc0fd2a3fd71afd2a3fd71bfd71cfd2a3e5fd71dbeb1e006043435e43,0x355bd55b95e0be552553e054bc5fd71e5e300255b1fd5df545fd71f5b1a5b1b102fd71efd2a48fd7068850e05fd7202a5afd6d906fd0bf8fd0c08fd721a5fd63,0xffd2a56556fd7220e0fd2a6e0fd2a5fd70366fd707fd70a0ebfd5e00fd7230e5fd2a7a5f226f05f34fd0c7c8655fce5e3fd0215e005e00e4f400ebfd5e10fd72,0x40e955f1d5e0f2b554e13354bc5e03355f1c0fd714505e205e10054a54e25fd725455fd7263f264fd7273434454455fd728f264fd6f744f1b4e0f174e33344bc,0x2fd71542a4e06455fd723fd72444a4e0f2644fd7294006fd0ce8380e0fd6c3a560055f235e0f64552553e058fd70c8fd716502553355d75e20e05e0b2b25e0fd,0x72a5fd72b5f26fd6c355060e06006c5f083fd70d066560fd72cfd72d6fd2a8e40fd72efc7f26f265500fd2a9e1fd704fd2a9f08c5668fd7083e0fd70b8fd70e8,0xfd717fd71f8fd640fd2a960600550fd2a9fd72ffd730fd2a9b1b1beb1e1b9b15fd6fe5b1e2fd731b1b10b1b10b0b0b1c9c9b1e1b0e0b14fd70f4fd71a40fd0a5,0xfd0a5b1b1b20e0b1b1b2b1fd5d544b2fd72fb2e2b5b5a2c4228aab5b5aafd710aafd71bfd71caa0b75afd732ae0beafd0a6fd0a62020e0aa5afd733aa2afd5e2,0xaab2fd730ae1550c4f13d82b6fd7110b120fd7345fd5d65fc7a5afd6cf005fd735a5de402fd0d68d688b102afd2aafd2aaa44030050e1fd5e30e0300fd0bb004,0xe150b90044be0e14e004e20e030536b1033b16fd0bbb1b1b9b1e0be5665b103b14bc0fd736b10fd2abfd2abab1b16de4e06b1fd5e4fd2ac4fd73744defd738b,0x1b1ab1e1442de42e7fd0c22bcbc62e0fd7392e0362fd0bb0fd2ad8e3be52b92fd73a220b102443506e03364bce6fd737bcbc3fd73b62e15fd64355fd2ae65655,0xf1cf1c62e05fd2aee1fd73cfd2aee3fd73dfd2aee03e2fd73e2fd73f4223e0fd74036e0b766fd0bb066fd741663e0663e0668f08f0868c5600fd73863062fd73,0x92e0b76e0336e0fd2af8e038e3fd74288be4fd7434e48e0b04b0fd2b0b100b14e08e0fd0dafd0dab0e04e0b0b0fd73cb0e08b04b042e1fd2b1200ae12e28bebe,0x28fd7442e0b5b52e18fd745b522b5fd73db5e02b58ae12e04fd2b2d8f1322fd73a0600fd7466fd7472fd73f36a48834fd103fd103a40560034fabfab0e1300bd,0xe14fd7480e144fd74944b90044be0e24e00e04bcbc030e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[y3L,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y2,y2Q],[yd,y1p,y5,y4,y0,y2],[yc,y1p,y5,y4,y0,y1,y2],[ya,y1p,y5,y3,y0,y1,y2],[y1p,y5,y3,y0,y1,y2,y9],[y1p,y5,y3,y4,y0,y1,y2,y7],[y5,y3,y4,y0,y2S,y1,y2],[y5R,y5,y3,y4,y0,y1,y2],[yT,y5,y3,y4,y0,y1,yi],[yT,y5,y4,y0,y1,yp,y2],[yd,yT,y5,y4,y0,y1,y2],[ya,yT,y5,y3,y0,y1,y2],[yC,y5,y3,y4,y0,y1,yi],[y5,y4,y0,y1,yp,y2,yi],[yd,y5,y4,y0,y1,y2,yi],[y5,y1q,y3,y4,y0,y1,yi],[yc,y5,y3,y4,y0,y1,yi],[yc,y5,y4,y0,y1,y2,yi],[yc,y5,y4,y0,y1,yi],[ya,y5,y3,y0,y1,y2,yi],[y5,y3,y0,y1,y2,yi,y9],[y5,y3,y0,y1,y2,yi,y3D],[y5,y3,y4,y0,y1,y2,yi,y7],[y5,y3,y4,y0,y1,yi,y7],[yh,y5,y3,y4,y0,y1,y2,yi],[yB,y5,y3,y4,y0,y1,yi],[y5,y3,y4,yae,y0,y1,y2],[yaf,y5,y3,y4,y0,y1,y2],[yC,y5,y3,y3y,y0,y1,y2],[yC,y5,y3,y4,y0,y1S,y1,y2],[y5,y3,y4,y0,y1S,y1,y2],[yC,y5,y3,y4,y2B,y0,y1,y2],[y5,y3,y4,y2B,y0,y1,y2],[yC,yU,y5,y3,y4,y0,y1],[yC,y5,y4,y0,y1,yp,y2],[yC,yd,y5,y4,y0,y1,y2],[yC,y5,y4,y0,y1,y2,yw],[yC,ya,y5,y3,y0,y1,y2],[yC,y5,y3,y0,y1,y2,y9],[yC,y5,y3,y4,y0,y1,y2,y7],[yC,yh,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,yZ,y1,y2],[y5,y3,y4,yZ,y1,y2],[y1v,y5,y3,y4,y0,y1,y2],[y1v,y5,y3,y4,y1,y2],[y3k,y5,y3,y4,y0,y2],[yU,y5,y4,y0,y1,yp,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1767 67 [0x63306b1033b16bd5b1e30344fd74a40fd104fd104ab155b1b144f80fd74bb1e1fd74cab1b14fd74d4fd107fd1078fd2b322550363fd0c7fd5e7fd0c7e1fd74ef,0xd0c78808368dc0fd2b38e0fd74f8e4fd0c74e00b104e03605533bcfd73bbcbc3ee5e24fd7484bce1fd74ebce065fd64455fd2b4656562e05fd2b4e1fd750fd2b,0x4fd2b4fd751fd2b4e02fd75242208fd75368dc055fd754fd5ab3e38e200fd74b6608e1fd2b563e055fd2b58e13b14e055b04e08e0b0e34b0c9b144fd7494e0fd,0x74c4e08e0fd108fd10844b0e04e0b0b0fd750b088b0b5e482c4800ae28fd74f8e0b78e1fd109fd1092b5e08858fd755b5ae02b5fd751b588b5ae1550c40fd74d,0x500fd756c85fd5e8fd7525fd5aba58e03fd10cfd10cfd647fd2b660e060d20050fd7570e2fd5eb0e0300fd5ea00fd7580e150b90080be0e18e2030e26050e133,0xfd5e905b900b1be0e0b1030e2fd10dfd10dab1b10e2fd5ec040e3b10e06e1fd75966fd757662fd75a2e2556605656225b2e00c8e08f2bf2b05f1d0e233400f,0xd75b008c8c8066c8050e86600366bc3636e00e12e38f17f1764f1b6fd75864463e064bc62e1fd7232e3fd2b78e00022088fd75c88be0fd75d8e10e1fd75e00fd,0x75f0e2b0b0400fd10efd10e00b20e38e06e1d766fd76066236e225656225b2e705e2b2b25e1f2b55f1d59fd1c0fd1c0fd761fd762990502242bc353235e09fd7,0x63905355f1c0c8c822fd7642252e2f633232e8fd2b8fd7652e082f1742f1b2fd1c09fd76699fd6df42e132342bc36e8066fd76766fd768662565662e05b2e206,0xe0fd7696e1236e2065e065656565e136625b2e002b722fd76a2fd1c0fd1c02e2362bd2e1b7622b7e0fd2b9fd76bfd2b9fd2b92fd76c52fd2b9e12f08c52c522f,0xd76dfd76e220fd71f02fd0c29e66fd2bafd2ba6b76fd2b9e06fd76ffd7706fd5acfd7716fd0c2fd0c2992362365fd64955fd2b9656565655b7b75fd2b9e1fd77,0x2fd2b9e3fd773fd2b9e09fd0c2fd0c299552255255fd2bbe05fd2bbfd774fd775fd2bbe15fd776b15befd2bbfd10ffd10fb20b2e2fd5edb2fd765b2e0fd76bfd,0x772b2e0b0c9b2c90fd777fd778b10b104b04b0fd75eb2e102e4b2fd779b22b22e2fd76c2e0b522c40fd77a220a0fd77bb22b582e15228bebe2b9b92e65fd7795,0x252e2fd7732e0fd2bce12fd77c22552fd77d52552e15fd64b55b90252f4dfd76df4df4d52fd77afd2bdd8f135b22e1005f4df4dfd64cfd2bd22006fd77efd77f,0x6fd7802f8a2fd5eefd5effd762fd766f4df4d6fd7816fd782fd5acfd2bdfd777fd2bdfd77cd8fd2bde0fd78399b12b12e1fd6adfd6b62b100525b2fd78460500,0x2fd76e0f29ab1b106e02e0fd7852e0fd7842e7f8b29e1fd2befd778fd2be2fd2802e0b12ec362bd0b1b1442e0b1b1be52b92b1b12e052334e02fd6b62e0b12e7,0x3300baba08bebe05b90e13e004bc0e12e30e02e00e36e1fd2676f05f056fd7866aac8e12e6fd4fa2c8c822fd787f34f342fd28ffd786fd2bf66b1fd7606f226f,0x5f34f31f31fd64efd2bf6e0005fd7600e2fd5f00e0300d700fd7880e150b90080be0e2fd2c0004030e3fd2a7ab1066f2266f05f34fd11bfd11bab1b10656600,0x60b136b1d706b16b1fd5f144fd789fd11b5b1b9b1e1beb1b1ab1e13344fd71e4044fd78a462fd75a2e1d766002eb56565b2005c88f2bf2bc85f1d40044334c8f,0x22fd2c155c8e2f220550fd2c2fd78b9e0fd1c2fd1c2fd78cfd1c2e09e06bcbc6636e18f17f1764f1b6fd78864463e064bc62e0fd78d22c82e7fd2c3fd78e22fd,0x1c2c82e38f64f6425f23200fd78923382e1bd2e5d7fd2c4fd78ffd2c42fd7902e0fd791f2229e06b1fd792f34fd793f34e100fd2c5e0b100b14b0b04b2b2fd79,0x4f34e1f05fd795f34f83f830b2b20fd4fefd5f2fd78bfd78efd78ff830022d7200aab5b582e18bebe2b9b92e6f34fd796fd4ff29922fd79022fd7972fd798f34,0x9e0f05d7d8f130fd78afd784600fd71e6fd7992f226fd797f05f346005d7ab10b100f226f05f342fd791fd129fd129fd650fd2c620fd6be005060e050fce0e0f,0xb200fd5f40e1300bd00fd79a0050fd2c6e10fd79b50b90080be0e180fd2c70e24030e22fd129fd12925fd65155fd2c62fd6be005fd79c252502e1020e0fd79d0,0xfd79e020fd79f2fd7a00e0b7e15fd2c6e1fd7a1fd2c6e3b7e180fd2c70e3b7e06050e13300bd05b900b1be0e0b1030e4b7fd12afd12aab1b10050e0fb300fd5f,0x50040050fd2c8e10fd7a200b10b10e1fd7a30e02050e0fd7a400fd7a55fd2c8e0fd7a6fd2c8b10b10e0fd7a300b72fd12afd12a25fd65255fd2c8252502e1020,0x20fd7a72fd7a80e0b7e154e1b7e6255220bced2fd130fd13025fd65355fd2c9200502e1020e0fd5040fd5f60e0b7e15fd2c9e1fd7a9fd2c9fd2c9b7e505e1f2b,0xf2b05f1d0e0fd79f0e0fd7a7003e004bc0e03300f1c005500225e20e8220e1fd7aa]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9:List (List Nat):=[[yd,yU,y5,y4,y0,y1,y2],[yc,yU,y5,y3,y4,y0,y1],[yc,yU,y5,y4,y0,y1],[ya,yU,y5,y3,y0,y1,y2],[yU,y5,y3,y4,y0,y1,y7],[ya,y5,y0,y1,yp,y2],[y5,y0,y1,yp,y2,y9],[y5,y4,yv,y0,yp,y2],[yI,y5,y4,y0,y1,y2],[y5,y4,y1a,y0,y1,yp,y2],[y5,y4,y0,y1,yp,y2,y7],[yh,y5,y4,y0,y1,yp,y2],[yB,y5,y4,y0,y1,yp,y2],[y1n,y5,y4,y0,y1,y2],[y5,y4,y0,y15,y1,y2],[y5,y4,y0,y1,y2,y18],[yd,ya,y5,y0,y1,y2],[yd,y5,y0,y1,y2,y9],[yd,yS,y5,y4,y0,y2],[yd,y5,y4,y1a,y0,y1,y2],[yd,y5,y4,y0,y1,y2,y7],[yh,yd,y5,y4,y0,y1,y2],[yd,yB,y5,y4,y0,y1,y2],[yG,yd,y5,y4,y0,y2],[y5,y3,y4,y0,y1U,y1,y2],[y3I,y5,y3,y4,y0,y1,y2],[ya,y5,y1q,y3,y0,y1,y2],[ya,y5,y0,y1,y2,yw],[y5,y0,y1,y2,yw,y9],[y5,y4,y0,y1,y2,yw,y7],[yh,y5,y4,y0,y1,y2,yw],[y14,y5,y4,y0,y1,y2],[y5,y3,y4,y0,yu,y1,y2],[y5,y3,y4,y2d,y0,y1,y2],[yc,ya,y5,y3,y0,y1,y2],[yc,y5,y3,y0,y1,y2,y9],[y3o,yc,y5,y4,y0,y1,y2],[yc,y5,y4,y0,yu,y1,y2],[y5,y4,y0,yu,y1,y2],[yo,yc,y5,y4,y0,y1,y2],[yc,y5,y4,y2d,y0,y1,y2],[y3M,yc,y5,y4,y0,y1,y2],[yc,y5,y4,y0,y6B,y1,y2],[yc,ya,y5,y0,y1,y2],[yc,y5,y0,y1,y2,y9],[yc,y5,y4,yv,y0,y1,y2],[yc,yS,y5,y4,y0,y1,y2],[yc,y5,y4,y0,y1,y2,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9:LN true stop_T 7 stop_d_7_9:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 2081 44 [0x322fd7ab2232e00e12e38f17f1724f1b22fd79afd7a0224fd7a8423e024bc2e2fd7242e3fd2ca8e000fd7ac2e80e02e130e62e202020e22020e1fd7adb7e02e0,0x20e0fd7ae0fc8020202b7fd767b7ef0025fd65455fd2cb200525255fd2cbe1fd7affd2cbe180fd0ca0088fd7b088be055088088fd7b18e0b2e1b0b000c90e0f,0xd79b0e0fd7a200b0e004fd7a900b2b20e1b20e18e000fd7af0e0fd7840e0ad8d80e2fd7a30e1fd2ccfd2ccfd657fd2cd20e020fd7b20e3fd5f70fd7ac0e1fc80,0xe18e2b2fd7b3b2f2be1f1db0e6f2be0fd7b4f2be040044fd73cb0e2fd2cefd2ce0b2fd78bb2b0fd7b5b0e6fd7b60e1b0e8fd7b7b0a00aafd73db5e2fd2cffd2c,0xf0b29e08f2be0fd7b8b5fd7b9b5e6fd7ba00fd7bb00fd7bcafd7bdaaf2bf2bb5ecfd7beb5e28f1df1d48fd65a84fd2d04bce0fd7bfbc40043f1cf1c09e14e1fd,0x2d0e1fd7b5fd2d0e3fd7b9fd2d0e03e1bc3fd7c008e0003e0fd7c100fd7c20fd7c30e033fd7c430fd7c5f1c0f1c44afd7c6a4f9d03e7fd7c100fd7c70fd7c804,0xafd65ba4f9d40fd6da04fd7254fd73e3e10fd761fd78c04f9de4fd7b6f9de3fd7baf9de03fd7c13e300fd7c90fd7ca003e08445c802290044f2b50f1d0e5334e,0x3300fd7cb0e72200fd65cfd2d299fd73fb6fd2d3fd2d3fd762090fd7cc0050fd7cd00a0fd7bb0050f1d0080f2b08fd7c20e3fd7c90e3b6e00bc003030e2300,0xfd7c80e0405005f1d004f2b0e04e303300fd7ce00a4404c6fd2d4fd2d40e24fd7c34e20fd7ca0e140e1559e08f2bf2b05f1d0e13e004bc0e03300fd7cf0089e1,0x990088fd7bc8e00e4220090f1cfd2d5fd2d50fd2d6e100fd7d00fd7c803e698fd65d8fd2d6fd2d6900fd7263fd7403e109fd76399fd7aafd2d6e2fd7b7fd2d6,0xe3fd7befd2d6e03fd7c43e10e23e24afd65ea4fd2d74004fd7d10c90fd29ae03e00fd764fd78d04fd2d7e1fd7d2fd2d7e2fd7d3fd2d7e3fd7d4fd2d7e003e500,0xfd7d50fd7d603e300fd7d70fd7d8003e028fd65f8fd2d8fd2d82fd6db2fd72823e02e3d722d7fd2d8e2fd7d9fd2d8e3fd7dafd2d8e43e12fd7dbfd7dc22f19fd,0x7d7f192fd7dd23ebb0b0f17e1b0b0c9b0e2fd7d2b0e5fd7d9b0e04f17fd7def17e2f1bb0e2f17e0fd7dff17e04fd6dcfd6f844b0e1fd7508fd765fd78e88b0e1,0xfd7e04fd7e148e0b0b0fd7e2b022c42b5e1fd7d4b5e5fd7dab5e42fd6de2aab5e1fd7512e28f17e0fd7e3b5e2fd7e42fd7e5fd7e6a2fd7e7afd7e8aaf17f172b,0x5e0fd7e9b5e28f1bf1b33bcfd7c0bcbc3eb0bcfd7eabce8300fd7eb0bcbc48fd66284fd2d9400409e04fd2d9e1fd7e0fd2d9fd2d9fd7e4fd2d9e000fd7ec0fd7,0xed02e2fd7ee22320e12e844f1744f1b2442e04e13324bc220042e2c4c4b60fd7d50b6e0fd7dbb6e00fd7d7303b6fd663fd2da22b6fd752fd766fd7ac2fd7effd,0x7f0fd6df2fd7f1fd7f2fd7f3fd2dafd7e1fd2dafd7e5fd7e6fd2dae5fd7f4f178008fd7ec4242e0b6fd7f5b6e20bc34e1c6fd7f6c6e12fd7f74244f1b4e0f174,0xe33304bc4b64f29c60fd7d60400fd7dcc6a442c64e0a4e2fd7ed4e02c64322fd7f82232e00e12e58f17f1724f1b2b6223e024bc2e5fd2db8e0fd7e788002242e,0x3bc32bcfd7f9bce6fd7fabce23ee28fd66484fd2dc2fd6e1242e14fd2dce1fd7e2fd2dcfd2dcfd7e9fd2dce02fd7f542fd10cfd10cfd666fd2dd2e00d20050f,0x40fd7680e2fd57c0e0300d300b6b60e050b90080be0e18e2030e22050e13300f1805b9004be0e04e20e0fd10dfd10da440e2fd5b9040e34e00fd7fb8e1fd7fc8,0x8be00880e1c9fd75ec9fd10efd10eb2b200c50e2b0e300b0e0008b2fd7fdb2f64e1f23b0e108fd7fe8f64e5fd6c100b2b0e10b2fd78fb2b2fd2c5fd2c5b0e10e,0x3b0e0fd7ffb0e8c5b0200b22b5e00b7e0fd790b72d7d728f64e0fd800b5e100fd80100b700b5e0fd802f64fd803f64e10b5ebb7b5b7b7f23e020fd66afd2de22,0xf4d0d7d720fd8040050fd80500fd2de0fd8010050f230080f64880e5fd8060e0b6e20e4300d30205005f23008f640e08030e33300fc5fd66bfd2df220fd791d7,0xd70e18e00e4fd8070c60e02d70d722fd2e0fd808fd2e0e003e7fd80900fc50d302fd2e0fd66cfd2e0e020fd6e20fd72afd72b3e102e0fd2e0e2fd7fffd2e0e3f,0xd802fd2e0e03e100fd8060fd807003e0f31f31fd66df272005fd7690f27e10e2fa00e0b70030e1d6e10e350b90080be0e34030e2fd11bfd11ba44520e1300b70,0xe340e04e20e233440e240f08f08f83e00e4b0e3fd80af08e30e0f83f83b2b20e1b0e10e0b0e02e40e02020e020202e40e02020e1b5e02020e2b5b50c500d32e2,0x20e02030e0f090220e12e40e1f31e00f27e10e1f7e0e0fd80b0d60e0fd66ff27200fd80cfd76f0e0c50c50080f080e38030e2f27f27fd670f27e0fd6c200fd7,0x2efd80d0c90fd80ef40fd741d6d6fd7540fd76afd770f310fd7aef27e2fd80ff27e2fd810f27e3fd811f27e00d3f7efd8120d60e0fd8130fd8140fd81503d6d6,0xe030300d6fd816d60e12dcdc02fd817228f08f080c5c50e13e008fd81800f782e2020e1f7e002020e02e10e2fd11b00f310e2f0ee0fd671fd2e20fd81920fd7,0x71008c50e533880e23e02e28e100fd81a003e022fd80b223e00332e1fd2e38e190e130e03e089e60e08e30e33e3080f08e1f83e20e0fd80f0fc9080b0e000b0b,0x8f08fd81bf08e2c58e3fd81c8f08f08fd6c400fd72f8b0b088fd76bfd772f830fd7af80b00e3b08822b72c40e0fd8110fca020b5e000b5b52020200fd7302b5,0xb5882fd76c22b728f08e0fd81d80b50e0fd81e00b7f08fd81ff08e10b5b588b58e2b7c589908fd82028fd8218fd812fa203e003389e78e0fd2e48e130e08e003,0x308e200fd82200fd8230090e03e009e28f08f0808c50e030e0fd8240e0b789e20e430e0c400fd8130e0b6e00e0300d30fd673fd2e522fd76d020fd81700fd825,0xfd82600fd2e50fd81e00c50c50080f08880e3800300]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10:List (List Nat):=[[yc,yh,y5,y4,y0,y1,y2],[yc,yG,y5,y4,y0,y1,y2],[y5,y3,yL,y0,y1,y2],[y5,y3,y0,y1,y2,yy],[ya,y5,y3,yv,y0,y1,y2],[yS,ya,y5,y3,y0,y1,y2],[ya,y5,y3,y1a,y0,y1,y2],[ya,y5,y3,y0,y1,y2,y7],[yh,ya,y5,y3,y0,y1,y2],[yB,ya,y5,y3,y0,y1,y2],[ya,y5,y3,y0,y2q,y1,y2],[yG,ya,y5,y3,y0,y1,y2],[yx,y5,y3,y0,y1,y2],[y5,y3,yv,y0,y1,y2,y9],[yS,y5,y3,y0,y1,y2,y9],[y5,y3,y0,y1,y2,y9,y7],[y5,y3,y0,y1,y9,y7],[yh,y5,y3,y0,y1,y2,y9],[yB,y5,y3,y0,y1,y9],[y5,y3,yF,y0,y1,y2],[yG,y5,y3,y0,y1,y2,y9],[y5,y3,y4,y0,y4q,y1,y2],[y2E,y5,y3,y4,y0,y1,y2],[y1e,y5,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y2,y2l],[y5,y3,y4,yv,y0,y1,y2,y7],[y5,y3,y4,yv,y1,y2,y7],[yh,y5,y3,y4,yv,y1,y2],[y5,y3,y4r,y4,y0,y1,y2],[y4v,y5,y3,y4,y0,y1,y2],[y1y,y5,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y2,y2e],[yS,y5,y3,y4,y1,y2,y7],[yh,yS,y5,y3,y4,y1,y2],[y5,y3,y4,y0,y6m,y1,y2],[y4n,y5,y3,y4,y0,y1,y2],[y24,y5,y3,y4,y0,y1,y2],[y24,y5,y4,y0,y1,y2],[yh,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y1a,y0,y1,y7],[ym,y5,y3,y4,y0,y1,y2,y7],[ym,y5,y3,y4,y0,y1,y2],[ym,y3,y4,y0,y1,y2,y7],[ym,y3,y4,y0,y1,y2],[yb,y5,y3,y4,y0,y1,y2,y7],[yb,y5,y3,y4,y0,y1,y2],[yb,y3,y4,y0,y1,y2,y7],[yb,y3,y4,y0,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10:LN true stop_T 7 stop_d_7_10:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 2079 38 [0xe0300d300f2900fd8140e0c6e020fd71f00c5c5008f080e08030e0fd674fd2e622fd76e0e28e00e0c6c63e589fd816f4b03e003329e18e100fd827003389e2f,0xd2e78e1303e05fd2e8fd2e85bebefd6c5fd6c65c75fd6fefd7435fd2e95fd75d5fd7945e0be5fd2e85c7c7fd1c4c7fd5f8c7fd2e9fd2e9fd7b3fd2e9fd7defd2,0xe9fd7fbfd2e9fd7fdfd80afd81bfd2e9fd0b2e0c7c7b9fd8285fd2e95fd8295fd776fd82afd82b5fd82cfd2e9fd2e9c7fd82dc7fd82ec7fd82ffd2e9fd830fd2,0xe9f4ee0fd6c700fd7318f56f5688fd774fd775fd7958fd7b18c7fd776c78fd83100f710fd5f9080fd7b4f56fd7dff5600fd7fe0fd81c080fd832c7fd833c780f,0x5600fd83400fd83508b90f13f13008e5bebefd82c4e888fd133fd1334b2fd836b2b0440b0e04fd8374e00b0fd7b5b0e088b00e08e00b0b008e3fd2620b2b2fd8,0x380e0b0b000fd8390e0b00e1c74e200fd137fd1374b0b00e1b0fd7e0b00e1b000fd82d4e3b944be04e00fd83400fd138fd1380b2fd83ab20e0b000fd83b0e140,0xe2b0b04400440e0c7d8e10e040d8d80fd83cfd139fd139fd6ca0fd7770fd83d0fd83e00b20fd83f0e1fd5fa0fd7e10e2b000fc90880e3400b00e04be004b9040,0x40e1b0b000fd840004e20fd82e4e30fd83500fd13afd13a40e2fd5fb04004e2008fd8418b2b2fd8420e0b0b000fd8430e1b0e004fd84444c78e10e040fd280fd,0x13bfd13bfd7780e18e400fd82f4e5fd84544be0e0fd13cfd13c0b2fd846b20e2b0b00fd84700b0b00e3b0e2004e2b2b2fd848b0e24b0fd8494e0fd84a4e0fd84,0xb4e0b0fd8304e288fd13efd13e4b0b04e0b0b0fd7e2b088b00b0e05bebe25e1fd732fd84c5fd84dfd84e5fd2eafd2ea99fd0c9e122fd2ebfd2eb2fd6cd525fd7,0x332fd745525fd75522fd7792fd796225fd5082fd5fd525fd7b82fd7e3522fd8002fd81d29fd2eafd2ea99fd84ffd850fd8519fd8529e2b529e50b5e08fd8538b,0x5a0b5fd7b9b5e088b50e088fd8548e0b78e10b5b50a8fd8558844b58e19e20b5b500fd8560e0b50e38bebe08fd857908b5890e2b5fd7e4b50e1b500fd8580e24,0xc4c4220fd77afd7970d8fd84f20fd85900b20fd85a0e1fd5ff0fd7e50e0fd80100fd81e0e1b500fca0880e2b70d8fd85bd8d80e0d1a0800b50f1300b90b90080,0xbec4e0afd6ce00fd6fcaad1d1ad8e2fd850fd85cfd85d00fd85efd85f0f440f720fd5bbfd5fefd6000a0fd7bbd1fd7e6d1d8e100fd8600fd8610afd855ae0fd8,0x58afd862d8e30b7b7ae200d1f13e4ad820a0e1b5b500fd8630080b50e0c40ab9008be0fd145fd14522afd851aa00fd6010a008e00e1afd864aa0402e2b7e3c40,0x8b7e3fd2802fd146fd146200aa9e18fd280e0fd85200fd50a0fd602020fd7bc2fd7e70202080ae0fd865aafd280e3fa9e04fd866fd867fd8684fd73240044f82,0xf8240fd77bfd798040fd869fd86afd86b0e0fd50b0fd603040fd7bdf82fd7e8f8200fd8030fd81f04bebe4e2fd0d3e30fd8654e20fd862fd85b0fd8640fd8650,0xf824029e20b5b582fd86c800ae1b58e19b52289b5ae02b5fd7e9b588b5ae408e15e1fd687554e3595fd6045e0325bd05bc595b2e3530304330059e22f1c228be,0xbe25b93003023324bc02e38fd6888224422422fab22bcfd7bfbcbc22fd2ecfd83622fabbc2e3bc2bd2288443e9bc22fd86d2fd821228fd68984fd2ed2fd6e624,0x43e1bc2e14fd2ede1fd837fd2ede3fd853fd2ede13e1bc2fd86efd86f4fd870223e0bcbc9b689e4b6fd605b6e08808328fd8218fd2ee8e0fd8548e4440304e03,0x449fd8710fd86eb6fd60603fa2fd2ef8a48fd872004009b689e5fd8739928fd86f08fd7c28e1b6fd87488fd85588fd2ef8e3fd8758e00034e53300330489c6,0x84429e124fd87004fd7c3448e7b7885e40545500205325bd05fd6075e0bcfd7ea59e05bebe55b9200554bcbc53505995b2b25bcde0022f1c228bebe25b920052,0x33402e4002400f802bcbc22fd2f0fd8382e3bc2bd02020e03e700fd8760fd823028fd68a84fd2f1200443e002e04fd2f1e1fd839fd2f1e3fd856fd2f1e03e100,0xfd8770fd878003e09089e60e28fd7eb8800fd8240e0300fd8230e388be50b90e744340e1220e0fd8770e08e5039089e30e18fd7ec880088fd858880e130e730e,0x220e0fd8780e0440908449e004fd7ed0e12e25e12e052e1322bd052e05b2e1be55b92e1050fd8792233502e4d7228bebe25b92004433402e549e1fd50d29e1f,0xd2f2fd83a2e8020e22030e22e2020e22020e822b72bd02020e03030203230e0303028fd68c84fd2f3200449e44fd2f3e1fd83bfd2f3e3b7e14e20b7e52050e13,0x300f29ef81fd167fd167a4fd87940e440044d80e7fd87a00c0d8f1322fd6ad05fd68ef0b22fd77e0e0fd87b2fd87c2fd85cf0bfd87d0022fd87e228bebe25b92,0x52334022fd6b62e4f0bfd68ff0be1200fd73429e3fd77f9e0fd7b2fd50f29e1f0bfd83d22c0c0fd87ff0b22fd8800fd87b0fce0e1fd60b0fd7ef0e2fd88100,0xf7c0e0f0b0fd85d00f0be30fd882990e3900d0002fd883f522f0bfd884f0be0200fd73429e2fd6af99fd7b22020e0fb50f4a020fd7cc2fd7f00e0fd8040fd817,0xf0be2fd83ef0be3fd859f0be090d00e39e00c4f13d802b6fd885042fd690fd2f5fd6d20fd7800fd87b00fd60c5fd886fd85e5b2e33355bd55b95e0be5e00b7b,0x722553e054bc0fd71e505e2fd6915e0fd2f52fd6d0fd6d30205fd7475dd505fd7995e1fd608fd60d5fd7f15fd8255b2b2500fd16ee0fd2f5fd8870fd6d2fd888,0xfd8890fd88afd87b0d20e1fd60e0fd7f20e2fd88b00fd88c0e0fd2f50fd85f0050fd2f5e10fd88dfd8730e4fd88e00dd005bd0fd88b05fd16ee05fd2f5e0fd88,0xffd2f550fd79c0fd6d0fd6d35ddfd890ddfd891fd8920fd713505e10f390fd5110fd5bcfd609fd60f0ddddfd7cdddfd7f3dd00fd8050fd82605fd2f5e1fd83ff,0xd2f5e3fd85afd2f5e0fd8710dd0e3ddfd893dd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11:List (List Nat):=[[y5,yV,y3,y4,y0,y1,y2],[y5,y4,y0,y1,y2,y7,yR],[yo,y5,y4,y0,y1,y2,y7],[yJ,y5,y3,y0,y1,y2,y7],[yh,y5,y3,y4,y0,y1,y7],[yG,y5,y3,y4,y0,y1,y2,y7],[y5,y3,y4,y0,y1C,y1,y2,y7],[y5,y4s,y3,y4,y0,y1,y2],[yag,y5,y3,y4,y0,y1,y2],[yh,y5,y3m,y4,y0,y1,y2],[yh,y5,y1f,y4,y0,y1,y2],[y5,y1f,y3,y4,y0,y1,y2],[y5,y1f,y4,y0,y1,y2],[y1L,yh,y5,y3,y0,y1,y2],[yh,yB,y5,y3,y4,y0,y1],[y5,y3,yah,y4,y0,y1,y2],[y3H,y5,y3,y4,y0,y1,y2],[y1x,y5,y3,y4,y0,y1,y2],[y1x,y5,y4,y0,y1,y2],[y5,y3,y4,y25,y0,y2],[y5,y3,y4,y0,y1,yai,y2],[y4k,y5,y3,y4,y0,y1,y2],[y2F,y5,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y3J,y2],[y3K,y5,y3,y4,y0,y1,y2],[y5,y3e,y3,y4,y0,y1,y2],[y4t,y5,y3,y4,y0,y1,y2],[y5,y1F,y4,y0,y1,y2],[y5,y3,y4,y0,y2b,y1,y2],[y5,y3,y4,y1M,y0,y1,y2],[y2W,y3,y4,y0,yg,y1,y2,y7],[y2W,y3,y4,y0,yg,y1,y2],[y3,y0,y6,y1,yp,y2,yy],[ya,y3,yv,y0,y6,yp,y2],[yI,ya,y3,y0,y6,y1,y2],[ya,y3,y0,y1O,y1,y2],[y1n,ya,y3,y0,y6,y1,y2],[y3,yv,y0,y6,yp,y2,y9],[yI,y3,y0,y6,y1,y2,y9],[y3,y0,y6,y1,yp,y9,y7],[yB,y3,y0,y6,y1,yp,y9],[y3,yF,y0,y6,y1,yp,y2],[y3,y0,y1O,y1,y2,y9],[y1n,y3,y0,y6,y1,y2,y9],[y1u,y3,y4,y0,y6,y2],[yI,y3,y4,yv,y0,y6,y2],[y3,y4,yv,y6,yp,y2,y7],[yh,y3,y4,yv,y6,yp,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11:LN true stop_T 7 stop_d_7_11:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1618 16 [0x22facfac022bd2e5d32020e22030e52e00e1fd692fd2f7fd6d40fd7810fd87c0fd8810050fd88bfd8940e0fd2f70fd8600050fd2f7e10fd89500b6b60e5fd806,0xb6e30e1f7300d30c4e00e2fd8130b6fd896b60e0f5e003fd693fd2f822fd782020f7c00fd8860fd88c00fd2f80fd86100fd2f8e30fd897fd8740e4fd89800b60,0xc7d8e10e0a0d8d80b9f4ff4ffd6d50fd7830fd87d0fd88200b20fd88d0e1fd6100fd7f40e2fd89500fd8970880e3800fcb0e04e4d80e13fd171fd171a440e4f,0xd60a040e34e000fd8990fd89a40039fd893fd611fd7f53f4ba48e039fd88efd6120fd89b0b6fd898a48e13005e40e53300bd05b9005be0e0b70e14030e6fd615,0xfd7f70e62e0baba08bebe05b90e23340e12e20e32e00e14050e0f1805fd2f9fd2f904fd89c4e50babaa440e4f25040e34e202040e0304fd2fafd2fa04fd89d4,0xe5040a440e4f25440e34e2002e88bebe05b90e23340e12020e22020e72bd22bd2afd696a4fd2fa20044c6c6402e1afd89ea4fd2fa0030300c6e1400fc50d304f,0xd2fae1fd840fd2fae3fd863fd2fae04e20e1c64044b9fd89f4e2fd86440fd8354040e1fd89c0e0fd89d004e20fd8a0fd183fd18340e2fd61604004e20e0fd87a,0x4e4fd2800e7fd184fd184a4e62e30e12e0322bd05252e25bebe25b92005233502e05b2b22e2d7228bebe25b92005233442e2b72e10e02e0fd51429e1fd2fbfd,0x8422e8020e22030e22e4020e22020e822b72bd02020e0f310d30203230e0303028fd6988fd2fcfd2fc200fd73529e2fd78599b7fd2fce2fd843fd2fce3b7e180,0xd60e0b7e52fd18afd18a28fd69a84fd2fd2bce0200402e102020bce100fd5160fd6170e0b7e14e2fd2fde1fd844fd2fdfd2fdb7e14e28e10b7e12e10025e0005,0x252e1322bd0225b2e1be55b92e1050235332e4f1c228bebe25b92004433402e4002400fd0c72bcbc22fd2fefd8462e3b72bd02020e0fd8a10fd61903e928fd69,0xb84fd2ff200443e002e04fd2ffe1fd847fd2ffe3b7e13e10e23e0b7b7fd18efd18ea44020050e1fd61a04400300fd6190e250b90044be004e204e20e02050e13,0x300fd8a205b9004be0e04e20e0fd18ffd18fa440e2fd61b040e34e00e05e3fd69d5544242559e003355bd5e1400554b732e13305fd61f5e0bcfd7f9595b2b25b,0xcfd0ca2e1f1c228bebe25b92004433403302e08fd69e8224e022fd0c02bcbc22fd300fd8482e1bcbc2bd28fd69f84fd3012fd6e92443e02e28844f19fd8a32fd,0x61e443e84fd301e1fd849fd301e3fd86cfd301e03e12fd8994223e0fd195fd195a40440054d6d60e1300fd61e0e14fd7fa0e144fd84a44b90044be0e24e00e04,0xb70030e2fd196fd196a44525fd6ea4404324fd8a44e2f0efd82754e4fd84ba4e533044fd89a49e000d0f65fd303f650fd013006e0fd303e0600d06e2009e1209,0xe0fd303fd304990066990fd305fd7b4fd305fd305010e17e00e67fd305fd3050fd8a500f4e0f4e70e27e40010e2fd306fd7b5fd306fd306001e0fd30610fd8a6,0xe61f28e40b2b2fd307001b0b0010e111fd0e40e2fd307fd7b6fd307fd3070e21001b0e24fd0eafd0ea4b2e14e18fd8a58fd308fd3080e1b0eb40404e20e04b0,0xe00b2fd2b0e3107e30e1fd309e110770070e1fd309fd7b7fd309fd3090e37b0e00e09fd7b90e1707fd30a70fd8a7770e1fd8a80e610e4b2b2990b5e0010e37e0,0xb8f500e0fd30bfd7bafd30bfd30b0e2b500fd8a90e0b8fd8aab8e0b5010e0fd30cfd7bbfd30cfd30c010e3b8007fd8a80e1b30e1fd8a90b8e10b8fd30cfd30c,0xfd8ab00c40c400b80e0b8e10e1b80fd016fd0160e7109fd7bc0e010e97fd30dfd30d0fd8ac00fd1460fd146707e1010fd30efd7bdfd30efd30e010e11e40fd0,0x16fd0160e21e10fd8aa0e11fd30efd30e0fd8ad00fa90fa910e6b5ef0090a0b5e100fd8ab00fd8acafd8adaafd308fd308b5e109e188b20b5e48fd0eafd0ea0e,0x590b20107700107709fd7be0e97b5e0073e117711001fd30fe10f19fd8aef19103e5fd30ffd7c0fd30fe20e11fd310e1fd8a6fd310e3fd8a7fd310e01010e0fd,0x8af0fd8b000fd30fe00e213e00e4fd311fd7c1fd311fd31111fd312fd3120e01e0fd3110e29fd7c20e377fd8a877007fd31370fd8af70eb1e10e19fd7c30e31f,0xd31410fd8b0110e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12:List (List Nat):=[[y1n,y3,y4,yv,y0,y6,y2],[y3,y4,y0,y6,y1,y2,yaj],[y3,y4,y6C,y6,y1,y2,y7],[yI,y3,y5X,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y2z],[y2L,y3,y4,y0,y6,y1,y2],[yI,y3,y4,y6,y1,y2,y7],[yh,yI,y3,y4,y6,y1,y2],[y24,y4,y0,y6,y1,yp,y2],[y5Y,y3,y4,y0,y6,y1,y2],[y3,y4,y1a,y0,y1O,y1,y2],[yV,y4,y0,y6,y1,yp,y2],[y3,y4,y0,y1O,y1,y2,y7],[y3,y4,y0,yg,y1,yp,y2],[y3,y4,y0,y6,y1,yak,y2],[y3,y4,y0,y6,y1,y5Z,y2],[yh,y3,y4,y0,y1O,y1,y2],[y3,y4,y60,y0,y6,y1,y2],[yB,y3,y4,y0,y1O,y1,y2],[y3,y4,y0,y2N,y6,y1,y2],[ya,y3,y0,y15,y6,y1,y2],[y61,y3,y0,y15,y6,y1,y2],[y3,y0,y15,y6,y1,y2,y9],[y3,y4,y15,y6,y1,y2,y7],[yh,y3,y4,y15,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y4a],[y4b,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,yal],[y3,y4,y4w,y6,y1,y2,y7],[ya,y3,y0,y6,y1,y2,y18],[y3,y0,y6,y1,y2,y18,y9],[y3,y4,y0,y6,y1,y2,y18,y7],[yh,y3,y4,y0,y6,y1,y2,y18],[y62,y3,y4,y0,y6,y1,y2],[yd,y3,y0,y6,y1,y2,yy],[yd,yS,ya,y3,y0,y6,y2],[yd,ya,y3,y0,y6,y1,y2,y7],[yG,yd,ya,y3,y0,y6,y2],[yd,yS,y3,y0,y6,y2,y9],[yd,y3,y0,y6,y1,y2,y9,y7],[yd,y3,y0,y6,y1,y9,y7],[yd,yB,y3,y0,y6,y1,y9],[yd,y3,yF,y0,y6,y1,y2],[yG,yd,y3,y0,y6,y2,y9],[yd,y3,y4,y0,y6,y2,y2e],[yd,yS,y3,y4,y6,y2,y7],[yh,yd,yS,y3,y4,y6,y2],[y3,y4,y0,y63,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12:LN true stop_T 7 stop_d_7_12:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1112 113 [0xe070e49fd7c40e5337fd3157e10e510b3001e760fd8b10050bd1e40e210b3001e10101e00e31e00e2110e0b2b2fd31600b0e0010e4fd316fd7c6fd316fd3160,0xb8b8fd0e4e00e2b000b8b00fd317fd7c7fd317fd3170ea7071010e6fd317e50310e3110e17e00110e15bdbd06fd8b2003e0010e0fd318fd7c8fd318fd3180e5,0xfd318fd3180e2990010e530fd319fd7c9fd319fd3190e3b80fd8a90010fd0e4fd0e40fd319fd3190e130e51fd0e40e0110e3990010e0fd31afd7cafd31afd31a,0xe11c69e30e71660fd8b30010e41e560501e10e29fd7cb0e91fd31b0e0300fd8b30e144fd30850fd0ea0e5556033440e39fd7cc0e010e96600660e9a0fd8ab00,0x50fd0ea0080fd3089e10e360fd8b40050fd0bb40030e09fd7cc0e090e3cb00fd31c0e56e00fd8b400c00fd8b5660e910070e360fd8b40050bd100330e1fd31df,0xd7cefd31dfd31d0e61071e10e51c6056001e00e65fd0ea004fd3080e060504e20e6404e20e39fd7cf0e110070e560500110030e67fd31e0e38fd308fd30805fd,0xea0e0556003e004bc0e388fd8ac8e10e4fd31ffd7d0fd31ffd31f0e1101007070e560500110030e2fd31ffd31f1e00fd1360e6fd320fd7d2fd320fd32000100,0x100fd320e11e10e31e00e6fd321fd7d3fd321fd3210e0b000fd321e110b0b00e8fd322fd7d4fd322fd3220e0b500fd8b60e190b2010b5b50e2b8f5000770010e,0xfd323fd7d5fd323fd3230e3b80fd8b60e19e10e3330e130e6110e1fd324fd7d6fd324fd3240e19e30e0fd325fd7d7fd325fd3250010e5101007070060fd8b70,0x50bd10030e41100770e260501030e3fd326fd7d8fd326fd3260e31b6e41e0b3b31e965651e47b6e31b3b31e0b3b3991e101c3fd8b8fd327b611001e07fd0f17,0xe3b0fd328fd7d9fd328fd3287b0e21010fd328e17e4b029fd7da2b5e4fd8b971010fd8ba77fd329e27e4b57e3fd7dbc33fd8b9fd0f1710c3fd0f01001fd0f170,0x1010fd7dc10e47e00110e0556003e001e00e1fd32afd7ddfd32afd32a0e31e0001fd32be10e07e4f56fd32bfd7dffd32bfd32b100177001e17e3b00fd8a61e1,0xb0fd32c01fd1360e3110e0fd32cfd7e0fd32cfd32c0e01b000fd8bb1fd8bcfd7e1fd8bdb00fd8befd0f50e1110011fd8bf1e07e011b0fd32d001177b0fd32dfd,0x7e2fd32dfd32db50fd8a71e1b590e69fd7e40e1fd8c00e210b30fd8b9f2a0b500fd8c1fd7e5c3b507fd8c2c3fd0f6f2ab800fd0181e1f2a0fd8b60b8e0fd32fe,0x100b8e1f2a00fd8c3b8d1d1fd32ffd7e6fd32ffd32f1001fd8c4d1b8fd32f7007fd8c01b8e17fd8c5fd32f00b8fd0fce0107e210019fd146fd1469007e2b87e1,0x29fd7e7299001001e9fd330e10e0fd8bafd331011f82fd330fd7e8fd330fd3301001e3fd018e01e1fd8c211fd33110e37e111b59e07729fd7e92b5b8e11e399c,0x6e29fd7eb0eefd33200b60fd8af11990e69fd7ec0e177fd8c0770e9c60fd8b011990e09fd7ed0e11e129fd7ee291e3771e177655600110330]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13:List (List Nat):=[[yd,y24,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2n,y2,y7],[y3,y4,y0,y6,y1,y2n,y2],[yd,yV,y4,y0,y6,y1,y2,y7],[yd,yV,y4,y0,y6,y1,y2],[yd,yJ,y3,y0,y6,y1,y2,y7],[yd,y3,y4,y0,yg,y1,y2,y7],[yd,y3,y4,y0,yg,y1,y2],[yG,yd,y3,y4,y0,y6,y2,y7],[y64,y3,y4,y0,y6,y1,y2],[y65,y3,y4,y0,y6,y1,y2],[yd,y3,y4,y0,y2b,y6,y2],[ya,y3,y4B,y6,y1,y2],[y3,y4,y4B,y6,y1,y2,y7],[y3,y4,y0,y6,y1,y2,yam],[y3,y4,y0,y6,y1,y2,yan],[ya,y4C,y3,y6,y1,y2],[y4C,y3,y4,y6,y1,y2,y7],[ya,y3Q,y3,y0,y1,y2],[y3Q,y3,y0,y1,y2,y9],[y3Q,y3,y4,y0,y1,y2,y7],[y3,y0,y6,y1,y6D,y9],[y3,yao,y4,y0,y6,y1,y2],[y3p,y3,y4,y0,yg,y1,y2],[ya,y3,y0,y1U,y6,y1,y2],[y6s,y3,y0,y1U,y6,y1,y2],[y3,y4,y0,y3O,y1U,y1,y2],[y3,y4,y0,y3O,y1,y2],[y3,y66,y0,y6,y1,y2],[y3,y0,y6,y1,y2,yy,yw],[y14,ya,y3,y0,y6,y1,y2],[ya,y3,y0,yP,y1,y2],[y3,y0,y6,y1,yw,y9,y7],[y14,y3,y0,y6,y1,y2,y9],[y3,yF,y0,y6,y1,y2,yw],[y3,y0,yP,y1,y2,y9],[yV,y4,y0,y6,y1,y2,yw],[y3,y4,y6E,y6,y1,y2,y7],[y14,y3,y4,y6,y1,y2,y7],[y3,y4,y0,yP,y1,y2,y7],[y3,y4,y0,yg,y1,y2,yw],[y1f,y4,y0,y6,y1,y2,yw],[yh,y14,y3,y4,y6,y1,y2],[yh,y3,y4,y0,yP,y1,y2],[y14,y3,y67,y0,y6,y1,y2],[y14,y3,y4,y68,y0,y6,y2],[y3,y0,yP,y4x,y1,y2],[y3,y4,y6t,y0,yP,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13:LN true stop_T 7 stop_d_7_13:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1138 92 [0x1e46e00e06e21e077007e1fd8c3fd333fd8c6010fd8c7fd3340e03b6e7fd333fd8bbfd333e1fd8c1fd333001010656513b6e000b6f19f19110e2fd7ef3fd8c4f,0xd335fd8c806fd3360010101600660c3e1fd7f0c3e21fd335fd8bdc3c300b6c30b3fd33700fd8c611fd7f4fd8c8fcb0fd8c9fd3380e0fd8b8600fd8c7fd7ef6d0,0xfd8c5fd339fd8c90fd017006e0fd339e0600fd1a06e200c3e2fd7f0c3e29fd339fd8bec3c30066dbc30e013f19fd7f5c33b817c3fd1010e21e00170e260501e1,0xe4fd33afd7f6fd33afd33a0e3100117e0100165560e037e429fd7f82900fd33b7e0007e3001e001e0fd33cfd33c0e0fd33cfd7fafd33cfd33c0011fd8bf110e,0x51ee7e10e1b0ed1ef00b0b007e40e710b80e1107100170e51101b6001e00ea10b8001e307e00e31b660fd8ca0050bd1e30e810b3001e960fd8cb0050bd1ef807,0xe10e11e9b0ef0007e400101e00e410b30e1107001ef307e1b0e31e507e00e11e30e11e9b5e3100117e80e1107ef00b8ef1011001060fd8cc0050f1c0e010e310,0xb8001e307e20e11e40e0b5ef20101017e0b5b500b8ebb5b507ef300e41e606fd8cc005bd01e80b8001e10e0fd33de00e39fd8cd9e0fd8cc9e40e190e3667070f,0x500e9fd33efd33e7e10fd33efd8cefd33ee2107e407010e9fd33ffd33f7e10fd33ffd8cffd33fe27e50e7fd340e30fd8cf006e19e1fd10ce090d00e26060e26d,0x266f5266060e2fd340e2fd8cefd340e7dae3fd10c090d00e269e87e10e1fd341fd7fcfd341e17ea17ebfd341e17ef200fd342fd7fefd342fd3420e17e20e4b2b,0x2fd3420fd8d000f4e0f4e1007e107e10fd343f28e40b2b2fd34400b0e001e00e0fd116fd1160e2fd344fd7fffd344fd3440b000b0e1f3ee08b2fd8d1b2f84e5f,0xd8d0f84e00e1b0ebfd8d20b20b0e10e1b0e10b2fd8d3b20b0e00e0fd346fd801fd346fd34600fd347fd34700fd8d400fd346fd3467700b30e1fd8d50fd347e00,0xfd3460fd8d600c40c4fd3460fd8d700100f2ad5070e0b30e1fd01e0fd01efd01e0e5b2b2990b5e00170070e37e00110e0fd348fd802fd348fd3480e1fd8d50e,0x2fd3480fd1160fd349fd803fd349fd3490e377fd34ae10100f500e6fd349fd3490fd8d800fa90fa9100fd3310e32b5ee20b20b5e100fd8d600b7f84fd8d8f84e,0x12b5e002e18f84e0fd34b0b5e48b7f3e09fd8040e7fd34c0fd8d40e3fd34dfd34d0e0b60e510b30e1101e00e999001770e410fd34efd806fd34efd34e0e1fd34,0xf0fd8d50ef00fd8d9fd350fd3500fd8d60050f3e0080f8422880e3f4df4d20fd8da0050ba80030e09fd8040e7fd3510fd8d700cb00fd3510e3f4df4d60fd8da0,0xc00fd8db900db0e29e00e560fd8dc0ee99001e10fd352fd807fd352fd3520e23300fd8dc05f3e008f840e020508030e6fd8ddfd35300228e00e5fd116fd1160,0xe0b2b2fd35400b0e007e00e3fd354fd808fd354fd3540e97e001103e10fd355e00e4fd355fd809fd355fd3550e325255be22c1eb2552f84fd8def84e18c1e02f,0xd8d9fd8dd25f3ef3e25252e18e3fd2bc8fd8df8e22e482f8452f3e2fd356fd8d22e25002338822fd8e02e0b702e4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14:List (List Nat):=[[y3,y4,y0,yP,yap,y1,y2],[yaq,y3,y4,y0,yP,y1,y2],[yar,y3,y4,y0,yP,y1,y2],[yC,y3,y4,y0,yP,y1,y2],[yc,y1f,y4,y0,y6,y1,y2],[y3o,y3,y4,yu,y6,y1,y2],[y3M,y3,y4,y0,yu,y6,y1,y2],[ya,y3,y0,yu,y6,y1,y2],[y4f,y3,y0,yu,y6,y1,y2],[y3,y0,yu,y6,y1,y2,y9],[y3,y4,yv,y0,yu,y6,y1,y2],[y3,y4,yu,y6,y1,y2,y7],[yh,y3,y4,yu,y6,y1,y2],[y3,y4,y6a,y0,yu,y6,y1,y2],[yG,y3,y4,y0,yu,y6,y1,y2],[yc,yV,y4,y0,y6,y1,y2],[yc,y3,y4,y0,y1o,y1,y2],[yc,y3,y4,y0,y6,y1V,y2],[yo,y3,y4,y2d,y6,y1,y2],[y3,y4,y2d,y6,y1,y2,y7],[yc,y1F,y4,y0,y6,y1,y2],[yc,y3,y4,y6b,y0,y6,y1,y2],[yc,y3,y0,y6,y1,y2,yy],[yc,y3,y0,y6,y1,y9,y7],[yc,y3,yF,y0,y6,y1,y2],[y3,y4,y6c,y0,y6,y1,y2],[y6d,y3,y4,y0,y6,y1,y2],[yc,y1e,y4,y0,y6,y1,y2],[y6e,y3,y4,y0,y6,y1,y2],[y6f,y3,y4,y0,y6,y1,y2],[yc,y3,y4,y0,y6,y1,y2e],[yc,y3,y4,y0,yg,y1,y2],[yc,y3,y4,y1M,y0,y6,y1,y2],[ya,y3,y0,y2X,y6,y1,y2],[ya,y3,y2X,y6,y1,y2],[y6F,y3,y0,y2X,y6,y1,y2],[y6F,y3,y2X,y6,y1,y2],[ya,y3R,y3,y6,y1,y2],[yas,y3R,y3,y6,y1,y2],[ya,y6G,y3,y0,y1,y2],[ya,y3,y0,y6,y6H,y2],[ya,y6I,y3,y0,y6,y2],[yat,y3,y0,y6,y1,y2],[y3,y0,y6,y1,y2,yy,y6g],[y4h,y3,y0,y6,y1,y2,yy],[y3,y0,y6,y1,y2f,y2,yy],[y1X,y3,y0,y6,y1,y2,yy],[y3,y1a,y0,y6,y1,yy]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14:LN true stop_T 7 stop_d_7_14:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 836 88 [0x220e55e1f3e0055f840e020e1558030e22553355f6355f3e5e0f8455200553e058fd8e18fd8e250225e0b2e15e0020e58f84f8405f3e0e02e03e008fd8e380e4,0x2e302e2d7228f84f8425f3e200fd8e40023382e1fd357fd8d32e500110e26e00e16e10e6fd8e50e5fd8e6fd80b17fd119fd119d40d40e6fd358fd80ffd358fd3,0x5800fd358fd3580fd35900fd358e110b00e4fd119e00e6fd35afd810fd35afd35a0e1fd35ae170fd35b0e9fd35cfd811fd35cfd35c0e3fd8e70e190b2010b50e,0x4701100770fd35dfd35d0fd119fd81217b6b60e1fd35efd813fd35efd35e0e3fd35f0fd8e70e19e10e310eefd360fd814fd360fd3600e19e3fd361fd361fd815,0x17300100fd8e8fd81617733010e466006fd8176e20e46060e26e2060e16fd8176e20e410770e16e20770e06fd8186e20e8fd8e50ef309e20e41e0077116e2133,0x6e20fd3627e010301600fd81a7e00e1fd363e110770010770fd363fd81cfd363fd3630e17e00e17e00e0fd8e70e0fd364e110f2a01070e4b50e0fd364fd81efd,0x364fd364fd365fd3650e1fd364fd364770fd365e00e2b5c50c5c50e010fd366fd3660e1fd367e110fd3310e1fd367fd81ffd367fd3670e177fd366e10e2f82f8,0x20e29fd8200010070e560501030e67e310016e3037e06726fd82166fd3687e7116e21336e40fd3697e0007e90e160501030e39fd8220eb7fd36a0010770e16e2,0x30e16fd8236e00e69e20e0109fd8240eb7c6006060e26e2060e16fd8176e20e21030e0fd827770fd12870f280ebfd36be17e5fd36be1107e9f287eb0e1b0ebf,0xd36be17ef800fd128e10ebfd36ce17e5fd36ce17ebfd1287eb0e1b0ebfd36ce17ef901ec7e10e11e9b0ef0007e61ec7e10e11e9b0ef0007eefd12c7e7b0e3fd2,0xc5e90e17efa0fd12d7eb0e1b0ebfd36de17efc01e47ef200e1b0e71e507eb17eb0e1b0ebfd36ee17ef200fd36ffd832fd36ffd36f070e955fd36f0fd8e900f4e,0xf4e1007e10fd8ea70771001fd370e117e0fd1cc7fd8eb00c7fd370fd833fd370fd37070077fd1cce0770e71001e5001e001fd371e21e20e0100110011001100,0xf56f5611f4ef4efd3720e07e41f56e21fd3721e47e117e80e1fd373fd834fd373e11e17e31e87fd8ec1ed7e5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15:List (List Nat):=[[yh,y3,y0,y6,y1,y2,yy],[yh,y3,y0,y6,y1,yy],[y1e,ya,y3,y0,y6,y1,y2],[y3,yau,y0,y6,y1,y2],[ya,y3,y0,y6,y1,y2,y2V],[ya,y1y,y3,y0,y6,y1,y2],[y24,ya,y3,y0,y6,y1,y2],[y3,y2m,y0,y6,y1,y2,y7],[y3,y2m,y0,y6,y1,y2],[ya,yV,y3,y0,y6,y1,y2],[ya,y3,y0,yg,y1,y2,y7],[ya,y3,y0,yg,y1,y2],[y1j,ya,y3,y0,y6,y1,y2,y7],[ya,y1f,y3,y0,y6,y1,y2],[ya,y1x,y3,y0,y6,y1,y2],[ya,y3,y0,y6,y6J,y2],[ya,y3,y25,y0,y6,y2],[y3,y0,y6,y1,y6h,y2],[y2F,ya,y3,y0,y6,y1,y2],[ya,y1F,y3,y0,y6,y1,y2],[ya,y3,y2b,y6,y1,y2],[ya,y3,y1M,y6,y1,y2],[yav,y3,y0,y6,y1,y2],[ya,y3,y0,y2Y,y6,y1,y2],[ya,y3,y2Y,y6,y1,y2],[ya,y3,y3S,y6,y1,y2],[y1e,y3,y0,y6,y1,y2,y9],[y3,y0,y6,y1,y9,y2l],[y3,yv,y6,y1,y9,y7],[y3,y0,y6,y1,yaw,y2],[y3,y0,y6,y1,y2,y2V,y9],[y3,y0,y6,y1,y2V,y9],[y1y,y3,y0,y6,y1,y2,y9],[y3,y0,y6i,y6,y1,y2],[yS,y3,y6,y1,y9,y7],[yV,y3,y0,y6,y1,y2,y9],[y3,yF,y0,y6,y1,y2,y7],[y3,yF,y6,y1,y2,y7],[y3,y0,yg,y1,y2,y9,y7],[y3,y0,yg,y1,y2,y9],[y3,y0,y6,y1,y9,y7,y1P],[y1j,y3,y0,y6,y1,y2,y9,y7],[yV,y3,y0,y6,y1,y9,y7],[y3,y0,y6,y1,y9,y7,yR],[yo,y3,y0,y6,y1,y9,y7],[y2c,y3,y0,y6,y1,y9,y7],[y3,yF,y0,y6,y1,y7],[y3,y0,yg,y1,y9,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15:LN true stop_T 7 stop_d_7_15:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1333 47 [0xe310101e20011001e00e4101e407e10e0fd374e001ef70701e0fd6201fd374fd835fd374e11e170fd1cc01e2fd3741e8771e07fd374e01ebfd375e10e01e107,0xe31e07711b0fd375fd837fd375fd37510017701e07e11e5b0ef001edfd8ed1ef30b0b00fd376e001e37e01e3b0e41fd3771e37e5fd377e11ed0e5fd378e11e10,0xe4fd378fd839fd378fd378110e01001e7fd379e11e10e1110e2fd379fd83bfd379fd379010e010e7f07f0700f07e0001e0fd37afd37a770e3fd37a0fd8ee00fd,0x37ae0100fd8ef001f50e10e1fd37afd83cfd37ae110fd8bc0e2110011fd37ae11f50e4b91e20101e300101fd37ae407e100fd37be10e7fd37cfd83efd37ce210,0xb00e7fd8bd00cbcb00cae10fd8ee0e5fd1390fd37dfd37d0e3fd139e0fd30400fd8f000cae3cbfd139e0cae4cbcae00e1fd8f1fd83e0c0fd8f20fd3040fd8be0,0xe2fd139e00fd37e0fd37e0e2fd304c0fd8f3c00fd139fd37e00fd37de001e0fd8ef07fd8f0fd37f0e010f281e30e6b2b2fd38001e00e4fd380fd840fd380fd38,0x1007e10e6fd381e1107e30e0fd381fd843fd381fd3810e07e6fd18817ea0e1b0eb10101010e27ef401e47e50e1fd382fd844fd382e10e11ef207e50e1fd38,0x3fd845fd383e11e50e11ef8007ef500e1fd384e11e10e21e00e2fd384fd847fd384fd384110e11e57e11e1fd385e1001107e011b0fd385fd849fd385fd385117,0xe51e87e10e1fd386fd84afd386e11e1fd8bf10e11ef00fd386e301ef507e11e1fd387fd84bfd387e11e17e11ed7ef1017eb0e1b0eb10101e20e017e90fd19710,0xfd1360eb10101e20e0fd388e11e6007e0fd13617ea0e1b0ebfd388e1107efb01e87e10e1b0eb1ed07e810019b2b299007e91129fd8532b5e37e000b37fd8f477,0x117e11b3e09fd854fd389e117e81b3ef1017efb0fd8f479fd855fd38ae117fd8a87e4fd8f5d1fd8f6d117e1fd38a17e7fd8f77e59fd8f8fd38ae117e2fd8f97e,0x1fd151e01e3b5ef001efa00fd38be01e7b51e0b5e91b3e67fd38ce417e51e07e11b5ef301b3e571b3e81b5e0fd38ce51b5e81e20e090b20107e70e09fd856001,0x1007700fd8fa0e2110e07e19fd8570fd38de0107e41011010101e20b87ef21fd8fa7e2fd38e17ecb49fd8580fd38ee017e0fd8c07e20e117e0fd38ee4fd8fbfd,0x38ee117e5fd8fc7fd163e0110e49fd85900b2c4010b50e1b3b300fd37be10e2c3e0fd8d4c3c30e1d1d10fd1690eb1e10d51e10710101e70fd148e1fd38fe10fd,0x8fd00fa90fa901e70f50f50fd38ffd85bfd38fe110fd8c20e61fd38fe01e2f07f0710fd1487e1fd38fe5fd8fefd38fe107e100fd8ff0110e99e10e2da0cafd8f,0xecaca0e0c4f240c4e00fd900f650900fd9010cb00cbe2cae00e19fd8590c3fd902c3c30c30e0fd8d700dacae190c4090f240e0c400dacafd8fdcae19e3c499c4,0x9cae009fd90399da9cae1cbcbb8d1e8997e0b8e47e10107e0fd391fd391fd900fd903fd391e37e2f2ae07fd176e017e401e0077b3b30107fd8fffd901fd392f2,0xab800fd17e10e1b30e0700fd393fd85dfd393e210f2a0fd37be10e3fd6230e0fd8c400fd90400fd393fd393fd8f500fd37be00e2d1fd169e10e1fd394fd860fd,0x394fd39400fd9040e1fd394fd394d1d10fd395e00e1fd8d5fd3940fd90500fd3940fd90600c40c4100f2afd16be10d50d50070b30e3fd8e700c4e00fd396fd90,0x700f2afd908f2a01b8007b3b30d5d50e2fd396fd861fd396fd3960e1fd396fd396fd8f600fd397e00e2d1d40d4d40e3b4b400b300c4e00fd398fd90900f2afd9,0xaf2a01b8077fd3990e3fd6240e0d1e10fd398fd398d1d10fd399e000fd3980fd90b00fd16fe101e5fd38ffd862fd38fe11e10e11eafd90cfd8ec1e7fd1481e1,0xfd38ffd90dfd38fe11e10f6700fd6250fd90efd85d0f49fd90f0f650fd8c50cae100fd90500fd90bc4e10daf24fd8f80f240fd8fbcafd90dcae30dadaf65f49f,0xd910f49cae1c4e0cae1f650fd9110fd912fd913cbe4caca]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16:List (List Nat):=[[y3,y0,y6,y1,y9,y7,y2r],[y1j,y3,y0,y6,y1,y9,y7],[y1f,y3,y0,y6,y1,y2,y9],[yh,y3,yF,y6,y1,y2],[yB,y3,yF,y0,y6,y1],[y3,yF,y0,y6j,y6,y1,y2],[y3F,y3,yF,y0,y6,y1,y2],[y3,yF,y0,y6,y1,y2,y1P],[y1F,y3,y0,y6,y1,y2,y9],[y3,y4,y0,y6,y1,y2,y6k],[y1e,y3,y4,y0,y6,y1,y2,y7],[y1e,y3,y4,y6,y1,y2,y7],[yh,y1e,y3,y4,y6,y1,y2],[yax,y3,y4,y0,y6,y2],[y3,y4,yv,y6,y2f,y2,y7],[yV,y3,y4,yv,y0,y6,y1,y2],[y1J,y3,y4,y0,y6,y1,y2,y7],[y1J,y3,y4,y0,y6,y1,y2],[y3,y4,yv,y0,yg,y1,y2,y7],[y3,y4,yv,y0,yg,y1,y2],[yV,y3,y4,yv,y6,y1,y2,y7],[yo,y3,y4,yv,y6,y1,y2,y7],[y1J,y3,y4,y6,y1,y2,y7],[y3,y4,yv,yg,y1,y2,y7],[y3,y4,yv,y6,y2,y7,y2r],[y3,y4,y0,yg,y1,y2f,y2],[y3,y4,y0,y6,y1,y2,y2V,y7],[y1X,y3,y4,y0,y6,y2,y2e],[y1X,y3,y4,y0,yg,y1,y2,y7],[y1X,y3,y4,y0,yg,y1,y2],[y3,y4,y0,y6,y1,y2,y6l],[y1y,y3,y4,y6,y1,y2,y7],[yh,y1y,y3,y4,y6,y1,y2],[y3,y4,y0,y6,y1,y2e,y7],[yS,y3,y4,y0,yg,y1,y2],[yS,y3,y4,yg,y1,y2,y7],[y1j,yS,y3,y4,y6,y2,y7],[y3N,y3,y4,y0,y6,y1,y7],[y3N,y3,y4,y0,y6,y1],[y3,y4,y1a,y0,yg,y1,y7],[yV,y4,y0,y6,y1,y2,yR],[yJ,yV,y3,y0,y6,y1,y2],[yV,y3,y4,y0,yg,y1,y2],[yV,y3,y4,y0,y6,y1C,y1,y2],[ym,yV,y3,y4,y0,y1,y2],[yG,yV,y3,y4,y0,y6,y1,y2],[yJ,y3,y0,y6,y1,y2,yR],[y3,y4,y0,yg,y1,y2,yR]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16:LN true stop_T 7 stop_d_7_16:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1023 85 [0xe9b8007fd8f90e0b8e10e07b8fd39bfd39b0fd91100fd39b0fd91400c40c410e0b80b80fd17afd17a0b80d5001e2f2a00d1e00b4b47e0fd392e100b8e4d1e4b,0x8fd3927007fd8fc1b8e17fd392fd912fd913fd392fd3921010b8fd17ee01e10e1b2b299b5b510e37e00b3f280e0fd39cfd863fd39cfd39c0e41ef30f071e1fd3,0x9dfd864fd39de11e10e11ef000fd39de001e00e11fd0341b90fd14810fd39ee001fd148e11e5fd39efd865fd39ee11efb00e4fd39ffd869fd39ffd39f01e1055,0x10fd3a0fd3a00e7fd39ffd915fd39fe21e10e111001e1fd3a1e11e10fd3a2f50e0001e0fd86afd3a1fd86bfd3a1fd3a11e2fd166e011f50e0f82e71e27fd037f,0xd0371e57e101e0fd3a3e41e00e01e20019b2b29907e71129fd86c2b5e17e0b8e31129fd86d29766010fd3a47e410106565001376011600311fd86e63fd3a57b3,0x170016fd14b00119e007e2c3b6b6729fd86f29900177c3b677fd8f477fd3a57c3fd3a677001e87e09e001e0001129fd8702990017e31efa03e71e9b3b31e70fd,0x3a7e00e510b30e11fd3a81e00e4110e2106079fd0260e060fd3a901e0fd3aa7b317001fd916fd3ab00160061e27e265560e01e5fd872fd3ab001e17e0b31e471,0xe077fd3acfd37df24fd3acf24fd91600fd1a0fd0260060609fd917009cacb9fd3acfd37e9e0db69e809e7c39fad00c30fd8f5fd3a971fd918fad9b61f9efd874,0xfd8f6fd220c3e207e4fd875fd3ab0077fd8f777fd3aae077fd919fd3ab7e00101e09c39fd91a00fd3ac9fd8f899fd3acfd37dfd37d9e3fd9199e0fad9e00099f,0xd1a00e377fd8f9770e17fd3ad7070fd91b0e51e00e7cb0cb00ca0ca0e090e1c0e3dbdb0e1b317e0fd91cfd1591e001e091e10eefd3ae0099f24fd3aff24fd029,0x6006cbcacacb9e0c4c460e0fd91cdb0d0e1fd3affd37ef24fd3af9009dbc0dbfd3b009fd8760e510e510070e160fd91d0050bd10030e19e30e09fd87700110,0xe177fd8fa770ed9e309fd87800110eb10b30e1100170e51fd3b1fd3b10fd91e001e00e01e00e3cae00cbcb0e09e5fd91e9e0da0e69e009e30e19e70da0e1fd3b,0x20fd8fb0e19e00e090e0b60fd91b009e10e577fd8fc770e61b3e00e91e30b3b30fd3b30fd91f00fd3b3e01e10e11e1b3e3fd3b3e11e9fd3b3fd87afd3b3e11ef,0xc00e1ca0ca0e7fd91f00fd167fd1670fd3b00fd3b4fd881fd3b4fd3b400fd92000fd3b50fd9040e8b60070010fd37bfd37b0e7fd3b6fd882fd3b6e210fd3370e,0x7fd8c80e16060e36face206060e76fd921060e39fd17910330e06022bd22fd9212e3f7c2020e22020e52e00e11003069fa513c30e1b2b2d40e0b2fd895b2e300,0xb2b2fd922b2e1f4f100fd3370e2c0fd881c0c00e1fd3b70fd90500cb0cb00ca0ca0e1c0c0fd923900db00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17:List (List Nat):=[[y3,y4,y0,y4y,y1,y2,y7],[y3,y4,y0,y1o,y1,y2,y7],[y3,y4,y0,y6,y10,y2,y7],[y3,y4,y0,y6,y1V,y2,y7],[yo,y2c,y4,y0,y6,y1,y2],[yo,yJ,y3,y0,y6,y1,y2],[yo,y3,y4,y0,yg,y1,y2],[yo,y3,y4,y0,y6,y1C,y1,y2],[y1K,y3,y4,y0,y1,y2,y7],[y3,y4,y0,y6,y3j,y2,y7],[y6u,y3,y4,y0,y6,y2,y7],[yJ,y2c,y3,y0,y6,y1,y2],[y2c,y3,y4,y0,yg,y1,y2],[yJ,y3,y0,yg,y1,y2,y7],[yJ,y3,y0,yg,y1,y2],[yJ,y3,y0,y6,y1,y2,y2r],[y1j,yJ,y3,y0,y6,y1,y2,y7],[y1j,yJ,y3,y0,y6,y1,y2],[yh,y3,y4,y0,yg,y1,y2],[yh,y3,y4,y0,yg,y1,y7],[ym,y3,y4,y0,yg,y1,y2,y7],[y19,y3,y4,y0,y1,y2,y7],[y3,y4,y0,y6K,yg,y1,y2,y7],[y3n,y3,y4,y0,yg,y1,y2,y7],[y3,y4,y0,yg,y1,y2,y7,y1P],[yG,y3,y4,y0,yg,y1,y2,y7],[y3,y4,y0,yg,y1C,y1,y2,y7],[y3,y4,y0,yg,y1C,y1,y2],[y3,y4,y0,yg,y1,y2,y2r],[y4D,y3,y4,y0,yg,y1,y2],[y1j,y3,y4,y0,yg,y1,y2,y7],[y1j,y3,y4,y0,yg,y1,y2],[ym,y3,y4,y0,yg,y1,y2],[y3,y4,y0,yg,y6x,y1,y2],[y19,y3,y4,y0,yg,y1,y2],[y19,y3,y4,y0,y1,y2],[yay,y3,y4,y0,yg,y1,y2],[y3,y4,y0,y6K,yg,y1,y2],[y3,y4,y0,yg,y1,yaz,y2],[y3n,y3,y4,y0,yg,y1,y2],[yaA,y3,y4,y0,yg,y1,y2],[yaB,y3,y4,y0,yg,y1,y2],[y3,y4,y0,yg,y1,y2,y1P],[yG,y3,y4,y0,yg,y1,y2],[y1F,y3,y4,y0,y6,y1,y2,y7],[y3,y4,y2b,y6,y1,y2,y7],[y3,y4,y1M,y6,y1,y2,y7],[yG,y1j,y3,y4,y0,y6,y2,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17:LN true stop_T 7 stop_d_7_17:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 1164 35 [0xe7fd3b80fd9060050fd3b8e10fd9229e10e360c40050bd90030e9fd3b90fd90700fd3b9e30fd9249e10e360c400fd16ce0900d00e2fd3bafd896fd3bafd3ba0,0xfd59b0e1300fd3bb0fd90800fd3bbe30fd925fd3bafd3bab6b60e360fd92600fd3bae0b6e10e910b8001e307101e20e060fd92700fd21c0fd21c1e300fd9200,0xe43e00e56fd9280e4fd397f280e3b2f4ff4f0fd3bcfd92400fd337fd925fd3370170e4fd3bcfd897fd3bcfd3bc0e1cae00cbcb0e06fd92966dbfd926db09fd92,0x700f9f06f7c660e171fd17993b61fd89800fd92afd3bd99fd92b060d20050fd16e0e1fd6270b6b60e1300fd9280e0fd3bd0fd9090050fd3bde10fd92c990e390,0x30e9fd3be0fd90a0050fd3bee10fd92dfd3bffd3bfb6b60e3fd3bf0fd92e0050fd3bfb6e10e01e50e610b8001e30710e490fd92f0050fd3c00e0b2e30e5770e,0x1b2f4ff4f0b2fd92cb2b2fd337fd92dfd33701770e7fcbfcb0b2b20e0cacacb0e0dada0e1c4e006d200dbfd92edb09fd92f90e7c0fd9300d0d00e0fd3c10fd90,0xb0e5cae10cb0e5f4f0fd37dfd37d0e3f4fe0f6500fd93100cae6cbe0cae5cbcae00e1fd932fd8820c0fd9330f650fd8c90e2f4fe00f240f240e2f65c0fd934c0,0xf4ff2400fd37de00e11e00e7b80070e37fd3c2fd3c20fd93500b20f4f70e1771107fd931fd3c3007e1fd33700fcbe007e1fd3c3e10e07e117e1b8fcbe2b8fd3,0xc37007e20e2cbcb00caca0e060c4c490db0ea9e20e0fd171fd171fd3b0e3ca0e1c40e7fd1710fd1a00e0fd171fd1710fd3b0cacb99fd9360fd937c0e2fd90efd,0x3c4fd93299facc000fd16cc0e1bd00fd16ce00e1fd9210e1fd93000fd3c50fd90f00fd3c5e30fd933fd91a0e4fd93800d000f65fd3c6f659e0fd2b2fd2b2c0e0,0xfd2d3fd2d3fd910fd3c7fd9349fd17ddb9fd900fd3c8fd37de1fd0389dbfd3b090db00fd939900fd91cf65fd3c9f659fa59fd93af65fd3caf659e0fd179db009,0xfd9389060e0fd3cafd3049cacb9e10db0e069ea0e7fd3cb0fd91100cb0cb00ca0ca090e3c0e1f1cdbdb0e2fd93b0e0fd93c00cae00cbcb0e09fd0bb09e0fd91e,0x90e699099fd912fd3ccfd9310fd17d00fd3b06006cbcacacbdbdb0dada9e0c4c460e0fd91cdb0d0e1fd3ccfd8f0fd3ccfd901fd913fd3ccfd3cc9009fd3b0fd3,0xb0dbc0dbfd93a6e1cae06cbcb600fd1a00069e3fd93d9e0dac0c006fd93e66fd88369e1fd3c4fd8f1fd3c4e19e00fac069e406fd93e6e10060060e366f526060,0xe26e0cacacb600c40066dbfd93fdb69fd9409c3e2fd883c3e0fd3c5c06fd3c5e0c3e00fd16c06d0d0c00c3e1fd883d2c3fd3c5e0200fd16c2d0fd941d0fd942f,0xd94302e1020e22020e2fd3c5e2fd8f2fd3c5e3fd902fd3c5e0fd9170d00e3d0fd944d0e1cacacb0e0dada00fd94506d2669fd9469e0fd9479e10e26060e36e5f,0xd3c6fd3046cacb69e00fd2b20c0c06e09e9c06e0060c0c09cacb9e1c0e39e90066cacacb660dada6fd2d3e169e36e0fd3c7fd8f399c0c06e09e20fd948096fd9,0x499cacacb900c49e6c066c0c09e0c0e1990066cacacb6d7e169e36fd3cdfd37e9e4d0e4fd3c8fd37de0fd903fd37de4db9fd3b0fd3b00db09ec0069cacacb900,0xfd1a0fd1a09e5fd9449c3fd3c9fd3049e0fd3b0fd3b09e210300c61fd89963b8176fd1930e510b80e1107100170e51101c0e01e00e01c3fd89afd3ce771e0771,0x9e4fd939fd3ce1e10e011b817fd93afd3cf]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18:List (List Nat):=[[y4l,y3,y4,y0,y6,y1,y2,y7],[y3,y4,y0,y6,y1C,y2,y2r],[y3,y4,y0,y4z,y1,y2,y7],[y6v,y4,y0,y6,y1,y2,y7],[y6w,y4,y0,y6,y1,y2,y7],[y3,y4,y0,yaC,y1,y2,y7],[y4D,y1j,y3,y4,y0,y6,y2],[y1L,y3,y3m,y0,y6,y1,y2],[yh,y6y,y3,y4,y0,y1,y2],[y1L,y1f,y3,y0,y6,y1,y2],[y1f,y3,y6n,y0,y6,y1,y2],[y3,y4,y0,y6o,y6,y1,y2],[y6p,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6q,y6,y1,y2],[y6r,y3,y4,y0,y6,y1,y2],[y6L,y3,y0,y2Y,y6,y1,y2],[y6L,y3,y2Y,y6,y1,y2],[yaD,y3,y3S,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18:LN true stop_T 7 stop_d_7_18:=lSF (nl:=1154) (nx:=stop_x_6) (dH stop_P 372 120 [0x11330b6fd89b6b6b81776fd3d00ef001c0e010fd94a0e9fd3d10fd91400fd3d1e30fd9359e10e360c400c0c0bd90030eb10b8001e307100170e51b690fd93b0,0x50fd3d21e3030e910b8001e307101e20e060fd93c00c0c0fd3d31e40e610b8001e307101e20e060c400c0c0bd1e4b6fd94ab6e10ea11990e310fd94b1e00e21,0xe0b2fd89cb2e00e0110e1b2fd94cb2e0fd18301e10e110e06050e35fd3d4fd3d404fd94c4e50e040e64e2010f281e00e5b2b2fd3d501e00e4fd3d5fd89dfd3d,0x5fd3d50e41e00e16e1b8e00e46fd89e660eac0fd8a1c0e11e3070e360501e10e517701e306e2133010e46fd8a2660e91e20c0fd8a3c0e11e3070e26fd94d005b,0xd01e10e11e76e31330e03301126fd8a4661e1b31c3c37e30fd197e10ebb80b807e5c0e1107e9fd1977eb0e1b0ebc0e17ef801e87e10e1b0eb1ed07e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13))) ++ ((stop_d_7_14 ++ stop_d_7_15) ++ (stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18)))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa (LNa stop_l_7_0 stop_l_7_1) (LNa stop_l_7_2 stop_l_7_3)) (LNa (LNa stop_l_7_4 stop_l_7_5) (LNa stop_l_7_6 (LNa stop_l_7_7 stop_l_7_8)))) (LNa (LNa (LNa stop_l_7_9 stop_l_7_10) (LNa stop_l_7_11 (LNa stop_l_7_12 stop_l_7_13))) (LNa (LNa stop_l_7_14 stop_l_7_15) (LNa stop_l_7_16 (LNa stop_l_7_17 stop_l_7_18)))))
def stop_x_7:=t16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7:882=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y8,yK,y3,y4,y0,y6,y1,y2],[y8,yK,y4,y0,y6,y1,y2],[y8,y3,y4,y0,y6,y1,y2],[yK,y3,y4,y0,y6,y1,y2,y1N],[y3,y4,y0,y6,y1,y2,y1N],[y3o,y3,y4,y0,y6,y1,y2],[yaE,yK,y3,y4,y0,y6,y1,y2],[yK,y4,y0,yn,y6,y1,y2],[yK,y5,y3,y4,y0,y1,y2],[yK,y1q,y3,y4,y0,y6,y1,y2],[yc,yK,y3,y4,y0,y6,y1,y2],[ya,yK,y3,y0,y6,y1,y2],[yK,y3,y0,y6,y1,y2,y9],[yK,y3,y4,y0,y6,y1,y2,y7],[yK,y3,y4,y6,y1,y2,y7],[yh,yK,y3,y4,y6,y1,y2],[yB,yK,y3,y4,y0,y6,y1,y2],[y5,y4,y0,yn,y1,y2],[ya,y3,y0,yn,y6,y1,y2],[y3,y0,yn,y6,y1,y2,y9],[y3,y4,y1a,y0,yn,y6,y1,y2],[y3,y4,y0,yn,y6,y1,y2,y7],[yh,y3,y4,y0,yn,y6,y1,y2],[yB,y3,y4,y0,yn,y6,y1,y2],[y3,y4,y0,y1g,y1,y2],[yM,y3,y4,y0,y6,y1,y2],[y8,y3,y11,y0,y6,y1,y2],[y6A,y8,y3,y4,y0,y6,y1,y2],[y8,y3,y4,y0,y6,yk,y2],[y3,y4,y0,y6,yk,y2],[y8,y3,y4,y0,yt,y6,y1,y2],[y8,y3,y4,y0,yt,y6,y2],[y3,y4,y0,yt,y6,y2],[y2U,y8,y3,y4,y0,y6,y1,y2],[y8,y3,y4,y0,y6,y1,y2,yq],[y3,y4,y0,y6,y1,y2,yq],[yo,y8,y3,y4,y0,y6,y1,y2],[yo,y3,y4,y0,y6,y1,y2],[y8,y3,y4,y0,y2p,y6,y1,y2],[y8,y26,y4,y0,y6,y1,y2],[y8,y5,y3,y4,y0,y1,y2],[y8,y5,y4,y0,y1,y2],[y8,y1q,y3,y4,y0,y6,y1,y2],[yc,y8,y3,y4,y0,y6,y1,y2],[y8,ya,y3,y0,y6,y1,y2],[y8,y3,y0,y6,y1,y2,y9],[y8,y3,y4,yv,y0,y6,y1,y2],[y8,yS,y3,y4,y0,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=882) (nx:=stop_x_7) (dH stop_P 2698 23 [0x1b3e11e03e0fd03ee13e21e0f410e01e331bdbdfd03e3e11bb1bb1e13e4fd03ed2fd03ee23e1636311b31bb113e011b3e01133fd03ee111f091e0fd043fd044e,0x1e9fd03e1ef60b3b31e9d31e4fd03ee11e6bdef161bb1e4f3fe01e7f41e1fd0461e0bbe71b3b31e4bbbb1e1bbf2fbbbb31f3fe0bbfaebbbbf1fbbf1f1e4bbfd,0x47e0bbe0f3ff43f3fe11bbb6b6f41f66bb0f5200f3703bbf18bb31fd047e1f85fd047e8f38f44fd047e91bb1bb1e3bb11bbbb3bbb411bbb41f3fe8f39f25f3f,0xe51b61f4111bb311b6b61e2f0d1ebbd1e0fd0491e7f3f1e5fd049f45fd049e11e1f41fd04a6fd04a1edb3b31ef00fd049e11e1bbbbf3fbbe31fd04bfd04b1e1b,0xbbbf2fbbe03bbf3ff3ffd04c1bb3e01e3bb1e4bb1bb1e4bbbb11bbe71f41b31e0bbbb11fd04cfd04c1e63f671e2fd04d3e11ec31e7b3b31e131e93ef00fd04de,0x13e1f1fe3bbbd3d23bdfd04ee53e8b1b7bbf43b1f45bbb73f1ff1ffd04efd04ef68fd04ee0f1fbbf69bbb1f463e1fd0512e13e4d23e9f533fd04ee2f86fd04ee,0x3f54fd04ee03e1b1bbf87b1f6abb3e11b4b4bbf41f371f411bbb4b46e0fd053e033fd054e13e1b4bbf41f66f41e231f41fd053fd04bfd04bf411e0f41bbf6bbb,0xf4111f41f1ff1ffd0543e56e13e2f41f41fd0530e41b4bbb466f18661f41f411fd055e016bbf88bb611fd056e13e36e0fd055e0336e23e0b4bb0f520e0b4336e,0x1f536e230e31ef90fd4e81e2f201e3fd0231e0fd0571e8f851e0fd0581f421e2fd057f86fd057e11e10e11e9f6c1e40fd057e01e10b3f201b3e2fd0241fd0240,0xfd05a1bf1fd05b1b3b3bf1b40b3f38f44b3e1b4b41b3e5f2eb3e2fd05af54fd05ae110b5b50e1b3ecfaff6db3e71fd05ae81b5101b3e11e0bb1e4bb1bb1e2bb1,0xb41bbf47bbe1d3bbe411fd05ee11f6c1b3b31e5bbb3b3bb1bb1e6bbe06bbfd4edbbbbf1fbbf1f1e3bbd3fd4ee1e2fd05fe21bf1e0bf1b4bb1bbb4bbfd4effb01,0xbbb31fd05ff87fd05fe11bbb6b60e33bbbb31b31b31e2b3b3faff6d1fd05ee5f6e1fd05fe5f6ffd05fe11b6101bbbbb61e431e431ef20fd05f11f211e6fd0601,0xeab41e1fd060f6afd060e11e10e11e7b3b31e30fd060e01e1bbbbf70bbe31b3b31e0bbbbfd05fbbf1ff1f61bb3e01e3bb1e4bb1bb1e2bb1b4bbe51b3b31e0bbb,0xb1f12f12f89f12e0f8afd00af8bfd4f83fd4f93e2fd4fafd4fbfd4fcfd4fdf12e2fd4fef12e23e2f12f12fd4fff12e03bd3e2fb1fb2fb3fd5033e7fd5043e21b,0xbbbfd062e0fd00bfd062fd062f42f201c9e01e2fd062fd505fd062e01f421bbf42e5c9fd4fec9e21bbf42e4f20f421c9e21e2bb1bbf42f42c9f71c9e511bbf42,0xf42fd064110fd058bbf42f42fb4f42f421c9e41b0e0b3f2eb30f2ee5f35fd4fff35e2f2eeaf20f2eb30b30b30b30e0fd50800f72b3fd50ab3b3fd062fd062f2e,0xf2ef35fd50bf35e5f2ebf0f2ef2efd05b0bf0b40f2ef2efd50cf2ee1fd062fd50dfd062e5f35e90b5e4fd00be0130e6fd067fb1fd067fd0671e0fd06211fd00b,0x1e6b3e01e10fd50e0c9c9fd0671e2bb10e3fd067fd50ffd067e21e1b40e7fd068fb2fd068fd068bbbbfb5bbe13bbbb1bbd5bbbbb3bbf07b30fd508001bbfd00b,0xbbbbb3bbfd062bbbbfd4eefd068fd068b6b610e3fd068fd511fd068e21bbfd06a1bbb4b4bbbb0f730e0b43bb3bbbbf18bbbb3fd068bbfd513bbbbc9bbc913131,0xe033001fd00b1e0fd0621e10fd51410101e2bb110e2fd06bfb3fd06bfd06b1e50b3b3110f21101e200fd06bfd515fd06be21e1b40e333bbbbfd516bbbbb3fd06,0x2fd062bb1fd00bbbe1b4bbbb3b433bbbbfb6bbc9c9fd06c1bb3e0bb1fd51811bbe4fd06cfd503fd06cfd06cbbbb1bbfd034bbbbb3bbfd06db30f720e6fd06cfd,0x519fd06ce21bbfd06e1bbb4b4bbbb0fd51a03ef40f81e2f71f81e7fd50bf81e0fd00ae0fd51b3e1fd50ffd511fd515fd5193e1fd51cfd51dfd51efd51f3e9fd0,0x70e4fd520fd070f0301010fb60f1801fd071e53ef50fd071fd504fd071e23e7fd070e2fb4fd070e7fd50cfd070e0fd071e13e100f7300fd51a3e10fd071e03e3,0xbbb3b3f20e1bbf42f42bbfd072e4bbfd073b0fd521b0fd522b0b0b8fd523b8fd524bbfd0750fd5250f570fd075f20f20b3bbbbb3bbf42e0b36f74fd072fd528f,0xd072e26bb6bb0e1b3f20bbbbb3f206b3fd072fd072f14e5fd529f14b3bbb3bbb3bbb3bb00fd52a0f8d06fd072e40b0b80e0313f751e0f14f1411f203e01bdbd6,0x63fd52d10e41fd073fd0731e033bb6e13e01e0bb0e56fd52e66110e2f093bbf16f16fd521f16fd522f16e33e0bbf2ce43fd52d3c2bbfd52f0fd5300fd5310f8e,0x3e2f093e4f2cfd533f2ce23e5f16e2fd534f16e7fd535f16e06bbf2cf2c3e100f580fd53703e10f2ce03ebf2cfb7f2ce23e5f16e2f59f16e7fb8f16e0f2ce13e,0x1fd53bfd53cfb9f3a3e1f2ce13e11e0b8e11e03e2f0fe11e03e3bffd53ffd540bf13e5f0ffd541f0ff0f3e11e7b81e6fba11bdbd6e01fbb10133113131e2fd07,0xafd523fd07afd524fd07ae33e4bbf0fe4bbbf0f5a0fbc0bf1363113e1113636f8ff0ffd547f0fe20e11fd07ae1fd548fd07ae7fd549fd07ae01e2bb1bb1bbf76,0x1fd54bbb1f0fe01fd54c100f0fe013fd07afd07a13fd07a313c2c2f0ffd54df0fe1bf3f9131fd07ae1fd54ffd07ae7fd550fd07ae01e2f0fe01fd551fd5521fd,0x553bfbfc2e4bff0fe0bbbbf18bbbbfd554bbbbb3f14f14bb1f20bbbbf3bbbbdbd6e03e0bb1fd556bb0e2fd07bfd075fd075bbfd07bfd07bbbe06e2d6fd52fd6b,0xbbfbfbb0fd5570e0b4bbe26fd55866bbbb0e5f62fd525f62e10e0fd07ee000c6fd530c60fd53ff5a00fd55700fd5590e0b40e2fd07ef92fd07efd07e0e8b30f1,0x410f200e0f930e2310f210066bd600313bbbbf62e10e1fd07ef77fd07efd55dfd07ee2c6e10fd55e00fbd00f0d030103f62e2fd560f62e7fd561f62e4fd562f0,0x3f62e3fd07ee1fd5630c60e0fd56400fd56501030103fd07eef000c6fd566c601c6c6fd5671030f18fd55900b400fd56800b3f14f1401f2000fd56900bde006f,0xd56a663e001fd56b0e3d4f57d4e10e06e2b6fd531b60fd540fbc0e0fd55900fbe0e26fd56d660e4f94f3701d4f95d4f030b3d4e10fbffb60fd081e5fd571fd08,0x1fc001b6fd573b6303fd574fd5751c20fd559f626060e26fd576fd081f5bfd081e26060e2d4e2f5cd4e7f5dd4e060fd081fd081f960b60e26fd081e40b6f97b6,0xe1fd082fd075fd0750fd082fd0820e1f620fd083e000f0ef8ef0e0bfbf00b40e0fbe0e6fd083fd57cfd083fd0830e2b30f1410f200e3310f210e0fd57d0e0bd,0xbd613310e063fd57e3f6711b3e011330fd085e03e210e23e21e5fd085f983e71edb3b31ef000fd085e03e10bde26f1f3d230fd04eb9f74b9be0b9e23e9f8f3fd,0x54d0b70f770fd5760b73bdbd6b9f99b9e060fc10f9afc23e102e1b9e43d23edf9b3e0f7833b9e2f79b9e3f7ab9e03e100fd5880f7b003e0bde2fd58ab9b9fd52,0x8b9e03e0fd52e3fd5333fb733fd541fd547fd558f92fd55dfd56df5bfd57cb9b9fd58bb9e0fd58af9cfd58dbdfd58ef5efd59033fd591fd592fd593fd594f9eb,0x9e2f9fb9e3f4ab9e0fa033fd599fd59afd59bf7cfd59dfa1f7df7e3fc3300b400f0d00d41010e1fd088fd089fd0890fd01cfd01c3306e23e003bfbf00fd55e0e,0xb40e1b3f14f1401b9100f3b0e0fc40bdbd663e20e26f9b6e030e7d400b400100b40010b31100fd5690e0fd5a36e23e20e1fd08afd08bfd08b0fd01ffd01f330,0x6e23e003f910e0fbd0e0b40e26f7866330e7f14f28e01e00f42f420fd08de411b0fd534b0f59b0b01fd5481fd54f0fd0580fd5600f5c0fd058100f20e11fd08d,0xe01e2f14fd5a4f14e0110f42e01fd08df79fd08df9ffd08de210b0b00e1101011b0e0110fd5a50fd5a601fd08de41b0100b3b30f2ef2e0fd08ee40bfb5fd535b,0x5fb8b5b5b8fd549b8fd5500b40fd5610f5d0b40f14e5fd5a7f14fc50b30f2ee0b3fd08ef7afd08ef4afd08ee2b5e10e1f14e1b30b30b30b30e0fc6fc7fd5ab0f,0xd5ac0fc8b3fc9b3b3f14f14fd08ee90b5b80f14e2b9b91e0b3e11e03e2fd08fe13e21e0bffd563f96bf3e113e1fd08ffa0fd08ffd08f331e3fd090fd0901b31e,0x1bdbd61e0fca100331fa2131e13e61e001fd091fd0911e0330fd02bfd02bfd0923e21e00e43313f751e0f14f1411b9331bdbd61e00e5fd092fd599fd092fd092,0x3311fd093fd09310e230013]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[y8,y3,y4,y1a,y0,y6,y1,y2],[y8,y3,y4,y0,y6,y1,y2,y7],[y8,y3,y4,y6,y1,y2,y7],[yh,y8,y3,y4,y0,y6,y1,y2],[yh,y8,y3,y4,y6,y1,y2],[y8,yB,y3,y4,y0,y6,y1,y2],[y8,y3,y4,y0,y6,y2q,y1,y2],[yG,y8,y3,y4,y0,y6,y1,y2],[y3,y1W,y4,y0,y1,y2],[y3,y4,y0,y6,y2G,y2],[y3,y3l,y4,y0,y6,y2],[y3,y4,y0,y6,y1,y2,y3P],[ya,y26,y3,y0,y6,y1,y2],[y26,y3,y0,y6,y1,y2,y9],[y26,y3,y4,y0,y6,y1,y2,y7],[yB,y26,y3,y4,y0,y6,y1,y2],[y5,y3,ye,y0,y1,y2],[yz,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,yr,y1,y2],[yX,y5,y3,y4,y0,y1,y2],[yl,y5,y3,y4,y0,y1,y2],[y16,y5,y3,y4,y0,y1,y2],[y1p,y5,y3,y4,y0,y1,y2],[yT,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y1,y2,yi],[yC,y5,y3,y4,y0,y1,y2],[yU,y5,y3,y4,y0,y1,y2],[y5,y4,y0,y1,yp,y2],[yd,y5,y4,y0,y1,y2],[y5,y1q,y3,y4,y0,y1,y2],[y5,y4,y0,y1,y2,yw],[yc,y5,y3,y4,y0,y1,y2],[yc,y5,y4,y0,y1,y2],[ya,y5,y3,y0,y1,y2],[y5,y3,y0,y1,y2,y9],[y5,y3,y4,yv,y0,y1,y2],[yS,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y1a,y0,y1,y2],[y5,y3,y4,y0,y1,y2,y7],[yh,y5,y3,y4,y0,y1,y2],[yB,y5,y3,y4,y0,y1,y2],[y5,y3,y4,y0,y2q,y1,y2],[yG,y5,y3,y4,y0,y1,y2],[ya,y2W,y3,y0,y6,y1,y2],[y2W,y3,y0,y6,y1,y2,y9],[y2W,y3,y4,y0,y6,y1,y2,y7],[ya,y3,y0,y6,y1,yp,y2],[y3,y0,y6,y1,yp,y2,y9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=882) (nx:=stop_x_7) (dH stop_P 3282 117 [0x1e001b3b31e000fd5140e0fd02efd02efd094101fd53b1e10eafd094fd59afd094fd0941e0f1411b91e00e1f210bdbd61e20e6b3f07f0701d50e0fd030fd030f,0xc10fd06afd53cfd06a01fd5510e0fd5640e0b400b430300d430300d30e1f0cfd59bf0cf0c00fd5680e13fd096e30fd5a5b30fc60010b900b30f14f0ce1fa20b,0x60e2f4b0e060fd5b200bd0bd1313110d3fd05f0fd096fd52afd096e00f0ce20bfb6f58b6fbaf76bffd5520b40f9300fd57db40b403003b4b4fd096e1f0cfd588,0xf0cf7cf0ce2b6e10e2fd5b303003fd5b4fd096e8fc7fd5abfd096e6fd5b5f0ce6fd5b6f0ce10b6fd5b7b6fd5b8b60b60f21f4b00fd50e0e21b91e0f141e10101,0xe20e21b3b31e00e0f29f29fd097101fb91e10e310e1fd097fd59dfd097fd09711fd098e11fd5a60010101e30f4b0e0fd5b9fd5ba0031301fd098e0fd5bbfd098,0x10101e10f4bfd0961e1b3f8db31fd0980fd097e211c6fd537c61fd54b1fd5530b40e0b410b31fd097f7bfd097fa1fd097e210c6c60e11b31b31e2b3fd5ac1fd0,0x98fd0981fd097e41c610e0b430300d43031e00b3fd06dfd06d01fd0340e0fd033fd033fd09910fd06ef3afd06e01bfbf00fd5650e0b40e03300fd55400b3f14f,0x1401b900fd0960bdbd6103e001fd5bc1e00e1fd099f7dfd099fd09900b30fc80e71fd09afd09a1e0330fd036fd036fd09b1e000fd5bd00fd5be00113e11e00e6,0xfd09bf7efd09bfd09b3e21fd5bf1e3f1411b910e2fd5c000fd5c10e1bd61e13e01e3fd5c2fd5c31e10fd5c43e11e6bdbd61e031e0b8e11e033fd09ce13e21e0b,0x4fd566f97b413e1fd09cfc3fd09cfd09c3311b81e0fd5b71131e03ecf983e61b3fd5c5b31fd09d1f40e03e1fd5c6bafd5c7babafd09de1fd5c8fd09de3fd5c9f,0xd09de03e11fd5ca1fd5cb13ef701fd09fe1fd5ccfd09fe7fd5cdfd09fe01fd0a0e03e11fd5ce1fd5cf13e0fd0a0e13ef811fd0a1e1fd5d0fd0a1e3fd5d1fd0a1,0xe01fd0a2e01fd5d21bfbffd0a2e03ef011fd0a3e1fd5d3fd0a3e8fd5d4fd5d5fd0a3e910103e1110010010b4110b43e10fd0a4e83ec1ef90fd5d61e2f42e01e2,0xc9c91e1fd0a5fd5c81e2fd5cc1e2fd5d01e0fd5d31e0fd0581e2f421f42eb1e2fd0a51e90fd0a5e01e10b3f2ee0b3e2f35f351b3e0fd0a6fd5c91b3e0fd05bfd,0x5cd1b3e0bffd5d11b40b3fd5d4fd5d5b3e1b4b41b3e9f2eb3f2eef0010101e20b3e71fd0a6e81b5e41e1001e2f2f11f0ce01fd0a7fd5ca1e0fd5ce1e0fd5d210,0xe2f700e910b31e50b3b301e20e0fd0a70fd5d700f400f401e300f470e31b3b31e00e0f40f40fd0a8103e01e3001e4fd033e01fd0a8fd5cb1e0fd5cf1e0bfbf0e,0x810b31e00e0f60e0b9e0fd5d8fd5d9fd5dafd5dbfd5dcc1c1fd5ddfd5defd5dffd5e0fd5e1fd011fd011f60b9f68f1ef89f99fd58bf1ec1c1fd5e2c1fd5e3c1f,0xd5e4c1fd5e5fd5e6fd5e7c1befd5e8bee9fd5e9befd5eac1c1fd5ebfd5ecfd5edfd5eefd5effd5f0c1fd5f1c16fd5f2bd6fd5f3bdbd6b9faafd5f4faabe6faae,0x2b1fd5f5fd5f6b1bcf80e1c8bc6b7f10fd5f7fd5f8fd5f9f10fd5faf10fd5fbb7fd5fc6f1ff1f6faafd5d8faae0fd5fdfd5fefd5ff6fd5f2b1fd5f56f80f80c8,0xc8fd600f10e0fd6016faae06f4cf8a6fd58af4c6f4cfd6026fd603f4c6f4cfd6046fd605f4cfaae2fd606faae3fd607faae0b1f80f80c8b1fd608fd609b1fd60,0xaf10f10f80c8f80c9e0fd0b2fd0b2fd5d9fd0b2e0fd5fdfd5fefd5ff0fd60b5fd60c5fd5f6fd60cfd60d5f32505fd60e5e20f690fd00a0fc1f9cfd58d00bd03f,0xd00ae303f32f32fd60ff32fd610f3200fd6110fd6120fd0b2e2fd613fd0b2e7fd614befd0b2e3fd615fd0b2e00bdfd60bfd6160f320e2fd617bc03f32f320bc0,0xb70fd6180fd6190b70f32fd61af326fd5f2f1f0fd61bf1ff1f0b9fd0b5fd61cfd0b5be0fd0b5e20fd60bfd00a0bcfabfd61dfab303c8fd61ebcfd61f0b70fd62,0xfd6210b7bde06fd0b5fd5dafd0b5e06fd5f20fd60bfd622fd623fd6246fabfabc8c8f10e06060e0f8b0bd060fd6256fd6260e0fd6270fd6280fd0b5e2fd629,0xfd0b5e3fd62afd0b5e0c80fab0e0fd62b0fd62c00fabc805fd60cfd00af40f40fd0b7fd4f8fd0b73f40e3fd0b8e4fd62dfd0b8befd0b8fd0b8b1fd5f5f1fb1bc,0xdefd62ede3dede4fd62fbcfd630b1b7fd631fd632b1fd633fd634b7f40e0fd0b8fd0b8fd5dbfd0b8e0b1fd5f55fd60cfd622fd623fd6244dede4fd635fd6365f,0xd6375fd6385e1b1f46fd0b7fd4f8f9afc2fd58ef5efd0b7dedefd639defd63adefd63bdefd63cfd63dfd63edefd0b8e2fd63ffd0b8e3fd640fd0b8e0b1dede44,0xfd6414fd6424de4dee13bc3fd0bb6b9fd0bcbcfd0bcbe6fd0bce26bcbcfd643bce0fd644bce3fd645bce0b73fd013fd0136fd0bcfd5dcfd0bce06fd60d643e3b,0xc6f10e03e5fd5903e2fd6463e5fd6473fd0bce2fd648fd0bce3fd649fd0bce03e2bcf36fd64a4f36e033bce13e7bc3bdbce0fd0bee2bce0fd64bbce0fd64cbce,0x3fd64dbce0b73fd019fd019fd0befd0befd5ddfd0bee0c85c844bce133f365c8f363e5fd5913e5fd64e3e2fd64f3fd0bee2fd650fd0bee3fd651fd0bee03bce0,0x33f36fd6524f36e26b7dc0b7dcdc0b9fd0bfb7fd0bfbe0fd0bfe20b7b7fd653b7e0fd654b7e0303b7bc0b7b76fd01bfd01b6fd0bffd5defd0bfe06fd60000fd6,0x35fd6366fd0c0fd0c0f36b7fd655b7e26060e0fd4fa0fd592060fd6566fd6570e0b7e1fd0bfe2fd658fd0bfe3b7e1f360fd0c00e3b7e0f63e0fd0c1fd0c1fd5d,0xffd0c1e0f105f105f10fd0c2fd0c25b7fd655b7f10fd659f10b7e1fd0c1e12fd0c3fd4fb2fd593fd0c3fd0c2fd0c2fd65afd0c2fd65bfd0c2b7fd65cf63f632f,0xd65dfd65efd65f22bdf63e5b7b7fd0c1e2fd660fd0c1e3fd661fd0c1e4fd662befd0c1e39fd0c2fd0c299fd663fd664fd6659fd6669fd6675fd6185fd633f10f,0xd668f10fd0c29e0bcfd0c2fd0c25bcfd0c2fd0c2f10dcfd6596b7b76d7e06b9f05fd669f05be6f05e26fd5fafd66afd66b6fd621fd66cfd66d6bcfd0c7e1c8bc,0xf10fd659fd0c16dcdc6f05fd5e0f05e06fd60e6fd6376fd0c7fd0c7c8c8b7f10fd659f10fd66eb76f05e06f22fd4fc6fd594f226f22fd66f6fd670f226f22fd6,0x716dcb7f05e2fd672f05e3fd673f05e0c8fd0c7fd0c7c8b7fd674fd675b7b7fd0c7c8b7e0fd0c10bd0b733030b7bdbd0b9b7b7fd0c9be0b7e0b9b90b7e0fd676,0xfd677b7e1fd678fd679b7e13303b7b7bcfd67a0b7b7fd021e0fd0c9fd0c9fd5e1fd0c9e0f10fd601005fd638f36fd0cafd0caf36f36b7e1fd66eb7fd0c9e100f,0xd4fd0f9e0fd0cafd0cafd67bfd0cafd67cfd0ca0b7e1fd67db7fd67eb7fd0c9e2fd67ffd0c9e3b7e1f360fd0ca0e0fd68000b7e2f1df1dfd5e2f1de0fd602fd6,0xffd625fd6393fd6463e2f1cf1cfd656fd65afd66ffd67bf1de2fd681f1de7fd682f1de03fd6833e6fd684fd685fd686fd687fd6883e8fd6893e0bd3e6fd68a3,0xe5fd68b3e0f1bf1bfd5e3f1be0fd603fd610fd626fd63a3e2fd64efd657fd65bfd670fd67cf1be2fd68cf1be3fd68df1be03e2fd68efd68ffd690fd691fd6923,0xe1fd69330b7b7bd6dc0bd3fd01bfd01b6fd0cefd5e4fd0cee0600fd63b3e10b7fd65cb7e23dc0b7e0fd0cebe0b7e0b9b90b7b7fd694b7e0fd695b7e03edf9b3e,0x8b7e0fd0cee2fd696fd0cee3b7e13e10e23e0f23f23fd5e5f23e0fd604fd611fd627fd63c3e1b7f63fd671b73d7d7f23e2fd697f23e3fd698f23e43e1b7fd699,0xfd69ab73e2fd69b3e8dc36dce20b7e16b90c5e20f450fd69c0fd5760fd69d3e9dcdc6c5fd5e6c5e0600fd63d3e102fd65d22fd67d2c5e43f533e0f783e8b73e4,0xc5e2fd69ec5e3fd69fc5e03e10e23e0dce2b7c5e1fd6a0fd6a1fd6a2fd6a3f5bfd6a4fd6a53e1fd6a63e0c5c5fd5e7c5e0fd605fd612fd628fd63efd64733fd6,0x4fb7fd65efd65fdcb7fd67ec5e2fd6a7c5e3fd6a8c5e0fd6a933fd6aab7fd6abfd6acb7b73fd6ad3bebefd6aebee8b9bee3fd6afbee0c9e0fd606fd613fd629f,0xd63ffd648b0b0fd650fd658fd660fd672fd67ff86b0fd4fef79f9fb0e0fd681b0fd68cb0fd696b0fd697fd69efd6a7b0fd6b0b0b0fd6b1fd6b2fd6b3fd6b4fd6,0xb5fd6b6b0fd6b7b0f35e0fd607fd615fd62afd640fd649b5b5fd651b7fd661fd673b7bee2fd6b8f54f2efd4fff7af4af2eb5b5fd682b5fd68db5b7f2efd698fd,0x69ffd6a8f2ebee1fd6b9b5b5fd6bab7fd6bbfd6bcfd6bdb7fd6bebefd6bfbee1b7b5fd6c0b5bee2b9b93fd026fd026fd0d1fd0d1fd5eafd0d1e0bce0fd6c1bcf,0xd6c2bcbcb1fd616c8b13e2bcf369e03e9bcfd6c3bcbc3e1fa03e2fd6833e5fd6a93bce0bebcb9bcbcfd0d1e2fd6b0fd0d1e3fd6b9fd0d1e03e1bce2fd6c4bce0,0xb73e3bcb1fd6c5fd6c6b1fd6c7f36e033bce2fd6c8bce0fd6c9bce13e2bc3fd6ca0bce0bebe0bce0b9b93e1bce2fd6cbbce0b73fd02bfd02bfd0d2fd0d2fd5eb,0xfd0d2e0c80044bce03309e03e5fd5993e5fd68e3e2fd6aa3fd0d2e2fd6b1fd0d2e3fd6bafd0d2e03bce13300fd6cc0fd6cd003e0fd02ee0fd0d3fd0d3fd5ecfd,0xd3e00b7b7fd6ceb7fd6cfb7b7b100b1f36f0ef0ef36f36b7e0fd0d3e10b7b73b730fd6d0b7fd6d1b7b700fb10fd59a0f0ef0efd685f0efd68ff0e00b7e4beb7,0xbeb7b9b7b90b7fd0d3e2fd6b2fd0d3e3b7e3fd6d2b7e0303b7bc0b7b7b10f0e00fd6d3b7e6f0ce0f13f13fd5edf13e0fd608fd60900fd62bfd641fd64ab6b6fd,0x6520fd663fd664fd6740fd680fd6d4fd6d5fd6d6fd6d70fd6180fd621fd6d8fd6d9fd6dafd6dbf13e10f870fb20fd588fd59bf7c0b6b6fd686b6fd690b600fd6,0x990fd6ab00fd6dc03fd6dd30fd576fd6def5b03f13e2fd6b3f13e4fd6bbfd6bcf13ebfd6dfbefd6c5fd6c60b60fd6cc0fd6d3b70fd6e00b7e2b6fd6e1b6fd6e2,0xbc030bcb6b60fd6d2fd6e0b1fd5fa0fd6e3b1fd6330fd6e40f450fd6e533030fd6e6fd6e7fcefd0d5e4fd6e9fd0d5be0b90b7b7b1bc03c6c60bc0fd6e0f13f29,0xe0fd0d5fd0d5fd5eefd0d5e0b1fd60a00fd62cb14c6c640fd665fd6750b10fd0d5fd0d50f6a0fb30f7bfd59dfa10c6c6fd687c6fd691c600fd69a0fd6ac0b1fd,0xd5e1fd6b4fd0d5e3fd6bdfd0d5e0b1fd6c70b10fd6cd0b70fd6e00fd6eab7b7c6400b7b7fd6ebb7e0fd6ecb7e133030b7fd6edfd6eeb7e1bebe0b7e0b9b90b7,0xf130b7e03303b7b7bcfd6ef0b7b7fd033e0fd0d6fd0d6fd5effd0d6e0f1000fd642f36d6d6f36f36b7fd666b7e0fd0d6e100fd5030f7d0d6d6fd688d6fd692d6,0xb7e1fd0d6e2fd6b5fd0d6e4b7fd6beb7e1f360d600b7e1fd6eab7e23fd036fd036fd0d7fd0d7fd5f0fd0d7e0c80044b7b7fd6f0b7fd6f1b7b73e10b7e03e5f,0x7e3e6b7fd6f2b7b73e7b7b7fd0d7e2fd6b6fd0d7e1b7beb7b9b7b90b73e10b7e5fd6f3b7fd6f4b7b73e10e13b73e5b7e0bce0fd6f5bce0fd6f6bce13e2bc3fd6,0xf7bce0bebce0b9bce0fd6f8bce0fd6f9bce233fa5fa5fd0d8fd0d8fd5f1fd0d8e0c8fd61ac844bce033b79e03e5fc33e5fd6933e2fd6ad3fd0d8e2fd6b7fd0d8,0xe3fd6c0fd0d8e03bce033b7fd6e14b7e03e21ef907e3b0b01e7c91e0b0e211b0b011b0ef401ef00fd0dae111b0b011bfbfb5b5b31b5b5bfbfb31bfbfb5b5bfbf,0xb5e2b4bfe6b31b3bfb5ef801fd0dbe011b5e0bfe0b8ebbfe1b8e3bfe711b61e3bf1e0bf11b61b6e01bfe4031e1b6eb1e0bfb81e5b8e0fd0dc1e1bfe01bfe06fd,0x6fafd6fbfd0136fd013fd0dcfd0dcbfe1031e400b01fd016fd0161fd0dde01e30b0e1fd0dee0fd6fcfd0dee010e0b0b0fd0ddfd681fd0dde21b0ea10101fd6fd,0x11b0e010b0e1fd6fe10e01fd0dde4b0fd6ffb0e2c9b0c90fd0dde0b0e5fd0580b0b0fd700b0b00e1b5b5fd0dffd682fd0dfe2bfb5eeb80b80bffd7010b5e1b30,0xb5e1fd70200fd70300fd704b8fd705b8b8fd0defd0debffd0dfe4b5fd706b5e2f35b5f350fd0dfe4b5e9b40b5b5fd707b5e0fd0dee5fd016fd016]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y3,y4,yv,y0,y6,yp,y2],[y3,y4,y6C,y0,y6,y1,y2],[yI,y3,y4,y0,y6,y1,y2],[y3,y4,y1a,y0,y6,y1,yp,y2],[y3,y4,y0,y6,y1,yp,y2,y7],[yh,y3,y4,y0,y6,y1,yp,y2],[yB,y3,y4,y0,y6,y1,yp,y2],[y3,y4,y0,y1O,y1,y2],[y1n,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y15,y6,y1,y2],[y3,y4,y4w,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y18],[yd,ya,y3,y0,y6,y1,y2],[yd,y3,y0,y6,y1,y2,y9],[yd,yS,y3,y4,y0,y6,y2],[yd,y3,y4,y1a,y0,y6,y1,y2],[yd,y3,y4,y0,y6,y1,y2,y7],[yh,yd,y3,y4,y0,y6,y1,y2],[yd,yB,y3,y4,y0,y6,y1,y2],[yG,yd,y3,y4,y0,y6,y2],[y3,y4,y0,y4B,y6,y1,y2],[y4C,y3,y4,y0,y6,y1,y2],[y3Q,y3,y4,y0,y1,y2],[y3,y4,y0,y6,y1,y2,y6D],[ya,y3p,y3,y0,y6,y1,y2],[y3p,y3,y0,y6,y1,y2,y9],[y3p,y3,y4,y0,y6,y1,y2,y7],[yc,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y1U,y6,y1,y2],[y3I,y3,y4,y0,y6,y1,y2],[ya,y1q,y3,y0,y6,y1,y2],[ya,y3,y0,y6,y1,y2,yw],[y3,y0,y6,y1,y2,yw,y9],[y3,y4,y0,y6,y1,y2,yw,y7],[yh,y3,y4,y0,y6,y1,y2,yw],[y3,y4,y6E,y0,y6,y1,y2],[y14,y3,y4,y0,y6,y1,y2],[y3,y4,y0,yP,y1,y2],[y3o,yc,y3,y4,y0,y6,y1,y2],[yc,y3,y4,y0,yu,y6,y1,y2],[y3,y4,y0,yu,y6,y1,y2],[yo,yc,y3,y4,y0,y6,y1,y2],[yc,y3,y4,y2d,y0,y6,y1,y2],[y3,y4,y2d,y0,y6,y1,y2],[y3M,yc,y3,y4,y0,y6,y1,y2],[yc,y3,y4,y0,y6,y6B,y1,y2],[yc,ya,y3,y0,y6,y1,y2],[yc,y3,y0,y6,y1,y2,y9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=882) (nx:=stop_x_7) (dH stop_P 2547 127 [0x3edfd0e0fd683fd0e0e23e41e2fd0e1e1fd6fdfd0e1e7fd701fd0e1e03e01c2e1fd0e03c23fd7081c2e01010e03e0fd70910fd70a0fd70b03e30fd0e0e03e1fd,0x70c3eff01e8fd0e2e21e8b3b31e5bd1e0fd0e33e51e0fd70d1e0b41e9fd70e1e40fd0e3e03e911b8fd70fb8be0b31fd0e4e03e00fd0e5e43e6fd70930b40fd71,0xfd7110b43e9fd0e5fd684fd0e5e23e71fd0e4e4fd6fefd0e4e7fd702fd0e4e010103fd7093e310fd7120fd71303fd0e5e63e1131300fd71400fd0e6fd685fd,0xe6fd0e6110e211fd0de11fd0161e40e2fd015fd015fd0e61e5331e10fd7150e91fd0e6fd0e60fd71600fd02e0fd02e10e5fd0e7fd686fd0e7fd0e7010e3fd71,0x70e1300100b3b80fd7030010fd01600b80fd0defd0e7fd0e70bffd70a0e1fd70e0e1fd7120e3fd0e7e00fd71800f0c0f0cfd0e70fd71900fd0150fd015b6e00c,0x2313030e3fd71a00300fd7110031e033001fd0161e0fd0de1e10101e5331e10fd71b0e2fd0e8fd687fd0e8fd0e8110e31e1001001fd70b1e50fd7130e11fd0e8,0xfd0e80fd71c00f290f2910e8b8fd0defd0de01fd0160e0fd015fd015fd0e9103e001c200b400300300fd71d0e0fd0e9fd688fd0e9fd0e9010e3100b3b80fd704,0xe9bffd0e9fd0e90fd71e00fd0330fd033bf0e23ef40fd0eae2fd6fffd0eae7fd706fd0eae0fd0bbe5fd716fd718fd71cfd71efd0bbe93e5fd0ebe5010fd71f0,0xfd71101fd0ece53ef30fd0ecfd689fd0ece23e9fd0ebe2fd700fd0ebe7fd707fd0ebe0fd0ece13fd70c3e10e13fd0ece63ef80fd0edfd68afd0ede23e51fd0ee,0xe1fd720fd0eee7fd721be1b81b8e21b8fd7221fd0eefd0ee3e010103e310fd7230fd7240fd0ede53e50b40fd7250fd7260b43e10fd0ede03ef411ef60b3b31e5,0xbd1e0fd0ef3e61e2fd7271e0b41ebfd7281e4fd0efe13e1113e7fd0f0fd68bfd0f0e23ef00fd0f1e2fd729fd0f1e7fd72afd0f1e8fd0f0e13e1bffd72bfd72cb,0xfc31f19fd725f191c3fd72dc33e0bffd0f0e83ee11b0fd0f4e21e2b0fd720b0e01b0e0c9b0e0fd0f5b0e3fd729b0e0fd0581b0e01fd018fd0181fd0f5e011b0e,0xfd0f4e0fd72efd0f4e01b0e2fd0f5fd68cfd0f5e211b0e61fd0f5e011b0e0fd72f1fd730177b0e0fd0f5e11b0e0fd731b0b5e3fd722b5e0b3b5e0f35b5e0fd0,0xf6b5e3fd72ab5e0b4b5e0b3b5e0fd0f4b5e3fd0f6fd68dfd0f6e2b5ecb8fd0f6e0b5e2fd732bffd733fd734b8bffd735b8fd736b8b8fd0f4fd0f4b5e1bffd0f6,0xe4b5e1fd737b5e2fd018e033c2fd708c2e03e613e2fd0f73e711c2e331c2e2fd738c2e03e7fd0f7fd68efd0f7e23e11fd0f8e1fd72ffd0f8e3fd732fd0f8e010,0x10e0fd7390fd73a00fd0f7e01e6fd0f91fd73b3131e4fd0fae10e0bfe131361fd73c1f0efd0fafd68ffd0fafd0fa1001e1fd0f411fd0181e0bfe011fd017fd01,0x761e03311c21bf1e0bfe41b3b311b60fd7230b61fd728b6f0cf0cfd0fb0e0fd72bb603b6e00fd725303b6fd73dfd73eb6e0fd0fbfd690fd0fbfd0fb10016fd73,0xffd740363b6b6fd0fcfd730fd0fcfd733fd734fd0fce5fd741fd0f4fd0fbfd0fbbf00bffd7391bf1bfe06fd742fd743fd0176fd017fd0fbfd0fbb6fd744b6e20,0xc231e3fd0fdfd7451e133133611fd0181e0fd0f41e1fd017fd01761e03311c21b61e4fd0fd1fd7241e1fd0fee10e0fd72cfd0fd01c6c6fd0fefd691fd0fefd0f,0xe1001e0b811fd0fe1e1fd73a1e0bffd0fd1303fd06ebffd7463bf3bfe21b3b311001fd0ffe10e0bfe13361bfb8fd0f4fd0f4bf1fd018bfb66fd017fd01761bfb,0xf33bfbfc211d6fd0fffd692fd0fffd0ff1001fd1007e0fd73577001bf1bfe03c23e41e3fd7471c2e53ea13e2fd1013e2b43e7fd101fd693fd101e23e11fd102e,0x1fd731fd102e3fd737fd102e01fd101e01fd7441bfbffd101e03ef011e5fd7481e0b91e4be1e7b8b81ef10fd7491e3bd1e0fd103311c2e13e11e0fd74a1e0b43,0x1e0330fd103e03e91ebbd1e0fd1043e51e0fd74b1e0b43ef601e5fd74c1e7b3b31ebfd74d1e40fd104e03e71b8b811f1ce83ef001fd105e1fd74efd105e3fd74,0xffd105e03e11fd7501bfe23ef011fd106e17eafd7517e910103c2e033110010010fd74a010bfe2330bfe3bdbffd107e03ee1ef707e3b0e21fd7481e2fd74c1e1,0xc9c91e1fd108fd74e1e37e21e1b0ee1ef00b0b007e6b5e1b8e6f35f351b5e0fd109fd74f1b5e3bffd751bfe2b41b5b5b31b3b5b8e2b5ef3010101bfe0b5b510b,0x8ebb5b50bfe0b8ea1e0001e3fd7491e0fd74d11f0ce01fd10afd7501e00e2310fd74a00310fd7520e410e310b81e50b8b8001bf1e20e01b6fd10a0fd75300fd0,0x190fd0191e303113b4b4610b36b301010dcefe4fd10be10f6b00f3b00f37030d403fd10cfd694fd10ce1bf0b6b60e1fd10be2fd754fd10be7fd755befd10be7b,0x4e4fd10ce3bfbf0b60bfe00e0b4fd10cfd756fd10cfd757fd10ce5bfbf03b6b601030b4e2bfb6b6bfbfb4e41e031e0f0d1e0b91e2be1e5bd1e0fd10d1e8b4e21,0xe5fc41fd10dfd695fd10de11e10e11edb4e11e2fd10d1e8b41e10b4e4017e0fd7587e0be07e4fd01c7edfd01f010fd7540771077c9077fd10e01b0e17e20e1fd,0x10efd696fd10ee1b0e37e2fd10ee17ef3000b0fd01ee07fd10fe0b0e107fd7597fd110e70e1b0b0fd10ffd697fd10fe2b0e370b0e3fd10fe1b0e10e210b0e1fd,0x75ab0e10fd10fe2b0fd75bb0e2c9b0c90b0e9fd01fb00e1b5b5fd111fd698fd111e2b5e3b4b4b5e4fd110e2fd111e1b5e100fd75c00b40b30b5e1fd75dfd110f,0xd75efd110e1b5e10b4e0fd111e1b5fd75fb5e2f35b5f35fd111e10b4e0b5eab4b5b4b4fd01ee2b5b30b50e0f4dfd699f4df4d0e5fd7600e1300fd1130fd75c00,0x100b3fd01e0fd01e0070fd110f4df4dbfbf0e3fd7610e1fd76200f4de00fd76300f0c0f0cf4d0fd76400f630f63100b6e20e3f3f30300d43110e03300fd7650f,0xd01efd01e007fd1100e0fd114e1bf330e2100313300f620e0fd114fd69afd114fd11400b40e5100b3fd114fd114bfe00e210e1fd7660fd114fd1140fd76700f2,0x90f29100fd0fd003efe01ef60b3b31e5bd1e0fd1153e51e0f3f1e0b41e7fd7611e40fd115e03e901fd116fd768fd116be0b3fd116e13e00fd117e43e6fd7693c,0x20b40f620d4013e9fd117fd69bfd117e23e5fd116e2fd75afd116e7fd75dfd116e0fd117e13e100fd7620fd76603e10fd117e03ef80f3ee2fd75bf3ef3efd76a,0xf3ee6fd75ff3ee0fd76bfd76cfd76dfd76e3e1b7fd763fd767b73e1b7f63fd76ff633e100d400fd7706060e06e2330e0f520010b3100fd7710e016e20610e06f,0xd6a06e20e4fd119e100fd77100fbf0e01f31e1fd7720d60e7f31fd6a1f31f310e3c50c50070fd08b0e360dc0bf330e2fd119e10f8800fd56900b4030b403f31f,0xd69cf31fd6a2f31e2d6e10e1fd119e2fd773fd119e7fd774befd119e7fd775fd119e00d4fbff31e1fd7760d60e0fd7770fd7780f31e5fd779103d6d601010303,0xb4f31e50d6fd77ad600100fd77b007fd08bfd08b0c5c50e16dcdc06fd77c663e00bffd77d00fbd006060e1fbf00fd77e6e2060e16fd6a36e20e410b3100fd11,0x90010e0fd77efd11be110f0e10e6fd11bfd6a4fd11bfd11b0e27c50e5dcdc6033bfbf330e01e431b41e3fd5a31fd11bfd69dfd11be11e10e21ef50b3b31e5bd1,0xe0fd11b1e831e0b41e7fd77f1e40fd11be01e13e066fd78067e100fd7816e23e16e07e01fd772616e23e00313e06fd6a56e23fd11c7e610e0fd11de13e00313e,0x4fd11dfd6a6fd11dfd11d3e30e47e30e3dc606e13e20770fd08be2077010fd7730f5c01f83e5770b0e0010b0b0700fd08be0c57f83e07e3fd7827fd08bfd08b0,0xe1f83fd69ef83fd6a7f83e2b0e1070b0e07f83e170b00e27b0b077f83e00b07e20b30fd7750f5d0b3fd11fe5bfbf0b5e00bf0b5b5c5c50b5770f040e1fd11ffd,0x69ffd11ffd6a8fd11fe2b5e10b4b4b5e0b4fd08be3fd11fe1bf0b50e0fd78300b4fd08bfd784fd08be1bfb5b5bfbfb4e0fd11fe10b4b5b4e0bfb5bfb5b4b4c5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yc,y3,y4,yv,y0,y6,y1,y2],[yc,yS,y3,y4,y0,y6,y1,y2],[yc,y3,y4,y0,y6,y1,y2,y7],[yc,yh,y3,y4,y0,y6,y1,y2],[yc,yG,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y2X,y6,y1,y2],[y3,y4,y2X,y6,y1,y2],[y3R,y3,y4,y0,y6,y1,y2],[y3R,y3,y4,y6,y1,y2],[y6G,y3,y4,y0,y1,y2],[y3,y4,y0,y6,y6H,y2],[y6I,y3,y4,y0,y6,y2],[ya,y6M,y3,y0,y6,y1,y2],[y3,y0,y6,y1,y2,yy],[ya,y3,yv,y0,y6,y1,y2],[ya,y3,y0,y6,y1,y2f,y2],[y1X,ya,y3,y0,y6,y1,y2],[yS,ya,y3,y0,y6,y1,y2],[ya,y3,y1a,y0,y6,y1,y2],[ya,y3,y0,y6,y1,y2,y7],[yh,ya,y3,y0,y6,y1,y2],[yB,ya,y3,y0,y6,y1,y2],[ya,y3,y0,y6,y2q,y1,y2],[ya,y3,y0,y6,y1,y2,y1P],[yG,ya,y3,y0,y6,y1,y2],[y6N,ya,y3,y0,y6,y1,y2],[y3,yv,y0,y6,y1,y2,y9],[y3,y0,y6,y1,y2f,y2,y9],[y1X,y3,y0,y6,y1,y2,y9],[yS,y3,y0,y6,y1,y2,y9],[y3,y0,y6,y1,y2,y9,y7],[y3,y0,y6,y1,y9,y7],[yh,y3,y0,y6,y1,y2,y9],[yB,y3,y0,y6,y1,y9],[y3,yF,y0,y6,y1,y2],[y3,y0,y6,y1,y2,y9,y1P],[yG,y3,y0,y6,y1,y2,y9],[y1e,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y2l],[y3,y4,yv,y0,y6,y2f,y2],[y3,y4,yv,y0,y6,y1,y2,y7],[y3,y4,yv,y6,y1,y2,y7],[yh,y3,y4,yv,y6,y1,y2],[y3,y4,yv,y0,y6,y2,y1P],[y3,y4,y0,y6,y1,y2f,y2,y7],[yB,y3,y4,y0,y6,y1,y2f,y2],[yaF,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y2V]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=882) (nx:=stop_x_7) (dH stop_P 2234 57 [0xbfbf1b3b316110bffd7856bffd786bfe01fd776f961fd120e13e20313e4bffd787bf3fd120fd6a9fd120fd12033bf3e0bf7e0fd1217e136dcdc60e0bfe03e00b,0xfe400fd78800fd7890010010b3110e0fd122e13e7007fd08bfd08b07c5330dcdc6030e0fd78a0e0b43fd122fd6aafd122fd122330e8300bf30010b31100fd777,0xe0fd77ffd123e110b610e1130300d43030e0fd123fd6abfd123fd1230e3fd77b0e1300fd1240fd78300c50c50070fd08bfd123fd123bfbf0e360fd78b00dc0d,0xcbf3030e1130300d43110010b31100fd7780e01fd125e110fd0fd10e23300fd7700c5c5007fd08b0e060dc0bf330e3fd125fd6acfd125fd1250e5fd125fd125b,0xfe00e0c6c63e9b4b417e01fd77af971fd126e13e20313e4bf3fd780bf7e100fd78c6dcdc6003e0fd126fd6adfd126fd12633b43e0fd1277e13bf303ef31fd128,0xe7fd78dfd78efd128e7fd78fbefd128e7b4e4fd129e53e50b4e4fd129e53e50b4e43e10b4e43ef40fd128e2fd790fd128e7b4e1fd129e13e1b4e13e1b4e53e51,0xe0b91e2be1e5bd1e0fd12a3e51e0b4e23ef801e0fd12be41fd7911e7b4e11e0fd12ae23e51e0b4e23e10b4e43e11fd12be0fd792fd12b1fd12ae03e11b4e03ef,0x1b31b33e11b4e23e1b4e53e3fd12ce1d7e93edb4b4fd12ce2fd793fd12ce3b4e13e1b4e53ef40fd12de2fd794fd12de7b4e1fd12ee13e1b4e13e1b4e53ef41,0x1fd12fe1fd795fd12fe3b4e11fd130e01b4e401b077fd7967e0be0b0e277fd1287edb0e2fd78dfd78eb0e11fd7910b0e0c9c90b0e0fd131fd79301b0e0fd794b,0xe2fd795b0b070e1b0ed7fd131e1b0e10e1b0e107e4fd4e8fd505fd5a4fd5d6f4efd6aff4ee17fd6fcfd72e77fd759fd78277fd797fd7987f4ee17fd799fd79a,0x77fd79bd5fd79cfd79d77f04d5e077f4ee87e6bebe1ef907e4b01fd79e1e3fd133fd6b0fd133e111fd6fd1e07e31e1c91e0fd1331e37e21ea7ef101eefd79f11,0xfd7991e4b0ef801e2fd1341ec771e0b0e011b0e110fd134e01e7b0b011b0e11e5b0e41e1c91e0fd1351e3fd7a01e0771ef00fd79a1e4b0ef001e2fd1351e9771,0xe07fd135e011b0b01e2fd1361e0b0e01fd7a11e3c91e0fd1371e37e81e87e11e1fd137fd6b1fd137e11e1fd72f10e11ea7e5fd137e31eaf041e0be1ed7fd79b7,0xe4b01fd7a21e3fd138fd6b2fd138e11e10e21e2c91e0fd1381e771e97ef0000f07e0d51fd139e01e37d511f07e2fd7a3fd7a41f6c00fd5a50fd139fd6b3fd139,0xe110fd7300e3fd7a50b00f5c0b01fd139e2171e077171107e2fd139e6fd7a6fd7a7fd139e517e20b011fd7a8b01e3be1e2b91e2b01e0fd7a91e3c91e0fd13a1e,0x7d51ef00fd79cfd79d1e5fd5a61fd13afd6b4fd13ae11e10e11e2fd13a1e9771e00fd13ae01e17e0d5077b00b00fd7aa07d5077c9077fd13b117e0fd7ab7e2fd,0x7ac7e6fd03417ebfd06dfd06d10e0fd13bfd6b5fd13be1107e31010117e617ef101e7fd7ad1e0be1e57e11e1fd13cfd6b6fd13ce11e0b01fd7ae1e30e11ef50c,0x91fd13ce81e27ebfd03717ef301b0ef901fd13de017e0b0b017e3b0e17e2b0b07e4b0e17ef70b0e01fd7af1e2fd7b01e2fd7b11e0c91e0fd13e1e27e41e87e11,0xe1fd13efd6b7fd13ee11e1fd73117e11ef00fd13ee31e37e3fd7b27e2be077b0e6fd7b3fd7b4b0e11fd7b5077c9077fd13f7e9fd03c17ea10e0b0eb10101e20e,0x17eeb57fd7b6771b5b3b3fd140fd6b9fd140e117fd7017eab5177f35177fd14017e4fd7b77e2b417e41b3e27e4b37fd7b87e217efb010e0b5efa010101b371b,0x5e17e00b8ebb5e0b8b8b5e1b80fd141e41b5e870b5b5b8b8711b8fd7b9b8e2be0b51e1b5e671b5b5f351b5b5fd1421b5e3fd7bafd7bbb5e17b41b5b57e0b5b3e,0x2b5ef201b3e677b3e81b5e07fd142e417b5b5b8e41e077b5e00fd7bc07b5177f35177fd14317ecbe17e1fd7bd10e0fd143fd6bafd143e117e0fd7327e6101017,0xe1b37e0b87fd7be7e21011017e0fd143e717e70faf00fc70c4fd6bbc4e170fd73300b4b4fd75cb4fd783b4b4f07e10fd7bf0b50f5d0b5b3c4e2770b3077b4e0b,0x30b4e0b3fd7c0f07fd7c1f07e207e0c4eefd7c2fd7c3c4e50b4b4fd7c4b4b80b47e30b507fd7c5b57b4d50b4b3d5e577f07f07b3f6dfd508fc6fd5abb3c4fd6b,0xcc4e1b8fd703fd734b8f07e1fd7c6fd7c7fd7c8fd7c9b3c4e2b3fd7b8b8e0fd7beb8fd7caf07e3b4e0b8c4e5fd7cbc4e1b8e2fd7ccb8fd7cdd5e4b3f071b3b3b,0x51b50fd7ce0771b3b3c41b3b3fd145171b51b5170b3b4d511b3b907717be0b3e2fd5acb3fd145fd6bdfd145e110b8b80e1b3e6fd145171e07e00b3e0711b3fd7,0xcfb3e21b8e00b4e0b3e117e5117b4e2d57b4e8fd06db3f72fc8b3fd146fd6befd146e17fd704fd7357fd06de1b3fd146e07b8e1fd7d0b8b8fd06dfd06d7fd146,0xe47e11fd7d1fd7d211fd50afc91fa9fd6bffa9e11fd705fd7361fd148fd75efd784fd1481bebe1fa9e01e2fd02de3fd148fd7d01fa9e01e2fd7c0fd7cafd7c11,0xfd7cffd148fd7d01fa9e41fd7d31fd148b5ef01b8fd149e07e1b5b577fd7c47e1fd7d37e4b5e17e2b5b57e1fd149eb7eff0b5e07fd7d47e0b8e5c4177fd14a17,0xea1b5b8b8fd14afd6c0fd14ae117e0fd7377e61b8ef70fd14ae717ef00117e11e13e36fd14be43e5c2e077f19fd7d56fd786773e173313e3fd14bfd6c3fd14be,0x23e9fd78731fd14ce1fd79efd14ce7fd7b6fd14ce01fd14be13e1c21fd7d6fd7d71fd7d8773e07fd14be03e1c2c217e01b6fcab6fd14dfd6c4fd14de117e737f,0xd7867e0fd14ee17eafd7b77e91fd14de11e27717e1b4117eabd7fd14de0117ec3efc01ef40b3b31e7fd14f311fd7d91eafd7da1e40fd14fe03e11e00fd7d601b,0x6fa2b6fd6c5fad00fd7db3f9631e3fd151e117e0b31e57e011c4c4fad1e07e1fd7dcfd7dd1fade011fd7da1e07e01e07e0fadfd7defd7dffade27e1031e47e4f,0xd7d77fadfd6c6fade117fd70a7e4fd7e0b6fd7e1b61e27e8fd7b87e2fd151e17e3fad17e7fd7e27e5fadfd7e3fade117e5fd7e47e31ec31ef007e6fd7d87fd15,0x2fd6c7fd152e111fd70b1e07ef90fd1521e77b41e17ef003ef401e2fd153e17ee317e1fd15417e51fd154e017e43e27e910ec11d51e1f0710b81e50b8b8001fd,0x7da1e171e00e01b61001fd1550fd7e500fd0280fd0281e5031e00e010e011031e103110e31b8b81e00e0fd028fd028fd156103e01e30030031e20e711771fd03,0x41e17e0b81e60e011fd156e21e20e01003e41e0b91e2be1eabd1e0fd1571e73ef701edb8b81ef60330fd157e01e43efb01fd158e1fd7a0fd158e8fd7bafd7bbf,0xd158e91fd159e013e211fd7e611711fd7e6b4117e03e07fd159e813ed]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y1X,yS,y3,y4,y0,y6,y2],[y1X,y3,y4,y0,y6,y1,y2,y7],[y1X,yB,y3,y4,y0,y6,y1,y2],[yG,y1X,y3,y4,y0,y6,y2],[y1y,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y2e],[yS,y3,y4,y0,y6,y1,y2,y7],[yS,y3,y4,y6,y1,y2,y7],[yh,yS,y3,y4,y6,y1,y2],[y24,y3,y4,y0,y6,y1,y2],[yh,y3,y4,y0,y6,y1,y2],[y3,y4,y1a,y0,y6,y1,y7],[yV,y3,y4,y0,y6,y1,y2,y7],[yV,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y7,yR],[yo,y3,y4,y0,y6,y1,y2,y7],[y2c,y3,y4,y0,y6,y1,y2,y7],[yJ,y3,y0,y6,y1,y2,y7],[yh,y3,y4,y0,y6,y1,y2,y7],[yh,y3,y4,y0,y6,y1,y7],[y3,y4,y0,yg,y1,y2,y7],[y3,y4,y0,yg,y1,y2],[y3,y4,y0,y6,y1,y2,y7,y1P],[yG,y3,y4,y0,y6,y1,y2,y7],[y3,y4,y0,y6,y1C,y1,y2,y7],[y3,y4,y0,y6,y1,y2,y7,y2r],[y4D,y3,y4,y0,y6,y1,y2,y7],[y1j,y3,y4,y0,y6,y1,y2,y7],[yh,y3,y3m,y4,y0,y6,y1,y2],[yh,y1f,y3,y4,y0,y6,y1,y2],[y1f,y3,y4,y0,y6,y1,y2],[y1L,yh,y3,y0,y6,y1,y2],[yh,yB,y3,y4,y0,y6,y1],[yh,y3,y4,y0,y6,y1,y2,y1P],[y1x,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y6J,y2],[y3,y4,y25,y0,y6,y2],[y2F,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y3J,y2],[y3K,y3,y4,y0,y6,y1,y2],[y3,y4,yaG,y0,y6,y1,y2],[yaH,y3,y4,y0,y6,y1,y2],[y1F,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y2b,y6,y1,y2],[y3,y4,y1M,y0,y6,y1,y2],[y3,y4,y0,y2Y,y6,y1,y2],[y3,y4,y2Y,y6,y1,y2],[y3,y4,y3S,y0,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=882) (nx:=stop_x_7) (dH stop_P 2523 62 [0x331fd7d91e23e41e3fd15a3e71ecfd7e71e83e71e9b3b31e70fd15ae0100b6b61e271c4c4fd15b1e0fd7e6101771b6e61e0b3b31e5b3e0fd15b1e47e0fd15bfd,0x7e8fd7e9fd15be2b61e0031e47fd7dd100d6d61e3fd033fd033fd15c1e07e133d6177b3b31e0717fd029fd029fd15c177331e2d6e11e17e0b31e471e0771e23e,0x11ed3ea1e3fd15d1e271e53e71e9b8b81e77fd15de01e207e01e13e36fd15ee4113e3070fd7ea0fd7890713e4f753e0fd15efd6cafd15ee2113e273e11fd15fe,0x1fd7a1fd15fe7fd7bcfd15fe010101e20fd7eb0fd7ec013e00fd15ee013e0107710e0fd160fd6cbfd160e117e0fd7387e2fd78a7e130fd789031fd161e17ef20,0xbe117b907101017e0fd7e77e0fd7ed7e33110317e0fd160ed117ed0e21f07f0711d51e0c4c4fd1621e10fd7ed0e0b41e1031e10310e811fd163e117e0b81e507,0x101001771e40e01fd162fd1620fd7ee00fd02b0fd02b1e3031e07e1fd7eb7e8fd16217eeb4b41077fd162fd6ccfd162e117e0fd7397e20e117e8fd7be7e2fd16,0x3e17e2fd162e4fd7effd162e117e7fd7f0771ef807e3fd7ec7e8fd1641e57e2fd164fd6cdfd164e11e1fd73a10e11e77e5fd164e31e607e01e10303116fd165e,0x411036311070303071071e00e016fd6d0fd165fd6d1fd165e210fd7146fd73c1070e071fd166e1fd7a2fd166e7b4e110101e20b4e11fd165e417e01e031e0f0d,0x1e0b91e2be1e5bd1e0f29ef541e9fd167fd6d3fd167e11e10e21e0f071ef50b3ebfd7f1fd7f2b3e7771e0fd167fd7f3fd167e11e100107100f2f0e0710facfd6,0xd6face210b610e330e1fd5b30e0fd73f0e1fd7f400f940e0fd1690fd7c600fd169e30fd7f5facfacfd7e00e460fd7f600face0fd7f700b60e0f94d4610767010,0x10b407016fd7f8facfd6d7face561036301030f3f01036060e0fb50fd56806fd6dc66facfac60fd7176fd7400e0fd7600fd77b0fd169e2fd7a5fd169e7fd7bff,0xd169e060facfacfd7db0b60e26b6b6face20b6fd7f9b6e1fd16afd6ddfd16afd16a00fd7f40e030e1fd16b0fd7c700fd16be30fd7fa10d50070f07fd16afd16a,0xb6b60e5fd762fd16a0fd7fb00fd16ae10fd7fc00c40c4b6e50e1f7300d40e17f07f0701d500fd77700c4e00fd16cfd7fd10b6fd7feb601fd7ff00fd5640030e0,0xfd16cfd6defd16cfd16c00f940e0fd80000fd16d0fd7c800d40d400fd16d0fd801fd16cfd16cfd7e10e460fd80200fd16ce0fd80300b60e2771100b4b400f2f0,0xc4e00fd16efd80410b6fd805b6e0fd806b60e2f370e1fd5b40e0b6b60e1300fd80000fd16f0fd7c900fd16fe30fd807fd16efd16eb6b60e3fd16e0fd80800fd,0x16ee0b6e100700f07e3d57f07e7d57b3f07e2d5d50f6e00fd5b50f4ffd6dff4fe170fd7410e3fd7f50fd7fa0fd8010fd807b3f4fe2770b3077b370b307e2f4fe,0x6fd809fd80af4fe507e20fd80b07fd80cfd80d0b3e00e11d51e0f071e0710101e20eb10b3b31e60b3b301e30b4e2fd171e10fd80e00f290f291ef10f071ebb4b,0x41e5f4b1fd171fd6e0fd171e11e10e11ef10b3e3fd1711e5b41e1fd171fd80ffd171e11e1cbe10f6f00fd5b60fd810fd6d60c0fd8110fd6fa0fd7420e3fd7f60,0xfd7fb0fd8020fd808cbe2fd7a6cbe8fd7c2fd7cbcbebfd809fd80afd030e10dafd7defd7e30fd7e80fd7ef0fd7f3da0fd80f0dae1fd812c0fd813c00fd030fd1,0x75e0c4e00fd814fd8150fd816fd8170fd8180fd819fd81afd81b0fd80efd80fcbe1fd4edfd513fd5b2fd5d7fd81cfd6d7fd81dfd81efd81ffd820fd6fbfd719f,0xd743fd753dafd764fd78bdacbe2fd7a7cbe7fd7c3cbe0fd030e0dafd7dffd7e5fd7e9fd7eedacbfd80edafd821fd822fd823fd824dafd030fd825fd030dafd82,0x6fd827dab6ebfd1767e0fd7c47e0fd176e27e3fd177fd1777e0b6b61717e30107e0b6fd177fd814fd826fd177e6101017e2b6e11e17e00331e400fd8281e4fd8,0x291e0fd82a1c4c4fd1781e07e2031e1fd7e631fd5b7fd6e1fd1781fd744fd7f93f9731e07b81e5771fd1781171e27e1fd178fd178fd815fd827fd178e21e001e,0x3fd82b31e0fd5b8fd6e2fd17910fd82c0e0fd7f7b6fd803b61e47b81e5771fd1791171e1771e07e017e1c4fd179e0fd816fd817fd179e21e07e1b6b67e00fd82,0xd1e30edb80fd7cc0010fd17ae10fd80b10d50070f07fd17bfd17b07fd7e40e77fd17be00fd81800fd17be10fd82e00c40c410fd82d0303b6b61e70fd82f0e0fd,0x830001f07f0711d511fd82911c4e01fd17cfd8311e00fd7ed00310e810b81e507100171e20e01fd17cfd17c0fd81900fd17ce01e20fd83200b6e27711b60b4b4,0x7e0b6c4c4fd17d0e0fd7e61e2b6e7fd17efd7a8fd17efd7c5fd7cdfd17ee5fd80cfd80dfd17dfd17d7007fd7f01717e0fd17dfd81afd81bfd17de2b6fd82bb6e,0x20fd8321e50e0f0d01fd17ffd17f11fd8331e10101e20e210e0fd180fd6e5fd180fd1800e01e001b3e300f2100fd180fd834fd180e21e10e5101e20e031e00e0,0x1e0fd181fd18111fd8351e10101e20e21b3b31e400f2100f29f29fd1821e10e310e0fd182fd6e6fd182fd1820e3101e2001e1b3fd836b3be071fd181e0110303,0x110fd182e411c6e111030f620d40310b31e00e016fd6e7fd182fcefd182e2106100fd7650fd77001fd181e1fd7a9fd181e7fd7cefd181e010101e20e01fd182e,0x41c6101e0b91e4fd7cf1e7fd79cfd79d1e0fd8331e0fd8351e3fd183e21e7f07f071e1fd5bb1fd183fd6e9fd183e11e10e11e2fd1831e9771e00fd183e01e3b4,0xfd7f21e8fd06d1e90e21b4e310b4e61e5fd184fd6eafd184e11eff033c611fd0371e07e11fd038fd038fd1851e03311717e11331e1771c6e8117e31fd1851171,0xe27e21e07e0c67fd185e21e00e0110776107e001010fd1190d4016fd186e477036301010303076070e0fd5160fd55406fd6edfd186fd6eefd186e27060070e07,0xfd187e2fd7aafd187e7b4e160fd186fd18670d60e0b4e17fd186e407e03ef40fd188e2fd7abfd188e7b4e1fd189e13e17b4e03e17b4e417711c2e01fd518fd5b,0xc1fd18afd6effd18ae17b4e01e2fd18be1fd7acfd18be3b4e11e2c2e41fd18ae01b4e91107e01e10fd8370fd5be016fd18ce4113ef40fd5bf3e0fd18cfd6f2fd,0x18ce2113e273e11fd18de1fd7aefd18de7b4e110101e20e013e00b4e61e5fd5c01fd18efd6f3fd18ee11e431fd5be110e11eeb91e4be11b4e11e2fd18e1eb771,0xe3bd1fd18ee41ecb4e21e031e0fd8381e0b91e2be1e5bd1e0fd18f1e8b4e21e5fd5c11fd18ffd6f4fd18fe11e10e11edb4e11e2fd18f1e8771e00b4e61e43ef5,0x1ef607e31e1bd1e0fd1901e87e21e97ef103e2117e0be07e1b93e0077bd077fd191113e47eb13ef101fd192e17ec101017e13e0107e53307e7117e11e1f19fd,0x8396fd5c4116fd193e4113ef0071e03e3fd193fd6f7fd193e2113e5fd78031fd194e1fd7affd194e7fd7d4fd194e01fd193e01e2fd8281773e07fd193e013e01,0xe831fd5c411fd195fd6f8fd195e11e1fd74710e11e5fd7b01e0b91e4be1e7b8b81ef10fd8291e3bd1e0fd1951e0b41e731e0771e0fd195e31e831fd83a1e3fd1,0x96fd6f9fd196e11e17f0efd78cf0e1edfd7b11e7b3b31e5bd1e0fd1961e831e071e9fd82a1e47fd196e01e23eff01fd197e6fd7b3fd7b4fd197e7fd83bbe1717,0xe4b4e41fd198e413e4170b4e2fd198e5113e3070b4e213e00b4e43ef40fd197e2fd83cfd197e7b4e1fd198e13e17b4e03e17b4e41e43ef901e0b91e4be1e0fd1,0x99e41fd7b51e7b4e41e0bd1e0fd19a1e8b4e21e0fd19ae21e8b4e21e10b4e6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[y3,y4,y3S,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=882) (nx:=stop_x_7) (dH stop_P 24 54 [0x13ef301fd199e1fd83dfd199e7b4e11fd19ae01e2b4e013e07b4e6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 (LNa stop_l_8_1 stop_l_8_2)) (LNa stop_l_8_3 (LNa stop_l_8_4 stop_l_8_5)))
def stop_x_8:=t16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8:241=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[yK,y3,y4,y0,y6,y1,y2],[y3,y4,y0,yn,y6,y1,y2],[y8,y3,y4,y0,y6,y1,y2],[y26,y3,y4,y0,y6,y1,y2],[y5,y3,y4,y0,y1,y2],[y2W,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,yp,y2],[yd,y3,y4,y0,y6,y1,y2],[y3p,y3,y4,y0,y6,y1,y2],[y1q,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,yw],[yc,y3,y4,y0,y6,y1,y2],[y6M,y3,y4,y0,y6,y1,y2],[ya,y3,y0,y6,y1,y2],[y3,y0,y6,y1,y2,y9],[y3,y4,yv,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2f,y2],[y1X,y3,y4,y0,y6,y1,y2],[yS,y3,y4,y0,y6,y1,y2],[y3,y4,y1a,y0,y6,y1,y2],[y3,y4,y0,y6,y1,y2,y7],[yh,y3,y4,y0,y6,y1,y2],[yB,y3,y4,y0,y6,y1,y2],[y3,y4,y0,y6,y2q,y1,y2],[y3,y4,y0,y6,y1,y2,y1P],[yG,y3,y4,y0,y6,y1,y2],[y6N,y3,y4,y0,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=241) (nx:=stop_x_8) (dH stop_P 1634 67 [0xd2f09d3f04e5fd003e0f1fe5fd005c23e11c2fd005b4f2ffaefd005f43f66b4f04e133f52d2f0933f1ff37f1fe13e1f183f853f04e2f38f04e7f44f04e0f1fe1,0xfd0053311f39f251f0df451f1fe41313e4f523e6fd00af67fd00ae23e5fd00be2f68fd00be73f03fd00be7f69fd00be03d33fd00ae13e1f46f53f86f5433fd00,0xaf87fd00ae53e6b43e0f6a3e3fd00ae13e1d2f09f04f20e0f6bf20f03f20e33e0bde5f88c23fd4e83f6c33faff6dc2f47fd4edb4fd4eefd4effb0f6ef6fb4f20,0xe1d2f093e1f21bdf70bdf89bde23e1f8a3f8b3f20e2fd4f8f20e7fd4f9f20e0bde1fd4fa33fd4fbfd4fcfd4fdfd4fefd4fffb1fb2bde5fb33fd5033e4f033e0f,0x433f043e1f1ff1f3e1f40fd5043e2fd5053e2f713e0fb43e0b43e7f213eb1fd010e1fd508fd010e7f72fd010e01f40e03e11fd50a1fd50b13e0f40e13e1bde0,0xfd011fd011fd50cfd011e0fd50dfd50efd50ffb5fd51133f73fd513fd514fd515fd516fd011e1f373f67f70f893e0fb63fd5183fd5193fd51afd51bfd51c3fd0,0x11e2fd51dfd011e3fd51efd011e0fd51f33fd520fd521fd522fd523fd524fd5253f573e2f043e0c2c233c2c233c2c233c2c233bd3e3b43e0c2c23ef801fd012e,0x1f74fd012e7fd528fd012e01fd013e03e2c21fd5291bfbf3e0fd013e13e1c2c23e7fd015fb6fd015e23ebfd016e2fd52afd016ef00f8dfd016e0fd015e13f753,0xe2fd52d3e2fd52efd52ffd530fd531f8e3fd015e43fd5333e2bd3bdfd015e13e5b43e0fd5343e5f033e0f043e0fd5353e0f583e0bd3e0fd0173e3fd5373e0b43,0xe7fd017fd518fd017e23e8fd018e2fb7fd018e7f59fd018e0fd017e13e2fb8fd53bfd53cfb9f3a3e1fd017e13e1fd53f3e4f033e0f043e0fd5403e0fd5413e1b,0xdbd3e1fd019fba3e3fbb3e0b43ef701fd01ae1f5afd01ae7fbcfd01ae01fd019e03c2e0331f8f1bfbfc2e033bffd019e03e1b4b4fd547b4e1f03f03b4e1f04f0,0x4b4e0fd548b4e0fd549b4e0bdb4e0fd01bb4e03e0b4c23e0fd01ce1f183f8a3fd01bfd519fd01be13e3b4e2fd01ce2f76fd01ce7b4e1fd01be1bf33bfbfb4e0b,0xf33bfbfb4e43e7f63fd51af63e23e3b43e4fd01ee2fd54bfd01ee7fd54cfd01ee8f63e13e1b4fd54df91b43fd54f3e2fd5503e1b4f63e23fd5513e2bd3bd3eaf,0xd5473b4e0fd01fe5fd552f43fd553fd554f3bf6efd556fd557dce5fd558c23e1fd559c23e0fd01fe1f853f8b3dcfd51bdcfd51cdce23e1b4b43e1b4fd01fe2f9,0x2fd01fe7f93fd01fe0dce1f7733fd55db4fd55efbdb4dce5b43fd5603e5f03f033e1f04f043e1fd561fd5623e1fd563fd5643e1bdbd3e1fd021fd5653e2fd566,0x3e2fd56733b43ef60b4fd022e2fd568fd022e7b4e1fd021e13e1b4e13e1b4e5f03e3f04f03e7fd569f03e0f38f68fd4f8fd508fd023fd51dfd023e1f74fd52af,0xb7f5af76fd54bf92fd568fd023e1fd56afd56bfbefd56df94f95fbffd571fd023e5fc0fd573fd574fd575f44f69fd4f9f72fd024fd51efd024e1fd528f8df59f,0xbcb4fd54cf93b4f03e1fd024e1fd576f5bf5cf5db4f96f97fd57cb4fd57df03fd57ef03e1fd024e9b4f98f99b4f03e2f04f0413fd025fd025c2e03c2fc1c2c21,0x3fd4fa3fd026fd51ffd026e133f7533c2bf3f773c2e0f03c2f04c2c21fd025e1fd56afd025e7fd576fd025e03e0c2e0bdc2e0fd026c2e3f9ac2e0b41fd026e03,0xfc23e0c2c21f9bf781f79bfbf33c2bffd026e0c2c2f7ac2e03efe01fd027e1fd56bfd027ef003f031fd027f5bfd027e01fd028e03fc23e3c2c21fd5881f7b1fd,0x28ee3e5b43e0fd58a3eaf033e0f0433c23e0bd3e0fd0293e3fd58b3e0b43ef601fd02ae1fbefd02ae7f5cfd02ae01fd029e03e2f9c31fd58d1fd58e13e0fd02,0x9e13e1f5e3c2e03e0c2fd590c2e1f03f03c2e1f04f043e0c2e0bdc2e0fd02bc2e3fd591c2e0b413fd02cfd02c13fd4fb3fd02bfd520fd02be13c2e0fb8c2bf3f,0xd55d31fd02ce1fd56dfd02ce7f5dfd02ce01fd02be0c2e2f9cc21fd592fd5931fd594bfbfc2e0fd02be3c2e11fd02de0b4e03b4f9eb4b41f46fd4fc1fd02efd5,0x21fd02ee11fd52ffd53b1b4e4f03b4f03b4f04b4f04b4b41fd02de1f94fd02de7b4e3f9fb4e0bdb4e0fd02eb4e03b4e0c2b4e01fd02ee01e1b4f4ab4e21fd02e,0xe4b4e1d5e1f39f25f53fd4fdfd4fefd50afd030fd522fd030e1fd529fd530fd53cf8fb4fd54dfd55eb4fa0fd599fd59a3fd59bf6ef7c3d5e2f95d5e8f96f97d5,0xebfd59df03fd030e3f9bf78fd588fd58dfd592fd593b4f4ab4fa1f7db4e2fd030e7f7efc3fd030e5b4fc4fd5a3b4fd5a4c2fd5a53fd5a6c2fd5a73fa1f9ff7d1,0xf43fc5313fc6fc71fd031e3fd5abfd031f031f04b4e01f29e41c213131c2fa1f7dd51fd031e01f0df86fd4fffb11f29fd523f29e11fd531fb91b4f91fbdb41fd,0x31e1fbffd031e7fd57cfd031e01f29e21f791e0fd5941b4fa1f7db4fd5acb41f29e4b4fc81b4e13b4e0fc9b4e1f03f03b4e1f04f04b4b4d5b4e0bdb4e0fd033,0xb4e13fcab4e1c2fa2b4e0fd034e1f45f54fb2fd50bfd033fd524fd033e1bff8ef3abfbfb4e0fd034e2fd571fd034e8b4fd57db4e1fd033e1bff7bfd58ebfbfb4,0xe1fd5acb4bffd033e4b4e113fd035fd03513fb33fd036fd525fd036e1b4e03b4f4bb4b43e1b4e11fd035e1fc0fd035e5b4f03b4f04b4f04b4b4c2e1b4e31fd03,0x6e0b4e0fd5b2b4fd5b3b4b4c2e1b4e4bdb4fd036e8b4b4c2e03e0b4e23efe0fd037e2fd573fd037e7f98fd037e8fd038e13f7a3e1b4fc4fc8b43fd5b43e2fd5b,0x53fd038ee33b43e5c2e23e0c2fd5b6c2e0f03c2e0f04c2e0fd5b7c2e0fd5b8c2e0bdc2e0fa5b4e03e013fd03afd03a13fd5033fa5f57fa5e13c2e0fd53fc2b43,0xfd56031fd03ae1fd574fd03ae7f99fd03ae01fa5e0c2e1f5ec2b4fd5a31b4c2e1fa5e3b4b43e1b4e13e6f03f033e1f04f043e1fd5b9fd5ba3e1fd5bbfd5bc3e0,0xbd3e0fd03b3e2b43ef40fd03ce2fd575fd03ce7b4e1fd03be13e1b4e13e1b4e63b4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:27=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y3,y4,y0,y6,y1,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=27) (nx:=stop_x_9) (dH stop_P 42 5 [0xfd000e1d2f09d3f2ffd001faefd001e1f43f66f52f37f18f85f38f44fd000e2f39fd000e7f25fd000e0fd001e1f0df45f67f68f69f46f53f86fd001e5f54f87f,0x6af6b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 17725981216081922762
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 5) (p2 := 7) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133868__k13

theorem PEqualNP.Outside.V_meta_133868__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216081922762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725981216081922762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_133868__k13.upper, PEqualNP.Outside.V_meta_133868__k13.lower⟩
