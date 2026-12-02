import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127837__k14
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


def WD:=[[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xffff0000ffff0000,0xc0c0c0c0c0c0c0c0,0xff000000ff000000,0xf000f000f000f000,0xeaeaeaeaeaeaeaea,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xff000000ff00,0x2a2a2a2a2a2a2a2a,3435973836,0xcc00cc00cc00cc00],[0xffffffffc0c0c0c0,0x3300330033003300,4042322160,0xffffffffaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xfcfcfcfcfcfcfcfc,0xcccc0000cccc0000,0x8888888888888888,0x3f003f003f003f00,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0x2222222222222222,0xff003000ff003000,0xf000f000f000f00,0xaaaaaaaafafafafa,0xfcccfcccfcccfccc],[0xccc0ccc0ccc0ccc,3233857728,0xc0f0c0f0c0f0c0f0,0xcccccccc0c0c0c0c,0x3c3c3c3c3c3c3c3c,0xfafafafafafafafa,0xf0f0f0f0c0c0c0c0,0xccccccccc0c0c0c0,0xc000c000c000c000,0x4444444444444444,0x5555555544444444,0xaa00aa00aa00aa00,0x5050505050505050,0xfffffffff0f0f0f0,0xffff3030ffff3030,0xa0a0a0a0a0a0a0a0],[0xa0a0a0a0a0a0a0a,0xff303030ff303030,0xaaaaaaaa0a0a0a0a,0xaa00aa00aa00aa,0xf0f0f0f030303030,0xffffffff0c0c0c0c,0xaaaaaaaa88888888,0xfff0fff0fff0fff0,0xffffffffff003000,0xffffffff2a2a2a2a,0xf000f000f000f0,0xffffffff30303030,0xe0e0e0e0e0e0e0e0,0xffaaffaaffaaffaa,0xffffffff0a0a0a0a,0xcfcf0000cfcf0000],[0x3232323232323232,0x30f030f030f030f0,0xf0f0f0f0c0c0c0c,0x3030f0f03030f0f0,0xff000000ff0000,0xffccff00ffccff00,0xeeeeeeeeeaeaeaea,2863311530,0x5500550055005500,0xf0f00000f0f00000,0xaaaaaaaaeaeaeaea,0xffffffff22222222,0x4040404040404040,0xf300f300f300f300,0xffd5d5d5ff000000,0x4c4c4c4c4c4c4c4c],[0x3300ff003300ff00,0xe2e2e2e2e2e2e2e2,0xfffffffff000f000,0xccccccccfcfcfcfc,0xd0d0d0d0d0d0d0d0,0xfaaafaaafaaafaaa,0xcacacacacacacaca,808464432,0xecececececececec,0x7070707070707070,0xcc00cc00cc00cc,0xc4c4c4c4c4c4c4c4,0xf8c8f8c8f8c8f8c8,0xf8f8f8f8f8f8f8f8,0xb0b0b0b0b0b0b0b0,0x8080808080808080],[0xc0ccc0ccc0ccc0cc,0x5555555504040404,4244438268,0xbabababababababa,0xffffff00ffffff00,0xf0f0f000f0f0f0,0xf888f888f888f888,0xfcfcfcfc3c3c3c3c,0xddccddccddccddcc,0xfff0f0f0fff0f0f0,0xfcdcfcdcfcdcfcdc,0xffffccccffffcccc,0xcfcccfcccfcccfcc,0xd5d5d5d500000000,0xffffffff33003300,0x3333333330303030],[0xf2f2f2f2f2f2f2f2,0xcececececececece,0xf4f4f4f4f4f4f4f4,0xeecceecceecceecc,0x44cc44cc44cc44cc,0xaaa0aaa0aaa0aaa,0xaaaaaa00aaaaaa,0xcc000000cc000000,0xfff00000fff0000,0xf3c0f3c0f3c0f3c0,0x330033003f003f00,0xccccccccc000c000,0x50f050f050f050f0,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0x1010101010101010],[0xf00ff000f00ff00,0x3333000033330000,0xf0f00000f0f0,0xcfcfcfcfcf000000,0x2aea2aea2aea2aea,214699212,0x222222222a2a2a2a,0xffffffffcc00cc00,0xf0f0f0f0fcfcfcfc,0x3f3f3f3f0c0c0c0c,4278255360,202116108,0xdcdcdcdcdcdcdcdc,0xffaaaaaaffaaaaaa,0xfff00000fff00000,0xe0e0e0e0e0e0e0e],[0xfa00fa00fa00fa,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a,0x3700370037003700,0xffffffffc000c000,0xaaaaaaaa2a2a2a2a,0x88cc88cc88cc88cc,0xf3f3f3f3c0c0c0c0,0xfffffffffcfcfcfc,0xa8a8a8a8a8a8a8a8,0xee00ee00ee00ee00,0xcf00cf00cf00cf00,0xa0f0a0f0a0f0a0f0,0x3000300030003000,0xf0f00000f0f0000,0xfc00fc00fc00fc00],[0xcc0ccc0ccc0ccc0c,0x30f0f0f030f0f0f0,0xcccccc00cccccc,0xf0f0f000f0f0f000,0x5555555555001000,0xfff0f0f0ff303030,0xffffffffff303030,0xffaabaaaffaabaaa,0xcfc0cfc0cfc0cfc0,0xf0f0f0f3c3c3c3c,0xaf00af00af00af00,0xeee0eee0eee0eee,0xf0ff0000f0ff0000,0xfcf0fcf0fcf0fcf0,0xcc000000cc0000,0xf030f0f0f030f0f0],[0xfcccf000fcccf000,0xc0c00000c0c00000,0xcc00cccccc00cccc,0xf0000000f0000000,0xff0f0000ff0f0000,0xfcfcccccfcfccccc,0xaa8aaa00aa8aaa,0xc8fac8fac8fac8fa,3237003504,0x6a6a6a6a6a6a6a6a,0xaea0aea0aea0aea,0xeaeaeaeac8c8c8c8,0xaaaaaaaababababa,0xff00f000ff003000,0xcccccccc00cc00cc,0x2020202020202020],[0xff00ff00f000f000,0xcc00cc00c000c000,0xffffffff0f000f00,0xf3f0f3f0f3f0f3f0,0xff00ff00cc00cc00,855651072,0x5454545454545454,0xa000a000a000a000,0x4f444f444f444f44,0xf000ff00f000ff00,0xf0faf0faf0faf0fa,0xaaaa0000aaaa0000,0xccccffccccccffcc,0xff00f000ff00f000,0xfffff0f0fffff0f0,0xf0fcf0fcf0fcf0fc],[0xff0cff0cff0cff0c,0xf400f400f400f4,0xff44ff44ff44ff44,0xf040f040f040f04,0xf444f444f444f444,0xf030f030f030f030,0xcc0c0c0ccc0c0c0c,0xccc0c0c0ccc0c0c,0x3f00ff003f00ff00,0x3000f0003000f000,0xc0f000f0c0f000f0,0xccfc00f0ccfc00f0,0xcf000f00cf000f00,0x33ff000033ff0000,0xf000f0f0f000f0f0,0xcccc0000cccc],[0xf0f0c0c0f0f0c0c0,0xc0c0f0f0c0c0f0f0,0xf0c0f0c0f0c0f0c0,0xfffff000fffff000,0xcccccccccc080808,0xffd5d5d5ffc0c0c0,0xff88b888ff88b888,0xffffffffff2a2a2a,0xffccfcccffccfccc,0xffffffffffaabaaa,0xffffffff20202020,0xf0c0f000f0c0f0,0xaaaaaaaa8a8a8a8a,0xd0c0d0c0d0c0d0c0,0xffffffff3f003f00,3234644172],[0xc800c800c800c800,0x2a2a2a2a3a3a3a3a,0xcfcfcfcfc0c0c0c0,0xf0f0f0f0c000c000,0xf0f0f0f0c0f0c0f0,0xccccccccffccffcc,0xff00ff000f000f00,0xa2a2a2a2a2a2a2a2,0xfaf0faf0faf0faf0,0x22aa22aa22aa22aa,0x8800880088008800,0x5f005f005f005f00,0xbbaabbaabbaabbaa,0x1100110011001100,0x5000500050005000,0xffccffccffccffcc],[0xf0000000f000000,0xf222f222f222f222,0xffdcffdcffdcffdc,0xff00ffaaff00ffaa,0xaaaa0000aaaa,0xffc8ffc8ffc8ffc8,0xfcf8fcf8fcf8fcf8,0xccc8ccc8ccc8ccc8,0x32fa32fa32fa32fa,0xc000c000c000c,0xfffafffafffafffa,0xccc0ccc0ccc0ccc0,0xcccccc00cccccc00,0xf0c0f000f0c0f000,0xc0c0c000c0c0c0,0xff000f00ff000f00],[0xc0ccccc0c0ccccc,0xfff0ff00fff0ff00,0x8080800cccccc,9042521081573616,0x3f1515153f000000,0xcccccccccc888888,0x8888888888cccccc,0xe222e222e222e222,0x8c808c808c808c8,0x22ea22ea22ea22ea,0xea2aea2aea2aea2a,0x33003300f3c0f3c0,0xcc888888cc888888,0xaaaaaaaaeafaeafa,0xaaaaaaaa2a0a2a0a,0xf555f555f444f444],[0xfcccfcccf0c0f0c0,0xaaa0aaa0afa0afa,0x3200320032003200,0x3b0a3b0a3b0a3b0a,0x3f3f3f3f30303030,0xd500d500d500d500,0xff00ff00c000c000,1056980736,0x444044404440444,0x3a2a3a2a3a2a3a2a,0xfc0cfc0cfc0cfc0c,0xcfcfcfcfc000c000,0x80a080a080a080a0,0x4050405040504050,0xccffccffc0f0c0f0,0xf0f0f0f03c3c3c3c],[0xf000f000fcccfccc,0x222222222aaa2aaa,0x33003300f300f300,0xc0c0c0c0f0c0f0c0,0xb8b8b8b8b8b8b8b8,0x3a3a3a3a3a3a3a3a,0x80c080c080c080c0,0xd5c0d5c0d5c0d5c0,0xf0f0f0f000f000f0,0xff00ff0033003300,0x3333333330003000,0xaa88aa88aa88aa88,0x88aa88aa88aa88aa,0xaeaeaeaeaeaeaeae,0xb300b300b300b300,0xcae0cae0cae0cae],[0xd050d050d050d050,0x7700770077007700,0xefccefccefccefcc,0xb0a0b0a0b0a0b0a0,0xff550000ff550000,0xaaa0aaa0aaa0aaa0,0x5550555055505550,0xa0a0aaaaa0a0aaaa,0xfcfe0000fcfe0000,0xff230000ff230000,0xfcff0000fcff0000,0xfcfefcfefcfefcfe,0xdc00dc00dc00dc,0x300030003000300,0xff00aaaaff00aaaa,0xaaaaa000aaaaa],[0xf050f050f050f050,0xffaaff00ffaaff00,0x5500ff005500ff00,0xf0f0fafaf0f0fafa,0xff005500ff005500,0xa0aaa0aaa0aaa0aa,0xaaaaa0a0aaaaa0a0,0xff00f000ff00f0,0xaaaa00aaaaaa00aa,0xf0f0fff0f0f0fff0,0xc444c444c444c444,0xf400f400f400f400,0xfff4fff4fff4fff4,0xf040f040f040f040,0x44f444f444f444f4,0xc800c800c800c8],[0xafa0afa0afa0afa,0xcc04cc04cc04cc04,0x3f2a3f2a3f2a3f2a,0xc080c080c080c08,0xfaa0faa0faa0faa,0xc0c4c0c4c0c4c0c4,0xffc0ffc0ffc0ffc0,0x404040404040404,0xeeaaeeaaeeaaeeaa,0x44004400440044,0x3c3cfcfc3c3cfcfc,0xf3c0f300f3c0f300,0xfc30fcf0fc30fcf0,0xc000c0c0c000c0c0,0xc000f0f0c000f0f0,0xc0f0f000c0f0f0],[0xcccc0c0ccccc0c0c,0xccccccc0ccccccc,0xc000ccccc000cccc,0xc0cccc00c0cccc,0xf0303030f0303030,0x30f0303030f03030,0xff330000ff330000,0xfff0ccc0fff0ccc,0xf0ffc0ccf0ffc0cc,0xf0fcccc0f0fcccc,0xf333f000f333f000,0x3f330f003f330f00,0xf0c0f0c0f0c0f0c,0xff00cc00ff00cc00,0xcc00ff00cc00ff00,0x3333303033333030],[0xf0f000f0f0f000f0,0xffff0000ffff00,0xffff00f0ffff00f0,0xff00fff0ff00fff0,0xf0f0f000f0f0f00,0xeaeaeaeaea2a2a2a,0x2a2a2a2a2aeaeaea,0xc0c0c0c0c0000000,12632256,0xcfcfcfcfcf8a8a8a,0x7575757575303030,0xcacaca00cacaca,0xcfc8cfc8cfc8cfc8,0xcfcfcf00c0c0c0,0xaaeaeaeaaaeaeaea,0xffffffff00c0c0c0],[0xffaafaaaffaabaaa,0xeee0eee0aea0aea,0x22ee22ee2aea2aea,0xffffffff32003200,0xc8eac8eac8eac8ea,0x8cc08cc08cc08cc,0xd5d5d5d5c4c4c4c4,0xbcbcbcbcbcbcbcbc,0xfffffffff3c0f3c0,0xfffffffff0c0f0c0,0xffffffff3c3c3c3c,0xcaeacaeacaeacaea,0xeaeaeaeacacacaca,0xfcfcfcfc0c0c0c0c,0x9a9a9a9a9a9a9a9a,0xdfdf1010dfdf1010],[0xffcfff00000000,0xff000000ff303030,0xffbababaffbababa,0xc0c0c0c0ccc0ccc,0xfaaafaaaf888f888,0x5555555577447744,0xeeeeeeeeeaaaeaaa,0xc0c0c0c0c0f0c0f0,0x2a2a2a2a0a2a0a2a,0xe000e000e000e000,0xe0eee0eee0eee0ee,0xeca0eca0eca0eca0,0xb3a0b3a0b3a0b3a0,0xcd00cd00cd00cd00,0xce0ace0ace0ace0a,0xe0c0e0c0e0c0e0c0],[0xb030b030b030b030,0xc8c0c8c0c8c0c8c0,0x3230323032303230,0xeac0eac0eac0eac0,0x40c040c040c040c0,0xd0c0d0c0d0c0d0c,0x2030203020302030,0x7030703070307030,0xc4c0c4c0c4c0c4c0,0x3130313031303130,0xecfcecfcecfcecfc,0x4c0c4c0c4c0c4c0c,0xa8fca8fca8fca8fc,0x5d0c5d0c5d0c5d0c,0x7530753075307530,0xea00ea00ea00ea00],[0xeaaaeaaaeaaaeaaa,0x2aaa2aaa2aaa2aaa,0xc0c0c0c0ffc0ffc0,0xc0c0c0c000c000c0,0xfffffffff300f300,0xaaaaaaaa08080808,0xbaaabaaabaaabaaa,0x8aaa8aaa8aaa8aaa,0xffffffff30003000,0x3000ff003000ff00,0x3030ff303030ff30,4243651824,0xffffffff30f030f0,0xf0f0f0f0c000c00,0x33ff33ff30f030f0,0xcc00cc00fcf0fcf0],[4092654576,0xffffffffc0f0c0f0,0xf0f0f0f030003000,0x33003300f3f0f3f0,0xfffffffffcccfccc,0xfff0fff0ccc0ccc,0xffffffffcfcccfcc,0xf0fff0ffc0ccc0cc,0xf000f000c000c000,0xf000f003f003f00,0xf0f0f0f0f3f0f3f0,0xfffff0f0ffff3030,0xf0f0000cfcf0000,0xf000f00cfcccfcc,4241292492,0x888088808880888],[0xffffffff0ccc0ccc,3486306252,0x4044404440444044,0xffffffffc0ccc0cc,0xcccccccc0c000c00,0x3333333303000300,0x30303030f030f030,0xc0c0c0c0ccc0ccc0,0x3030303033303330,0xfcfcfcfcccfcccfc,0xc0c0c0ccc0ccc0c,0xf5f0f5f0f5f0f5f0,3422604288,0xf0f0f0f0fff0fff0]]
def WP:=[[16,19,17,18,0,22,21,23,5,20,6,7,24,4,25,26],[3,8,2,27,28,29,30,33,31,34,36,39,38,40,37,43],[45,49,41,48,44,52,47,46,51,50,42,54,53,56,55,58],[57,60,59,32,63,61,64,67,62,70,65,68,74,76,66,79],[80,81,71,82,83,84,87,89,88,75,77,72,92,93,86,90],[95,85,96,98,97,103,100,105,101,106,102,99,107,110,111,73],[113,109,69,114,115,112,117,94,35,104,118,119,124,126,127,129],[130,132,133,134,122,116,135,136,78,108,137,125,138,139,128,140],[141,142,143,121,123,144,146,147,148,149,150,153,154,155,156,158],[159,160,161,162,145,163,164,166,151,167,9,169,131,170,171,120],[172,173,157,174,175,176,177,178,179,180,181,182,184,165,152,168],[186,187,188,189,190,191,192,193,194,195,196,198,183,91,199,200],[201,202,203,204,205,206,207,185,208,209,210,211,212,213,214,215],[216,217,219,220,221,222,223,224,225,226,227,228,229,230,231,232],[233,234,235,236,237,238,239,240,241,242,243,197,244,245,246,247],[248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263],[264,265,266,267,268,269,270,271,272,218,273]]
def s0T:=0x6a6a6a6a6a6a6a6a
def s0R:=[0,1,2]
def s0E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:=[[0,1,2,3,4]]
def s0d1:=mD WD WP 3 3 [340]
def s0x1:=t16 s0d1
def s0d2:=mD WD WP 19 21 [0x15041524154b8104b4124]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 4:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s0C1 s0K1
  have l1:=lSF2 s0d1 0 [] (dH s0P 0 0 []) c (LN0 true s0T 0)
  have n1:1=s0d1.length:=by decide +kernel
  have l2:=lSF2 s0d2 1 s0x1 (dH s0P 2 2 [0]) c l1 n1
  have n2:5=s0d2.length:=by decide +kernel
  have l3:=lSF2 s0d3 5 s0x2 (dH s0P 5 5 [4660]) c l2 n2
  exact lSr2 s0B l3

def s1T:=0x6e6e6e6e6e6e6e6e
def s1R:=[0,1,2]
def s1E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 10 [133702861828]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 12 18 [0xd9104dbb715b5b81b5]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s1C1 s1K1
  have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
  have n1:2=s1d1.length:=by decide +kernel
  have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1 n1
  have n2:4=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2 n2
  exact lSr2 s1B l3

def s2T:=0x1e1e1e1e1e1e1e1e
def s2R:=[0,1,2]
def s2E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0,1,2,3,4]]
def s2d1:=mD WD WP 3 4 [50980]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 13 20 [0x1c7240b7b7c40b7d51b5]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 4:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s2C1 s2K1
  have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
  have n1:1=s2d1.length:=by decide +kernel
  have l2:=lSF2 s2d2 1 s2x1 (dH s2P 2 2 [0]) c l1 n1
  have n2:5=s2d2.length:=by decide +kernel
  have l3:=lSF2 s2d3 5 s2x2 (dH s2P 5 5 [4660]) c l2 n2
  exact lSr2 s2B l3

def s3T:=0x3e3e3e3e3e3e3e3e
def s3R:=[0,1,2]
def s3E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 10 [65553773604]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 15 20 [0xc724c40b502d14db024]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s3C1 s3K1
  have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
  have n1:2=s3d1.length:=by decide +kernel
  have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1 n1
  have n2:4=s3d2.length:=by decide +kernel
  have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2 n2
  exact lSr2 s3B l3

def s4T:=0xacacacacacacacac
def s4R:=[0,1,2]
def s4E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:List (List Nat):=[]
def s4d2:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 3:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s4C1 s4K1
  have l2:=lSF2 s4d2 0 [] (dH s4P 0 0 []) c (LN0 true s4T 1)
  exact lSr2 s4B l2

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
def s5d1:=mD WD WP 6 9 [8357458724]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 13 19 [0x1c724d51b515b5b41b5]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [4132]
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

def s6T:=0x1818181818181818
def s6R:=[0,1,2]
def s6E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:List SD:=[]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s6d2:=mD WD WP 52 85 [0xc0c72410f43410f1b410f3541f22041f2e24f151b51bfb5f051b5dbd6040b324ba0b5f60b7f93b7b8b414]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 44 62 [0xc0102410c7b2c410b2d5b7d9b7102d14db1024d6b715b5102c34b81024b4b7]
def s6x3:=t16 s6d3
def s6d4:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 5:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zN
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s6C1 s6K1
  have l2:=lSF2 s6d2 0 [] (dH s6P 0 0 []) c (LN0 true s6T 1)
  have n2:15=s6d2.length:=by decide +kernel
  have l3:=lSF2 s6d3 15 s6x2 (dH s6P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s6d3.length:=by decide +kernel
  have l4:=lSF2 s6d4 12 s6x3 (dH s6P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s6B l4

def s7T:=0x1ab81ab81ab81ab8
def s7R:=[0,1,2,3]
def s7E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:=[(13107,4,[2,0,3],false),(43690,4,[1,2,3],false),(39321,4,[0,2,3],false),(255,3,[0,2,1],false),(65280,4,[0,1,2],false),(61680,3,[3,1,0],true),(61455,5,[0,1,2],false)]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(1,[(1,0,1)]),(2,[]),(1,[(1,2,0)]),(3,[]),(4,[(1,0,1)]),(0,[(2,1,2)]),(4,[(3,1,2)]),(5,[]),(0,[]),(4,[]),(6,[(3,1,2)]),(6,[])]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[1,0,5,9,11,6,3,10,2,4,14,15,7,16,17,8],[20,21,23,18,19,22,32,33,34,35,37,39,24,25,26,27],[28,29,30,31,36,38,12,40,41,42,43,13]]
def s7d3:=mD WD WP 14 31 [0xf441f6124d7fd14bb5f60d70b2f45b7]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 140 82 [0x10f1b234c4b41b2d91f2eb210b51b5f15d91b5d910c38b4d910810f3428dbb410810f61281b5f4410b5d710f6124d71b2f36d71b2d7102fc54f44d71024d7102,0xc34b4d71024dc102c34dcb41024f601023410b1c38f451028b410b18fd14c10281ceb5f371b5102cb8]
def s7x4:=t16 s7d4
def s7d5:=mD WD WP 36 52 [0xc410234d9b7dbb7d7b7d71024dcb7102c334b41028bcb710b1b2]
def s7x5:=t16 s7d5
def s7d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 7:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zS 0 s7B s0B s0L (zS 1 s7B s3B s3L (zE 0 1 s7B s1B s1L (zS 0 s7B s4B s4L (zS 8 s7B s5B s5L (zS 4 s7B s4B s4L (zE 2 3 s7B s6B s6L (zN)))))))
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,32,128,512,2048,4096] [1,2,4,64,256,1024,8192,16384,32768] s7C1 s7K1
  have l3:=lSF2 s7d3 0 [] (dH s7P 1 1 [1]) c (LN0 true s7T 2)
  have n3:4=s7d3.length:=by decide +kernel
  have l4:=lSF2 s7d4 4 s7x3 (dH s7P 47 59 [0x18e01e3619e012501e229112ab01191e12b12a1b200b318b2b31b40202]) c l3 n3
  have n4:30=s7d4.length:=by decide +kernel
  have l5:=lSF2 s7d5 30 s7x4 (dH s7P 224 19 [0x1100636a65621001007b0301b2b3b86b9170025520030e0b5b6301ba6100255230e23b72012c1c26217232c300110e0240141224420401c4c521c62c72c81100,0x110e11bb1bc040545b154540e5b1bdb1be88b53c9060bbbd13137311bf32552600ca331125527b0b6b7bcbe1313b4b4c0cb600cc25232cd112412122420ce024,0x1cf12bfc042252232e0]) c l4 n4
  have n5:10=s7d5.length:=by decide +kernel
  have l6:=lSF2 s7d6 10 s7x5 (dH s7P 26 36 [0x70a0b00b20b3b804b907b57b6747bab744d0]) c l5 n5
  exact lSr2 s7B l6

def s8T:=0x7e7e7e7e7e7e7e7e
def s8R:=[0,1,2]
def s8E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s8d2:=mD WD WP 51 88 [0xc0c72410f43410f1b410f3541f2204d90d141f34241f21b51f53b5f461b515c34fd14d024fc4b7f29b7f45b7]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 44 62 [0xc0102410c7b2c410b2d5b7d9b7102d14db1024d6b715b5102c34b81024b4b7]
def s8x3:=t16 s8d3
def s8d4:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 5:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s8C1 s8K1
  have l2:=lSF2 s8d2 0 [] (dH s8P 0 0 []) c (LN0 true s8T 1)
  have n2:15=s8d2.length:=by decide +kernel
  have l3:=lSF2 s8d3 15 s8x2 (dH s8P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s8d3.length:=by decide +kernel
  have l4:=lSF2 s8d4 12 s8x3 (dH s8P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s8B l4

def s9T:=0x2c2c2c2c2c2c2c2c
def s9R:=[0,1,2]
def s9E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,1,2,3]]
def s9d1:=mD WD WP 6 10 [64463262500]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 11 18 [0xc724c40b5d9b7d6b7]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 4:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s9C1 s9K1
  have l1:=lSF2 s9d1 0 [] (dH s9P 0 0 []) c (LN0 true s9T 0)
  have n1:2=s9d1.length:=by decide +kernel
  have l2:=lSF2 s9d2 2 s9x1 (dH s9P 2 2 [1]) c l1 n1
  have n2:4=s9d2.length:=by decide +kernel
  have l3:=lSF2 s9d3 4 s9x2 (dH s9P 4 4 [291]) c l2 n2
  exact lSr2 s9B l3

def s10T:=0x7fa07fa07fa07fa
def s10R:=[0,1,2,3]
def s10E:=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[0,3,1,4,2,5,6]]
def s10d4:=mD WD WP 12 15 [0xd7102341023f0f4]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 6:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 0 s10B s3B s3L (zS 2 s10B s2B s2L (zS 0 s10B s1B s1L (zE 0 3 s10B s5B s5L (zN))))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,64,128,256,512,1024] [1,4,2048,4096,8192,16384,32768] s10C1 s10K1
  have l4:=lSF2 s10d4 0 [] (dH s10P 5 5 [9218]) c (LN0 true s10T 3)
  have n4:2=s10d4.length:=by decide +kernel
  have l5:=lSF2 s10d5 2 s10x4 (dH s10P 18 22 [0xe1201e356330020e521e1]) c l4 n4
  exact lSr2 s10B l5

def s11T:=0x6ac86ac86ac86ac8
def s11R:=[0,1,2,3]
def s11E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(52428,4,[0,2,3],false),(65280,4,[0,1,2],false),(43690,4,[1,3,2],false),(61680,4,[1,0,3],false)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[]),(3,[(0,1,2)]),(1,[]),(0,[(0,0,2)]),(3,[]),(2,[(0,0,2)]),(1,[(2,1,2)]),(3,[(2,1,2)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(2,[(0,2,1)]),(0,[(0,1,2)])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,2,1,3,4,6,5,7,8,14,16,23,20,9,17,18],[21,22,28,15,19,25,24,26,29,43,27,30,31,36,37,38],[39,40,41,45,32,33,34,35,10,42,44,46,47,48,49,11],[50,51,52,12,53,13]]
def s11d3:=mD WD WP 69 115 [0xc0d7534f36c0d724c0d75b2c0d754bac05341fd14e024f151534f36b7fc6d7024f37b7f36d7154bad7024bad7504fd14f1b2c8153410fd150b2]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 151 113 [0xf2310234f1cb7fc7b7fd151b7c0d7b5c0d7024c015234c0158f15102b2f94b7fc8b7d91508f361028f44b7d71508b8d71b2d71bd024d710b18fc7d7108f36b7f,0x94b7f44b7d715b2d71504b8d71b2dc15024dc1504dcb81b2ba102341d2b5c21b5150b18f231508bab71d2b5c21b5fc61028f06b7f37b7c8b7]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 39 53 [0xc010234d9b7d7b7d71024dcb71502341508b81b51bd02b210b1b2]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 7:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 2 s11B s1B s1L (zS 8 s11B s0B s0L (zS 1 s11B s1B s1L (zS 4 s11B s0B s0L (zN))))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,64,128,512,2048,8192,16384] [1,2,4,16,32,256,1024,4096,32768] s11C1 s11K1
  have l3:=lSF2 s11d3 0 [] (dH s11P 12 12 [2281201410851]) c (LN0 true s11T 2)
  have n3:16=s11d3.length:=by decide +kernel
  have l4:=lSF2 s11d4 16 s11x3 (dH s11P 135 47 [0x294211336b86ab36613a0053227b479b37702b9b10b111b5210b592e0800b611b03b6621b8bbb031331baa3e0226bb7bc76b3663e468866b2262e177b288b2b,0xf8e03b220ba20e0b72b1730b4bcb720223bd2b622b003b7]) c l3 n3
  have n4:40=s11d4.length:=by decide +kernel
  have l5:=lSF2 s11d5 40 s11x4 (dH s11P 237 57 [0x10933b8a22b30e011b4b9110b1b50031900b611b022bb1131e0ba522a00bcb033bf11b4113121241b7bdc0446c1343141c966cacb33cc1b91e531c2c333c46,0x14124242442441e5c5c6b2b2c7cd91ce1b10ba557c2c530e0be22cf0e035002c8225d07d170b50e1b7c322c67050d222d30e12035350503553550e1bdc488c7d,0x40e1a1d51c0420be33d60e320b01d715d8c14be0d90c854da223e0223]) c l4 n4
  have n5:10=s11d5.length:=by decide +kernel
  have l6:=lSF2 s11d6 10 s11x5 (dH s11P 28 36 [0x9001b8151ab314b41b9b105b50b6040b0445]) c l5 n5
  exact lSr2 s11B l6

def s12T:=0x3dc03dc03dc03dc
def s12R:=[0,1,2,3]
def s12E:=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:=[(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(13107,4,[3,0,2],false)]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,3)]),(0,[]),(1,[]),(0,[(0,1,2)]),(2,[]),(0,[(3,1,2)])]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[1,4,2,6,0,3,5,7,8,9]]
def s12d3:=mD WD WP 5 6 [1231668]
def s12x3:=t16 s12d3
def s12d4:=mD WD WP 20 27 [0x10b12341023f074f0110234c5b7]
def s12x4:=t16 s12d4
def s12d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 6:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zS 1 s12B s5B s5L (zS 0 s12B s2B s2L (zS 0 s12B s5B s5L (zN)))
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,16,64,128,256,512] [1,2,32,1024,2048,4096,8192,16384,32768] s12C1 s12K1
  have l3:=lSF2 s12d3 0 [] (dH s12P 1 1 [4]) c (LN0 true s12T 2)
  have n3:1=s12d3.length:=by decide +kernel
  have l4:=lSF2 s12d4 1 s12x3 (dH s12P 12 12 [2555807662118]) c l3 n3
  have n4:4=s12d4.length:=by decide +kernel
  have l5:=lSF2 s12d5 4 s12x4 (dH s12P 16 19 [0xe120020e5201e73789]) c l4 n4
  exact lSr2 s12B l5

def s13T:=0x3fd5c0003fd5c0
def s13R:=[0,1,2,3,4]
def s13E:=[(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:=[(3435973836,6,[0,2,3,4],false)]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[6,7,8,10,12,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,9,11,13,22,23,24,25,26,27,28,29,30,31])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0]]
def s13d6:=mD WD WP 6 6 [1057636]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 7:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zS 2 s13B s12B s12L (zN)
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [64,128,256,1024,4096,16384,32768,65536,131072,262144,524288,1048576,2097152] [1,2,4,8,16,32,512,2048,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s13C1 s13K1
  have l6:=lSF2 s13d6 0 [] (dH s13P 2 5 [61425]) c (LN0 true s13T 5)
  exact lSr2 s13B l6

def s14T:=0x1aee1aee1aee1aee
def s14R:=[0,1,2,3]
def s14E:=[(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(13107,4,[0,2,3],false),(61680,4,[0,1,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(0,[(3,1,2)]),(0,[]),(3,[(1,0,1)]),(2,[(0,0,2)]),(1,[(3,0,1)]),(3,[(3,0,1)]),(1,[]),(2,[(3,1,0)]),(3,[(3,1,2)]),(2,[(3,0,2)])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[1,2,3,5,6,7,9,11,12],[0,4,8,10,13,14,15])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,1,2,3,5,6,10,7,4,20,14,15,16,18,8,19],[21,22,23,28,17,26,27,29,35,43,24,25,30,31,32,33],[37,40,41,45,9,34,36,38,39,42,44,11,12,46,47,48],[49,50,51,52,53,13]]
def s14d3:=mD WD WP 68 127 [0xf0d0c7b14f29c7234fc9b710f62b14f0df62c724f0dc7b1b2f0dc7b141f62b7c72f1d34c7b1b5f951b21fd1522b51f750b14f0d0b1f1d410f63b141fd153034]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 171 19 [0xf0d0c7234b41b5bcb710f02b2f4710b210f62b2fca10b210c7b18c510c78f0dc7281f02b7f471b51f62b5fca1b51c7b1b21c7b18c51c7b2d51b12b2d51b18c5d,0x51b210f532b2fcb10b21f75b5d610b1810f6428f6510b2f0d10b124f0d10b141f290234f661b510f63b2b410b181fc90281ceb5102f1d8102cb810b1f1d8fcb1,0xb1810b1cb8f6610b18]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 33 51 [0x10c72341b5d51b5d610b5f0db7b4b7bcb710b1b210b18c510b2]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 7:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 0 s14B s0B s0L (zS 4 s14B s2B s2L (zS 0 s14B s9B s9L (zS 8 s14B s5B s5L (zN))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 14 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,32,64,128,512,2048,4096] [1,16,256,1024,8192,16384,32768] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 11 12 [128849088528]) c (LN0 true s14T 2)
  have n3:16=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 16 s14x3 (dH s14P 137 47 [0xab0211b123012b90a00b938041122b25b459551e0b0120b2b5b15b6211b4100b7755759b551e458855b3050e177b38b38bf88b3081c001ba2ba211b4330071,0x7a977bb7b00011b803b80b10bc1b6300b7bb31ba70e0b80]) c l3 n3
  have n4:40=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 40 s14x4 (dH s14P 240 59 [0x20220400112a22411b0454b1b911b2b4339b5b622421e12e3b7bf11c0ba55bbb8bc151c124204404404042e5c2c3b3c9b3c4110cab2022bd33cb2e0121c56320,0xcc90bd11cd2e0ab72e0322c63c7332ceb221100be33cfb04d060101d14c862d29233be11d300b140303e0b8c22d42bd767c53c60d50be060c800331e0331360b,0x5bc70c37d67d73e2c70d80d900300336316161661863638b6c1da8c43e5]) c l4 n4
  have n5:10=s14d5.length:=by decide +kernel
  have l6:=lSF2 s14d6 10 s14x5 (dH s14P 28 36 [0x2ab024b1262b9232b2464b44339b5b6336b7]) c l5 n5
  exact lSr2 s14B l6

def s15T:=0x2e2e2e2e2e2e2e2e
def s15R:=[0,1,2]
def s15E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:List SD:=[]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:List (List Nat):=[]
def s15d2:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 3:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zN
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s15C1 s15K1
  have l2:=lSF2 s15d2 0 [] (dH s15P 0 0 []) c (LN0 true s15T 1)
  exact lSr2 s15B l2

def s16T:=0x3cec3cec3cec3cec
def s16R:=[0,1,2,3]
def s16E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0,3,1,4,2,5,6]]
def s16d4:=mD WD WP 12 15 [0x1bd02341023fcc4]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 6:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 1 s16B s1B s1L (zS 0 s16B s0B s0L (zS 4 s16B s3B s3L (zE 1 3 s16B s9B s9L (zN))))
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,1024,2048,4096,8192] [1,2,16,256,512,16384,32768] s16C1 s16K1
  have l4:=lSF2 s16d4 0 [] (dH s16P 5 5 [9218]) c (LN0 true s16T 3)
  have n4:2=s16d4.length:=by decide +kernel
  have l5:=lSF2 s16d5 2 s16x4 (dH s16P 18 22 [0xe120020e5201e156331e3]) c l4 n4
  exact lSr2 s16B l5

def s17T:=0xbea0bea0bea0bea
def s17R:=[0,1,2,3]
def s17E:=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(21845,5,[1,2,3],false)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0]]
def s17d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 6:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 0 s17B s6B s6L (zN)
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,64,128,256,512,2048] [1,4,16,1024,4096,8192,16384,32768] s17C1 s17K1
  have l5:=lSF2 s17d5 0 [] (dH s17P 2 5 [61312]) c (LN0 true s17T 4)
  exact lSr2 s17B l5

def s18T:=0x3dcfedc03dcfedc
def s18R:=[0,1,2,3,4]
def s18E:=[(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,8,24)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:=[(1426085120,4,[1,2,4],false),(2863267840,4,[1,2,3],false),(251662080,4,[0,1,4],false),(858993459,7,[3,0,2,4],false),(13107,3,[3,2,0],false),(84215045,4,[1,3,4],false),(4294901760,6,[0,1,2,3],false),(2863289685,7,[1,2,3,0],false),(2694881440,3,[1,3,4],false),(168430090,4,[1,3,4],false),(1431633920,4,[1,2,3],false),(252645135,6,[0,1,3,4],false),(4042264335,6,[1,0,3,2],false)]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[]),(3,[(2,1,0),(0,0,3),(1,1,5)]),(1,[]),(2,[(1,0,2)]),(3,[(3,2,3),(3,4,0),(0,0,3)]),(4,[]),(3,[(1,1,2),(3,2,0)]),(1,[(3,1,2)]),(3,[(1,1,2),(0,0,3)]),(5,[(0,1,2)]),(3,[(0,1,0),(0,0,3)]),(6,[]),(7,[(0,2,3)]),(3,[(2,1,0),(1,4,2)]),(3,[(2,1,0),(3,4,3)]),(3,[(2,1,0),(0,0,3)]),(3,[(1,2,0),(0,1,4)]),(3,[(1,2,0),(3,1,4)]),(3,[(1,2,0),(0,4,3)]),(3,[(3,2,3),(3,4,1)]),(3,[(3,2,3),(3,4,0)]),(8,[]),(6,[(2,0,3)]),(3,[(0,0,3),(2,1,4)]),(6,[(1,2,3)]),(3,[(0,0,3),(1,2,4)]),(3,[(0,0,3),(1,1,4)]),(9,[(0,1,2)]),(3,[(1,1,2)]),(5,[]),(3,[(2,1,2)]),(9,[]),(3,[(0,1,0)]),(10,[]),(3,[(1,1,0)]),(7,[]),(3,[(2,1,0)]),(11,[]),(3,[(3,1,0)]),(3,[(0,1,3)]),(3,[(1,2,0)]),(3,[(3,2,0)]),(12,[]),(3,[(3,2,3)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(3,[(3,0,3)]),(3,[])]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,20,22,23,24,25],[0,1,5,8,16,17,21,26,27,28,29,30,31])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,2,4,7,1,3,13,46,8,11,23,28,30,31,5,10],[14,49,12,25,18,27,39,47,35,44,51,52,43,6,50,15],[17,22,55,32,45,9,21,53,24,54,34,37,42,48,26,38],[62,16,20,29,33,36,56,57,58,59,60,61,63,19,40,41],[64,65,66,67,68,69,70,71,72]]
def s18d5:=mD WD WP 39 57 [0xfcd10d1734dc027f67410f96274f38023f48640273f67f484f380273a]
def s18x5:=t16 s18d5
def s18d6:=mD WD WP 131 53 [0xc510d1364102d1734d71027410fce3641023fd1544dc10274fd15502364fd156b71023f5481023f544fd1570236410f96b5f681027340273f6764f380273af38,0x2810273f488102810273f674b7f380273410273f484fcd102734]
def s18x6:=t16 s18d6
def s18d7:=mD WD WP 67 89 [0x102d1364db1028d7b71023f0fadc1023af0db7f97b71023f07ac51023af68b710278102734b91028f0a102364]
def s18x7:=t16 s18d7
def s18d8:=mD WD WP 6 6 [1057636]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 9:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zS 8 s18B s2B s2L (zS 17 s18B s5B s5L (zS 8 s18B s3B s3L (zS 0 s18B s7B s7L (zS 0 s18B s4B s4L (zS 0 s18B s0B s0L (zS 16 s18B s12B s12L (zE 0 4 s18B s14B s14L (zS 5 s18B s15B s15L (zS 1 s18B s1B s1L (zS 16 s18B s2B s2L (zS 0 s18B s16B s16L (zE 2 4 s18B s17B s17L (zN)))))))))))))
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 50 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [4,8,16,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,16777216,33554432] [1,2,32,256,65536,131072,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648] s18C1 s18K1
  have l5:=lSF2 s18d5 0 [] (dH s18P 31 38 [0x4150e14025e12b300c2c2004433c2e0100310]) c (LN0 true s18T 4)
  have n5:6=s18d5.length:=by decide +kernel
  have l6:=lSF2 s18d6 6 s18x5 (dH s18P 631 65 [0x100180e210ca180010088ca0e220e110120e21b41525b40b4001c30032922090e240e3b70e660e2b70e5100b50e019b7919b7e1191900c40ec11c41e00e1c4c,0xacac40e11e10e5d60eab50e011d61e00e13e10e11e10e8c50e8200c50e210e2bf0e011c51e05c55c51e100b90ec11b91e00e1b9e10e11e10e720ea11f021e00e,0x124420e314410e330e6315353e21141e20e9d70ec11d71e00e13e10e11e10e5cb0ee3cbcb39cb0e132230e132230e3c6c60404e05c65c6c61014031e001001e3,0x3c011032b52300533521e00e01e10031c0332133913113131121335353e0235253b3ab33b3223440e222042420220030e1220e33e303e3cc933cd9320e32cd0e,0xb80ef103b8b839b80e132230e132230e3acc13131d30110aba0404a15a5ba1e031e0310401e0004140020502020e2200b50e0bf002b0b00b0525b0121d840e1,0x260e25b0b05b3b0535350b00b0b052b05b0b0b3ceb33b300b3b322d82e00e0b5b5020bf00b80e8b50e33b8b839b83e10e2b83c7930e2cd0babacec7910202ba1,0x1ba5ba5ba1e031e03d31e1010032b52300533531e031c033c3133913113131131]) c l5 n5
  have n6:23=s18d6.length:=by decide +kernel
  have l7:=lSF2 s18d7 23 s18x6 (dH s18P 753 101 [0x420b14001004141100101004041ab181b12842422b1800b124420e01b2001c312442e0b20e142424242422bf0420e4c80e080020e820e0d900c80e610e71ac8,0xa1b20e1c822c80e1121a0e9cf0e080e0b20e010e320e0bd00cf0e510e81b2cfb71b20e1b722cf0e1121b200bdc00e420e210ec20e011da1e00e280e2da24420e,0x210e2114410e82d00e1260e5d40e080e11cc0e11bb0e4260e1bdce00d40e210e9cd0e011d41e00e1c422bd0e11e100bdc70e620e020e010e020e320e020e120e,0x510e81af03a1d90e124420e114420e920e020e020e010e720020ea20e13b2f0439b20e124420e124420e5d10ebdb0e4dc0e111d11e00e280e2d1b9d3b9d1010e,0x3101e10e8ddde0e1260e11e0200181e0c1110e01e1be1e02110ac10c1801c30110e2a0a11c11e10018c18c1110e0101e30110302be2d022abe0df383c93be382,0xe03be1010bef001e032c9b2c92122a12b2112e21ac931bb311c932231e3221123d5126102707202010022f01d000f05f06220bd00bd0e026002b517731738373,0x8373070773b4262b43711f07f08113be1001e026113d52e00e2226260e07707b40bf010f09f0a0f0bb50c000c70177b417b47b47b4070771f0c1f0d10016e002,0x202626162166702bc0bc202010e11bce01bcbc00bc10010e8d20e080e010e010e26700d20ee11d21e00e2d232230e11e10e32]) c l6 n6
  have n7:14=s18d7.length:=by decide +kernel
  have l8:=lSF2 s18d8 14 s18x7 (dH s18P 44 82 [0xb1b6e1b1bbc3bfbbc0cccec7db66d0b1b6b6b1bbb6b1b6b1b6b166b6bbdcbbddbb66dedff0066d5f01]) c l7 n7
  exact lSr2 s18B l8

def s19T:=0x9898989898989898
def s19R:=[0,1,2]
def s19E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:List SD:=[]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[0,1,2,3]]
def s19d1:=mD WD WP 6 10 [0xf0514f9304]
def s19x1:=t16 s19d1
def s19d2:=mD WD WP 16 20 [0x10d14d610410c34b4104]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 4:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zN
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s19C1 s19K1
  have l1:=lSF2 s19d1 0 [] (dH s19P 0 0 []) c (LN0 true s19T 0)
  have n1:2=s19d1.length:=by decide +kernel
  have l2:=lSF2 s19d2 2 s19x1 (dH s19P 2 2 [1]) c l1 n1
  have n2:4=s19d2.length:=by decide +kernel
  have l3:=lSF2 s19d3 4 s19x2 (dH s19P 4 4 [291]) c l2 n2
  exact lSr2 s19B l3

def s20T:=0x3dec3dec3dec3dec
def s20R:=[0,1,2,3]
def s20E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(43690,4,[1,2,3],false),(21845,4,[1,3,2],false),(65280,4,[1,2,0],true),(61680,4,[0,1,3],false),(13107,3,[2,3,0],false),(50115,4,[1,0,3],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(1,0,1)]),(2,[(1,2,0)]),(3,[(2,0,1)]),(2,[(2,2,0)]),(1,[(0,0,2)]),(5,[]),(0,[(0,0,2)]),(1,[(0,2,1)]),(0,[(0,1,2)])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[2,3,5,6,7,8,10,11,12,13],[0,1,4,9,14,15])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[0,1,2,4,3,14,15,5,16,7,17,18,19,10,6,8],[20,22,25,9,21,11,23,24,26,27,12,13,28]]
def s20d3:=mD WD WP 9 14 [0xf76023402fcfb2]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 66 102 [0xb40c7234bcb70c7b1b2c4b40b2c4bcb5c40b1b2c210b210f63b2b410b18f0610281ceb5bc10b1240b12f1d34f370b128102cb8]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 24 36 [0xc7234c40b515b7b41b51bdb5bc1b510b1b2]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 7:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 1 s20B s1B s1L (zS 0 s20B s1B s1L (zS 8 s20B s19B s19L (zS 4 s20B s3B s3L (zS 0 s20B s4B s4L (zE 1 2 s20B s5B s5L (zN))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 14 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,256,1024,2048,4096,8192] [1,2,16,512,16384,32768] s20C1 s20K1
  have l3:=lSF2 s20d3 0 [] (dH s20P 0 0 []) c (LN0 true s20T 2)
  have n3:2=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 2 s20x3 (dH s20P 10 10 [23104589825]) c l3 n3
  have n4:15=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 15 s20x4 (dH s20P 143 50 [0x1037353b3360e787b370e01e7393a3b43b0b19b491030131033b84e034322b54e0310014434b222b95a34e0b6410301310332ba22344bb32e13100122b244bc,0x326b032e0b728b110bd01be10bf42c03c13b24b62b72242e14]) c l4 n4
  have n5:7=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 7 s20x5 (dH s20P 26 29 [0x10516010101010844ab022b1b5224]) c l5 n5
  exact lSr2 s20B l6

def s21T:=0x1ffe1ffe1ffe1ffe
def s21R:=[0,1,2,3]
def s21E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(21845,5,[1,2,3],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0]]
def s21d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 6:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 0 s21B s8B s8L (zN)
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 1 15 12 4 16 18764998447377 0xffffffffffff [2,4,8,16,32,64,128,256,512,1024,2048,4096] [1,8192,16384,32768] s21C1 s21K1
  have l5:=lSF2 s21d5 0 [] (dH s21P 2 5 [61360]) c (LN0 true s21T 4)
  exact lSr2 s21B l5

def s22T:=0x3feffdc03feffdc
def s22R:=[0,1,2,3,4]
def s22E:=[(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(1431633920,4,[1,2,3],false),(2694881440,4,[1,3,4],false),(168430090,5,[1,3,4],false),(858993459,7,[0,3,4,2],false),(3342387,3,[4,2,0],false),(2863289685,6,[1,2,0,3],false),(84215045,4,[1,3,4],false),(252641280,4,[0,1,3],false),(4278190335,6,[0,1,2,3],false),(858980352,4,[0,2,3],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[]),(2,[(0,0,1)]),(3,[(1,0,1),(0,1,2),(1,1,2)]),(4,[]),(0,[]),(2,[(0,1,2),(1,1,2)]),(2,[(2,1,2),(1,3,0)]),(2,[(2,1,2)]),(3,[(1,0,1),(3,1,2)]),(2,[(0,1,2)]),(3,[(1,0,1),(1,1,2)]),(2,[(1,1,2)]),(1,[]),(5,[]),(2,[(3,1,2)]),(3,[(2,0,1),(1,4,3)]),(6,[]),(3,[(2,0,1),(3,4,3)]),(3,[(2,0,1),(1,3,1)]),(3,[(2,0,1),(3,3,2)]),(7,[(2,0,2)]),(3,[(2,0,1),(3,1,2)]),(3,[(0,0,2),(1,4,1)]),(8,[]),(3,[(0,0,2),(0,1,2)]),(3,[(2,0,2),(1,4,3)]),(3,[(2,0,2),(1,4,1)]),(3,[(2,0,2),(0,1,2)]),(7,[]),(3,[(1,3,1),(0,4,2)]),(3,[(3,3,1),(3,4,2)]),(3,[(1,3,2),(0,0,4)]),(3,[(1,3,2),(3,1,4)]),(3,[(0,1,2),(2,0,4)]),(3,[(2,1,2),(3,4,0)]),(9,[]),(3,[(2,0,1)]),(3,[(0,0,1)]),(3,[(1,0,1)]),(3,[(0,0,2)]),(3,[(1,3,1)]),(3,[(3,3,1)]),(3,[(3,3,2)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(3,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[2,3,4,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25],[0,1,5,16,26,27,28,29,30,31])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[3,0,7,6,1,15,11,12,5,31,17,26,39,18,38,46],[14,19,47,48,10,13,49,50,52,24,51,53,20,21,56,28],[57,34,41,22,25,29,60,43,54,55,27,30,58,32,59,35],[42,2,9,33,44,45,16,36,37,40,61,62,63,67,68,69],[73,81,4,8,23,64,65,66,70,71,72,74,75,76,77,78],[79,80,82,83,84]]
def s22d3:=mD WD WP 19 46 [0xf39fd15834dcf69fd11264dcf393fd1594dcf39fd15a34]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 22 54 [0xf39fd15b364dcf69f39b5dcf393fd1128dcfd15cf3938dcfd15db5]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 72 118 [0x27f0ff3a4f9823f0f64dcf3938dc027f07b2dcf0a028dc023f54adc02f773adcf0ac502a10273fd11341027fd15e34fd15f023f5464f38023f48a]
def s22x5:=t16 s22d5
def s22d6:=mD WD WP 193 49 [0x273f0f64023f0f6f3a4b9023f0f64f0ab710fce3adcb7dc0fd160b2dc023f078dcc5023adcf68b5dc0278dcf0a0281023fd161afd1621023af9710273410fd1,0x633641023fd1138102fd1643afd11410273410273f0764f0a10281023f54b0fd165023a102f77b2f0ac51028fd166b2102f99b2fd16710280273f67af380273a,0xf3802810273f48810273f3a4fd168023641f98b510fd169b2]
def s22x6:=t16 s22d6
def s22d7:=mD WD WP 72 99 [0xd7102364023f0fadc10238dcb5f971b7fd114b71023f07ac51023a10236f9a4f681023641027810236f3a4b9102364f0ab7]
def s22x7:=t16 s22d7
def s22d8:=mD WD WP 6 6 [1057636]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 9:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 16 s22B s2B s2L (zS 5 s22B s3B s3L (zS 1 s22B s8B s8L (zS 0 s22B s20B s20L (zS 0 s22B s4B s4L (zE 0 4 s22B s21B s21L (zS 0 s22B s1B s1L (zS 16 s22B s3B s3L (zE 3 4 s22B s12B s12L (zS 16 s22B s3B s3L (zN))))))))))
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 49 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,8,16,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432] [1,2,32,65536,67108864,134217728,268435456,536870912,1073741824,2147483648] s22C1 s22K1
  have l3:=lSF2 s22d3 0 [] (dH s22P 4 5 [70870]) c (LN0 true s22T 2)
  have n3:4=s22d3.length:=by decide +kernel
  have l4:=lSF2 s22d4 4 s22x3 (dH s22P 27 36 [0x114d6114041bb114bc441bc01d61bff071bd]) c l3 n3
  have n4:5=s22d4.length:=by decide +kernel
  have l5:=lSF2 s22d5 5 s22x4 (dH s22P 36 50 [0x8e31132f0823e11132d7211bb1e201e3bcbfbdc01e6b912124]) c l4 n4
  have n5:12=s22d5.length:=by decide +kernel
  have l6:=lSF2 s22d6 12 s22x5 (dH s22P 1087 108 [0x338383e404043e022363232bb3377bae1828ba04041132bb3262b52b542433833bc3386034543003e0b9db323e3113e02b92866804402e044a336e3223232aa1,0x4012412414014012411012154545b2e2211204042114211212b21220e3112121b25b25b2e3211200b652112211212c1122020e1121e0200c10bf0e1c1e121120,0xe21102112c2b65044101050353c20e03030500bdc0cd1150e03350443e20e0311ce3003003c31212c8220443c853113f09530050500101332e03db23223e7050,0x3bd3113231131010be2e16223bebe305501133bee1c0c33131b522b51b512214b5012422c9b58c98c9040411b02b022b50012141340431283380440114110331,0x313e12e0cf2070242b0b0227227472472cf7cfcf1e04012414141401241e154545b6c4e12112545401142112a2a21a12214a012422caacaca8ca8ca040411c51,0x21c531210233143013241313e08383e004041131121122d02e1d1c5272724702472d07d0d0114b6bd04b99400140c0b027d27cd14701d32477578d28d29d2041,0x4e03010b0b0441451241421401401041e10454003e21120404011431125d85514145ce5a8d88d83304145a4401204433b5a2c314512414141451241e1045400c,0x6e1211204040114211233143013243e18383e00404e011311211212454018d4d48044011211352525ad4d44422113e904043e0223a3e023377332e03033223e8,0xcb731132311312dc1231221221201031e13b6dc37b63e21123b673211231124cb3403e123bb33223e3931132b03212dd12312121201031e13b6dd3b9b63e2112,0x3b6b932112311212b3123121212bc1231e139b33d793e211239d73211232112214512414141451241e13454593e211234b9421143112]) c l5 n5
  have n6:36=s22d6.length:=by decide +kernel
  have l7:=lSF2 s22d7 36 s22x6 (dH s22P 994 99 [0x120b1123de123610e010e3121212121001201010e112001e100de0e03e21120e2110311200c70e06c76c70e2c76c76c70eab10bbbcbfbd0e3120122b11226100,0x20c010e5121212121200120010e010e0120e412101210e0b10e0b2b1b2b121120e211021122b1b12b1b20b6cd20ce0e02e10b1b1b20b1b2b1b2b1b222b10c30c,0x5020d1d322cb120122d5122610e010e0122df122f001001001201001001001201001210e0d50e0c9d5c9d521120e21102f011122120122b3122610020f0a10e2,0x122f0b122f0c100100120100100100120121010e1b30e0c4b3c4b321120e21102f0211220400cc4e20400c34404040400404045400c2ccc2cc5645465ccc29c2,0xcc0e2454050040450e0f0399f045f0d4252454040e040450f0e463d94536450e14552425f0f0400d94e004400400c5404040454003e293d900450e1404393f05,0x14012414141401241e202f10101010e145400c6b3c6b321122612122b304040e0104240221122f1112122f121004040404046594556420455945590e1400da4e,0x4400400d140404045400c8dac8dac822904500400420e0922937b42b4327273270f13022f14f153037bb2d332f0122f0223b4b437b4363b4363b433b433b43,0x2b43b3b430f16570353f03737229322b0e02f06232b0b012b3122121212bc1221e22101210ba9b3bab59bab3bab321122612122b3b59b592112201210252f062,0x12e1b0212212120010122f171232b3f1812326b110225f1912e00032b412212b3123121212bf12312112139b33b993e21212b339b93211232122b02e0a0a0226,0x6b0b7b0b066a0b05b05a02e0b0b0b42ab72b762a2a2abd2cba2e16b7b76ab76b7b76b7b7622b3af04af05a229b0b02e0b02]) c l6 n6
  have n7:14=s22d7.length:=by decide +kernel
  have l8:=lSF2 s22d8 14 s22x7 (dH s22P 42 73 [0xb10b8e00e2bb0bcbfbd0c00cd00b8b8b10b8b1b8b1b8b1b8b1b80ce0c30c50d1d3cbdff00]) c l7 n7
  exact lSr2 s22B l8

def s23T:=0x6eea6eea6eea6eea
def s23R:=[0,1,2,3]
def s23E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(61680,4,[0,1,3],false),(42405,4,[0,1,3],false),(52428,5,[0,2,3],false),(65280,4,[0,1,2],false),(43605,4,[0,1,2],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[]),(2,[(3,0,1),(3,3,2)]),(3,[]),(2,[(3,0,2),(3,3,1)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(0,[]),(3,[(0,0,2)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[4,1,2,3,7,8,15,12,16,11,5,10,13,14,20,17],[18,19,24,0,6,9,21,22,23,25,26]]
def s23d3:=mD WD WP 5 9 [8541086260]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 50 76 [0xf9410234fc8b71f75b51f75024d610b134f441028f65b7f65108f0d10b124102f1d34f371028]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 16 26 [0xd910234d6b7d7b7f0db710b1b2]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 7:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 4 s23B s1B s1L (zE 0 2 s23B s0B s0L (zS 2 s23B s8B s8L (zS 8 s23B s1B s1L (zE 0 3 s23B s0B s0L (zN)))))
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 16 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,32,64,128,512,1024,2048,8192,16384] [1,4,16,256,4096,32768] s23C1 s23K1
  have l3:=lSF2 s23d3 0 [] (dH s23P 1 2 [184]) c (LN0 true s23T 2)
  have n3:1=s23d3.length:=by decide +kernel
  have l4:=lSF2 s23d4 1 s23x3 (dH s23P 17 20 [0x123e01001ae1113801b9]) c l3 n3
  have n4:11=s23d4.length:=by decide +kernel
  have l5:=lSF2 s23d5 11 s23x4 (dH s23P 111 14 [0x11433422800b451124e15ba11232b024220022b5b62121b05b0b0b35009339811bb70e179e001100733b1271517bcbd7070e0b1e00b708bebf25b30b7b23b23b,0x25b20e01e00e01]) c l4 n4
  have n5:5=s23d5.length:=by decide +kernel
  have l6:=lSF2 s23d6 5 s23x5 (dH s23P 28 32 [0x6446855b4b500b6664564660064b3005]) c l5 n5
  exact lSr2 s23B l6

def s24T:=0x7aaf8f807aaf8f8
def s24R:=[0,1,2,3,4]
def s24E:=[(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,1,17)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(2576980377,7,[0,2,3,4],false),(3435973836,7,[0,2,3,4],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,17,19,21,23,24,25,26],[0,1,2,8,9,10,16,18,20,22,27,28,29,30,31])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[1,0]]
def s24d7:=mD WD WP 6 6 [1057636]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 8:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zE 0 1 s24B s14B s14L (zS 2 s24B s14B s14L (zN))
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 2 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,16,32,64,128,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,16777216,33554432,67108864] [1,2,4,256,512,1024,65536,262144,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648] s24C1 s24K1
  have l7:=lSF2 s24d7 0 [] (dH s24P 4 8 [506523489]) c (LN0 true s24T 6)
  exact lSr2 s24B l7

def s25T:=0x7fafff807fafff8
def s25R:=[0,1,2,3,4]
def s25E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(252645135,7,[3,0,1,4],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,24,25,26],[0,1,2,16,18,27,28,29,30,31])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0]]
def s25d7:=mD WD WP 6 6 [1057636]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 8:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 0 s25B s23B s23L (zN)
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864] [1,2,4,65536,262144,134217728,268435456,536870912,1073741824,2147483648] s25C1 s25K1
  have l7:=lSF2 s25d7 0 [] (dH s25P 2 5 [61377]) c (LN0 true s25T 6)
  exact lSr2 s25B l7

def s26T:=0xeac8eac8eac8eac8
def s26R:=[0,1,2,3]
def s26E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:List SD:=[]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:List (List Nat):=[]
def s26d3:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 4:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zN
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
  exact lSr2 s26B l3

def s27T:=0x6868686868686868
def s27R:=[0,1,2]
def s27E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:List SD:=[]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[3,5,6],[0,1,2,4,7])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0,1,2,3,6,4,5,7,8,9,10,11]]
def s27d1:=mD WD WP 9 16 [0xc0f024d9bf4f6054]
def s27x1:=t16 s27d1
def s27d2:=mD WD WP 33 51 [0xc0c72410f024f55104d90d141bf24f051b515c34f60024f93b7]
def s27x2:=t16 s27d2
def s27d3:=mD WD WP 44 62 [0xc0102410c7b2c410b2d5b7d9b7102d14db1024d6b715b5102c34b81024b4b7]
def s27x3:=t16 s27d3
def s27d4:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 5:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zN
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 0 31 3 5 32 1057 32767 [8,32,64] [1,2,4,16,128] s27C1 s27K1
  have l1:=lSF2 s27d1 0 [] (dH s27P 0 0 []) c (LN0 true s27T 0)
  have n1:3=s27d1.length:=by decide +kernel
  have l2:=lSF2 s27d2 3 s27x1 (dH s27P 6 6 [4386]) c l1 n1
  have n2:9=s27d2.length:=by decide +kernel
  have l3:=lSF2 s27d3 9 s27x2 (dH s27P 12 12 [78170703748]) c l2 n2
  have n3:12=s27d3.length:=by decide +kernel
  have l4:=lSF2 s27d4 12 s27x3 (dH s27P 12 13 [20020528192176]) c l3 n3
  exact lSr2 s27B l4

def s28T:=0x3cc83cc83cc83cc8
def s28R:=[0,1,2,3]
def s28E:=[(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(43690,4,[1,2,3],false),(21845,5,[1,2,3],false),(61455,4,[0,2,1],false),(52428,4,[0,2,3],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[]),(2,[(2,0,1)]),(1,[(0,1,2),(1,1,2),(0,0,4)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(1,0,1)]),(1,[(2,1,2)]),(2,[(1,0,1)]),(1,[(0,1,2)]),(3,[(1,0,2)]),(1,[(3,1,2)]),(2,[]),(1,[(0,1,2),(1,1,2)]),(1,[(1,1,2),(0,0,3)]),(0,[]),(3,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0,3,6,14,17,18,1,2,4,9,10,25,11,13,27,8],[12,68,26,28,29,30,34,23,24,37,39,44,48,50,52,55],[56,63,71,73,15,7,31,33,40,42,45,47,49,53,57,59],[60,61,62,64,66,70,76,32,35,36,38,41,43,46,51,58],[65,67,72,74,75,77,19,20,21,22,54,69,80,81,82,5],[16,78,79,83,84,85,86]]
def s28d2:=mD WD WP 28 59 [0xb1fd1154bfbdb14f560f9b45f57b14f580f9c40b1fd1164fd117b1f074]
def s28x2:=t16 s28d2
def s28d3:=mD WD WP 240 65 [0x2fd16bf354023fd16c4f9d02f354f9d0234f9d0240fd16d3f9e4f9f0234f9f03f9e4f9f03402fa0b5d50b1f074fd16e0234f95b7b8bfb5023fd1154fd16f023,0x4bfbdb5bf0b1b2c5bf0b2fd11802b2bd0b1d14f56bd0240f9bd1340fa1b5f1e0b1d14f1ef560240b1d1f074fd1700b134f56b7f5602f074fd1710234fd172b75,0xf57b550b1f0f4f58503402f9cf0f402f12b2fd1730234b80b1f0f4b8f58034f1ef572b202fd116b2f570b124f01f570b20b1f0ff074fd1740b124f58b7f5803f,0x74fd1750234fd11910b140b1f1df0740b1f07fd11a41fd11b0b14fd11723f074]
def s28x3:=t16 s28d3
def s28d4:=mD WD WP 295 71 [0x2f3534023f9e4d50b1234d5023f074f01d50234c5b7502d18b8b7bf028bd02d1b2f1eb70b1b50b1b202d13f074f0102d134c5b7c50b2f5602b25023f0f4b8b7,0xbdb7f1eb7f5702340b123f0f40b128023f0ff074f01023f0f4f01028c5023b2f58023450b3b5b815b21d20b21023fd1764c210234150b18c51508fd177b80281,0x23f9c4fd11910234102f128b810b18b8c5108bd0fd17828f1e1bdb2102f788f0610281bd0b124f011bd08fd179f1e0234102f9b810fa128f1e10b124f1ef011,0x80b12f1d34c8102810b12f07410b13810b18023f07fd11a41fd11b02341f6ab51f2ab5]
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 47 67 [0xd5023402d1b2023f0f4150234b81b51bdb5f1e1b510b1b21023f074f0110234c5b7]
def s28x5:=t16 s28d5
def s28d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 7:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zS 1 s28B s0B s0L (zS 0 s28B s27B s27L (zE 2 3 s28B s9B s9L (zS 2 s28B s3B s3L (zN))))
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 24 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,64,128,1024,2048,4096,8192] [1,2,4,16,32,256,512,16384,32768] s28C1 s28K1
  have l2:=lSF2 s28d2 0 [] (dH s28P 2 3 [227]) c (LN0 true s28T 1)
  have n2:7=s28d2.length:=by decide +kernel
  have l3:=lSF2 s28d3 7 s28x2 (dH s28P 51 70 [0x676700670bd10b0bdb00b01b70b700700b30b3b8110b80b9b9b30060e0ba80f14ba76]) c l2 n2
  have n3:54=s28d3.length:=by decide +kernel
  have l4:=lSF2 s28d4 54 s28x3 (dH s28P 301 68 [0x221100bdb0b7b3b8caca11b9b0bacbdc00cc0e0bbb00bbdd06de07210be0011dfbfb4becdb4f00ce0f01cdc0cff02d0bf0c1d19c2a0f000c0c1f030a70e0c30c,0x27d2010b1601a877a71a0ce7e18bff0f91e0c300cfd1c3d2880c4c5d3f04d4d5d60d7c6ca10d800f05d611c5b5b5d8d9f06b2b6a0d3d7d90a6f100e2dab6c760,0x101a8a066961f066e0860b17d6f0700b21e0daf04c6dac78810010132010d323271be2d410210c801d50c8d7272100132010c023261d8caf0210201d00c8c126,0x210f08010c2c908b6c908c9bbf08c90f090c90dbc888f0af097c76d2101f15db1010]) c l3 n3
  have n4:63=s28d4.length:=by decide +kernel
  have l5:=lSF2 s28d5 63 s28x4 (dH s28P 318 128 [0x1e004bd04404b004452525252b7b3b8b9bab4cbb44dc004b4ccb4bbb41e0dddebedfbfcd4044f000ceb5f01b5c0b5cfb54f02004b5d0c1d1c2f03c340404d21e,0x10f0f41f0b1055baf0bcef0bc4522c5d33f0425c42d4d5f0c110d6041c45223d7c6d855cbf0cf01f0cc4225f05d910f0641f0d1055ccf0dc0f0db65c5f103da2,0xe05b62c7f07f0e110c8041b653f08c6f092255bbf0ecff0eb6225dbf0ab1b710f1641b1100dddeb100d0c1b10c52f172d4f05c7db393b2f11f12f1333bcb3beb,0xcd1bc10f1841bc10f192c62f11f12f1333b239313040911322f1a3b13bc9b8df96c2f0396f07f0a338813040b211322f1b3bc3b1b2b97bfcdb27c3b2d5d93388]) c l4 n4
  have n5:11=s28d5.length:=by decide +kernel
  have l6:=lSF2 s28d6 11 s28x5 (dH s28P 23 37 [0x1e2bd11b01e2b71e0b35b85b95ba5cbdcccbb]) c l5 n5
  exact lSr2 s28B l6

def s29T:=0x3cecfca03cecfca0
def s29R:=[0,1,2,3,4]
def s29E:=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(1431655765,7,[1,3,2,4],false),(2863311530,7,[2,1,3,4],false),(3233857728,4,[0,3,4],false),(4042260480,4,[0,1,3],false),(3435934515,6,[0,1,2,3],false),(2852170240,4,[1,2,4],false),(2290649224,5,[2,3,4],false),(65535,4,[2,3,1,0],false),(4294901760,6,[0,1,2,3],false),(4042264335,7,[0,2,1,3],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(0,0,3),(3,5,2),(1,4,6)]),(0,[(0,0,1),(0,0,3),(0,2,1)]),(1,[(0,1,2),(0,1,3)]),(1,[(0,1,2),(0,1,3),(3,5,0),(1,6,4)]),(2,[]),(3,[]),(0,[(0,0,1),(0,0,3),(1,5,1),(0,2,6)]),(1,[(0,1,2),(0,1,3),(2,0,2),(1,6,5)]),(1,[(2,1,0),(3,4,2),(0,1,3)]),(0,[(2,0,2),(3,4,1),(0,0,3)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(0,[(2,0,2),(0,0,3),(3,5,2)]),(1,[(2,1,0),(0,1,3),(3,5,0)]),(4,[(2,1,3)]),(1,[(0,1,2),(0,4,0),(3,5,1)]),(1,[(0,1,2),(0,4,0),(0,1,3)]),(1,[(0,1,2),(3,4,0),(0,1,3)]),(1,[(0,1,2),(0,4,3),(3,5,1)]),(1,[(0,1,2),(0,4,3),(0,1,3)]),(1,[(0,1,2),(0,1,3),(3,5,2)]),(4,[(0,1,3)]),(1,[(0,1,2),(3,4,3),(0,1,3)]),(1,[(0,1,2),(0,1,3),(0,0,3)]),(1,[(0,1,2),(0,1,3),(0,2,3)]),(1,[(0,1,2),(0,1,3),(1,4,5)]),(0,[(0,0,1),(0,0,3),(1,4,5)]),(0,[(0,0,1),(0,0,3),(1,5,1)]),(1,[(0,1,2),(0,1,3),(0,5,0)]),(5,[(0,0,2)]),(1,[(0,1,2),(0,1,3),(3,5,0)]),(6,[(3,1,2)]),(0,[(0,0,1),(0,0,3),(3,5,1)]),(1,[(0,1,2),(0,1,3),(0,0,2)]),(0,[(0,0,1),(0,0,3),(2,2,1)]),(0,[(0,0,1),(0,2,1),(2,0,5)]),(1,[(0,1,3),(3,4,0),(3,5,2)]),(0,[(0,0,3),(3,4,1),(0,2,1)]),(1,[(0,1,3),(0,2,3),(2,1,5)]),(0,[(0,0,3),(0,1,3),(2,0,5)]),(7,[]),(5,[(2,1,2)]),(0,[(0,0,3),(3,1,3),(3,5,0)]),(0,[(0,0,3),(3,1,3),(3,5,2)]),(0,[(0,0,3),(3,4,2),(3,5,0)]),(1,[(0,1,3),(3,4,0),(3,5,1)]),(0,[(0,0,3),(0,4,1),(1,4,1)]),(5,[(2,0,2)]),(6,[(0,2,1),(1,2,1)]),(0,[(0,0,3),(1,4,1),(0,2,1)]),(0,[(0,0,3),(1,4,1),(0,2,5)]),(0,[(0,0,3),(2,4,1),(3,5,2)]),(6,[(2,2,1),(3,3,0)]),(6,[(3,2,1),(3,3,0)]),(1,[(0,1,3),(0,0,2),(2,1,5)]),(0,[(0,0,3),(0,2,1),(2,0,5)]),(0,[(0,0,3),(2,2,1),(3,5,0)]),(0,[(0,1,3),(2,0,4),(3,5,2)]),(1,[(0,1,0),(0,4,2)]),(0,[(0,0,2),(0,4,1)]),(1,[(0,1,0),(0,4,3)]),(0,[(0,0,2),(0,4,3)]),(1,[(2,1,0),(3,4,2)]),(0,[(2,0,2),(3,4,1)]),(4,[]),(1,[(2,1,0),(0,1,3)]),(0,[(2,0,2),(0,0,3)]),(0,[(0,0,1)]),(1,[(0,1,2),(0,4,0)]),(1,[(0,1,2),(3,4,0)]),(0,[(0,0,1),(3,4,2)]),(1,[(0,1,2),(0,4,3)]),(0,[(0,0,1),(0,4,3)]),(6,[(2,1,2)]),(8,[(0,1,3)]),(1,[(0,2,3),(2,1,4)]),(0,[(0,0,1),(3,4,3)]),(0,[(0,0,1),(0,0,3)]),(5,[]),(0,[(0,2,1)]),(0,[(0,0,1),(0,2,1)]),(1,[(0,1,2),(0,0,2)]),(0,[(0,0,1),(2,2,1)]),(1,[(0,0,3)]),(0,[(0,2,3)]),(1,[(0,1,2),(0,0,3)]),(0,[(0,1,3)]),(1,[(0,1,2),(0,2,3)]),(0,[(2,0,1),(3,4,2)]),(8,[(2,1,3),(3,4,2)]),(0,[(2,0,1),(3,4,3)]),(0,[(2,0,1),(0,2,1)]),(1,[(2,1,2),(0,0,3)]),(1,[(0,1,3),(3,4,0)]),(0,[(0,0,3),(3,4,2)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,0,3),(0,2,1)]),(1,[(0,1,3),(0,0,3)]),(0,[(0,0,3),(0,2,3)]),(5,[(0,1,2)]),(0,[(0,0,3),(0,1,3)]),(1,[(0,1,3),(0,2,3)]),(6,[(0,1,2)]),(0,[(0,0,3),(3,1,3)]),(1,[(0,1,3),(0,4,0)]),(0,[(0,0,3),(0,4,2)]),(0,[(0,0,3),(0,4,1)]),(6,[(1,2,1)]),(0,[(0,0,3),(2,4,1)]),(1,[(0,1,3),(0,0,2)]),(0,[(0,0,3),(2,2,1)]),(0,[(2,0,3)]),(1,[(2,1,3),(0,0,2)]),(0,[(2,0,3),(0,2,1)]),(0,[(0,2,1),(0,0,4)]),(1,[(0,0,2),(2,1,4)]),(0,[(0,2,1),(2,0,4)]),(1,[(0,0,2),(0,4,3)]),(0,[(0,2,1),(0,4,3)]),(1,[(0,0,2),(3,4,3)]),(0,[(0,2,1),(3,4,3)]),(0,[(0,2,1),(0,1,3)]),(0,[(2,2,1),(3,4,0)]),(0,[(0,1,3),(2,0,4)]),(1,[(0,2,3),(2,0,4)]),(0,[(0,1,3),(2,2,4)]),(0,[(3,1,3),(3,4,0)]),(0,[(3,1,3),(3,4,2)]),(1,[(0,1,0)]),(0,[(0,0,2)]),(1,[(2,1,0)]),(0,[(2,0,2)]),(1,[(0,1,2)]),(6,[]),(0,[(2,0,1)]),(8,[(2,1,3)]),(0,[(0,0,3)]),(8,[]),(1,[(0,0,2)]),(0,[(2,2,1)]),(9,[]),(0,[(3,2,1)]),(1,[(3,0,2)]),(1,[(0,2,3)]),(0,[(3,1,3)]),(0,[]),(1,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[5,7,10,11,12,13,14,15,18,19,21,22,23,26,27,28,29],[0,1,2,3,4,6,8,9,16,17,20,24,25,30,31])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[4,5,29,2,40,78,1,31,59,134,67,66,83,73,79,47],[64,74,75,148,149,21,103,138,8,9,86,151,158,14,166,150],[165,112,11,152,153,154,77,96,156,159,160,20,161,163,173,10],[155,162,27,170,171,172,174,175,178,179,93,94,137,157,164,167],[32,168,177,80,97,33,169,176,55,58,63,69,71,180,181,182],[183,184,187,189,190,196,198,199,200,205,133,12,13,38,39,41],[52,54,70,72,76,81,185,188,95,191,192,193,195,197,100,201],[202,203,207,208,110,113,114,117,119,224,121,124,125,126,139,142],[144,15,25,34,36,37,43,51,56,62,65,82,84,186,91,194],[101,102,204,206,209,107,211,108,212,217,218,220,221,223,116,118],[120,228,141,146,147,0,3,6,7,16,17,18,19,22,23,24],[26,28,30,35,42,44,45,46,48,49,50,53,57,60,61,68],[85,87,88,89,90,92,98,99,104,105,106,210,213,214,215,109],[216,219,222,111,115,225,226,122,123,227,229,230,127,231,232,128],[233,129,130,131,132,135,136,140,143,145]]
def s29d3:=mD WD WP 16 33 [0xf091f12f1641fa22b2b8f6b1b2c8f09b5]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 181 67 [0xf091c1f12341c12f12f164f171c12f124f09fd17a1c134b8f0913f164f79b8f091341fa2c128b8f6b1c18b81f3b2f1641c12fd17b34fa31c128b81c1f7a8f061,0xbdc1b141bd2f7b64f171bdfd11c24fa41bdc181c12fd17c34fa51bdc124f091bdc1b141bdc1fd11d241fa6bdc181bdc12f7b41bdc1fa724c8f09136410fa82f1,0x64f0910b18c8f091c134f6b102f164c81c1b2fa31c1f7a34c8f171c124f171f6ab2]
def s29x4:=t16 s29d4
def s29d5_0:=mD WD WP 359 72 [0xc81d22364f061d208fa41028fd11eb71fd17db51c12f1234b8f091c18b81f3bc128b81c123f164f79b81c1234b8f17b5c81bd23641d2bdc1234f061b5f061bd0,0xb164f0610b13af0610f0c8f6c1bd281f3bbdc1234f6b102364fa91bdc12341fd17e023641bdc12f16af171bdc12a1bdc1b18f011bdc181bdc1f0c2341bdc127a,0x1bdc1fd11c2a1f7cbdc18f091b51bdc12f164f171bdc1234f171bdc1241bdc1b12341bdc1b124f011bdc18c81bdb1264fd17f1023afa5b710fa8b2f0910b18f0,0xaf09102341fa602364f1710b12af01f17108102f7b3ac81c12810fa7b21f6ac1b2f6c1c1234f2b1c10b21f7dc181c10faab2fa41c1081f7c023f164f091c1fd1,0x80234fa51c1081c10fa88f091023f164f79f0910234f091c10b1af6b1c102a1f3b02f164]
def s29d5_1:=mD WD WP 122 75 [0x1c10b12f1641c10fd11d2341c10f7a81c10f7aa1fa6c1028f171c10b124f01f171c10a1c102f7b34c81c1b12ac81c181c10fa7b21f6ac18f2b10b1364fd18110,0x281fd182b5fd1831b51f7d0f0c23410fd18423641fa20b2fd1851b51f3bf7d0234fa3102364]
def s29d5:=(s29d5_0++s29d5_1)
def s29x5:=t16 s29d5
def s29d6:=mD WD WP 314 91 [0x1d2023641f7cb5150278f0a1502a102f12ab81c12341d2bd02364f061b5f061b21f3bbdb51f3bb2fa91bdb5fa91b21bdc1b21bdc12341bd0b123641bd0b12b0f,0x11bd081bd0f0c23a1bd027a10fa12a1023fd186af1e10b12af1e10f0c23af091c108f091b21c1023f16af171c1023b0f171b21c10b1b2f011c1081c10f0c234,0x1c1027af0a1c102a1f7cb5f091b51f3bb51c1023f164f791c10234f17b71c10b18f011c108fab10b18fabf011081d20b12364c81b5c810810f7eb1b210f7e8f3,0xc10b1b2f3c10810b12781f6a02a1023f7faf0a10f0c234f6c1027364f6c102af2b10278f2b102a1f7db510faab2]
def s29x6:=t16 s29d6
def s29d7:=mD WD WP 63 88 [0x1502364b81b51bdb5f1e1b51c1b51c10234fab1b510b123641023f07af011023ac5b710f0cb210278f0a1028]
def s29x7:=t16 s29d7
def s29d8:=mD WD WP 6 6 [1057636]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 9:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 0 s29B s11B s11L (zS 1 s29B s23B s23L (zS 6 s29B s3B s3L (zS 20 s29B s3B s3L (zE 1 4 s29B s16B s16L (zS 9 s29B s1B s1L (zS 3 s29B s8B s8L (zS 0 s29B s26B s26L (zS 16 s29B s16B s16L (zE 2 4 s29B s28B s28L (zN))))))))))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 148 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [32,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,268435456,536870912] [1,2,4,8,16,64,256,512,65536,131072,1048576,16777216,33554432,1073741824,2147483648] s29C1 s29K1
  have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
  have n3:4=s29d3.length:=by decide +kernel
  have l4:=lSF2 s29d4 4 s29x3 (dH s29P 28 48 [0xb8b8f6ab8b9c4b9c463f6b030613f6c33f6d3c01c0b9c4c0]) c l3 n3
  have n4:32=s29d4.length:=by decide +kernel
  have l5_0:=lSF2 s29d5_0 32 s29x4 (dH s29P 363 62 [0x66360bdbe00bdbebdbe0b8d4c7b9c40e4c00e0b8f20f2100f21f20f21f20c8c9ca0bdbe0d5cdd4b90f02bdbec8cdc10bdbe0cec2c90c7c4bdbe6f4636f6e0e06,0x30e0f6fcf6cf6616f7036f711d0ba63f7203e06101d1311f731e0036f74110f47f7536f47ba1d6d7036f76112d21063f03bac52f7710c32d72d7d72323d7372d,0x2f0423610d0f05c722d03e0f05602d7c5f06d0f05d0f05f05d0d62366f0a60e02f0a6f0a66f0a36e30110e5cff0bc50c3202323300d82262f482f48001100f4,0x6f780361036f49062d9101630f4a36d1011d9630211260e011f22f23f23f22f22f2344630caf2424f792e060e06024f4b0c136010d241f7af7b0e03601c536f4,0x90daba0d4da0c81d30c2c962d3dbc3630cadcd524f7c2e04b44dc42f7dcd22]) c l4 n4
  have l5_1:=lSF2 s29d5_1 32 s29x4 (dH s29P 112 47 [0xf7e4d3f0c136f7f01f0463f4c20c1f25ce24f4c2e04b424f25f07226301f80f0610f4addde13601f0b00f26f0df0d110e1f26f0d00f26f0d0dbf0cdd26301d82,0xf4d2f4d00221100602de6610404040f81036ca00b4362c1]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:86=s29d5.length:=by decide +kernel
  have l6:=lSF2 s29d6 86 s29x5 (dH s29P 1510 92 [0x63f0e3688300f0e8b80b90e04114006343648300f82f831040422c40e5147840c00200c8410063f4e36f0f83f4ef0f0e41c90e71e30e5b50e8c9bebdf4fbeb0b,0xd0e3bebdf4fbeb0bd0e2cad5cdf02c10e13af0e8f840ce00b9cfa30e0f10f27f10b90d1d6f27683f103360e1b90e2411400f10f270e1d20f0303af11f28f111c,0x5b2b64c363436483f28f11f11f284b7400f044b2474ba221207f2974c2f0663362007400f0b011044f2977f297c24b64b63cb3cbcb3e1cb36363b61e020e1c3b,0x61ba11f06d822d900dad3db0b60dc2b626336cb36336cb36cb363363e16cb33c3f0cb5ba12cf0e1d10e0f0700ddc32de2f12f13f14f1502f1605b33af08f2af0,0x80e2d20ce5f145f2af083f2a3f08360f086050e6d61100f2b00daf150050535330e1505f500020e0110d3f1600b1f51f8541140f0314dbb7bf3af864010140c5,0xdc636350f8700550e520e24114020f88f895e063635540b704ba40f52010102e150e211257f53250f530e320211441f8ab030010e1dff00401140f00683df336,0xe110140f1722f2c0e6dff000e3f18010e01f192f2d3b042b2d810d44201103b02100110b2cc44d9c7446b23e0cc681001f1700f2e440211b200ccb2b2ccb2e0,0xc7f2ff3042245b33b0f094f544f170f185f2f0f31da1411411b032f1a240f3221142f502f30d31e044636300f8bf8c10e84f3340e2110e0db010412144f55f56,0x634364b03f56f551140402204252411404bb4f1b0dcbb40f1c0116336220e024220e027f1d200f341124f8d2e0114f1922421122634364b034400f8ef8f00101,0x40422f3510e14f36400f070f006b03df3360e4f570b540f1e22f58dff0000dff001040e0f37f380e1cadd0f590634364b0344f5abbbbf5a224bbf1b400f904b2,0xbaba42f5b24bbd5c3bb2f2df2d2e0632362b03d4d4f36f3742f5b22b22f5ccdf5c2de22b52b501020f5d2f9102022623e026b02427f1d220e02f92f932e04f94,0x2e0c2c24f3822427f02226b23e0cc6b022c7110b200b5f1e00f9544b2ccccb2b2ccc7c74242b2c1b2f12f13b2b2f5ef5ff39f0963f3936f09b0360f0960f39f0,0x9104f964f1e0f59f5df5e0e2f60f610e1f14f150020e22026b0323362f97240e220f6220e02f980022102f5f0e02f160020e0101e3c67f3a7c6f3bc67f3a0f3b,0xf3af3b0e3b40e2b401e2001e0b4b4c67b477b40e1b40e2b4b400b40e05b3f0e8f990d200b80e0f63f3cf3cb80f2bf606336b80e6411400f63f3c00ce00f31f,0x61005b3f64f3df3d1f3e11416343648311f64f3d40f9a04141e041e14110f65f3ff3f4116336400f9b100101e10041e0f65f3f41e041e0b7bff9c5b31010140f,0x3e1163536f9d8302005520e230e041140e020f32f62001155634364831240f9e04110101e00101101e02214f6610e0410041e1f33f3341e041e0021b7f404c24,0xb4633644c000f9f1001b420c2004f40b7b7f40c5bbbb4f1bc2c2b4b4bfb70f41f42411f24f42683f41336c000fa04110011001e0f41f42f1c1f3e1e3f246363f,0xa177522c800fa23110fa340ba0072274f1dbabaf66b65b66363f4b1fa41155c80fa501f25f3412101101001121e1]) c l5 n5
  have n6:61=s29d6.length:=by decide +kernel
  have l7:=lSF2 s29d7 61 s29x6 (dH s29P 867 76 [0x8030e030e787fa68fa7781170e4b80e050e0b90e010ef90c411c00e13b103008a0e650e0c80e010e010e7f0f7fa8f0ffa971e10ea1c90ea1e1a833f1fb1a8aa,0x337303aa303f1fa33f1ff1faa33a3a35e0cab80e1d5cd0e0f02c1b61b61cecf0e35e00099d1d60b6909d2f0305c50c30b60f04b6b652823232855a250e15f060,0xe02551215f0b70025faa002522759252752520e1550e159909905d80250d90fab0525248339b1b08f01a337303b0f013039b039b0f0134b0331b0331e04b90e1,0xdad34c1db545dcf0c0e210109d109090011b51b500f070dd01de001bc004f121bc1bc4f13b039b0f0137303b0f013039b039b0f013b5e0f1400f15f16f2bf52f,0x170090c909d60909f2c0f180171b5e0910011b51b57007c6c60079c679c6c670e19090f190f2e0b3005b3853f43b1b38b3a53b3e100b35f4355f435b35b3115f,0x2fb800f30f540e3d2f0305d80f07f2c01f1905e00e0f31f1a1e1f32f1b005e0001010f1c1e150e7225252080a030e030b11e10ef6050e9501e1010e0100258a2,0x3253b128250e15f1d55b30e0251e15f3450025fac002522525251120e15c50250ddf1801f2e0550e15101051e120e13b103008a0eab30e11bc0e11f670e2f440,0xf440e255fad5f4451e10ef2050e11e1b100b118131e03110011b1e1f51b11e2b900110e3c30d901de01101e1f1a1e05110e01010e01e0001e2f35bfb7bfb7bfb,0xf11b7f4548b73f45b1bf8bfa435b7f455bfb74114c411bb4c1bb0f36f5740f0455bb4f1211bc44f1a10f1ef5810f1c151e5455151e045282323282570205f372,0x510105f381e045bf72725fae11252252524112c011752274f1311bc751211f3511bc1451e051]) c l6 n6
  have n7:14=s29d7.length:=by decide +kernel
  have l8:=lSF2 s29d8 14 s29x7 (dH s29P 46 84 [0xab1ab1af68b1ab1f69ab1f69af68b1ab1ab1b89b99c49c09c8c99bcca9d5cdf02c1cebcbcf67cfbcbcd1]) c l7 n7
  exact lSr2 s29B l8

def s30T:=0xbf3fac00bf3fac0
def s30R:=[0,1,2,3,4]
def s30E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(855651072,4,[0,2,4],false),(2863311530,7,[1,3,2,4],false),(1431655765,7,[2,1,4,3],false),(3435921408,4,[0,2,3],false),(1347440720,4,[1,3,4],false),(5570645,3,[2,4,1],false),(858993459,6,[0,4,3,2],false),(3422604288,3,[0,2,4],false),(65535,4,[2,3,0,1],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,3),(0,2,4)]),(2,[(1,1,2),(0,0,3),(0,0,4)]),(3,[]),(2,[(3,1,2),(3,4,0),(0,0,3)]),(2,[(0,0,3),(1,1,4),(3,4,2)]),(1,[(0,2,1),(1,0,4),(0,2,5)]),(2,[(0,0,3),(1,1,4),(0,0,5)]),(1,[(0,2,3),(1,0,4)]),(2,[(0,0,2),(1,1,4)]),(2,[(0,0,3),(0,0,2),(1,1,5)]),(2,[(2,0,3)]),(2,[(0,0,2),(2,1,4)]),(1,[(0,2,3),(2,0,4)]),(1,[(1,0,2),(0,4,1)]),(2,[(1,1,0),(0,4,3)]),(4,[]),(2,[(3,1,0),(3,4,3)]),(1,[(3,0,2),(3,4,1)]),(5,[]),(1,[(0,2,1)]),(1,[(1,0,1),(0,2,4)]),(2,[(1,1,3),(0,0,4)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,3)]),(1,[(1,0,3),(0,2,3)]),(2,[(1,1,2),(0,0,2)]),(6,[(0,3,1)]),(2,[(1,1,2),(0,0,4)]),(1,[(1,0,3),(0,1,3)]),(2,[(1,1,2),(0,3,2)]),(1,[(1,0,3),(0,1,4)]),(7,[]),(1,[(3,0,3),(3,4,2)]),(2,[(3,1,2),(3,4,0)]),(1,[(3,0,3),(3,4,1)]),(2,[(3,1,2),(0,0,3)]),(8,[]),(1,[(3,2,1)]),(1,[(3,0,3),(0,2,3)]),(2,[(3,1,2),(0,0,2)]),(1,[(3,0,3),(0,1,3)]),(2,[(3,1,2),(0,3,2)]),(1,[(0,2,1),(1,0,4)]),(2,[(0,0,3),(1,1,4)]),(4,[(1,0,1)]),(1,[(0,2,1),(2,0,4)]),(2,[(0,0,3),(2,1,4)]),(1,[(0,2,1),(0,4,3)]),(1,[(0,1,3),(2,2,4)]),(1,[(0,2,1),(1,4,3)]),(2,[(0,0,3),(1,4,2)]),(1,[(0,2,1),(3,4,3)]),(2,[(0,0,3),(3,4,2)]),(1,[(2,2,3)]),(6,[(2,3,1)]),(1,[(2,2,1),(3,4,3)]),(2,[(2,0,3),(3,4,2)]),(1,[(2,2,1),(0,2,3)]),(1,[(3,2,1),(3,4,3)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(1,[(0,2,3),(1,4,1)]),(2,[(0,0,2),(1,4,3)]),(1,[(0,2,3),(3,4,1)]),(1,[(1,2,3),(3,0,4)]),(1,[(2,2,3),(3,4,1)]),(6,[(3,3,1),(3,4,2)]),(2,[(0,3,2),(2,0,4)]),(1,[(1,1,3),(0,2,4)]),(2,[(1,3,2),(0,0,4)]),(1,[(2,1,3),(1,4,0)]),(2,[(2,3,2),(1,4,1)]),(1,[(2,1,3),(3,4,2)]),(2,[(2,3,2),(3,4,0)]),(1,[(3,1,3),(3,4,2)]),(2,[(3,3,2),(3,4,0)]),(1,[(1,0,2)]),(6,[]),(1,[(3,0,2)]),(2,[(3,1,0)]),(1,[(1,0,1)]),(2,[(1,1,3)]),(1,[(3,0,1)]),(2,[(3,1,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(2,[(3,1,2)]),(2,[(0,0,3)]),(1,[(2,2,1)]),(1,[(0,2,3)]),(2,[(0,0,2)]),(1,[(1,2,3)]),(2,[(2,0,2)]),(1,[(3,2,3)]),(6,[(3,3,1)]),(1,[(0,1,3)]),(2,[(0,3,2)]),(1,[(1,1,3)]),(2,[(1,3,2)]),(1,[(2,1,3)]),(2,[(2,3,2)]),(1,[(3,1,3)]),(2,[(3,3,2)]),(1,[]),(2,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[6,7,9,11,12,13,14,15,16,17,20,21,22,23,24,25,27],[0,1,2,3,4,5,8,10,18,19,26,28,29,30,31])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,3,16,19,1,9,37,2,11,8,20,27,78,6,12,5],[32,33,34,49,23,7,21,22,106,44,54,71,73,13,14,15],[108,112,29,114,116,120,43,121,123,128,90,18,109,111,113,115],[119,122,53,132,69,70,75,76,88,96,107,110,25,26,28,117],[118,124,52,126,127,56,129,130,131,68,74,83,91,17,38,39],[40,46,47,51,64,72,79,80,85,86,87,133,136,137,93,95],[97,100,101,104,105,4,10,24,30,31,35,36,41,42,45,48],[50,55,57,58,59,60,61,62,63,65,66,67,77,81,82,84],[125,134,135,89,138,139,140,141,142,143,144,92,145,146,147,148],[94,149,150,151,98,99,152,153,154,155,102,103]]
def s30d5:=mD WD WP 164 12 [0x10f7e23f494fd18710236410b1fac8102f773f494102fd188364c510fac8f4a1023f494fd18910f0c234f2b1023f4941fad0b1364c51fad08102fd18a8fd18b1,0x28f4af5910234f2bb7f3c12cb3641b1faeb2c81236faf4c8f3c12364f2b10b2f4bf3c102341b12fb0364f4b1023f7f4f01f4a10264f01102fd11faf4a12fb03,0xafd120f4a128]
def s30x5:=t16 s30d5
def s30d6:=mD WD WP 261 29 [0x102f6936410f6328b410b1b210fae810fae8fd18c10b210b1236f494c510b210f0c23b010fac236410273f494102fd18d3641fad0281fd18eb5f5910b1b2c5f5,0x9108f5910f0c234f591027a10b12cb3641b51b5c81b12b210f7eb210b1236faf4f3c10b12364f3c10810b1f0cb2f4b10b181023f54b01023f7faf0110f0c23af,0x4bf01108102f77a1f0c2fb081b5fd1201f0c2b210f0c23fd121af4a10f0c23b0f4a108fd18f1b2102f99b2102fd11f810f962810273f48af2b10273b0f2b102a,0x10f6db21f98b210fd190b510faab2]
def s30x6:=t16 s30d6
def s30d7:=mD WD WP 97 2 [0x102c3364b410281023fccabc1023a10236f494f5910236410b1b21023f07af011023ac5b710f0cb210236f9a4f4b102364f68b71027810236f3a4b9102364f0a,183]
def s30x7:=t16 s30d7
def s30d8:=mD WD WP 6 6 [1057636]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 9:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 8 s30B s3B s3L (zS 1 s30B s20B s20L (zS 0 s30B s7B s7L (zS 18 s30B s9B s9L (zS 4 s30B s3B s3L (zS 0 s30B s4B s4L (zS 0 s30B s16B s16L (zS 10 s30B s15B s15L (zS 0 s30B s26B s26L (zN)))))))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 106 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [64,128,512,2048,4096,8192,16384,32768,65536,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728] [1,2,4,8,16,32,256,1024,262144,524288,67108864,268435456,536870912,1073741824,2147483648] s30C1 s30K1
  have l5:=lSF2 s30d5 0 [] (dH s30P 36 47 [0xe04704741f2a04700740b4b2baba04795f2b008859b3c2]) c (LN0 true s30T 4)
  have n5:27=s30d5.length:=by decide +kernel
  have l6:=lSF2 s30d6 27 s30x5 (dH s30P 1017 4 [0xc3c47474c30c40e3110e92101e1017f125474d04d0f120eb101e130a20e33d0221074bb47bc54bab2bbbbbabcbcb20e1110e210e210e31e10e11e10e1bab2bbb,0xabcb20e31e10010e910e11e10e12e30e51e10e71e10e94b9f2c100bd1311dfc52b941d1211f000d22f01f02f01f02f02f01010b001b01e1bdc6d31124e2f0354,0xe1f034f03401e00b01e0b01e230031001c5d211c7f2d0010e11bdc810e2f2e374740e532b5210e3174b647b754b6b7b7b60110113003011011d4c91173547434,0xf2f30e01010e0322b510e63010a21f04132d403b6b7f30100611f0521b7b61016f1322c901e102010121166f14f15f15f14010b0b011b0116d51e00e61f31f32,0xe01010e16ca10cbbebe0010e2b4b23cbb43beb2cb3b43beb430e23e011ccd60f33003b4b2cbb4beb21e1b4be00b2cb1e40e030031e2001e30100310e13e0f16,0x33f173f16330f170e1303cd3f060e0374347354f343e001310301bd63b83e06f35f18f181cd3161f07d7d7ccf0633744701100110200233f07d7d7f076f08339,0x5a221b0f09030101603a2100303bf221f361f08220074740e31212e00e5f0af370074740e331b816ce0e595010316f0a8f382b500f0b0b810f0a80f0cbf21ce2,0xe0746472542f39220101d16101022300322339e2559955911b3106b5b5f0d61e16119e1591e1959e11e5f09b5b5f3a1ef10b0b0b3b3c2c2b3e1c2b3b3c211600,0xd866f3b116f3cf3d59b50603590f193f0dd8363754344701101001332002f193e0c6d53f0b361ef002e8f3e1e12e1121e52274742e1301010202e011011011f3,0xf373547434330101e230b803f0c1101101174742e33013103013f400110223006223632b8c732337b84e0f0e7501103310010110b8f0ef0eb8c8ca336674d947,0xda54d9da0e1110e91e1001e53c0c03f1ac03f1a003c01e6001001130031e201074c147f0f54c1e0f0fc1f0fc10101e230031001331174db47dc54dbdc0eb3116,102]) c l5 n5
  have n6:50=s30d6.length:=by decide +kernel
  have l7:=lSF2 s30d7 50 s30x6 (dH s30P 1002 117 [0x110c4c32c42c315141e04c4200c3f411e1002001e20010b100110110e020021e2bd0e11e80101e14a1411581e00e0110e11df1e5011022f1b2f1c22f1c00d0f,0x1b1e100110020e211011c50021e2010e010e0bcbbf42bcf43bb0e45080e240a1e10010ef0010e2d10f000e220d21e10e510e010e010e040e310e010e310e010e,0x33f10f103f44f100e31e10ef101e10e2410b94f1db9b94b9b9004f1d1414154411440110b110e31001e2c600d31c81e2d41e221c901101f0400110e21e14a141,0x1581e321e0f05110e11d50e1110b7b6f1eb7f1fb6b7f1f00b6f1e1e10b110110010b10e011001ca00cc1d61e2cd01100a202534aa25dd83422a2dd2e0dddd002,0x3a2a2a00f061f45f0800f09b13100200c50e2c60ca0e02e03cef0b131f0cf0d020e022d82f2023030e22e30e45080e240a2e10ef3020e3202e10e5f460e010e3,0x4a0e1580e7a0e310e0f470e188f488e008080e28e10ee20f212f2220e1225824224a250021210e222a2e01212f4902202e5002f132e10020020e2d30cc220e02,0x2e1303051195594cfa55f1189459cf5f1195f11959cf5119b0011f4af4bb00f4cb111b0121b01b01e0c811d61e06cef4d060f4ef4f2e0d82f212121e0226116,0x1e12e8f501e25141e041ea01b11e001e0f512e1121e321e3f52101e001e44a141158101e2011cf1e00101f531e422bf2f2322f23bf2bfbf1ef00f202f2221e22,0x1e225242425201e1201e02e00202f5422cf2112e9f5521122121f241f241e22e31e021611601103c7de3f25c7353435343f25003de311c70101001100110e21c,0x901cd3cef562f57f5832300361161e00e21e00e3dad9f59daf5ad90e31e105080e240a0ef601e10f5b0e220010e5101e041415001e0f5c11010b11e021e0f5d1,0x1de0e11103c0f263f27c03f27003f261e101010e21101130031e30e110e14a0e1580e820e0f5e0e2de0e1dcdbf5fdcf60db0e361160ed61160e31]) c l6 n6
  have n7:18=s30d7.length:=by decide +kernel
  have l8:=lSF2 s30d8 18 s30x7 (dH s30P 44 79 [0x8a8a8af288f29a8f29a8af288a8ab1bdb1dfb1c5b1d1b1f00b1d2c6d3c8d4c9f04f05d5caccd6cd]) c l7 n7
  exact lSr2 s30B l8

def s31T:=0xa8eca8eca8eca8ec
def s31R:=[0,1,2,3]
def s31E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:List SD:=[]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:List (List Nat):=[]
def s31d3:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 4:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zN
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s31C1 s31K1
  have l3:=lSF2 s31d3 0 [] (dH s31P 0 0 []) c (LN0 true s31T 2)
  exact lSr2 s31B l3

def s32T:=0xaff88800aff888
def s32R:=[0,1,2,3,4]
def s32E:=[(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(3435973836,6,[0,2,3,4],false),(286331153,5,[2,3,4],false),(2694881440,4,[1,3,4],false),(168430090,3,[1,4,3],false),(16711935,4,[0,4,1,2],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,2,3),(0,1,4)]),(2,[]),(0,[(2,1,2),(1,4,3)]),(0,[(2,1,2),(3,4,3)]),(0,[(0,2,3),(2,1,4)]),(1,[(0,1,2),(2,0,3)]),(1,[(1,1,2),(0,0,3)]),(1,[(2,1,2),(3,1,2)]),(1,[(0,0,1)]),(0,[(0,1,2)]),(3,[]),(4,[]),(0,[(2,1,2)]),(1,[(2,0,1)]),(0,[(0,1,3)]),(1,[(0,0,2)]),(0,[(2,1,3)]),(1,[(2,0,2)]),(1,[(0,1,2)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(1,[(1,1,2)]),(0,[(1,2,3)]),(1,[(2,1,2)]),(0,[(2,2,3)]),(1,[(3,1,2)])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[3,7,11,12,13,14,15,16,17,18,19,21,23],[0,1,2,4,5,6,8,9,10,20,22,24,25,26,27,28,29,30,31])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[3,1,0,12,13,2,30,22,23,28,29,42,6,8,10,33],[34,20,25,27,7,11,31,32,35,38,43,4,5,9,14,15],[16,17,36,18,19,21,37,24,39,40,41,26]]
def s32d4:=mD WD WP 16 26 [0x10f6d764fd1911028f0a10f6d8]
def s32x4:=t16 s32d4
def s32d5:=mD WD WP 100 18 [0x10236faf4f3c102364f0a10b12a10236fd19241023f7f64f011027af01f0a102a1023fd121a1023fd193af2b103a10276f3a410f6d3810f6d364fd1941036f3a,0x4f0a1028b9f0a10264]
def s32x5:=t16 s32d5
def s32d6:=mD WD WP 40 56 [0x10b12364f0110b210f0cb2f4b10b21027810236f3a4b9102364f0ab7]
def s32x6:=t16 s32d6
def s32d7:=mD WD WP 6 6 [1057636]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 8:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 2 s32B s17B s17L (zS 0 s32B s6B s6L (zS 5 s32B s3B s3L (zS 1 s32B s15B s15L (zS 0 s32B s31B s31L (zN)))))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 28 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,128,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608] [1,2,4,16,32,64,256,512,1024,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s32C1 s32K1
  have l4:=lSF2 s32d4 0 [] (dH s32P 0 0 []) c (LN0 true s32T 3)
  have n4:3=s32d4.length:=by decide +kernel
  have l5:=lSF2 s32d5 3 s32x4 (dH s32P 38 49 [0x215021c000121c1b1005b9b1b1b99a06b255b25b296526ac2]) c l4 n4
  have n5:16=s32d5.length:=by decide +kernel
  have l6:=lSF2 s32d6 16 s32x5 (dH s32P 228 27 [0x10e01b310e012ba21b312bab330e0393a003030461001122130e03bb3bc00c3c430e13b4b500101012321312c5c6303bd340030e03010011221303c7340e3c,0x8c90330e0b6b61040141012421412cab6304034cb04b44e074be44881010cc812123cdce030cf04be4b07b0441001122130034e08b7b7d0b74e0bf1001172e0b,0x8113003b0844b877b86b54b04bf]) c l5 n5
  have n6:8=s32d6.length:=by decide +kernel
  have l7:=lSF2 s32d7 8 s32x6 (dH s32P 22 30 [0x212e11e92e91290a060bb0bcb4b5bd]) c l6 n6
  exact lSr2 s32B l7

def rT:=0x3f1d3d1d3fc8f8c8
def rR:=[0,1,2,3,4,5]
def rE:=[(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,8,24),(5,0,32)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(1145324612,4,[2,3,4],false),(1347440720,4,[1,3,4],false),(0x4444000044440000,4,[3,5,2],false),(0x55000000550000,4,[5,1,2],false),(876173328588,4,[0,2,5],false),(0x4400440044004400,4,[4,5,2],false),(0xff000000ff0000,7,[1,0,5,2],false),(0xa0a00000a0a00000,4,[3,5,1],false),(2852170240,5,[1,2,4],false),(0xaaaa00000000,4,[3,1,2],false),(0x5050505050505050,6,[3,4,5,1],false),(0xf0000000f0000,3,[1,5,0],false),(3422604288,4,[0,2,4],false),(1431655765,7,[2,3,4,1],false),(0xc3c3c3c3c3c3c3c3,7,[0,3,4,5,1],false),(0xffff0000ffff0000,9,[0,3,5,1,2],false),(0xff00ff00ff00ff00,9,[0,4,5,2,1],false),(0xf0000000f0,4,[1,0,5],false),(0xff000000000000,3,[2,0,1],true),(2863311530,7,[1,3,2,4],false),(0xaaaa000000000000,3,[3,1,2],false),(93823560602965,6,[3,5,2,1],false),(0xa5a5a5a5a5a5a5a5,8,[3,4,5,1,0],false),(0x9999999999999999,8,[3,4,5,0,2],false),(0xf0f00000f0f00000,6,[0,3,5,1],false),(4294967295,9,[0,3,1,2,4],false),(0xaa00aa0000000000,4,[4,1,2],false),(0xffff0000ffff,9,[3,0,1,2,5],false),(0xff000000ff00,7,[0,2,1,5],false),(2694881440,4,[1,3,4],false),(0xf0000000f00,3,[1,5,0],false),(0xf0f0f0f00f0f0f0f,8,[3,4,0,1,2],false),(1426085120,4,[2,4,1],false),(0xff000000ff,7,[1,0,5,2],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,1,2)]),(2,[(1,1,0)]),(3,[(0,1,2)]),(4,[(2,0,1),(1,3,2)]),(5,[(1,1,0)]),(6,[(0,0,3),(1,1,4),(0,0,5)]),(7,[]),(4,[]),(4,[(1,0,2)]),(8,[(0,0,1)]),(3,[]),(9,[]),(10,[(0,0,1),(1,2,4)]),(8,[(0,0,1),(1,0,1)]),(6,[(0,0,3),(2,3,2),(1,5,1)]),(11,[]),(10,[(2,3,1),(2,0,4),(1,5,2)]),(6,[(1,1,2),(0,0,3)]),(12,[(1,1,0)]),(13,[(0,3,0),(0,0,1),(0,1,2)]),(14,[(0,1,2)]),(15,[(0,0,3),(0,3,4),(1,0,6)]),(10,[(2,3,1),(2,0,4)]),(4,[(1,0,1)]),(8,[]),(10,[(3,3,0),(0,0,1)]),(10,[(1,3,0),(0,0,1)]),(16,[(2,0,4),(0,4,3),(1,5,6)]),(15,[(2,0,3),(0,3,4),(1,0,6)]),(6,[(1,1,3),(0,0,3)]),(8,[(3,0,1),(1,3,2)]),(17,[]),(8,[(1,0,1)]),(17,[(1,1,0)]),(16,[(0,4,3),(1,0,5),(3,5,4)]),(14,[(1,0,4),(0,1,2)]),(8,[(2,0,1)]),(16,[(0,4,3),(1,0,5),(1,4,3),(3,5,7)]),(5,[]),(17,[(3,1,2)]),(18,[]),(7,[(1,0,1)]),(15,[(0,3,4),(2,4,2),(1,6,0)]),(19,[(3,0,2),(1,4,3),(0,1,5)]),(0,[]),(15,[(0,3,4),(2,5,2),(3,6,3)]),(1,[(2,0,2),(2,1,3)]),(6,[(0,0,3)]),(20,[]),(12,[]),(6,[(2,3,2),(1,4,1)]),(10,[]),(16,[(0,0,4),(1,5,3),(0,4,3)]),(10,[(0,0,1)]),(19,[(0,0,2),(3,4,2)]),(13,[(0,3,0),(0,0,1)]),(14,[]),(21,[(0,3,2)]),(10,[(2,0,1)]),(13,[(0,3,0),(3,4,1),(0,1,2)]),(16,[(0,0,4),(0,4,3)]),(15,[(0,0,3),(0,3,4)]),(13,[(0,0,1),(0,1,2)]),(13,[(2,1,2)]),(22,[(0,4,0),(0,0,1)]),(15,[(2,0,3),(1,5,2),(0,3,4),(1,0,7)]),(10,[(3,3,0)]),(23,[(3,3,0),(0,0,1)]),(10,[(0,3,0)]),(13,[(0,3,0),(0,4,1)]),(16,[(2,0,4),(0,4,3)]),(15,[(2,0,3),(0,3,4)]),(24,[]),(25,[(3,2,1),(3,5,3),(0,1,4)]),(17,[(2,1,0)]),(6,[(3,1,0)]),(19,[(3,0,2),(3,4,3)]),(23,[(0,0,1)]),(19,[(3,0,2),(0,1,3)]),(10,[(1,0,3)]),(16,[(0,0,4),(1,5,3)]),(4,[(2,0,1)]),(13,[(0,0,1),(2,3,4)]),(13,[(0,3,0),(0,1,2)]),(25,[(0,2,3),(0,3,1),(0,1,4)]),(15,[(3,0,4),(3,5,3)]),(6,[(3,1,3),(3,4,0)]),(15,[(3,0,4),(0,3,4)]),(6,[(3,1,3)]),(13,[(0,3,0),(3,4,1)]),(1,[]),(1,[(2,1,2)]),(13,[(0,3,0),(2,1,2)]),(6,[(1,1,2),(2,0,3)]),(6,[(1,1,2)]),(15,[(1,0,2),(2,4,2),(3,6,3)]),(16,[(0,4,3),(2,0,5)]),(13,[(0,3,0)]),(6,[(0,0,3),(1,1,4)]),(15,[(0,3,4),(1,0,5),(2,0,5),(1,7,2)]),(10,[(3,0,3)]),(26,[]),(14,[(1,0,4)]),(27,[(0,2,3),(1,1,5),(0,2,6)]),(15,[(0,3,4),(1,0,5),(1,5,2)]),(15,[(0,3,4),(1,0,5),(0,3,6)]),(28,[(0,2,1),(1,0,4)]),(16,[(0,4,3),(2,0,5),(1,5,2)]),(16,[(0,4,3),(1,0,5)]),(29,[]),(16,[(0,4,3),(1,0,5),(1,4,3)]),(19,[(0,0,2)]),(15,[(0,3,4),(1,0,5),(1,3,2),(0,6,7)]),(16,[(2,0,3),(0,4,3)]),(15,[(0,3,4),(2,0,5),(1,6,2)]),(25,[(0,2,3),(3,5,1),(0,1,4)]),(15,[(0,3,4),(2,0,5),(3,6,2)]),(30,[]),(27,[(0,2,3),(2,1,5),(1,5,4)]),(16,[(0,4,3),(2,0,5),(1,3,2)]),(16,[(1,0,3),(0,4,3)]),(6,[(0,0,3),(2,1,4)]),(15,[(0,3,4),(2,5,2),(1,6,0)]),(16,[(0,4,3),(1,5,2)]),(6,[(2,3,2),(3,4,0)]),(14,[(1,4,3)]),(24,[(1,3,2)]),(6,[(0,0,3),(1,4,2)]),(31,[(1,3,4)]),(16,[(2,3,2),(3,5,4)]),(16,[(0,4,3),(1,4,3),(3,5,6)]),(13,[(0,0,1)]),(16,[(0,4,3),(1,3,2)]),(7,[(2,2,1)]),(15,[(2,0,3),(3,5,4)]),(25,[(3,2,3),(1,5,4),(0,1,6)]),(15,[(1,0,3),(0,5,4)]),(16,[(3,4,3),(3,5,1)]),(15,[(0,3,4),(2,5,2)]),(24,[(2,3,2)]),(15,[(1,3,2),(0,4,5)]),(19,[(3,0,2),(1,4,3)]),(1,[(2,0,2)]),(15,[(0,3,4),(2,4,2)]),(25,[(3,2,3),(1,5,4),(0,1,6),(2,3,7)]),(1,[(0,0,2)]),(19,[(3,0,2)]),(28,[(2,1,3),(1,4,0)]),(28,[(2,1,3),(3,4,2)]),(27,[(0,1,2),(3,2,3)]),(6,[(2,0,2)]),(6,[(2,3,2)]),(16,[(2,4,3),(2,5,2),(3,6,4)]),(6,[(0,0,2),(1,1,4)]),(6,[(0,0,2),(2,1,4)]),(16,[(1,3,2),(0,4,5),(2,0,6)]),(27,[(1,3,4),(0,2,5),(2,1,6)]),(15,[(1,4,2),(0,3,5),(2,0,6)]),(13,[(0,1,2)]),(27,[(0,1,2),(3,5,3)]),(16,[(0,0,4),(3,5,3)]),(23,[(0,3,4)]),(23,[(2,0,1)]),(15,[(0,0,3),(3,3,4)]),(16,[(2,4,3)]),(22,[(0,4,0)]),(27,[(1,1,2),(2,1,3)]),(22,[(0,0,1)]),(27,[(1,1,2),(0,5,3)]),(16,[(2,0,4),(1,5,3)]),(27,[(2,1,2),(3,5,3)]),(16,[(2,0,4),(3,5,3)]),(19,[]),(15,[(2,0,3),(1,5,2),(0,3,4)]),(15,[(2,0,3),(1,5,2)]),(27,[(2,1,2),(1,5,4)]),(16,[(2,0,4),(1,5,2)]),(23,[(0,3,0)]),(23,[(3,3,0)]),(27,[(2,1,2),(1,1,3)]),(15,[(2,0,3),(1,0,4)]),(25,[(0,2,3),(0,1,4)]),(25,[(0,2,3),(2,1,4)]),(27,[(1,1,3),(3,2,5)]),(10,[(2,3,1)]),(10,[(0,3,1)]),(25,[(3,2,1),(3,5,3)]),(25,[(3,2,1),(0,1,4)]),(25,[(0,3,1),(0,1,4)]),(27,[(3,1,2),(3,5,3)]),(27,[(3,1,2),(0,2,3)]),(27,[(3,1,2),(2,2,3)]),(16,[(0,0,4)]),(27,[(0,1,3),(3,5,2)]),(27,[(1,1,3),(0,2,5)]),(16,[(2,0,3)]),(27,[(2,1,3),(3,5,2)]),(27,[(2,1,3),(1,5,4)]),(13,[(0,3,1)]),(16,[(2,0,3),(1,5,2)]),(25,[(0,2,3),(0,3,1)]),(25,[(0,3,1),(2,2,5)]),(27,[(3,1,3),(3,5,2)]),(28,[(3,0,1)]),(15,[(1,0,2),(0,3,4),(2,6,2)]),(13,[(0,3,0),(0,3,1)]),(15,[(1,0,2),(0,3,4),(2,3,2)]),(27,[(1,1,4),(0,2,3)]),(27,[(1,1,4),(1,2,3)]),(27,[(1,1,4),(2,2,3)]),(27,[(1,1,4),(0,3,0)]),(27,[(1,1,4),(3,2,3)]),(13,[(3,3,0),(0,1,2)]),(28,[(1,0,3)]),(13,[(3,3,0),(2,1,2)]),(15,[(1,0,2),(2,3,2)]),(15,[(2,0,2),(0,3,4)]),(15,[(0,3,4),(1,0,5),(2,0,5)]),(27,[(0,2,3),(1,1,5)]),(15,[(0,3,4),(1,0,5)]),(15,[(0,3,4),(1,0,5),(1,3,2)]),(15,[(0,3,4),(1,0,5),(2,3,2)]),(25,[(0,2,3),(0,5,1)]),(25,[(0,2,3),(3,5,1)]),(15,[(0,3,4),(2,0,5)]),(27,[(0,2,3),(2,1,5)]),(15,[(0,3,4),(2,0,5),(1,5,2)]),(27,[(0,2,3),(2,1,5),(2,2,4)]),(15,[(0,3,4),(2,0,5),(2,3,2)]),(32,[]),(15,[(0,3,4),(3,0,5)]),(31,[(2,3,4)]),(16,[(0,4,3),(3,5,4)]),(15,[(0,3,4),(3,5,4),(1,6,2)]),(15,[(0,3,4),(1,5,2)]),(27,[(0,2,3),(1,5,4)]),(28,[(0,2,1)]),(25,[(0,2,3),(0,5,1),(3,6,2)]),(16,[(0,4,3)]),(25,[(0,2,3)]),(15,[(0,3,4),(1,5,2),(2,3,2)]),(25,[(0,2,3),(3,3,1)]),(31,[]),(15,[(0,3,4),(2,5,2),(3,6,0)]),(16,[(0,4,3),(1,4,3)]),(15,[(0,3,4),(1,3,2),(0,0,6)]),(13,[]),(15,[(0,3,4),(1,3,2),(3,0,6)]),(15,[(0,3,4),(1,3,2),(3,5,6)]),(25,[(2,2,3)]),(25,[(2,2,3),(0,1,4)]),(25,[(2,2,3),(2,1,4)]),(27,[(0,2,3),(2,2,4)]),(15,[(0,3,4),(2,3,2)]),(23,[]),(15,[(0,3,4),(2,4,2),(3,6,0)]),(6,[(2,0,3)]),(16,[(2,4,3),(1,5,2)]),(16,[(2,4,3),(2,5,2)]),(25,[(2,2,3),(3,5,1)]),(25,[(2,2,3),(3,5,1),(0,1,4)]),(14,[(3,0,3)]),(16,[(2,4,3),(3,4,3)]),(27,[(2,2,3),(2,2,4)]),(25,[(2,2,3),(0,3,1)]),(16,[(1,4,3)]),(25,[(2,2,3),(0,3,1),(0,1,4)]),(16,[(2,4,3),(2,3,2)]),(21,[]),(25,[(3,2,3),(1,5,4)]),(33,[]),(15,[(3,3,4)]),(15,[(3,3,4),(1,5,2)]),(25,[(3,2,3),(3,5,4)]),(27,[(3,2,3)]),(16,[(3,4,3),(1,5,1)]),(15,[(0,3,4)]),(27,[(1,2,4),(0,3,5)]),(15,[(1,3,2),(0,0,5)]),(15,[(1,3,2),(3,0,5)]),(27,[(1,2,4),(3,1,5)]),(25,[(0,3,1),(0,2,5)]),(27,[(1,3,4),(0,2,5)]),(15,[(2,4,2),(1,5,0)]),(27,[(2,3,4),(1,5,1)]),(15,[(2,4,2),(3,5,0)]),(15,[(2,4,2),(3,5,3)]),(27,[(2,3,4),(3,5,2)]),(28,[(2,1,3)]),(19,[(0,0,1),(3,4,2)]),(16,[(1,4,2),(0,3,5)]),(15,[(1,3,2),(0,0,5),(0,4,5)]),(22,[]),(16,[(1,4,2),(0,0,5)]),(15,[(1,3,2),(3,0,5),(0,4,5)]),(15,[(1,3,2),(3,0,5),(3,2,5)]),(16,[(1,4,2),(3,3,5)]),(27,[(2,2,4),(3,5,3)]),(15,[(2,3,2),(3,5,4)]),(6,[(0,0,2)]),(16,[(1,3,2),(0,4,5)]),(25,[(3,3,1),(3,5,2)]),(15,[(2,4,2),(1,5,0),(1,5,3)]),(15,[(2,4,2),(1,5,0),(3,5,3)]),(15,[(2,4,2),(3,5,0),(3,5,3)]),(16,[(2,3,2),(3,5,0)]),(15,[(0,0,3),(3,5,4)]),(15,[(0,0,3),(1,0,3)]),(15,[(0,0,3)]),(13,[(3,3,0)]),(15,[(1,0,3),(0,3,4)]),(15,[(1,0,3)]),(27,[(1,1,2)]),(16,[(2,0,4)]),(25,[(3,2,3)]),(15,[(2,0,3)]),(25,[(0,2,1)]),(25,[(3,2,1)]),(25,[(0,3,1)]),(25,[(0,1,4)]),(25,[(2,1,4)]),(15,[(3,0,3),(0,3,4)]),(15,[(3,0,3)]),(27,[(3,1,2)]),(15,[(0,0,4),(0,3,4)]),(15,[(0,0,4)]),(16,[(0,0,3)]),(27,[(1,1,3)]),(15,[(3,0,4)]),(27,[(3,1,3)]),(15,[(1,0,2),(0,3,4)]),(15,[(1,0,2)]),(27,[(1,1,4)]),(15,[(2,0,2)]),(15,[(0,3,4),(0,0,5)]),(27,[(0,2,3)]),(15,[(0,3,4),(3,5,4)]),(15,[(0,3,4),(1,3,2)]),(16,[(3,4,3)]),(27,[(1,2,3)]),(25,[(1,2,3)]),(27,[(2,2,3)]),(15,[(2,3,4)]),(15,[(2,3,4),(1,3,2)]),(15,[(2,3,4),(2,3,2)]),(16,[(3,4,3),(1,5,2)]),(15,[(3,3,4),(2,5,2)]),(15,[(1,3,2)]),(27,[(1,2,4)]),(15,[(2,3,2)]),(27,[(2,2,4)]),(15,[(3,3,4),(2,3,2)]),(27,[(1,3,4)]),(15,[(2,4,2)]),(27,[(2,3,4)]),(28,[]),(6,[]),(16,[(1,4,2)]),(16,[(1,3,2)]),(16,[(2,3,2)]),(15,[(1,3,2),(2,3,2)]),(15,[(1,3,2),(3,4,5)]),(16,[(2,4,2)]),(25,[(3,3,1)]),(15,[(2,4,2),(1,5,3)]),(25,[]),(16,[(1,0,3)]),(15,[]),(27,[]),(16,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[3,6,7,11,12,13,14,15,19,22,23,24,25,26,27,28,29,32,34,35,36,40,42,43,44,45,48,50,51,52,56,57,58,59,60,61],[0,1,2,4,5,8,9,10,16,17,18,20,21,30,31,33,37,38,39,41,46,47,49,53,54,55,62,63])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[8,0,7,10,16,1,3,12,25,5,39,32,11,52,2,45],[48,6,19,91,50,173,41,98,73,112,37,64,271,247,54,165],[21,102,24,58,99,59,15,240,61,159,110,57,56,243,18,118],[152,269,150,151,26,97,272,4,147,239,34,14,93,35,84,109],[92,33,51,219,20,250,124,191,315,63,366,95,125,275,141,89],[103,140,9,127,22,40,46,132,225,182,226,31,76,27,104,336],[130,55,235,257,128,320,30,85,101,266,62,195,220,70,380,115],[201,236,379,223,341,369,67,82,107,204,23,233,277,72,114,122],[139,278,321,351,371,377,49,69,253,342,349,355,372,373,374,28],[382,83,133,183,283,339,381,524,617,301,340,350,375,378,36,389],[394,395,400,401,439,525,196,286,291,298,348,370,386,390,391,392],[396,399,406,414,415,71,417,108,530,544,135,284,288,318,358,363],[17,387,388,393,405,78,416,90,437,438,440,447,448,463,465,503],[513,514,119,523,531,534,543,597,193,280,281,285,319,353,368,376],[397,419,420,422,442,105,502,505,515,517,518,532,540,551,604,607],[157,160,169,189,224,279,324,398,410,412,413,383,402,421,423,424],[427,432,441,444,459,460,462,464,466,471,472]]
def rd3:=mD WD WP 10 19 [0x5fb1b1f2c4fb123fb24]
def rx3:=t16 rd3
def rd4:=mD WD WP 52 111 [0xb4f6e2fb3f10450b1f2cfb44fd122ba5b1f2c4023fb2fb445fb123f2c40fd195b5fd1960b5fd123bafd12403415fd125c9f104fd12615b2]
def rx4:=t16 rd4
def rd5:=mD WD WP 256 52 [0x50b3f2f7945b5c05b3c98b412fb3f104b4f6ec02c98c45b3c99450b3b17f3d410b12f6ff2d4c20b327f24450b3b185f1f0b3c9945bfb33dfa50b3c9abfb323df,0x850b3f3e7a5b32b25bfb3b25b55b3cb79da4bac2502f2c4ba50b1a5023f2cfb44bafd197023f2c4ba023f2cfb24fd198ba023f2c4bafd124b5fd122ba5b2fd12,0x3ba508cc5cb794bbb8f250b174cc02c9f0e4cc50c99415cdb2f8002f10f704f800f4c2f1041f4c2fb5810f4c2c9fb64f6e10f4c2c94150c9f10fb6410fd1992c,0x9f104b41fd125b2fd19a10b2f6e1508b4fd126128d3f132cb794]
def rx5:=t16 rd5
def rd6_0:=mD WD WP 369 50 [0x50b3f267394f1c1ce07b015bf0b18c2c00b32abcc05b250b3f2f36b0c050b3b17b0150f2fa15bfb18c2c05b3285b3f2f36b0c05b3b17a15f2f8c05b33dd8c015,0xc9ab412c9fb38b4c02c9f81ab4c012c9f104f760236f3d40c7b127a50b3273f824b950b32a1ce027b0c4f8302794bc15f19b2c4bc5b38c215f19815f19b1a5fd,0x127b3236ac4c25b327b0c4c2b2c45b3b18c45b33ddac415c9af1515b17815d1cb81bf23dfafd19b10b51bf02f3e7b01bf2cba1bf2f3e850b3b136f3d450b3273,0xb0150b17b015f1f0b1794db50b38d615cbad6150c9ac6150b17f2d4bbb7beb7bbb81b210b12df9b0be1023dfb01023dff2df704f841ce027f2d4beb710b1f008,0x1023f6fb0ba50b1794f850273ab9f85028d20b3236f244c2b7]
def rd6_1:=mD WD WP 390 82 [0x50b3b136f24450b3273b0b950b32abac20b32794ba50b3b1abab515b32cb8b850b3b1ab85b2b80b55f1f0b33ddab450b3c9b0b45bfb373ab9b45bfb3a50b33df,0xb050b33ddab40b32c9af1f0f04b323a0b323dfb0fd1285b3236af4d5bfb2f4d02369d84f065bfb33694f4dbf28c20b3279d84c25bfb32794c2bf0b2c2bfb2bbc,0x20b5ca0b3369d8450b3b17a50b3f303694c6ca0b38fd1295bf28bc5bfb327b050b3f3e36b05bf0b3b17b05bff31b336b05bfb3f2673b0f5a5bfb327b05b32f3e,0x36b0f865bf285bfb3b127b05bfb3f3e36b05b55bfb3b17a5bff71b336a5bffd19cb2ca0b3273b0ca50b38b9ca50b3aca0b37ab9ca0b38cab32780b32f3f7a50f,0x87273ab950f872abb50b3b17b050b32cba5b3cb369da45b32cb794f8650369da450b3b17a50b3cb794]
def rd6_2:=mD WD WP 399 76 [0xc20b3279450b3b1850b3f996a0b32cb7ac215027f244150b1a50fd12a236abac25027b0ba50b1abac250f40274ba50f40b1b0ba5023f2c4f4eba023694bbba02,0x36f5b4bac20279d84bbbac202794ba50b179d84bbba0273b0bbb9ba02aba0b1279b0ba02f3f794bbba50b18ba52cba150b179f274b810b179d84c6b810b1794b,0xbb8158b815b179d84c2f1402794c21cdb5150f3036d84c6ca108bbca128beca108ca12739b0102f3f7abb150b17b0152cb79b0f1450f303694c6caf1408caf14,0x5b2caf14b2f1450b17af72b715cdb515cd8fd12b1028cacc5036acaccb215cb79da4cc5cb3694be15cb7acc50b18f03b7f2502f128bbb8f250b1364bbb8f2502,0x734b8f250b1794bbb810b17f274b8cc0b1794102c9fb7410f1bc9941f2902c9f10410f02c994]
def rd6_3:=mD WD WP 326 43 [0x1ce02df941ce08cc023ddf0e4be102c9ac6102c99402c9f819f0e4fb8102c98102c9f0ef104102c99f704f8802c994fb9b710d0b510d08cc503dd8b4cc02c9a1,0x5cd3ddab41cd2c9abe1508fb8102dfab41fd12c2c9ab4fd12c2c9f81af80b402f104b412fb5810f4c2c99810f4c2c994102c9f10f70410f4c2c9f104b4102c9f,0x10fb64b4f6e102c9f104fd19d1023df94ccb5fd19eb71023df9fd19f4fd12dce02794fd12eb71cecdb5deceb2d4b7ccb7f03b7bcd30f13b2bccccd0802fd12fa,0xf002f89fd1a08102f89f6fa10f002f89f10410b12f6f94d3f132cb36a1d32cb7b0becc0b5b7c8d3f13236afd1a1d30b2d30f13b127b01d302fd130abefd1310,0x2afd1a2d30236af41d30f1327b0f41b5f4ff41d30b2]
def rd6:=((rd6_0++rd6_1)++(rd6_2++rd6_3))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 406 80 [0x50c7f2636940c72f2673b050b3f2636b0150f2673b0f1c50b336b0f1c15073b0b9f1c150af1c1ce036b0bcf1c1027b015bf0b136b015bf0273b6c0d20b3236b6,0xc2c0b5b4c05b3ac05bdb328bcc05b2c050b3b1ac050b3273b6b9c050b32b0c2c015027b6bcc015a150f2f36b0c0150b17b015bfb136b015bf273b0c0d25b3236,0xb0c2c0b5c05b3b1ac05b3273b0b9c05b32ac2c01527b015f2f36b0c015b17ac0153ddab4c012c9ac01ce027a102f2fa50c7236f3d40c7b1b20c7273b0b90c728,0x5f1f0c723694dbf7608db0c7b127b050c7236f24410f19273941ce0c727b0bc10f02810f02b1810f02b1af5510b210b1f438bc10f1b2810f1bb1a50b3236f824,0x150273b0b91502a1ce0236b0bc1027b010b1b2c4f83023694c4bc02d17b0b415f1936b015bdf1928]
def rd7_1:=mD WD WP 384 70 [0xbc15f1923694150f19273b6c4b45b336b6c45bdb328c4bc5b2c450b3273b6b9c450b32b0c4bc1527b61d25f19236b0c21b515f19b1a15f19273b0c4d25b3236b,0xc4d2b2c4c25b5c4c2b2c45b3b18c45b3273b0b9c45b32a15fd127236b0c4c21527b0c415b1af051f0423ac4153ddac4b412c9ac41ce027a1f220b18c8d51523,0x6b0c2d515027b6d5150b1ad5150b1b0b8d51b2d51ce02a102fa0a0f2e2d173a15f2e28f1515b136b0f1515273b0f1510b127b0d9150b1ad91ce02af0515273b0,0x15d1cb36b0150b1d17b01f1f0f0423b01f1f027ab41bfb2102d13dfb0f5a1bf027b0bcb7bc1bf81bf02f3e36a1bf2cbac81bf028c81bf81bf0b127b0f5a1bf81,0xbf2f3e36afd1281bf281bfb127b0f05bc1b2f051236fd1a34fd132f0512794f051b1b2]
def rd7_2:=mD WD WP 432 102 [0x1f8302794102d1cb850f34b3236b0c81f2181f210b127b050b3236f3d4150b18150273b0bc1027b0c810236a10b127b05f1f0b32369415f1f0b1a15f1f0273b6,0xdb50b3b136b6db50b3273b6db150b17b6fd133102abcf46b7d615cb36b0d6150b17b0d61503ddb0b4d6102c9b0d61023dfb0d61ce027b0d6102cbaba5f64236b,0xba0fbab2baf5c5b2c8152369f2d4150236fbbb6c2150279b6c6150b136b6c6c5150ac6150273b6c6b91502b0bb150b136b6bbc5150abb150273b6bbb91502b0,0xbe150b136b6150b1279b6150b1abe150273b0bbb810b136b6bbb810273b6b810b179b6c8b41236ab410b127b0beb410273b61023df9b6bef0610236b01bdcdb2,0xf841ceb2beb71ce0279b6bebc1027b010b1f00236b010f00273b6b910f002abbc810236b0bb10b127b6bb1f2a0236b0bec81b2]
def rd7_3:=mD WD WP 433 119 [0xbe10b127f2d4fbc1f2a0236b01cd0273b6b91cd02af0bc21502794f0b150b1b0f0b1ce02aba50b136b0ba50273b0b9ba502af8550236b0f85b5f230b3273ab9f,0x230b32af23150b17b050b3236f244bad20b323694bac2b5ba50b3b1aba50b3273b6b9ba50b32b00b3236f244ba0b3b13694ba0b3273b0b9ba0b32ac815b3236b,0xc2150b327b6c21b2ca150b336b0ca1b2bc150b327b015b32cb36b6150b3b127b6150b3b1b050b3c336b0b850b3b18b850b3273b6b85b3b136b6b85b3273b0b8,0xb3b136b0b80b3273b050b32369f0e4b40b32369d84b45bfb323694b45b3c3ab450b3369da4b45f1f0b33694b450b33ddb6b450f04b33b0b450b3369d84b45bf,0xb33694b45bf8b450b373b0b9b450b3ab450b336b0b40b323ddb0b40f04b323b0b40b327ab9b40b32ac850b3236b0c85b2f4d50b5f4d508f0650b38]
def rd7_4:=mD WD WP 401 81 [0x50b32369f5b4d20b32369d84d25bfb323694c80b2f4db7f4d0b2f060b3b5d2bfb7d2bfb2bbd20b5c20b32369d84c25bfb323694c250b327b6c2bf0b3236b0c2b,0xfb2bbc20b5c20b327b650b3c3369d84bb50b3236b650b3b1369b6c550b3850b3273b0b950b32a50b3f003694c650b3c385bf0b3f26a5bf0b3c3a5bfbdb32abc5,0xbfb25bf0b3b1ac55bf0b3a5bf0b3273b6b95bf0b32b05bfb3f2636b65fbdbfb328f5a5b55bfb3b185bfb3b1ac55bfb385bfb3273b0b95bfb32aca50b3236b0ca,0xb550b32c373b0ca50b3c336b6ca50b3aca0b3c38ca0b3850b3c373ab950b3c3aca5b3236b0cab55b32c373afd12950b3236b050b3f78a50b32369f5d40b32f3f,0x36945fd1a40b32850b32369f324bc50b32794bb50b3236cf450f872369b650f872369450b32739cf4]
def rd7_5:=mD WD WP 417 91 [0xb950b3239cf450b3f733694bb50b3b18bbc550b3abb50b3273b6bbb950b32b050b32cb36b65b5f8650b328f8650850b32369f18450b3b1369da450b3b1279450,0xb3cb36b050b3b17b00f71b3236a50f71b3850f31b2fd13450b328f33b750b32739da4d20b323694c2b750b3b18c550b3850b336f9ab0f4b50b336b050b3273b0,0xb950b32a0b32c37abc0b327b00b32cb36a0b3b127b00f31b3236a1d250236f244c21b5150b1a150273b0b91502abaf11027394b9baf1102abac215027b0ba150,0xb1b05f210f4023640fd135b323694fd1a5ba5b2bad250236f244bac2b5ba50b1aba50273b0b9ba502abad250f402364bac2b5ba50f40b1b0ba50f402734b9ba5,0xf402b0ba50fd12a23694c8ba508c8ba58ba502369f5b4bad202369d84c8ba023694ba02369f5b4bbbad2023694]
def rd7_6:=mD WD WP 447 121 [0xbac202369d84bac2502794ba02369fbb4bbbac2023694bac2027b6c6ba0236d84bbba5b5ba50b1369b6c5ba508ba50273b0b9ba502ababd0236b0bbba0236b6b,0xa0b12369b0beba0236b6ba02739b0b9ba028ba02fd13636afd137ba028c6ba027394c6b9ba02abaca5036b0bacab2ba02f3fb2babc5027b050fd1a6236b0bbba,0x50b18bbc5ba50abbba50273b6bbb9ba502b0ba52cb36b6ba502369f184ba50b12794ba50b1aba5f8a0236ababc027b6ba0b1b2c2f1110b21fd1a75036b0caf11,0x1b5caf1118f11150b17b0150236f27d84bb150236f274150b1369b6150273b0bbb815236d84bbb8108b810b1369b6b810273b0c6b810b13694c6b810273b6bbb,0x815236cf4b8152739b6b815f003694bbb815b18bbb815273b6b8150b17b6b815b1369d84b815273b0b815b1794b41502c9a150236f0ed84b4cc503694]
def rd7_7:=mD WD WP 414 62 [0xb415cd369415023dfb0b4150c9b0b4f145036a1503dfb0f4e150236ac8102369d84c6c81023694bbc8158fd138b7f4eb7c8152369d84bb150236f5b4f14d2023,0x6941d2cdb5c2150279d84c21b2c2f14023694c21cdb5c6c21027b6bbc215b215cd0236d8415cd8150f008c6150c38ca102369b6bb152c336b6be1508f281502a,0xca150369b6ca1b2ca152b2ca1b2152c373a102f3f36b0150236f32b61502369fd1a84bc150279d84bb150b136b6bbc5150abb150273b6bbb91502b0152cb369b,0x61502369fd1a94150b1279d84150b1abc102810b1b2f1450f003694c6f1450c38b7f1450b18c5f14508f1450273b0b9f14502af7250b136b0f7250273b0b9f72,0x502a15cdf0036b015cd0b1815cd0273b6b915cd02b015cdb136b615cd273b0]
def rd7_8:=mD WD WP 407 48 [0xb915cd23941502f3036b0c6ca102ac6150f30ab7c6ca1508c6ca18152f308c6ca128c6150b17b0102f3036b0fd12b1028c6bc1027b0c610b181cd0273b0b91cd,0x2a1502369fd1aa4ca152369cf4bbca1523694beca150aca150273b6ca12369cf4bbca123694beca108ca10273b0cc50c336b0ca15073b0b9ca150aca107ab9c,0xa108ca15278ca1b21502f3f7ade50273b0b9de502abbd4502364d45027394b9d4502abbf501502364f5015027394b9f501502b0f501027b0b9f50102abb15023,0x6f184bb150b12794bb150b1b0fd13950236b0fd139b55fd1abb71502cb7b015cb369da4be15cb3694152cb7b015f420236a150b179da4cc50b13694f03b7be15,0xb17b0150cbac5cc5036abefbe028fbe5b5fbeb5cc50273a]
def rd7_9:=mD WD WP 428 118 [0xb9cc50239450fd1ac236b0f0350273b0b9f03502a15f2027ab915f202a1ce0c37b0f28d402364f2810b12794cc02c373b0102fd1ad8f2502f1236b0102f1279f,0x274f4eb81023694bbb8102f127b6b81f420236b6bbb8f2502364b8f250b13694b8f250273b0bbb810b136f274bbb810273b6b810b179b6bc102810b1b21d3027,0x394b8b4cc036b0b81023dfb0b8108bbb8102f5e364b8102f5e7394bbb8d402364b8d4027394b810d0b2102f5eab9102f5eab810f3036b0bbb810236f184bbb81,0xb12794bbb810b1b0b8102cbab8cc0b136b0beb810b17b0b810fd13aab810cb8b8cc0273a1023ddfb74fd1ae02369410f1b3dda10fd1af23af8b102c9a1f29b5,0x10f023ddaf47102c9a10f04f0223af45102c9b0b412cb7ab41ce028b41ce0af66102dfabe1023ddf0e4c61023dd94102c99f0e4f88023dd94fb9b7]
def rd7_10:=mD WD WP 380 89 [0x10d023dd9410d08f1a102c9ab4cc023ddab41cdb2be1508beb4102c9b0102c9dfb0b4102c9f81ab4b5f80b402c9ab412c9fb5af6cb412c9afb8b410b2b4102c9,0x9f104b4102c9b0fd1b0b4102c94f880f04239410f04d0b210f04fbf8b4cc0f048b41cdb2b4cc0236f0e4d4b510b1279a10d027394102fd1b1ab910d028bc102d,0xfb010fd13b2369f18410fd13b2369410b12dfb0b4d30f13236a1023df9da410fbf27394b4cc0b2b9b4cc02ab412f3036b0b41cd273b0b9b41cd2abe1023dfb01,0x23dffd1b2b0fd11e1023dfb01023df9f704f06cc023694fd1b310fc0b2bdd30f138f4fbdd308ccbdcdb2f03b7fd13c1ce027b6fd13db7fd12dce0236b0fd12e,0xb71cecdb5f841ce027b6dece0236b0d4b71ce0279cf4bb1ce02794ccce0236b0f03b7be1ce027b0d40236f324]
def rd7_11:=mD WD WP 359 60 [0xbcde02794bcd4b5bc10d0b210fd13e8bcd30f13236abc1d3027b6bccccd0236b0bebccc027b6b7bebcf03b5b7bebc1cdb5b7de0d0273b0b9de0d02ade0fc1236,0xb002fd1b48de0b127abbd40d02364bbf08d408d40d027394b9d40d02af08d4027abbd402734bbb9d402afd1b5023694d40fc1b502fd12f8d40b127abbf0810d0,0x236410b1d0279410b1d0af0810b18f0810d0273af8c10d0236b6f8c108f8c10d08f8c108f08fd00110fd13f2810fd13f810f002f89a10b1f0027a1023f6fb010,0xfd14027a1d32cb36a102cb79da4becc02cb3694b7be102cb7b0f4ec81f42236b0c81d308c81d38bec8cc0b2b7bec8f03b5b7c81cdb5fd141f4202369f184f420,0xfd1b623694fd141f420b21fd1b702369f184d30f13b1236941d302fd130a]
def rd7_12:=mD WD WP 163 27 [0x1d30b12794befd1310236b0becc0b127b0b7bef03b7b71cdb7cc0f31236b0ccf2a0b2f33d30f13b21d3027f8db6f8ed30f13236b0f8eb5f41d3b7f41b5d30f13,0x273b0b9d30f132af4ff8ed30236b0f4ff41b5f4fd30273b6b9f4fd302af411d3027b0cc0f20273b0b9cc0f202acccd027ab9cccd02af03cd027ab9f03cd02afd,0x1421cd027b0fd1b8fd1430236b0]
def rd7:=(((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++((rd7_9++rd7_10)++(rd7_11++rd7_12))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 400 76 [0xc72f263694150b2102f2673b0f1c15036b0f1c1bd028bcf1c1b2f1c10273b6b9f1c102ac050c7236b0c00c7273b6b9c00c72a15bf0236b0c050b38c01d2508c,0x2c01b2b4c015b0c015bd28bcc0158c0150b1ac0150273b6b9c01502b015bf236b6c05b3b2c01d25b2c2c01b2c015b1ac015273b0b9c0152a1fd1440236b0b41f,0xd144b2b4c0123ddb0b4c01f0423b0b4c0127ab9b4c012ac01ce0236b0bcc01027b6102f2f36b0c8c01028c010b127b6f210c7236b00c7236f3d4db50c723694d,0xb0c7b18db0c7273b6b9db0c72aba50c7236b0150f028150c7273b6b9150c72b010f02c336b610f1928b810c7273b0b410f02236b6b410f02af55b41081bd0f02,0x281ce0c78bc10f028bc10c727b610fd1b9f02236b010f02b1810f02b1ac510f02810f02273b0]
def rd8_1:=mD WD WP 380 49 [0xb910f022394f5510b136b0f5510273b0f7610236b010c7b127b010fd1ba236b0b410f43810b1b2102f4373b0b410f1b36b01bd0f1b28bc1b510f1bb1a10f1b27,0x3b0b910f1b2a150236f824b41b51bdb5bc1b510b1b210273b0b91028c4bd02d13694c4bcb5c402d173b6b9c402d1a150f19236b0c450b38c4b415ac415bd28c4,0xbc158c4150273b6b9c41502b015f19236b6c45b3b2c41d25b2c4c21b2c415b1ac415273b0b9c4152ab4f051236b0c4b4f29b2c4b4123ddb0c4b41f0423b0c4b4,0x127ab9c4b412ac41ce0236b0c4bc1027b6102fcf36b0c410b127b0150f3536b0102f3573b01f2250236b01f2250ab81f22b21f220b1281f220273b6b91f2202a,0x15f210236b0bad55b2d51d2b5c2d51b2d5150b1ad5150b1b0]
def rd8_2:=mD WD WP 380 54 [0xc5d51503694d5150273b6b9d51502b0b8d510b136b6b8d510273b6d51ce0236b6bcd51027b6102fa036b0c8d51028d510b127b6f9510236b0d51f2ab50f2e2d1,0xa150f2e2815b2b41b510f2e273b0b910f2e2af15150236b0f15158b4f151b2f1510b1b2f1510273b6b9f15102ad902d17ad950b3236b0d9150b1ad9150273b6b,0x9d91502b010fd1bb236b61fd1bc0b2d91ceb5bcd91027b6c8d910236b0d910b127b6b4150d136b0fd1451502afd1451b2f0515b5f05158150b1d181502d173b6,0xb41f1f0236b6b7b410f042d13b0b41bf0236b6b41bf8b4102d173b01fbdbf0236b6f5a1b51bfbdb21bfbd8bc1bf0b2bc1bf81bf0b1b21bf0273b6b91bf02a1fb,0xdbf236b0f5a1b51bfb1b21bf273b0b91bf28f051bd236af05bc1b2]
def rd8_3:=mD WD WP 391 84 [0xf051027394b9f05102afd132f051236b0f051fd1bdb2f051b1b2f051273b0b9f05128fd11810236a1f83b5bc102d17b0102d1cb36b0c8102d1a10b12d17b6150,0xf34236b010f34273b6b910f342a1f210b1236b01f210273b6b91f2102a150236f3d4b41b51bdb5bc1b510b1b210273b0b9102815f1f023694db50b38db150b1a,0xdb150273b610fd1be236b6fd13310b2dbbc1027b0dbc810236b0db10b127b610f53273b0b910f532af461bd0236b0bcf461b2f4610273b6b9f46102ab4d61503,0x6b0d6150b1ad6150273b6b9d61502b0b4d61023ddb6b4d610f0423b6b4d61027b0b9b4d6102b0f06d610236b6d61ceb2bcd61027b6d6102cb36b0c8d6102ad61,0xb127b6150f61236b010fd1bf81fd1c00b2f3615b51fd1c1b2fd1c21b5150fd1c3b2fd1c41508d750b38]
def rd8_4:=mD WD WP 365 42 [0x150f642369415b2b810b5b41b210fbab510fba8fd1c510f64b2fd1c6108fd146b7fd1c7b7f5c15b5f5c158b8f5c10b2b4f5c181fd1c80b2fd1c91b510fd1cab2,0xfd1cb10b2f6515b5150fd14781b5fd146150b2baf0db5fd1cc1b2fd1cdb7fd1ceb71d2502369f2d4c21b5c6150236f5fc61b215bd02369b0bb150236f5f150b1,0x2369b6150b1ac51508be150236b61502739b6b91502af2810236b6102c3739b010236f27b6b81bd02369b0bbb810236f5fb810b1369b6b810273b010236f0eb6,0xb410b12369b0beb410236f5fb4102739b6b9b4102af0610236b0bb1bd0236b6beb71ce02369b610236f32b6bebc10236b0bc10279b610f00236b0bb10b1b2bbc,0x5108bb10273b6bbb9102ac8102369b0be10b1236b6]
def rd8_5:=mD WD WP 352 128 [0x10b1279f2d41f2a0236a10236f8fb61cd0236b0be10273b0beb9102af0b1d25023694f0bc21b2f0b150b1b0f0b150273b6f0bb91502b0f0b1ce0236b6f0bbc10,0x27b6f0bc810236b0f0b10b127b6ba50236b0f2350b3b2f23b5f23150b18f23150273b6b9f231502b0ba50b3236b6bab5b415b7b4150b3b01d250b32a1d2b2c21,0x5b5c21b2150b3c3a15bd0b32abc15b2150b3b1a150b3b1b0c5150b3a150b3273b6b9150b32b0b850b3236b6b85b2b80b5b45b7b450b3ab40b328d25b7d2b5c25,0xb7c2b550b32369d84b7c650b323694c6b55bfb75bfb250b32c3850b385b32b25bd0b328bc5b550b32369cf4bb50b32369450f02b250fd1cfb250b3b1850b3b1a]
def rd8_6:=mD WD WP 374 28 [0xc550b323694c550b3a50b32369da4be50b32369450b3273b6b950b32af5150b3236b0b70b32c38bd0b328bcb70b3b1b2c50b3b20b3273b0b90b328150236f244,0xbaf115023694baf11b2ba1d25b5bac21b2ba150b1b0ba150273b6b9ba1502b0ba5f210236b6ba50fd1358ba50236f244ba50f402364bab45023694bab450abab,0x4028bad25b5bad2b2bac25b5bac2b2ba502369d84bab5c6ba5023694c6bab2ba50c38ba5bd028babc5b2ba502369cf4bbba5023694ba50b18ba50b1ac5ba508b,0xeba5028ba50273b6b9ba502af51ba50236b0babdb2babcb5ba0b1b2ba0273b0b9ba028b4f1115036af111d202ac2f111b2f11150c3af11150b1ac5f11150af11,0x150273b6b9f111502b0150c336b6]
def rd8_7:=mD WD WP 442 66 [0x1502369f274b81502369d84b81b2c6b815023694c6b818b81502369cf4b8158bbb815023694bbb815ab8150b1ab8150273b6b8152369d84c6b81523694b815b1,0xab815273b0b415023ddb0b4150f0423b61502369f0e4f1a15023694b41502369d84b41b2c6b41023694b415c3ab4150369da4beb41503694b4150273b6b9b415,0x2b0b4150236b6b41503ddb6b4150f043b0b4150369d84c6b41503694b415073b6b9b4150ab415036b050fd1d028fd1d150b2c81b7c8158f06150b2f06150a15,0x2369f5b41d2502369d841d2b2c61d2023694bb1d25b21502369fbb4c21502369d84c21b2c6c21023694bbc215b2c215027f5fc6150236d841502c3369b61508,0x152b215bd028bc15b2bb150236f5ff521502369b6150b18150b1ac515028c5150a]
def rd8_8:=mD WD WP 399 11 [0xbe150236d84f1a1502369b6150273b6b91502a1502fd13636b0fd1371502a102c3a1bd028bc1b5bb10236b610b12369b0c510b210273b0b91028c6f145023694,0xb7c6f72b7b7c615cdb5c615cda15cd0815cd8c6150f008150f002a150f00ac61502c38c6150ac61528c6150b1ac6c5150ac6150273b6c6b91502b0c6102c336b,0x6c61bd02ac6bc1b2c610b18c6c5108c610273b6c6b9102aca150236b0ca1b2152c3369cf4bb152c33694be1508f281502a1502c373b6ca150c336b6ca150aca1,0xc38ca108150c373ab9150c3aca15236b0ca1b2152c373a150f7836b01502369f5d41502f3f36941502369f324bc1502794de502369cf4de5023694d4502369c,0xf4d45023694]
def rd8_9:=mD WD WP 423 68 [0xf501502369cf4f5015023694bb150236cf4f081502369b6150273b6b91502af52bb15023694150f73b0bb150b128bb150b1b0bbc51502abbc5150b0bb150273b,0x6bbb91502b0502f1d36b6f3750281502cb815b21502369f184150b1369da4be150b13694150b127b6150cb36b0150b17b0150f71236a150f3181502369f8f4be,0xc51503694150f71a150f318fd13415028f33b71502739da4becc5023694b7bef03b7b7150f20b215b2be150273b0beb91502b015fd1d20236b61fd1d35b2150f,0xc2815f8a08150fd1488b810c373b6b41f042c3ab412c37a1ce0c336b0bc102c37b0d402c336b010d0b510d08f2810236cf402f1dc33694102c3369f184f2810b,0x12369410b12c37b6cc02c336b0be102c373b0102f69c37b6102739f744f281027394]
def rd8_10:=mD WD WP 457 6 [0xf28b9102394102f12369f274bbb8102f123694b8102369fd1d44b8102f12794b8f250236b0bbb810236f274b810b1369b6b810273b0fd1d50236b0f25b7b41b7,0x1bdb5bc1b5bb10236b610b12369b010273b0b91028f521027394b8102369f0e4b8b412369cf4bbb8b4123694beb8b410ab8b410273b6b8b410ab9b8b410ab8b4,0x127ab8f061036b0b8102369f5d4b8102369f324b8bc102794b8102f5e369cf4b8102f5e3694b8de02369cf4b8d4b5b8d4023694bbb810236cf4b810d02369b6b,0x810d023694b8102739cf4b9b8102ac6bbb81023694b810f00ab810f00abbb810b128bbb810b1b0bbb8c510abbb810273b6bbb9b8102b0b802f1d36b6b8102cb8,0xb8102369f184beb810b13694b810b127b6b810fd13a36b0b810cb8b810b17b0b810f3136ab8cc028beb810273b0b810fc2236b6b81f8a08b410236fb74f8bf29,145044]
def rd8_11:=mD WD WP 398 93 [0xf8b1023dd941f29b51f290f0423b0f47f450236b0f471023ddb0f4710f0423b0f451023ddb0b4fd1d60236b0b4fd1d7b5b412cb8b41ce028b41ce0ab410236fd,0x1d84f66b41027941023dd9f0e4f1a1023dd94beb4b7b4102c93b6b4102c9b010f04239f0e4f1a10f042394fd1d9b4108b410f04239da4beb410f042394beb410,0x236f0e410236f0ecf410b12369f0e4c510b210273b0b91028b4f88023694b4fb9b5b41f20b2b410d0b2b410d0af1a10273b0f1ab9102ab410f9036b0b4bc1027,0xb0b4de0236b0b4d4b5f08b4108b402f1d8f37b4028c8b41b2b4102369f184b410b12794b4102369f8f4b410fbf23694b41d308b4102739da4beb4cc023694b7b,0xeb4f03b5b7b41cdb5b41cd8beb410273b0beb9b4102b0b41023dfb6b7b4fd1da1023afd1db10236b0102369fd1dc4]
def rd8_12:=mD WD WP 374 52 [0xbef061023694bb10236f5d410fc02369b010fc023694fd1dd102369f5d4debd023694d4b71bd0d0b2fd1de1081bdd3b5beccbdb2b7bef03b7b71fd1dfb5be1bd,0xcdb5b7102f90369cf4bb102f903694fd1e0102afd13c1ceb5fd13db7102369fd1e14f841ce0236941ce02369cf4bb1ce023694beb71ce027b610236f32cf4102,0x36f32da410fd1e223694bcde0b2bcd4b5bc10d0b2bc10279cf4bbbc10279410fd13e236b0bc1d30b2bc10279da4fd1e31023694bebcccb5b7bebcf03b5b7bebc,0x1cdb5b7bebc1027b6bbde0236cf4de0d02369b0de0d023694f1ade0b2f08de02369cf4de0273b0b9de028de02f913694f92de028de0b1b2de0273b0b9de028bb,0xd40236cf4d40d02369b0d40d023694d402369f744f1ad4023694]
def rd8_13:=mD WD WP 421 112 [0xf08d402369cf4f08d4023694d402739cf4b9d4028d402f913694f92d4028bbd402364d40b123694c5d40b2d40273b0b9d4028bb10d0236cf4bbf08108bb10273,0xb6bbb9102a102369fd1e44fd1e5102369410b1d0b210b1d0af0810b1810b1279cf4102369fd1e64102fd1e73694c510d028c510d0af0810d02369cf4f0810d02,0x369410d02369f74410d0810d02739cf4b910d02a10d02f913694f9210d02a10fd1e8b2fd1e910b210d0273b6b910d02af1af0810236b0f1af0810af08102739c,0xf4b9f08102af081027394102fd1ea369cf410fc128c6102f733694c6108102f7373b0f5210f00236b0f5210f00a10f0023fd1ebb0fd1ec10f0023b010b1f0023,0x6b0c510b210f00273b6b910f002abb1027fd149b010fd140236b0f4e10b2bbc8b7bb10236f184bb10b12794fd1ed10236b0fbcb7bb1f2ab5]
def rd8_14:=mD WD WP 397 88 [0x102cb369da4be102cb3694fd1ee102a102cb7b0fd1efc810236afd138b7102369fd1f04f4ec81023694c8102369da4bec810236941f4202369f1841f42023694,0xfd14a102369f184fd14a10236941d30b1b210b1279da4becc0b123694b7bef03b7b71cdb7be10b127b6fd1f110236b0be10f31b2fd1f21f2a08102369fd1f34f,0xbc1f2a023694beb71fd1f4b2fd1f51b5c5ccb5d30f132369da4f331d30236941d302739da41d302f8d3694d30f132af4fd30b21f8eb7f411b51d30273b6b91d3,0x2af33102739da4f331027394b9f33102abe10273da41027f8d9b0cc0f2023694cccd0b2cc02fc38becc0273b0beb9cc02acc027ab9cc028f030f20236af03cd,0xb2f0302fc38bef030273b0beb9f0302af03027ab9f03028be10f20278beb910f202b010f2027b0b910f202a]
def rd8_15:=mD WD WP 63 107 [0xbe1cd027394beb91cd02b0fd1421cd0236b61cd0273b6b91cd02a1fd1430236b0fd1f61b51fd1f7b5fd1f81b5102fd1f98fd1fa1028]
def rd8:=((((rd8_0++rd8_1)++(rd8_2++rd8_3))++((rd8_4++rd8_5)++(rd8_6++rd8_7)))++(((rd8_8++rd8_9)++(rd8_10++rd8_11))++((rd8_12++rd8_13)++(rd8_14++rd8_15))))
def rx8:=t16 rd8
def rd9_0:=mD WD WP 328 85 [0x102f263694f1c1028c00c7b2c0150b2c0158b4c010b2b4c018c01bd0b2bcc01b2c010b18c010273b6b9c0102adb0c7236b015b710c72c3ab810c72ab4b71bdb5,0xbc1b510f028f5510b210c7b1b2c510c7810c7273b6b910c72a102f4336b010f1b2810236f824c402d13694c415028c4158c4b410b2c4b418c41bd0b2c4bc1b2c,0x410b18c410273b6b9c4102a102f3536b01f22028d515b5d5102c3ab8d5102ab4b7d51bdb2bcd51b2d510b18c5d5108d510273b6b9d5102a10f2e236b0f1510b2,0xd902d18d915028b4d91b2d91bdb2bcd91b2d910b18d910273b6b9d9102a1502d136b0b41b51bf02a1bfb2]
def rd9_1:=mD WD WP 328 95 [0xf051023694f051b21bd02d1b2bc1b510b1b2102d173b6b9102d1a10f34236b01f210b210236f3d4db15023694dbb41b2db1bdb2dbbc1b2db10b18db10273b6b9,0xdb102a10f53236b0f4610b2d615b5b4d61b2d61bdb2bcd61b2d610b18d610273b6b9d6102a10f61236b0f3610b2102fc58f441028d715b5b4d71b210f648f5c1,0xb2102fd1fb8f651028f0d15b5f0d102c3ab8f0d102ab4b71502369f2d4102c38b81028b4b71bdb5bc1b5bb10236b610b12369b0c510b2be10236b6102739b0b,0x91028f0b15023694f0bb41b2f0b1bdb2f0bbc1b2f0b10b18f0b10273b6f0bb9102af23150236b0150b38b7b7ba150b5]
def rd9_2:=mD WD WP 359 87 [0xba5023694bab5f1115b7b8b7b8158b810b2b415b5b4150ab410281d25b5c21b51502369d841b5c615023694c61b21502c381508152b215bd028bc15b21502369,0xcf4bb15023694150b18150b1ac515028c5150a1502369da4be15023694150273b6b91502af51150236b0b810c3ab4102b2b41b21bd0b5bc1b5102c3369cf4bb1,0x2c3369410b1b2be10b2102f698102369f744f28102c33694f28102a102c373b0b9102c3af51102c336b01502a102c38b8102f128b8102369f274b7f52102369,0x4b8b4b7b8b410ab8b4128b81bd0b2b8bc1b2b8102369cf4bbb81023694b810b18b810b1ab8c5108beb81028]
def rd9_3:=mD WD WP 411 46 [0xb81027394b9b8102af51b810236b0f8bb4b5b41f29b2f47b41b2b4f45b5f66b4b5b410f638b41023ddb6b410f0423b0b4102369f0e4b7f1ab41023694f1ab5b4,0x1bdb5b4bc1b2b4102369cf4bbb41023694b410b18c5b4108b4102369da4beb41023694b410273b6b9b4102af51b410236b0102f78af061028102369f5d41bd02,0x369cf4bb1bd0236941bd02369da4be1bd023694102f90a1ce028102369f324bc102369cf4bbbc1023694bc102369da4bebc1023694bc1027b6de02369cf4de02,0x3694d402369cf4d4023694bb10236cf410b12369b0c510b210d0b210d023694102369cff744f1a102369cf4f08b7f081023694102739cf4b91028102f9136af9,0x21028c6bb1023694bb102f73ab7f52bb1028bb10f008b7]
def rd9_4:=mD WD WP 245 85 [0xfd1fcbb1023694bb102fd149abb10b12abbc5108bb10273b6bbb9102a02f1d36b0f3702b2102cbb2c81028102369f18410b12369da4be10b12369410b127b610,0xf31236a1f2a0b2102369f8f4bec510236941d302369da41d3023694f33102369da4f331023694be10236da4102739b0b91028102f8d36abecc023694b7bef03b,0x7b7be10f20b5b7be1cd0b2b7be102fc38be10273b6beb9102a10fc2236b01f8a0b2102fd1fd810fd14828]
def rd9:=((rd9_0++rd9_1)++(rd9_2++(rd9_3++rd9_4)))
def rx9:=t16 rd9
def rd10:=mD WD WP 131 46 [0xc0102369410c7b2c410b2d5b7d9b7102d18db1028d6b7d7b7f0db7102369f2d4f0b102369415b5102c38b81028b4b71bdb5bc1b5102369cf4bb102369410b1b2,0xc510b2102369da4be102369410273b0b91028f5110236a]
def rx10:=t16 rd10
def rd11:=mD WD WP 7 7 [16922260]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 12:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 2 rB s0B s0L (zS 4 rB s1B s1L (zS 18 rB s2B s2L (zS 16 rB s0B s0L (zS 2 rB s3B s3L (zS 10 rB s2B s2L (zS 16 rB s7B s7L (zS 21 rB s5B s5L (zS 9 rB s8B s8L (zS 33 rB s9B s9L (zS 4 rB s10B s10L (zS 16 rB s4B s4L (zS 10 rB s3B s3L (zS 0 rB s11B s11L (zE 1 2 rB s13B s13L (zS 16 rB s18B s18L (zS 8 rB s22B s22L (zS 4 rB s5B s5L (zS 48 rB s4B s4L (zS 1 rB s23B s23L (zS 49 rB s15B s15L (zS 0 rB s16B s16L (zE 0 2 rB s24B s24L (zE 0 1 rB s25B s25L (zS 20 rB s12B s12L (zS 0 rB s29B s29L (zS 41 rB s3B s3L (zS 0 rB s30B s30L (zS 8 rB s20B s20L (zS 5 rB s1B s1L (zS 8 rB s4B s4L (zE 2 5 rB s32B s32L (zS 8 rB s1B s1L (zS 0 rB s7B s7L (zN))))))))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 371 268435455 36 28 268435456 (oL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) [8,64,128,2048,4096,8192,16384,32768,524288,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,4294967296,17179869184,34359738368,68719476736,1099511627776,4398046511104,8796093022208,17592186044416,35184372088832,281474976710656,0x4000000000000,0x8000000000000,4503599627370496,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000] [1,2,4,16,32,256,512,1024,65536,131072,262144,1048576,2097152,1073741824,2147483648,8589934592,137438953472,274877906944,549755813888,2199023255552,70368744177664,0x800000000000,562949953421312,9007199254740992,0x40000000000000,0x80000000000000,0x4000000000000000,0x8000000000000000] rC1 rK1
  have l3:=lSF2 rd3 0 [] (dH rP 4 5 [87475]) c (LN0 true rT 2)
  have n3:2=rd3.length:=by decide +kernel
  have l4:=lSF2 rd4 2 rx3 (dH rP 16 28 [0x611dcf49b35b3f5159f515f491e1]) c l3 n3
  have n4:10=rd4.length:=by decide +kernel
  have l5:=lSF2 rd5 10 rx4 (dH rP 229 69 [0x15e0b616e1556e1b611261e0661161166101e0f496f171f49121b661e2661161151511b611b621e0b611b6e11b61e7b61b6b611b6e13691635665966f5165516,0x16116619f52b3b39b1f537339f61f51fa416f53319b3f4a9b33175116f6255f521b3fd00df6211f001f00cb411cbcb19441141e0212cb211cbcb141e041e2414,0xe01ec4e0f854f851ed4f85f854114411441e3441e5611d31e1f371e1f3311611f3311]) c l4 n4
  have n5:45=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 45 rx5 (dH rP 650 25 [0x11f00b61e1b1e011b1b116b6651e13b61b616f496f49b6151f49656056e5b75511616616e250f0956b3665b65665b656e3355363616655c56c5616e31b666b66,0xe0f00f0066f5166b666366f516e155316e1556e156f51566566566566566565e0f0966c56616e15f09f0956e25566556e056b66621e166f19661e2c51e261e6f,0x191e261e66e11e361e1661e201e101e10f3f221101f531e2662101121101e56611f85110f531e001e1f611e3dcdc5511dce555dc9dcb3dce113c7c7b301e2001,0xe00e11e0b11e28812b1d911b1b11e0f22116525665256e22655f5416e55316b66e1136e626b66e3553636166556e1336e226b666112b766fd01d661e221161e8,0xfd01d1e261e66e11e361e0556516616626e2116b366f0011f0011f001e2d91f001c511f00f2b1e0f2bf2b1f20b711b7b7c51f20b0b0f206c5261490b0f061f22,0x1e0c5c51e0f061e0b01e2c513131e0b0b01f06f2211f06f22b0f22f22f06c5e01e13c5311f22b0e036f4a13df5f4af4a65dc56e4f09551616166166166556b36,0xe0b661616f4a3115f001e24f0011f001f00141144121ea21f3f64261e221e12121144156f091f096f171156515151e6f621e5f62f20116b6556e355161616616,0x616e0b3664411432243239f37]) c l5 n5
  have l6_1:=lSF2 rd6_1 45 rx5 (dH rP 423 7 [0x36f3313f375f33b366f37316e0f3335116556536b66e4336e05516616e4b3661f00f0011b75f021f6342b66224425544242422442b6622b7c722325112c72c72,0x2c7c711b66f5b1221e021f5b141b61e121e0f63114e11b6f55b61b6b6b34b71144f55b71144b64f19b612211b66b6b6f19b6b61e021212f19141b61e121e1214,0x1124412b7f20b74b7114144b642b61b6b653b6e06b65e03b6e03b663b63b663b6b63b6b666b6e133b6e111b743e021b653b6bfb61e06fd1816263fd18116b621,0xb65f63f00b6bfb66f71b653b653b6f716e1f866e1b66f00f00b6b6f87b6b66e23b63b6e13366f86b6f87b6e533b6e16b666b6b63fd0264c7b7b61b7c7b3c7b71,0x1c7c722c7b72b7524f63242e144bff221e144343114e313c7c7b3331e0311dff6313f641e14dff0014e0f6344f644e23b7f64f631e0f631f631f001e0c711c7c,119307377]) c l5 n5
  have l6_2:=lSF2 rd6_2 45 rx5 (dH rP 614 95 [0x1e03b6e06b6e522663b63b61b6b633b661b6b61b6e722b3b34b6b66b6b6f19b6e02b6e1f19f061141e3c7c73131e0c7c7191f3766f3365dc56e4f09551616166,0x166166556b36631365f376916f335dc56e4f09551616166166166556b3663691f726335665a6f096e1551616166f09f09166166f096f096f736e0b393359fd00,0xd5939f749551169e1f726b1f88f65f66f751551e09fa5fd00d6f7396fd00dfbc9b31e141b34e01e94e21e341141e241e0441e044163151530525113511b71e03,0x2234e331e051136114112121b72b663e0434223e11443314414e0243b66556e355161616616616e0b36651961145e04545e06541455455455445451e14e01e04,0x121b72f641b01e0d91e1b011b01f22b014f001f00f004b7f00cbf76f00f0041f761e34e014141e041411441343e2cb3cb553e11cbcb551cbf76cb1cbe02cb346,0x556e355161616616616e0b36655f1a5115bb5e0f1a52f1a59f673bbf67535b7f1a5e1aa55f1a5115f6752f1a515f67535b7f1a5e3a5f1a1152f1a51e701ef306,0x61e301e6f3f1e201ef3060061e301e74101e1fd02a1e2011b1141e001e061bb1fd02a1eb21e221ef3062261e301e0]) c l5 n5
  have l6_3:=lSF2 rd6_3 45 rx5 (dH rP 721 26 [0x1e5001e10e11ef600e11ed4b744f684e01f681e241144121e041e32114114121e141e064464141e441e741241e0011061bb11261e141b041101ef20f85414411,0x61e5011601ef004424201e101e721ef302e11e301ea01ef3060061e301e801e860061e10e11e101e801ef300e11e301e0212e1cb2fd02b2212121e02fd02b14,0x1cb1e0f681e0fd02c21241e0214414411b4b4124e1f1b441fd02f14f1b1e141e24e01141fd02b1ec41f1b64462141e041e021141e0441011400122110e02201e,0x216601121121e022110122066002e101e2001efb0b5b51e0fd1941e0f891e3f851e14f854f851e3b5b51e8f771ef204b04b01e4061e401e901e042241e20101,0xe14011010fd194bbf4b1bb1fd02a001e101014e0f854f851e5fd02a1fd02a1010f89fd197fd19801010010f7701e04f85f854601e14411d3bbfd1971bb1fbdf1,0x711fd19b1e0fbe1fd02afd02ab1fbff4bfd1981f7811f611190b04b74b71144242214e0c7c74e0b642b64bb31341e122114e23b11e4b1b11e0b1e11e301e2001,0xe00e11e301e1221e00110e013131341e122114e23b11e42b11e0b1e11bf131ef6002021e521e401e74141612161e541fd02c141ec4e02461141e741eb4141610,0x1b01144f62b9114e3f79f791b01e0c51e1b0b01143f061f06f0714f761e13131e0f07f0712b713df53132f79231e1c51195cb54595e0cb545e025f1a545e2452,0x19df361e032233dfdf3dfdf339]) c l5 n5
  have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3))
  have n6:252=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 252 rx6 (dH rP 1985 117 [0x22b22b211b72b72b7255b7232112e2c755112e0c72e0722c7b722a2b1a2a22b72e042f00f00b72b6e1f4921f491ab15b75b7b0b0b7b75511ab0b011c5b0b01f0,0xfd035f001b0e060b0622b0b02e0442244b6e1224ab2b2445001151154e0604614145544554e1114e1b3b3442e0b3b32b3b3466b34b3466225021e166b3b3114,0x5b1b1f51b1b11e3431e24f51b11e86b1b161e3b11e1b1b116b6623a1366f523a3c3153b0b0130c53b0f52b62bfb63b69b63b622f532e166a6f196af262af261e,0x1aab622aa6b6f616fa4b63b6366f4a3322f4943413f535a3f61f4a2e24b36a3091e06b063b04f536601e0f221e1d961e1b081e0d911611f611161e26e21fa46e,0x6e4b7b20a1616616e6f000d1066b3b366f626e2f5263606e0f626e006e2f0963f4a66056e5f0955161616e01661616e150f0956b36e0b66e1b66e236636366,0x36e033d06fd0356636e4f376652335c3c32535c33b03355c5c56b0b0663e1b06b05335b055c5b0b03b0e16f373622b032b2b6aa66b66f33b666366f5b6e33636,0xe0336e3f55663e022c33c322c3c8c33c355aa3f333c855c3c8c36f553622c8366232e2ca2e1ca66a2326e236116d96e2b0b06e0d96e2f336e2fd03c006e5f5b6,0xef40d166fd0356e8f00d1d1f006ecfc06ea56656f3756656e0fc056e05665665e26f55566566566566566565e0f0966cd6616e15f09f0956e25566556e056166,0x16d016616161b31b31e26f1916616161b31b3161e0b46e2b3b361b4b416e0f2fb3b36e016611b361e9f3ff2f1ea21e2f711eaf861e602f3f21e3f871e4b08113,0x31e1d9b0114f511b1101e5b11e0d91e22b1d91e2b1e1150050b15e26b150656b15b165b15e0f0ec3f62c3fc055c30c3601b161600650f0e56b15b13565b15e26,0x6b16b155b1655b1b165b122b22b211dc99dcdcb3b3dc1771a2b21221b4ab42dcdcb3b3a266dc1dc1dce01dc2dcdcf641dcdcd1dcdc9dce0b3b3dc13dc12dce2f,0x72dcdc1b1b1a121dc1dc1dc11dc1e32121dc17dc71dc1dc1171e07dc27dcdcf72998dc1271dc22177dc1719dc1b3e62b32dc27b32b32b3b122b32b3dcb3dcb3a,0xb37b32b32b3dcb3dcb32c0b32b32dc99dc2e1dc9dc912b2b2232a2e08f642211921911b122a2e03322b1228f72225511a22b122fd0412e0b155992b32b1e0b2a,0xb2ab211dc99dcdcb3b3dc1371aab21ab21b4ab4adcdcb3b3aa5052122312e202bf02151521121125116206699612712026026220031e43101e2411d911221e20,0x41d910101e20e01e8421e2481e141101e501160061e10011015e022852e0062262fd04122002551102206206226206524502e062063242006626626286fd0412,0x660606e00606626200220660106160060e1620e06620e06324266062660606006005e20050e0305005005e22525205025205025e10010010e150050e02255005,0x50e05052525605065e2605065e160106100b0550e06006500500b06606255065650e05e3006501e7401e041e241101e501160061e10e01505055c35b15560506,0x5605065e100550060106160065005650e05650e05e26606055065500650b2b2aab1b7b7c733c77f4bf4b7377b7b2b2b7b2b2b73d1c7c7b2fd042f73f7413f737,0x1ab135500551160066a989060177115510011550e060a60e1b30b30b3b300b33f748b3ab1366ca0b3b36996377b7b30cab33066131301151165960b3b301771e,0x66b3b300f88001e9f881101ee01ec01e260061e301e050505605065e2605065e1601061005500600650050086606055065650e05e3006502b133b1b13b1b138,0x8b78355177f3bb733b1b1f65b1b1b7b11e2418b11e281e0d91e08f65b11d9118fd0441e0b111b1b111b11202e006626260121aa12122a1102623a]) c l6 n6
  have l7_1:=lSF2 rd7_1 252 rx6 (dH rP 2124 115 [0xb2266f662ac3311f540550f54f660b72e0b7f26b7b72e0b7b766b76fd01d6b711b7e1623536b72bfb26f752f733513c7c3b73f75c72f7432b3cab71e2f66d916,0x1e3f221e1d9611f75811d9161e26e212b263a6e1fa5626e126e126e0f546f546e6fbc66525c3c35252e1c32c35502f54fa5552c82c826fbc2622c8c8f763ab73,0x6e1b66e036b76e353656636e036f6756566b66e1526365536e35365636366f686636626b66e33636636e03366336e3fc16622c3322c8c3c3355b7b76c8c8663e,0x1f676f685335e03c833c3c8c36fc13622c836262662322ca2e0ca366b7263363e1262366f7665656f4c6f3262500f546556e6fa5d96e336116d96e0f67f6866d,0x96e0fd03c6006e356e1fbc56656656656655655656fc156656656656656655f0956566f7a6616e15f09f0956e25566556e0561e2b31b3121019191e2b31b3121,0x219191e10b32b300b39b301b30109921271190116e1216161b31b311611616fd01d16616161b31b311b41616e2b3b361b4b416e0f42b3b36e016611b361e2bd1,0xe721e301ef10f3ff421e7f3f1e201e602021e301e3b0141e0d91410101e0f881e0fd04afd04b1e2d9101e0d91e220d91e20e11525255242e0455021612131622,0x624652451142992b324e0051b1b0411913b1366b043b12b15e0113b0342b11e02003a36e2101016160063e2a6060e233221019100101010e0b3005252e109902,0xe0552101210120205bf2552502020bf2112b3001131e031e231e031e00131e631e4221e0f21e11ef1081efc081e102f2121e521e4f211e0552e1112e2c723551,0x12e0c72e1c7b71214b1552e005511405520202e1006e02166126e04146e0b3b366f896655100511551421e02142411442426f892622445225e061b1121612252,0x5026b1265a25e02b12e0b111a2f8922992b32b1e06e10066366066af896e6f09636466556e155161616616616e0b3661e04131e231b1101e1411411b11e2221e,0xb1e011b115e11515001e02331aa21100110e239390e013310e2302200f00af00f005f005b7f00e111b0b0f00afd035f00f0066b3b3f00e0f2bf77f00f00535c,0x3b1535c73f2b3e0f2b33553e11a3f2bf2b551f2bf77f2b1f523f3703030f2be03f2b263f2b63e1f2b312fd04d7142ab7ab7c84e1b7e1b07712120b3b32021109,0x90177122b0b012f8a31425b75b7c344b0b0b7e1b033151505116b0b066a939b060177155b0b011b0b022b0b05225e0c536c5b0fd197c5c56716c53133657751f,0xd04f1b711b0b0b7b7c5511b0b0ab0e022b0b0b7b71414e0b7b744b7b7ab0af20fd1971c51f2001e1b0f20f20009f209a00f20fd19801f20f2012b02213e06313,0x61881b0b0263886c7363c76c7fd04438b088330b1606b0b063883b0d9d9b06b0b063883b081331131b0b01e0881e5fd044181e031e26b0b061e1b01d9161b01e,0x2b01e23e01c5d91b0b016b01261e2381fd044313131681b06181e08b0d9116b0e1618816d9b06188118b0618f06b7fd0502b7a11d0c5b0563fd199f06b752b75,0xb7b22b7b701c5c5663f063535c5633576675775b0b0fbdb0b02c79566c7e0f0205c722c75b2b00225663553533676675775bfc7bfbf006bfb06b0b052885c725,0x2c75c7c328b0668b088556fd199b0fd051b0161f520056506b0b06588561b0fbdb016c5f52b0f375b05b0b06b0b06588533b02b0b033b086e13e06c5d96b0b06,0x6b062668636386fd044363636686b06683638b0d96b06b0e1638836d9b06388368b0638f06fd0506652f0625fd050b22f06f06d0b0fd0356c56e13f063535663,0x3576675775b0b0fd19bb0b05bf2e0a5b26635535bf33b0627a626b0775775bfabfbfb096bfb06b0b05285c325685b065655655685b06585e086b0fd19bb06c5b,0xf37556b06b0b0658853e066b0625586565b0e05535e0358b06581ef0001ef00b01101ea01e40e11e301e501019191b31b31e231319191b31b31e109900b3b30,0x177100b3b30919011b301ecb01101ef1001ea01e40e11e301e0522501001005050e350055205025e2205025e10030e02255005050e05e30e050]) c l6 n6
  have l7_2:=lSF2 rd7_2 252 rx6 (dH rP 1383 100 [0x13131181f65113131381b03181e08e01e0313b0b0d91e0b1b02b0b0b11881b01d91b11b0e01e2b1d9b0b1188118b0b1181e2f221f2211b01e1f22f771e0f22fb,0xd1e631311f221fd0511e20f22b001e2b0b012212241f3cb110121615ab1b1f560066b1b152a5b1b125a5b1e033b1e0f0e5561b113161a0053506b1b165abb51b,0x11b11a5b05b0b1b199b1b3b1e122a2b1a2df33df2e1377822a2b22e0ad1d1b42fbe2e0fbf2fbe66dc6e3d122a6861a6e01661f09f0966b3b366f786612fbf71a,0xb125a5ac3b0b0af0355116b0b066a989b06b117711551b0b01155b0e06f78b0622b0b01e9b011b11ef10b11eeb11e26b1b161e3b11e1dc2e0dc1b16691585196,0xb1b3b3b11731dcdcb1f56b0b066b1b152f725b1256b15b165e26b15b165b15e0f0e6b11b161b0f7855b0b06b1b165abb5b1b1866b16255b16565b1e05e3b1b16,0x5b122a224b26b66f26a61f79f8aa3c315ab035130f796fbe3313662f8bf8a2234fbf3113df5f8b6e0f79566056a6e5f09f78663f2c6f8b8665a56e4f09551616,0x16616616e0b3661ecb011b11ef10b11eeb11e26b1b161e3b11e1331e0d9fd0561e231e26fd057d961e381411fd057fd0571f00f0001f0055a66b3b3f00e04554,0xb0f004f7bf00f003e050e056350e05c3c3643664363e15354553434553e11445514f7b414e02432e1001e0221012afd05869962b3b321b4211214662242fd058,0x221e12f3f1e1221e021e0f3f1e02fd058141b11e121e321f3f1124201e421121e1214414f20411a11099004401f20411414e1a1144242213e0411311d9110430,0x1331341314341e122114e23f221e80f22f0601e2f2211f06114f7b1e13131e0f14f1412e055aa2211665566b3b3442e011aa4151e269954b3b341b44166b3b34,0x45522aab14b156a554996e34451553b1f8c133f8c10313b1fd03c3bb433fd03cfd03c0b86d13d1fa6b956b8b8151a3f03f033bb3f03fa63f05b9a3f01f013f01,0x6f1711fa716f17311031b93bb31fa733b903ab93c0b86b2b43d1b4fc2255115bb522515e03fc2433f093f095f175f17f093d33d36363e05513131d3d33fa6433,0xf091d3d31d3d33fa7f095f0903050d32636d3d33636d366315b02553bb25fc20fa81315313bb31fa85e035f06fd05e5e4252525e4115fa85225525225fd05e55,0x225e01e23fc3b1bb55225515e0351fc47112551ef00fc3f201fc41f2041e1211901fd1a911f2001e092725756bf11b13b0fd1aa31b125fc51131e8221fd1aa13,0x31e1f101e3f10f101fc51331f1011301e381e3bbbb181e3fc521e081e1bb1811817171fd1ac1e171e9317fd1ad1e3fd1acb97b971b9b971b7b7b3b3b7b733b9b,0x9f05b973b9ca0f1710158bb5e011bbfd1acbbbb50050f17f178bb8bb8811fa7fa8500533bbbb8bbe08bb310f171f1701b125]) c l6 n6
  have l7_3:=lSF2 rd7_3 252 rx6 (dH rP 1489 102 [0x5e1bb5e1bb5e1b1252525e011fc253552255bb5e125150f17e0001515b17575e131575e0115511557bf75fd060fd06075b3bfb3f05b1bfb9bfbf73e0bfb3f05f,0x563639136e333663360636e63365356e6355161616616616e0b3661e03131e231313101e131e62b11e0b1e116b66e34a46a6146e0166166b3b366da663e0554,0x4aa55116446649a946b11f0341155144114e06da464e1b34b34b3b3442e066aa22b3b369963f0143b322b3662e1a4b142b2224e033442243bc43a224e422ab24,0x2244334c822c83bcbc342244334c822a3ab434232e232424fd1af22fc63e32c82e043fd1af44b644b6b63e14b6c93e251134432243b62b62232242fc642b633b,0x63e126e0da636af896e0cd6e006e2f09636466556e155161616616616e0b366b2b2aab1aafd1b133fd1b27f4bf4b7337b4b2aab2b2ab2b2ad1d1b4b4fd1b3b2b,0x2fd064fd1b4f8d36fd1b13f2d996b623b663b6fd1b23196a16e0a6f8e66fd1b3323136e0f6923fd1b43513f8ec35f6922f8d32b3ca6773737b17b2ab2aa33a7e,0x337e1373e27373773737b233b27e237e137c6373737e16e036b66e4336e03616616e3b3b366f8f6652253e0434223b6c8ab6b633b63a373e1a3c315151551ac8,0x11451163c8669961331c3c8c36f8f3622c83b62b62b32b32b3b32362262e042e2b633b63a3c63e1a2cab32b36b322b322b3b36996323266b2b22b06f2d314f8e,0x3f33f676b06b63b6c911636cd13226f5336c7f683e043df3b63c9b63e1b03b00366c9c9036063c963e1c9e03aa21f6322a1120a2b72e0c72b72e2b72a2c51210,0x9922b3b3212b41a2bf1e03f61f751b01af00f00b2b2f001b05fc74c32c3c343f8b3531b05fc720360646f69f8f36f4af5536c7fc13e0b63c9b6b63c9b63e1226,0x63e11c9c933f523f37036e01c9c91c9c963a663c963e1c92c932211f152f1542b6e1b72b7af02b7f02c7f154fa9b7345b7f02df24f024fa92b66224424e1242e,0x142fd1bb2e0332e142e0554244242424fd1bb2e1442b6622b7322322b7b72c72e1c72fc82e032e3b6df2b6b623322b6c927232522b72f02df2df2df2c7fc82e1,0xdfdf17b732324f4b7733272422f232a2e142241142e042e1fd1bd11f262b72e2422fd1bdb644b64e0b74b72211f15b744fd1be4e174b744f194e0b711f15b744,0x3faa22fd06a121b72e2b6b6f15b6fd06ab6f1522ae0b7e1f90f914334b744fd1c1441b6c91b64b71144f90b744114e3b64b64f19442e2b6b622b3b3f91b72e2b,0x6b64b6f19b642211f26b7442e342f19b644b64274b74b72242e1142fd1c32e4422fd04d4e477b7fd04db742b724e0122422f8a43b644fd1c544b671b6c93133b,0x63773fd04fb742b724411414e12244b624f3db62e142e342b633b637732242e1b332b623b1f02c7c74c72e0b6fd1c6f76c72244f2d44b644b6e24432b6fd1c62,0x93c9fd1c7a932294b1b6aa4df99b649a94b6da4b6b643da439449b6e14e0224b64244b6b64b6f19b644b799b644b6fd1c9b744]) c l6 n6
  have l7_4:=lSF2 rd7_4 252 rx6 (dH rP 1114 122 [0xb13c9373e1f7c33fd1c6fd1c7fd1c963b6e0bf22c73223b633b67b6b673773bfc744b6b6c7c7abf23223b6b64223b622b67b6b673e1a3fd1ca93934399b699b6,0xc7b6b63e49e23949e2b69c79a9349df9e2c79b6939a9b699b64b6b643df43b6a9b6a9b69b693b6c7b63223422dfb6e022b674b62b64773773dfb74b749b6b644,0xbfbfa3b66b6bfb63fd1cab6dfb6e43b63663b633b6e037b6b74a7373b63b63fc9b633b6b66b63b6fca3e14b64c9b64424df4f8eb144b644b63fc943fcaf67c74,0xe8b63b62b63b62b636b63fd1cdb63b62b62b63b62b63b6e43b6366b63b63e0b63b6b6fcbb6b63b6b633b6b74b63f92b633b68c7b63b6c9b6c93b64f04b6b6c9b,0x62b6b6c9b63fd1cdfcb33c7f684c7df4b6c7c9c7c9b63c7f92343df3b63c9e0b63e1b64c94c9b63df43b6c9c9b63c9fcc7342b43e1f9333f033fc9373f93f013,0x734b71127274e0774774f26b724e0f26b7b6b64b6f19b64e0b81fcdfd1d322aab74b2f26121f15f26f26b623b663b62fd1d4fd1c9bfb66fd1d56263fd1d6b63b,0x66b6fceb7b6fcf626622a3fd1cdf49434c3f903fd1d5fce22a24caf9122b22b2f152f15b22f262f00f00d12b6e1fd1d92b623b663b6fd1d42fd1c9bfb6b66b63,0xb6fd1da6b633b63b6fd1dbfd1c662fd1dcb6fd1dd6e23b63b6b63b6e03366fd1deb6fd1dfb6b63b6e033b6e3fd1e0b6e0fd1e1fd1e2b6e26e2b6b6336632b6b6,0x22c33c3f90fd04fb6f23f23b6b63e1fcab6fcb3e1c33fd1d922f90f23f233fd1da3f2333f23f23fd1ddb6fd1e03b622f233b62b62b6b62322ca2caf912b633b6,0x3e1ca2e1f9132b6b62e0422ab7242e9b72e2f152b633b62b6b6237732e1f152e2b724fd026fd02642e1b8cfcfb82e1c72b72e2b72cf2fd1e321fd1e3b7c724fd,0x6f4c7b7432e0142e144b6e122ae0c7b7b7c7c722c7b7fccfd1d3b7fd1e4fd1e52e112f152b72e2b72b72e2b72b72b72e0b7f15f6322f15c7b7b7c7c722c7b7f,0x15f63b7f1522b7e2c722b7e2c72b72e2b72cf2c7fd1e622fd1e7b7e32c72e011fd1e4b7fd1e6b7c744b7c711c7c7b7c7b7b6c9b7b622c7b7b6b62b722b3b3fd1,0xe52fd1e742b6b62e142e042b2424e12e14cf4b842e84fd026f6342e1f63f15f63b82efb0fd1e82e14fd0264fd0262e1554242fd1e8442e042e042e042e144322,0xb6293c9fd1d4229942b6b624b6e14293c93e0bfe0b74232b64f0242bfb634323b6e433b67b6b67377344fd1e944f024bfa224b217337334244fd1e93314c9144,0x24df1e2b644b61c641fd1d5f7514414e521cfbe1b832b2b2aab1b7b7c733c77f4bf4b73773b23b7b2b2b733c7c7b2fd071fd1eafd1eb13c7bffd1ea3c7]) c l6 n6
  have l7_5:=lSF2 rd7_5 252 rx6 (dH rP 1647 17 [0xb3bffd1eb2e011f152b7b7227724b6e1b7233b7b633b7fd1ecb7b623e123b743413f9273fd1ec322324a731dff15432fd1ed4a4e0dfb6b6f00f00b2b2422f15b,0x6e1fd1ee4e0fd1ef443b23b6fd1c6b2393c9fd1dca39a4b294b1b6aa342299b649894b6c94b6b643c6439229b6e1f434e0b13c9373e0b733b7fd1eefd1f0fd1f,0x1224c3b1b644834b6c944b644b63c643fd1ddc3fd1ed4fd1ef44c72fa92fd1bb4e33f8b3443342b644b63fd1f14344f15b711f15b7f15f00f00b6e3b7b7b6e1b,0x7c7fd1f2b7b7fa9fd1bbfc8f69daf8fb64f048833b6c9b64c94c9b633f93433fcefd1e033c7fc1b6c7fd1f2c9c7c9b6c9b6c7c9c7c9b63c7fd1ec3b63c9e0b6b,0x63c9e0b63e1b6b6c9b6f19b6b6c9b63b6c9c9b63c92e0b62242e2b62422b6b62b633b6427b62b6223773292b62b642e0b6b699b6b6b7b6fd1e1b7b6b64b64b6f,0x19442e211b6b6fcfb7b6e3b7b6b7b6f19b7b724212421253dfb7fd1f143b6c7b63ab64b6e43b63b66b6e03b62b62b63b62b63b6e43b63b66b63b63b63b6b6c9b,0x6b63b622663b63b6b63b6e033b66b7b6e8c9b6e04b7b6e22266b6b633b66b6b622b3b34b6e04b6b66f19b6b6b72b6e2f19b6e2f19b647b6e0b7b6e322b3b3b6b,0x64b6b66b6b62243b144b644b6b63e14b6c93e3b7224e03434e1b6c93b62243b62b62b6b6232242b142b633b63e12e24b6b625b72e04211212e2c72e1b62c7b62,0xb6c92233b63272e0c7b713313181c9414f041b6c912b61e188131841df1b61c9c7c91e24311b6388c9b61331b644b6184118c9b618f06b7b74b74b6e1b71f062,0xb723b73232b7b633b67b6b673773b7c7fabb7b78822c78b6c7fabc7b6c94c922fc84b6c7c7b63c783b6288c9b6282282b6288c9b632323e0b6b6c9b62b6b68b6,0x3b62c94c9b6332423b68c9b638b6b622b72e0b6e12e1b72e3b633b6b727b62b622377321b72beafd1b1669f2d9a6916fd1b26e0a6f94fd1b366dc6e3d1b2aa6a,0x61a6e01661f09f0966b3b366fd1f86613fd1b471ab135a5ac3c8aaf0355116c8c866a9a9f946b113711551ac81155c3c8c36fd1f8a6c8ac8c8b3f34b3f34b3b3,0xc8ab33f8dc6b3ab136a6acaaf01caab3b36996337c0b3acab3f05a66a3fd1af44a355116436639a936b11331e0432243b32b3223a2fc6a32ab3b369962323366,0xf94fd074916f8e46e235660566a6e7f09fd1f8663f2c66f69f8f64566a566a6e6f096f0955161616616616e0b3663e0b2ab21b4b41e0b199b1c8b3b3c8aab2ab,0x41aa31ab41ab21b4b4ab4e0aab3b3aab62b62c7b6e063b6b692b693ab62b64b6e43b63b6939b6b655b14b156a554a44aa4aa996446e244facfd1b169f2d9a6fd,0x1b269166a6fd1fa6fd1b36dc6e3d1b2aa6a61a6e01661f09f0966b3b366fd1fb66afd1b475a5ac3c8aaf0355116c8c866a9a9fd1fa6b11f03f0311551ac81155,0xc3c8c36fd1fba6c8ac8c8b3f34b3f34b3b3c8aaf8dc66a6acaaf01caab3b36996c0f01f01c0b3acab3f05a663369f2d9a6369166a6fd1fc6336e1a6d166b2aa6,0xa61a6e0ad11661d16a66d166b3b366fd1fd663e05ac35aaf033ac8a551f03f031e06c8c866a9a9fd1fc6b1af031551ac811c3f03f03c8fd1fec8c8af03c3c8c3,0x6fd1fda6c8ab3fd075b3fd075f01f01b3b3c8a3e06aca6aaf013acaa3f01f013b3b36996af01b3acab3caf01af0166366fac3629366595614c7ab1a455b14b15,0x6a554f2d4f2df2d446446e2443f7cb14e0b491331b1316691545196b1b3b3b11f3cf561b1e14466b1e1131b1f32fd200f321f5614e0591b1b16e096166b1b3b1,0xb36e01f5613fd2001]) c l6 n6
  have l7_6:=lSF2 rd7_6 252 rx6 (dH rP 1281 99 [0xd4b4196af956af8e4c96644fd1fafd1fc44a1161164e1d94464464f954fd03ca4e6b1b11b11351b81fd04bfd04b1545b1b16e096166b1b3b1b36651b816af966,0xe2b16b16b16b166b16b166b1b16b1b16b1161b161b16b1da66b16b166b16b14d9d946b1e16fd03caf96a6b1e164d94d96b1b16b1b14bcbe4b84e0b4b1bcbc4e3,0x71b44fad43f7cf95441fad34436959b4e14114411b4b1b4b4bc11b4fd204fae3b46b41344faf4b8be4e055b84e055b4b12b8455b444f97f03e0131f0311f03fd,0x204c3151faff7c4e0511f97f01f97f036f976f97696944f97f03b3d4b3d4f01f01b32b3f01f01faecab32b34e02b326969449f7c6d496f7c3e055116446649a9,0x46b14f0344f03f03114e3b344b33e04f054469964f0144f01f01af15f15aa11b214166b3b3b2aa99af3cb3b3f3c1b4b41aa1a1a1e29191b31b311a11aa11aa99,0xaf3cb3b3f3c1b4b419191b31b31e2aab3b3a919a11b3b411214a4aa1141514a44a51e066b3b369954b3b341b44144fd20744a41481141e14fd2071e344141e06,0x4461e34114e112e211a99af3cb3b3f3c1b4b41a21221aa11ae1b3b3aa1e1fd208114151e23af96fd2041fd2084ca23ca43faec0a4a455aa114a66455a66b3b3b,0x44e0fd209443fd078b14e0b4914c34855446c364e0c3c355644da41614464465faf4514fd20941a5c35c34e464464c34f0944f69f8fc966a66a66fd0796f436e,0xf446f4466f09fd1fb6f09fd1fdc3e064dae04a6164f444f4464fad4f096a1f44f3cf44616af44f3cf446f09afd208f0966f446f3466f446f096f44f446f09f4,0x433b1653b1b24e0c81ebb11eeda11b11ecb11e26b1b161e3b11e05b15b156b15b1655b155b156b15b1655b155b16b11b1614da55c346b1b165af0e5b1b1a66b1,0x6b155b16565b1e05e3b1b165b143a1e032233c93d93464363e16634e33121a11200212166b3b322a21f151b22a1122f152a29902b3b321b421a233c9663c3c36,0x34cd316164363e16364663434223e11443314414e02437b83754225227b4be1063bf0b44fd20a75a3bfb07511355fd20a4457b47b4510302f983bb7311505f98,0x2af021f020f5c1251f02034f5c51cf15201e1b84e0b4b452440042e04e032b40b7f6a3554f0241f6a6336b00a60063fd20ab0352fa9fc85c3c3252520e2c50c5,0x1010e15f98f5c5010c5010c50e150f6a50200fd20e3fd20e565e060e0b0e05b0b05b005e22fd1bb5c3252b05b0252b05b025e104c540c504405fd20e4500b02,0x255b0055b0b005b01e3210101e34fd1c31e7012120e11e52c510e21e1017b4371424f262e2cbcb42fd02b24e11f26b72244]) c l6 n6
  have l7_7:=lSF2 rd7_7 252 rx6 (dH rP 1076 42 [0x554b84e1f1b4e111b4b4124e11f204fd1c514a4a01a144011049a90e41b94110e04c51e00e1949a0e21b94100b521e8b5b51e301e001e7fd1be1e801e5c510e1,0x1e501e401e02e24e02fd07b2441f26b722441afd1c11a41a1101191910101e10c5009a90e31b941911911010e01e20e0b59001e090110019153137f56bf03150,0xb09165bfb1f0200b0b0415b16b042b04b040373427fd200b9071323234a24bf4e0372273e37519657531fc9f954431e0f0bbbe1636bbe06363bbbbfd074bbb00,0xd90bbbb440d903bbbb6bb6bb443223233242234372273e3434334fd20f3e15315536f113e0643fd20f346b14f114464464bb1e04e2bbfd0744e3114b0d93b043,0x1f92f96bbb97b83754b84e0b8b8774455b84e6b4e14b4774477114e3b8fd2111f7d731172b8f992055b4fb0021145f99b81fb07327b41fccb4b4f7d1fd07eb41,0x1c501212b4b4c5121b9b909090b30b3b4f7dcfb8445fd07eb855c5252524e0505fd215f180fd0260fd026020244fd2153370711f9a7b4371427b4101f9a1c611,0x4136b4b4fd217b43673407fd204b9bb1fd21773427fae34b01fd2183b43710c6fafc61445fd218fd20e440b003f93fadf09f09f29e16363fd20ef98f0bc6c631,0xf29f2943f2c43e01f29f291f29f29f2cfd217f2c0b00f29faa6f2963f29f2c6f296f29441e0f0bbb1e4bb1e3bb1e441e1bb16bb6bb14bbe1525211f2cf98f2cb,0xbb005533bbbb6863bbbb43f2c430bb05053bbbb6bb6bb4e111f26b7f26b74b727274e077477424e32fd07b24e01b8fd219fd21a2122fd21b2fb14242e0b72b66,0x3e04223e143e0433b74e02e134fd21d3324b722322b662e13e22323e04b123e04224474473e243fd20f3e1b7224e034e13fd21d3322432e432e24b12e2423e52,0xe0432b66e44a46a6146e0166166b3b366fd21e6613e014b175544aa55116446649a946b11771155144114e06fd21e464e1b34b34b3b344b3322b34b1766aa4ab,0x3b369963773b344b3664411b4b4117455744774b84e4f1b4e12bf96b44f9b75135bff1175133054d44f9bbff05332c6bfb33b94e06644b8b8624e3b94e0554e3,0xf7e4e05e045e005055454e05e445e1454f7e554e05]) c l6 n6
  have l7_8:=lSF2 rd7_8 252 rx6 (dH rP 2032 127 [0x4e254466f05f052bf2724e0774b9224e0cfb41132fd081b4b84551e02a51fd219b41b81fd211b4fcdb4e0b8b4110b401fd211b41b811466b3b3b9b91fd21ba1b,0x8fd1d3b4f7db41e0fd21a2fb12b41ab8b409900b3b30f7db4e0b9b94455b8b844552b825445455b8445e042e045b244044002204b8e044643fd21d346fd21e33,0x4f9bf7e644cd316164464f2c44f09f094e1fa6f2c4f5c44c63144344314414e51212b4e04b44551314551e035b41169960b3b301771b9b912213115351169950,0xb3b301771bfbf4bf44f2544bf441f2514181e141e0644641e144141e14415428245b155644831614464464bb4e1bbf2c114f5c334e33344151575e13115e0756,0x55935560155155115e17bf75b3f1bb3f1be075b32b32bfbf733b3236996022b3447e0b4a27b41132515cfab2252542554cfb4f99b41fd222ab4011b8cfb4fb0b,0x41551103fd1e3a51a0c50d440a115e002050b22520211405050e5202b4051541252254155140fd026fd02600220e011b4b411b9b91e0b4501b82fd2232b41ab4,0x5115b409900b3b3022112255b9b912215e0101401e1050060060609c5936177152521b01a0e04150510e310fd083010b050b950e49b09a01b0b912200212e155,0xfd2222fd22342f00f00cb2e0b7211c51010e060c561afd1e4fd1e61ae000c50e3a9a90e01b9b9100110e1b3e00b30e0b3b32b30b366b32fd1e5fd1e7b3aa2e00,0x990b7b9b9b71c5c510110e499c501c5c51e30010019191e1010191191e30e010e0101901b30b30b3e50e0b30b30b322b32b3b300990b7b9b9b7b3e29b39b32b3,0x29b39b30b30b309095e105c554e0c5524fd1e854c32440e0440044fd083440b05fd215454e12244522505540c5c500c5e105c5c55e32b05b0252525e105450b0,0x54b05e22e05b0b005b05b0051bf4fd1e914fd2074f22f224e0f221e304401f9a41144114414e1b5114e317fd1ea71ab135500551160066a98906017711551001,0x1550e060a60e1b30b30b3b300b37fd1eb8b3ab1366ca0b3b369963773b30cab330667171301131aa3be710a11cf01109900b3b3010cf100b3b30021aa2331031,0x1001122110e239390e01331122100110e4302200b32b32b3b3202b3aa2e0b322b3b322b3b309903e1b322b30e02be1cfa1a315bf51bf00a2b32bfab351b15e03,0x15110115e005659561551051e15050500550e05b30b30b3b305ab3b12bf22b32b3b32b3b32069963223b3b30e173407f1c80714855114b0b048f0e11bb81f6a6,0x3364b9b033061010161600600fd1ecfd208f090e2fa7b9f6a01010100fd217b9101010030e62e06611aa221169964b3b341b441122166b3b3441e221b116161b,0x31b311b111b141216191b31b31e269962b3b3212416b1b3b3b1619611b3b114ab14df44b644b64b6b644bc4b7b2e04b74e0b6e1b24e011fd1edfab1e901c51e0,0xc51c50e11e4c5c51e20101e241b51e10e11e2001fd1eeb455f00f00b0b011b4c5b0b0fd224b0b066b3b34e0f00fd225f00401455b466b3b34b04455b4b44b04e,0x1fd226441fc7fd1ef1fd20941f22f7714f7b1e2b5b51b501e4c5e004401fd218414b511c5c504b54b501f22fd2244fd226101b50b51e3b5b501b53f322a32913,0x293fd1f1c355b0e1636355f578831b0b055b9b01b0fd224b01b0b0f2c0b00b0233b0b06b06b044343e2cb223e1cb3e0cb33b7cbfd225cbcb2e13cbfb23346e4,0x4a4686146e0166166b3b366fd2286e043fb2346fd228450e05345005f9bf7e643664464b044554e1fc2f2c554483144544514fd226414e511fd1f21ec01e5c51,0x1c51c50e11e801e801e401e02e04b72232e042e1553355321533451b1451a15b4b81149944b3b3422b4b41221442e1a11aa221149944b3b341b441122144b3b3,0x441e221419191b31b311a11a41219191b31b31e249922b3b3212414ab3b3a919311b3b41353e04a53e2433554474473e243f075335b7554e034e13fb2332243]) c l6 n6
  have l7_9:=lSF2 rd7_9 252 rx6 (dH rP 1980 82 [0x2e432e24a2e4423e52e04324b24ab14e37447477b7b2b2b74e6174714b175544aa551164466498946b11771155144114e06fd228464e1b34b34b3b344b374c6b,0x34b1766a2e0b3b369963773b322b36645e0054511405e2050550e050e05446640b3b377221eb01e9c51c50e11e801e601e401e501e002121019121b31e221219,0x191b31b3121219191b31b3129922b3b3220b3b3295e105056505e26505e00505e0110505055205505505e3f1a55b75e045115e175f1a55cbf0755335e222f1a5,0x1515b05e3131e25e4b0565956155122b0552525533bf3f1abfbfbb2525e22e15775bf2fd22922bfbfb05e2b15e1fd229115bb5045e1b05e42b055b065b055b06,0x5e1f02911f027bf5b9455b9113bbb90195373255957b77355b7b73b8b43b8beb7b7bb33bb7bbbb7b4b8b8b7b7b8fd22ab8b8fd086fd22bfd086232b732232aa2,0x2b7b7bffd22a5522bf2fd22c225e235e0f1a57553355bffd2295e3f1a5e2b75bff1a5fd22b5f1a5bffd22c5522f1a5b42fd22afd22d5e1b9bb1fd22bfd22d5fd,0x20a5b0b05e4b05b05e2c35e1fd22c115fd22d50f5c552b055b005b055b005e01e0b0b01e4b01e6bb81b01e3d91e2b016b06b01d9b05b05e2b15e1811fd20a55b,0xb5045b0552b055b0655b05e70b055b065e012331c3b125537550511677663939b060133155771133b0322732b7fd223242255b7b72e1b7e121f20c5140110c59,0xa90e41b9c511b01a04c51100110e29b09a0e21b0b91202211c5c510c5009c590e31c5c51e391910101e19119110101e20e0c59021e09011001e230507171bf01,0x13113cf01109900b3b3011cf110e0b3b300211220112020229392001721e0021121121100202002e1001130500121200110151e00e05110e2306006699613310,0xe1b3e00b30e0b32b32b3b32b32b30e02b3b30069962332b8b41e1b4b41100b3b3b9b987b90980584511f5c55b9b7bb8f6a5b9f5c55225e0010101010e3f6a0b7,0xe0fd22db90e1fa8b91150050e31e1c51b511c5180e11e5011c5c51e3c51c51e00e11e2001232b732232e0ab7b75522bf2fd22e225e2fd22e5e0c3f5c50505b0,0x505b05e145b0b05e0b05b05e01152b05b05e2b0b0a0e05b0505e2959595952b05b025e1991991090959b7509b022559b755b0b005b01e2c511c5180e11eb01ef,0x4001e401e05e235e0f1a57553355cbf075e4f1a5e1b75bff1a5f1a5bffd22e5522f1a51e2b11b116161b31b31e10010016191b31b31e269960b3b301f3f41600,0xfd22fb3b306019611b301e321419191b31b31e101219191b31b31e209922b3b32124100b3b30919011b301e32f7f1b1216161b31b31e10012216191b31b31e26,0x9960b3b301f3f41600f7fb3b306019611b301e3b31b31271b1216161e1b31b3101216191e20b32b360b36b301b301699612711961e6f3ff7f1e001e001e2fd22,0xf1e2fd0881e3f3f1e201ef3062061e301ef1021121eebd1e221e021e021e021ef402e11e3fd2311e16116112212216161b31b31e12012216191b31b31e269962,0xb3b321221602fd089b3b326219611b321e62fd0891e001e001ed21e221ef302e11e301e022122712e30121e00b32b3e000110992127102271eb21e0f3f1e0b11,0xe001ef10f3f11b11ef5062b161e3b11e6b51ef8001ea0e11e501e401ea41e04110fd233110b01e701e2411201e24c510e21e101e4b01e60fd2341ef2001e9c50,0xe11e501e401ebfd233fd234110fd08a1ef010e11e54b4fd2354e011411990012212e04b4122144fd23644142e041b14b41169960b3b304bbbbb44b41144f4544,0x1e7fd2381ef710f16fd23901e1fd2361e121f451e1fd23a1e3fd23b101e721219191b31b31e12012219191b31b31e229922b3b321221202fd23cb3b329219011,0xb321e3b11b116161b31b31e10010016191b31b31e269960b3b301f3f41600fd23db3b306019611b301]) c l6 n6
  have l7_10:=lSF2 rd7_10 252 rx6 (dH rP 2186 79 [0x12121a1421210101e069960b3b301bb4109900b3b301bb4100f13001e2a1419191b31b31e10010219191b31b31e209900b3b301bb410e0f13b3b309019011b30,0x1e3fd23c1e2fd23d1e2f13f131e001e001ea01ef300e11e301e02e342fd02bcb44cb42744b7fd23544b7fd08e2242e042fd241224fd08f44f1b44bb411b4b412,0x44fd24344142fd02b241a44001e044114b4f1b69960b3b302244b4b42e1144144fd090441e041fd08841f451e141fd2411e641fd24311044021e54fd09014141,0xe0fd2361e0fd0881141e3214121141e3b014100100110211021e10010010110110011001e30e1fd2450e120b5021b041e20e010110fd23b001e1011211211b11,0xe02b510161e1221e16b11e3f861e00112121e22121e421012fd2461e22e11101e32200b5b510e010e01022120b1101fd238101fd02c0012202010e010fd24712,0x101e10202e21241e20e01012fd02c1ef3001e6b5b51e001e001ebf3f1e101e20e11e301fd2481e7b5b51e401e5b51e701ea0e11e321e301e001fd2491e50e011,0x110020201e1001e200b5b51001001e2b0141001001e10e11b04110e01001140b040b501e0221001e040b000221b041022b12204b50e0fd2450e0b00fd2390f,0xd091f3f0e12020e0220e01e4b5b5101011011fd23a11011fd0881e1bbfd23b1e1fd24afd24b1e001ebb01e001e7b04142421101e30101fd231101b110e1b5b51,0xe010e0100fd24c100fd24d1f8711011b0141100110fd24801fd24e1fd24f0010e0b00110fd249001101010e14b04b01ef7001eab5b51e001e001e901e6b01e1,0x10e11e2b31b3121219191e1b31b3101219191e20b32b300b39b301b30109921271190112120121e00b32b3e00011099017710077b4b412127121220b32b3b0b,0x211099017714e022fd04d2e24e57e04b7fd04dfd04db742b724e0fd0924e37711b4b4124e077dd4b74e3744fd23544774b73ddb744b74e01e171719191b31b,0x31e201019191b31b3110110109900b3b30177100b3b30919011b3010e1bbb95252110e1550e0b70e161106011004e0545006060e012120e0151e460066996133,0x10e230330e11e271710010019191e10101010191191e30e399a0177100910210e0101901b30b30b3b300b32b322b32b3e26996233200331ebfd233fd2341e201,0xef010e11e506112120101351969160b3b301061340e94b0b040e1afc3ab90010010eba0eb4b04b00e12e071b721f201f20b9b011b91c51b0b04141e02b02210b,0x909b0a0b00fd250445512123b0315155b0b01105116b0b0663939b0601331b033422b03455fd04f5543744fd25144771cbf073133cb547e0453fd04fb74e0b,0x745b754411442244224fd0942e242e342cb33cb347c674332242e04455445511b4b4154e05454411551145e01545e24e0544fd0954e054f054477b3b3f05b9b3,0x214f20fd251441a411b911099004404b0fc4b94b91144144144bd21440044001010e0f20f2000110f20d71010e0f204f204b0202210e0901e3f20f20114f20fd,0x252441a40b00e049a90e0401fd253410e340040e1b50011fd1a9b91f201f20001e19901010b9704e0b04b000fd23b01990e0901e00101e000455f1a3523cb3cb,0x52cb742e047757754b7cbcb4414322363df369599653353cbbf596596b41e031e24f141b1101e241141b11e2b1b11e2b1e113311311d91e00430133113143434,0x1e122114e2332322332cbcb322372273e1b7433cbcb34fd25433131b1e04115116596b1b3b3b11771e066b3b3b1b1f9cb1b111355134fd256143fd254341f9c1,0x1411fd2561e004404b01144fd1aafd04a1e1441441e04e51b11301151165960b3b301771e066b3b300fd257002121e021121109900b3b301331e00e1b3b300fd,0x2580e01e0fd2571e1fd2581e100411b01e001e300411d90101101e341e0c51e241e0c51e001d81e0d81e4f16d81e0d81e1d8e013535332335cbcb35237227533,0x5b7433cbcb34fd259331b11b1e04115116596b1b3b3b11771e066b3b3b1b1fd25ab1b1143fd259341fd25a4411411fd2561104404d91144fc5fd04a1e124e011,0x4e11441441e131319191b31b31e201019191b31b3110110109900b3b30177100b3b30919011b301]) c l6 n6
  have l7_11:=lSF2 rd7_11 252 rx6 (dH rP 1908 9 [0x1e9fd2571101ee01ec01e260061e301eefd2581101ef3001ea01e40e11e301ea401e201e501160061e1001101e3313131313b01b031e1b011d911b01d91b01b0,0xe01e2b0b0d91e0b0b02b0e01b0b01b0d9b0d91d9b011b0e01b0bf1fd25b1c6c61e0b0b01e0fd25b81e3b01d91e26b0b061e2d91b011b013fb31441e1411fb311,0xcb44cb4848334e024488441441441831881331f07414fd2591cbf0712cb1e181134311cb388f073133141f1a1cb1f07e01e2cb44cb184118f07cb181e14181e3,0x644641e144141e14141141eafd25a11b11eeb11eeb11e26b1b161e3b11e0fb31141c61c6c61e0fd256f111e2f111e041e26f11f1161e1411f1111f1111713770,0xe0151e255116006699617710e2a0770e1b30b30b3b300b37b33770b30b3e030b3b36996377300771b113b1b10151e265960b3b30177166b3b3770e3600660060,0x660e26b1b16600606607e16e6b16b16066066060060650505605065e2605065e1601061005500600650050086606055065650e05e300650307171e03131e0010,0x1e209900b3b30e0b3b30071717011311301101109900b3b301e100b3b3002121e000110121e200110e299013310e230330e1b30b30b3b3002b32b3e02b32b3e0,0xb3b309902332003321122110112020229392001721e0021e300202002e0722001e2307171010e0101191e33131010e01911911010101019119110e39980e1b,0x300b33b3b330307b77b70990b3e60b30e1b3e13b33b39b39b30b30b39b39b309901e171719191b31b31e201019191b31b31e209900b3b30177100b3b30919011,0xb3012121e02121e0001109900b3b30133100b3b3330e11201e29191b31b31101101811209922b3b3212819191b31b31e20e0fd25db3b309019011b3012020201,0xfd25d20012e200200232300100100220eb30e02e00e220e0232820e3100525243f093001100550e16060030e160065bb450e13bb430e943f0930e33e1001001,0xef213bb430e35e20050e0b005005005e22525205025205025e10010010e150050e0225500550e0501130101e222151121e1050069960b3b3017711717010105,0x509900b3b301771001e100b3b3771717010109900b3b301771001771011009900b3b301771e39191b31b31e19191b31b31e200b3b30919011b301e177101100,0x9900b3b301771e000b3b3770012121717e05131b41b4157b451e1757369960b3b301771bbb7b7bb7e117717b91e2717171717171e1b41b41b71b717171e2bbb7,0xb7bb7e117717e1b9717711771ef10fd25e1eff0f451e0fb41e001e54e11e5fd2601e0445252c64e0fd1acb91155804b9611463114e5644fd2614460500544bb4,0xe01e27171717171711fd1ad11b94b91b9b91411b71141b91e24fd26144b94e077177140fb4b54421e07711771ecd81efa081e5d81e20d8d801e3d81e0fd262b4,0x5501c5c566b455c577b0b0fd263b0e01e3f22fd2241e2f22fd2631e28181e1f221e1b01881e2b010f220b01f221353543fd264f065b75b74fd225b74cbe13b73,0x535b7233572275775b7f07fd265b7b71fd2641fd2651eb0d5d50f221d51e14fd2261e14181e0f221e0d5d510e2356bfb1f02055022565577fd266f2d006fd099,0xb06b0b03535b1bf55bfcb3355353327227577544cbcbbfbf9175bf1b1316691545196b1b3b3b11771b1b14466b1b150913d1b1d1617e2f323b1322b7f173e1fd,0x9af17f1722f1733f17f173e32f32f3277a5196f329a1fd09b67b3b371b16177fd09bfd09b3b150373591363e0b7323dffd262fd26622fd267fd2683b42b4311,53066678109]) c l6 n6
  have l7_12:=lSF2 rd7_12 252 rx6 (dH rP 954 117 [0x52fd26885c3b1255b0e1556f5d883161f2c0053506b0b065bb451b0fd263b01f2c5b05b0e0bbbb33b02b0b033b0b09533cb59b1499b833cb59895cbf07422422,0xf1a84b855322344fd26a4455b14545cb535e03cb545e34fd26a5455fd264445355245545e1458585cb858e0f07f435e2cb588f075e2cbf07fd265f07cbf074fb,0x255fd22e4cbf07f07cb58853e0cbcbf0722558cb5cb5f074f075535e0358f07cb5855845456545e06545e04545e01145455445545e1455b15b156b15b165e26b,0x15b1655b155b16b11b1614fd22855c346b1b165abb5b1b1866b16b155b16565b1e05e3b1b165b15e1f115f115e1455aa55605e2055f11565e111f9b5f7e5e1bf,0x55f1bf1155f1155f1152e0525e0b7525cbcb22b7252522cb33cbb7272e25775b722525225525523e12e15335e0332232e1152775c3b12557755055067766c688,0x31615775e0771b0c6b0177b03e072773c6fd09c63dfdfbfdf3a322b7df372273e66df3fd26c23323223b7223df372273e3df3e0df33dffd26d3e122c33b1322b,0x77e13e2fd26c3fd26d3e322773fd25b3e07fd268322732e2322ca2b12e13e52e13e19f2dfd09c6396fd09cfd26e3e055fb5c3e055a5116fb5fb566fd09c9a9fd,0x26e6b1177155fb5fb51177c3c3fb5cafb5f03b3fd09eb3fd09efb5c32e1cae022a22b369963f01f01b322f01f013e01e0b0b0263fd26cfd26d6fd26eb13d9d9b,0xb0d9d90d9306b0b060bb40d9d9b0b0bbbbb0b05e475575e0115e37575cb535e47b775b7d42b72d475f06b7f062b727744773223cb33cb32235e475e235e2757,0x553355cbf075e3bffb35e37bf752d42f05d4d475bf2bf2bfe1733223cb33cb32234477f05bf1515e075e17115e07565598556b1155155115e17f0575b3d4b3f0,0x5d4d475b37b3277f05f05773b3246996372b34477bf53115e0f1b5e1f115e145e2f11565e5f11533211a841151169954b3b341841e066b3b31144]) c l6 n6
  have l7:=(LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa (LNa l7_9 l7_10) (LNa l7_11 l7_12))))
  have n7:798=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 798 rx7 (dH rP 4811 92 [0x2b222f492e282e1b7e12e1b7e12ef30c02efd0722f512e1b7e12e1ab12f52ab1b2b22ab22f49ab2b22e2b02a2e2ab22a2bc2e0ae0b0aab0b022b0b4bcbcb4b2b,0x2202a0b2b0afd035afd035b0b022b0b4ab4ab002b02022d32d32b42b22b0f5322bdb0b0ab0ab02b0252f515c325b155b155b153505352b05b0252525c35e0ceb,0xf53b055b0e18b085053b00b0b1b0b0b1b1b0fd051b0b1b05ace55b1e05b05b1b05b0b05e2b105b0e050b1b00b553b0b03850535757532e05b0b0b15b05b0b15,0x4b24a44b2b58404b14ab2040b2b2404e0044d34d344b24b44b1b2f61ab1b24ab2aab2a4aa4a44b2ab4ab4b2e04e6bc4b44aa4c844ab4ab4a4fa444f4a44a4ab4,0x4c84633626259a49a56039986e099606603bb43525266b1ab1554b1e022b15ab154aab1e21b10b1581523435225b1ab1b15b25b14f62b1e022b15b4b15133131,0x181169960b3b301bb41e04ab1b1ab1e0f37b1b1ab15053535b1435040585b1e005c34fb650b1c30b5534c33850535757535a5a5b155b155b1fb65c3b15b15b15,0xe14fa455c34b1afb6b1b1afd0a1ab1f375ace5b1545b1c354c35e2b1fb6ca5cefb6b15ce5ab15224ca224f3d2e2a2d42e1b1fb6c32c02c0b102e1b1b12e140ca,0x8b1e104343b1043caca4c0ca3b12b122b122b12b12b12b12b124f4a22ca4b1aab1c0ac0ab12424242b1ab1a18be812e2a0fd0a2a2f492ab4a22b20b21109900b,0x3b30177100b2122130b40e0b3b3001301a0f8a1af511aa10010019819011717110e0101010191191e30101010e019191181e00e4998017710e010e0101901b3e,0xa2b320e0b30b30b322b3a0fd0a3b322b32ab39b39b388b383b30e0b32b39b39b30b30b32b32b39b39b308b30b30099232820909a2be8ab2b22a2bef040b22b22,0xbeb2e02b2bc2e3aab033b07227377322b22b22a0e033002203bcbc3a22ab2d0b033b0b022b03bcbc3f33b2b2bdf5bbda4b28be82e5b2be4b22f522b24f614334,0xb222f233bcb2322aab1aaf5533fc072273773b20220b2b2a22ab2fd180fd18133f71c822c83bcbc3b4b4f86b2f19f19f87f640bea26b063b04cd0beaf55669f2,0xd9a60230a9536b2166b063b04fc06e0a06cd6f721aa1e1aab21691961b3a6f2f16b3a1e2001ad01c5a19191b31b31e2afd1801aa19191b31b31a1e0b409900b3,0xb301b4b410ab3b3a919011b3016e0b0866566cd56e0b06e4fd1816656656b266b96a6836599a6e2556aa6e35a656e556656fd050166515cd6e35b4656e0b086e,0xb06e2f716e0b4116e1b3b366f7366a6e1f3363606e0f746e006e0cd6e006e2d163f866606e4b9b20a6861a6e116616e730d1066b3b366f88660014b18f5b81b,0xb13e24ab0f53b0a4fa40c8a00a3cd3a0b53f03a313f8781ab133050c33c8aab955116c8c866a989f726b117711551aa6ac86613cd316f735af035c3c8c36f88,0xa6c8ac8c82f2f2ab3f2fb3f2f6a6f2fb3b3c8a00b34b18bd8b32e44a2bd2a4f4a03303f01a3b32f648b3ab122060ca2ab922b3b369963f01f013b322b3aa6336,0x3af01366b2b222be8b2e122b2b22beb2e02e23232e23b2232bc2e0b2d0b2b0b03e1b0e072e1b0733bc7bc7332b22e0b2d0b033b0b022b03bcbc3b0f65232b222,0xb22bd232b22b0f6622bd3e32b02b2b28be82e1b2b2beb22b22e0b2e033b2b222b23b2b23b2e1fd180b2f7533fa5c822c83bcbc32e13232e23d1232d1b2fbc232,0xb222f192f19232b22c8f7622f673e32c8266566be56b266b0b06e0b06e1566be56b266f756e0f32636aa6e35f326500cd6e656655665636e05656cd6e35f8c65,0x6e0b0b06e0b06e0fa56e0f8c0066cd6e1cd6e2f6866cd6e3f656e4fc16ef20fbc6ef40d166cd6e2cd6e43d1d136edfd1936ea5c3c35c38f6685b03355c3b05b0,0x5c356c85c3656c356c35e233f765c3335e26c85c3656565c35e0f03ae06c8c8663cd36f685f03f03565c3c3c856c36fd19353c3565e16c8ca5c8c865c853656e,0x6f2f6f2f6626626c8c36f2f636caca6ca8bd862e062ca262caca6e2ca63622f676ca2262626e2ca262f01ae063363f01f01366236632ca263631212121212121,0x201121219191b31b31a1e0212b1121201212e012e01092139212b3212b32131217122a2122129191b31b31e229922b3b3212212ab3b32919011b321121e021a2,0x2a219191b321b3a1e221121121219191b31b31a1e0212212219191b31b31e129922b3b3212212ab3b32919011b321122112121aaf2ff2f1919b3ad71e2001221,0x2f3f19191b31b31e221219191b31b31a1e0b409922b3b3212b410afd0a4f89b3b3a9a19011b3011aa117171b3ad7aac819191e2001b31b31ab01c5a19191e2b3,0x1b31a1a19191a1e0b40b30b30ab39b3a1b30109901b4b4119011aa113131aac310a10a1191191e20015b01c551ad71a019a19a1e25151ad71a019191a1e0b905,0xc350c359a515510d7a1d7d701d71901b3b3ab3ab3e72b320d7ab3fd0a4b3b9b322b3b32b32b3aacab39b39b3ab3ab300b322b32ab39b39b3ab3ab32b32b39b39,0xb3a2b32b90992b92ca20909001b1e0b081b123e2b1b1b0b0b1b14f6203300b1b103b4b1312123003b1b4cdab213151165960b3b301771cd11aa3366b3b3b1b1f,0x77b1b11e081e9f7711b11edb01e0f371e0b11e001ef30b11e7f731e5b11e26b1b161e3b11e060060b16b16b16b162b18600626e6b1b16b1f1cb2f74b2fc10b2b,0x20b26b100b126060060660f060f1c06b1b12b13626b1b160660f06b2b2f06606363626062626063b176b1b136b1b1fd19766b16b16b16b1060601b10e1220101,0x20201066915051960b3b30107100b10b1b0b1f2d0b10c40e5b1f56b1bf0e0b1b1b9f2d06600500b1b18506b1b1fd1975b16b10b55b15b05b15c3506b15b1605,0xb15f0e5b1580b1050b1b156b15b165e26b15b165b15e0f0e601061c3f88c3fd19355c30c3600650f0e5b1b1866b16b155b16565b1e05e3b1b165b11221aab2a1,0x2e019191b31b31e071711ae012e019191b31b31e221219191b31b311b41e0aa9922b3b3212b41aab3b3a919311b3b41ab2b2fd19822aa88a7227b477a2e18282,0xe27c0272c0fd199282e282727fbd22fd19b7b477872722fbedd2e0a2e2b4fd1982e1b22b211b199b12b3b321771a2b2122121122ab42a2b3b32b4a22a2e0332e,0x8fd1992266b11a1a2212e0b1fbf122fd0a62e0b182992e0b3b3217b112992b12f78221a1e0a1a82331b1fd0a71ab119819a11a7fbd17181b1b1a121b11a1911,0x91e32fd0a81218b1187fd0a71918981181e08b12df2b1f78998212712e017fd0a7b1181931b3e72b3b32b32b32e08b32b32b32b3e0ab32e2b39b39b3228fd19b,0xb32e0b3b122b32b39b39b33b38b322b32b329b3298b328b32b322992e239392e2ae122ab4f79aa2e0b2ab211b199b1c8b3b3c81b4b41aab212214ab244aa4c84,0x4ab4ab4ae0b3b3aa2e24b22e3f042e602002003302e137732e302e00220232e2324202e144212331aa230e0303a003322c30c3110e239390e0133100c3122100,0x1140b00e63030e3302200b32b32e2b3b320b32e0b3aa2202e4322ca2cab3b309903e102cab322b32e102023232021e22212211211219191b31b31e1201221102,0x9191b31b31e22e19922b3b321221901912b312b321e0217120b3b32919011b32122b22e782ef50b222b52e302e4020e12e1bf0b402e602e032e832e072e002ec,0xf8b2e10f540f542e21a2e0312022f8b1120202293920017215052e302bf5521121125520202020252bf5202002e1002e202b22212012202b5020e12e202fb707,0x322122dd122122dd12a2012e21012e21109922b3b32124109922b3b32124102110212101221202812001091901b302fd08912b301171011a110112dd1a21919,0x1b31b31e1001220219191b31b31e209922b3b32124100b3b30919011b3010b20122120110029902b3b321b421e021211221091901b302bd12b30117101e39191,0xb31b31e19191b31b31e200b3b30919011b30102826e034864334430060092262294a092e094a0e022007030906990e1996996066038436e1840012321dfa230e,0x303df33211240b2012012b00b01109900b3b301331001140b00e63030e0b3b300f7b0e02280010e02212204b2100212240e0220070366134814334430101e00,0xe11169960b3b30184166b3b38400fd1a200801ef40f7b1101ef1081e201ef2001e3fd1a21e0b01e001e001e70e11e301e0662e20b22622862e30e22262002302,0x32e307032e20262266232426e124026e022862e40b2262262fd0a6202260e22202602e103262e062e002622662324202e407032202622662324202fa62266266,0x26286fd0a62662060626e626200220660e06060060660e26220800626220e06226623242622662626607600600fa76606060600606e0262662062e2620662626,0x6276226626626226226e6262202e06600626620e162e0062662e2606626606026268820822b123882b1fd0a82322382fd0a8230287fb72023232324b5202b000,0x42020e5800fd1a2307020e12fb74fb720e023e0203327e02302fb74fb720fa60fa723820327e02e107fb70380303]) c l7 n7
  have l8_1:=lSF2 rd8_1 798 rx7 (dH rP 5012 122 [0x2ef6082ec82ef40b52e202e20e230802e102e032e032e082e002e58203032e20020e0302002002e282302020220800220202e232320e8220e22e002e10e070e3,0xfc2220e52025b153535b15b00050b0b550050b0b05b000503838530b00b55357575352525535535285b0252525e1b05050e5800b0507505b0e050b00fc253850,0x5575752e057b0058530500b1b52e0020e832e1002e10e32e10e030e070e120202282fbf20202e23283820220e3220e3202e2328200220e42020b10e020280020,0xe02e082f782020e023283820e2100100220e920e02020fa6fa72020b0fc220e020e02008200820e030e02e00e220e0232820e32eff002e202e10e12e10e12e60,0x2e002e832e072ec02e10e12e1101e0b112200b21091901b302bd12b301e2a1101121219191b31b31e100b2120109191b31b31e209922b3b3212b4100b3b30919,0x11b301626260606b10b2662626e626260e060e0b0220e060060660e4b06226626266060620e062662b02b02600fa8660606060060652525b155b155b1535b15,0x352b05b0252525e1b0b050500b0b0b5b0505b000b080e3fd0aa00b050b9550e05b0e050b00fa85b0b0505e1005b0e0500b00b553b0b03850535757532e05b0b0,0x5b05b0051010110b1100100b2810e01091901b300f7f10b301e2a11011ab21a419191b31b31e10010e0c519191b31b31e209900b3b301b44100b3b30919011b,0x30152526346b1b13646b100600958652933095a594a0e02205a050909e00e16e099606603bb436e10052250012205b215004cd100515040e02205b4051341b1b,0x13141b10101e00e11169960b3b301bb4166b3b300fc300a0606063b26b1360606b106e73630e360e06060060660e260b208006060b20e06006603b2436006606,0x66060600fc4660606060060650535b153c35b1c3da535b15c35b1c3553fd0ab5c3053505e14b5505b00045050e5fd0ac00fc350b9550e15c34fd0ab50e053e0,0x505357575305c34fd0ab50c30fc453c3505e10f7fca5cefd0ab05ce53052e2020224ca224f3d2022020f7fc32c023b1202b1b122cab1b1cac02e0b12ca2b1ca2,0x23232324b5002e142020e330b90e33e10033caca4c03300232032420303ab1b27fd1a9baab1b2e07ab200b2aab2ab20aa00b2a0ab4ab4b2e00e2a8a80e1fd0a,0xeb1fd0aeb100b48bc7bc7b4b400b2e00e7b4d10b40d100aa0e0b2e0fd0ae0b4b2b2b40fd1aa00fc500a0a0bc0b41017101b110e1b21090109010b300fd0af10b,0x300fd0b01017101b41a11011a1a19191b31b31e10010e0b29191b31b311b41e0009900b3b301b4b4100b3b30919011b301606b16b16069696b16b16e6b16b190,0x609a609a600606060606097609a090990090600669090969960660b7bbbbb760660669690606101b1101b1100100b2100fd1ac60010b3010b30101710181e2b,0x11b116161b31b31e101016010900b31b31e269960b3b301bbbb1600fd1adb3b306019a6011b3016060606b10ba6b10b2606b16b16e6b16b160e260e460060660,0xe48600606060606007600b40b20e0600660b9bbbbb9600fd1ae6606060600606b1007b17b170b1fd0b0b1ce00b1b10b17b17fd1aa0c30e4fd0b100fd1ad80700,0xc3fd0b000fd1ae88fd0b10b977b90fd0afc007fd0b007ce07080b10b10e2ca0fd0af0fd0afce0c00b9b1008b18b180b1b10b18b18fc50ca0e280b900880b9cac,0xb908083e2b14b183e0b1b13833b155b7b155b7b1e022b157b15f4cb7b78fd0b2b7e033b166b7b7b1b15b1b18533233b14b18b1383b13b1b13833b155f3bb1b1,0x585b18fd1afb1e022b157b15f3bb7b78fd0b3b7b7b13b7311b7b7b1b1fc6b1b1b7b13e05c35e0c35c385b1fd0b45c3b153353b1535c355838c3c355b7c38f8a8,0xf8a558b78b1b7c7b1b1383b1fc657755b1e05c35b1c35385e2b1587fd0b45385385e08585b1fd0b4857fd0b4b15853352b1fd0b52b1ca2b72c72e5b1fd0b4828,0x232e0b1ca22caca8ca8b13e1b133b7cab13838caca22b7ca8fd0a38fd0a3228b78b133b13b7b732b1e0232328232323283823e12e2b2b222b2b22e4f042e3b22,0x20200200f54f5402e1bfbcbcbf2e202b22e002fd1b1fd1b2f54f54fd1b32e1d1bcbcd12e10232e232bc202e0fd1b42e3b2be42244334b222f233b2bcfd1a9b2b,0x23be2e0aab1b7b7c733c772273773b2e02b22b722b7b2f8df8e33f69c822c83bcbc3b2abcbcc7c7fd01dfd01df8ffc711010110a00fd1b119191b31b31101101,0x10110e0b21691961b306f4216b301e2af8d1aa19191b31b311b41a109900b3b301b4b4100b3b30919011b3016e0fd1b266b06e3f8e8665656f4c6b966a683659,0x9a6e2556aa6e35a656e3566cd56e2fd1b3b06e456e15b26fd050166515f3b6e35b4656f69866f3b6b46116e1b3b366fa966a60a0fd1b4f8b0e0b0040e7b9fd1a,0xa003f1e13f8f81ab1350c3030c3a00b9a551160066a98906017711551006006610f7a016fa950b950e060a60e12020b30b306060b3b30e0a2e202240e3b9fc50,0x3f58b32fc78b3ab1260ca220caab9a22b3b369963b9b93b322b300600630b90662e3b2b22ef90b222b222fd1b12fd1bbf54f54fc82e1d1bcbcd12ef10fd1bd2,0xecfd1be2e1d1f54bcf542e4b2b2beb22e1b2b233b2b222b23b2e03b2e2f8db2f90f913e1fd1c1fd1c2c872e1c8733bc7bc73322b22b223232e232bc3bc2b2fd1,0xc3232b222fd01d2fd01d232b22c8fd1c422fd1c53e32c826e1fd1c66fd1bbb06e0566be56b266f90f9166f4c6f326636aa6e35f326500f7a6e65656e1fc8b06e,0x25665636e05656f3b6e35f8c656fd1c1fd1c266f3b6f8c60066f7a6e1f3b6e2fd1c766f7a6e3fd1bd6ef40fd1c36ef10d16e2f7a6e2f7a6e43d1d136edfd1c86,0xea5c3e1fd1be55b05b0556c85c36565655c355c3533fd1c485c33355c35c3556c85c36565655f035c350e06c8c8663f7a36fd1c75f03f03565c3c3c856c36fd1,0xc853c3565e16c8ca5c8c865c853656e6f426f426626626c8c36f42636caca2e062262ca6e2b9ca63ca622fd1c586ca2262ca6ca26e22f016ca20e063363f01f0,0x1366236632ca263631221012121a00b21090109010b302bd12b300fd0b810171013101e0a202120019191b31b31e221219191b31b31e109922b3b3212b4100b3,0xb30919011b301e0011210a12010019191b31b311011010a00b219191b301b301e22b21a219191b31b311b41a109922b3b3212b4100b3b30919011b301e000bd1,0x21210a1202120019191b31b311011011021210e0f42f421919b3001e22fd0b91a219191b31b311b41a109922b3b3212b410e0fc9b3b309019011b301e000fd0b,0x8101010a1b31b3100b010e0191911011011071010b30e1c819191e2b31b31afd0ba1aa191911b41a10b30b300b39b301b30109901b4b411901e0008101010a15,0xb01050100100191911011011031010e0c31001001191191e25c31a5100100191911b91a105050059a515510e010e0101901b3e30b30b3e32b320e0b30b30b3b,0x3008b32b32b30ab3202b3200b39b39b300b300b3b302b32b30e0cab39b39b30b30b32cab3a2b39b39b32b9b3a20992b72b9209090b11002b0210e04cd0e0b004,0xe7b4fd1ac003fd0bb12fd04b81b1b120030f3bb1b4b1f3b0b210151165960b3b301771f3b110e166b3b300fca001eeb01e0fc31e001e001e2fd1ad1e2fd0bc1,0xebfca1101edfc61e201e7fa91e501e260061e301e06006006b1b26b1b16062086b10626e6b1f1c6b1b10b20e16002006060060660e26002036260060660bfb2b,0x2bf6060606260626260600760036066066060060650b10e0506050605050b0fa85050c3fc4506050605050f0efd1ae50508fb850e1b1056050655c35b1556050,0x655f0e5b1560106100c3fd1c8550e0600650050086606055065650e05e300650122be81a2211a1a1e39191b31b31a1e0b42e0ad0ab099b0b0b3b3b01b4b41e00,0x1109191b31b31e2901910b31d3b3d31e2b0ab3b3a919311b3b01e081a11531531b1101b1131281b021919181e08b0a15b011a101b11071b0191191e353375b05,0x8b059851551701b0e0109b00b513983810131717132e017b071819312e112e014a2e0121214b11002e042e002e20232e23242e01149942b3b32177112e214992,0x2b3b321241421e222be1a221a11a119191b31b31e222b581022112010121091901b3d31d3b31e12e049944b3b341b4419191b31b31e24ab3b3a919311b3b4112,0xe112e2a29922b3b321221e79191b31b31e321011091921b3212b31e19191b31b31e22ab3b32919bf11b3216262e012e014a2e062021602e0133262e062e03262,0x2662324241a142992e0b3b321771299242fd1cd221b1131b1101811811231231281a219191e2b110101a233102fd0be1a20110b593113890131717134a12a171,0xa191191e372424fd1cd998212712e017fd0be7181931b3e22b32b32b32b3e22b32e08b32b32b32b32b32b32b32b3b32b3b322b322b39b39b32b32b3b1b32b30b,0x32e1b3092b3392b3322b382e0ab322b39b39b33b38b32992e2393912bebe1aa242ae0b22ae2b42e311b199b1b0b3b3b01b4b412e012a210e033002203ab43122,0x1aab3b3ae12e2a03aa3be24b21aa2b2b214b1aab241aab214a4aa4c844ab4ab4a2211b199b1c8b3b3c81b4b411221aab3b3aa2a203b1366b042a3b19fcb9302a,0x29123b1366b043b1030f922b12662a203b0342b12a039130afcb22fcc003a36e210a0160600606603e2a6060e0332230391399010a0122b3b300f9300]) c l7 n7
  have l8_2:=lSF2 rd8_2 798 rx7 (dH rP 5190 95 [0x621a6102991120b3b32e0a26e2026266223232a626032e09902002331aa23314b13ac331b0a314a0a30013cd310b53e112331aa230303a3322110f0cf0c00393,0x9f920f2113311221af0c11f0cf0cfcc0f933022f0c32e1b32b32b3b3232e2b3aa2e0b34b12aca2b32a2b32a23202323b32e0b3aa2e1032e0b3b309903e1b322b,0x302e509e12e00210a210020202e2bf2bf2e0020bf21122b3b302fcd2252321a51b12231223221a23112fd0c0202293920f2117212255215b0512a2a2021f02c4,0x210b05bf2552502abf22112112fd0c020fcd2e1fd0c0bf002321b0b023214a3b131b0b0314a03300b1303e1121230303321121109900b3b301331e000b3b33f2,0x1fd1d3331e0f9d1e9fd1d311f211eb81e081e001e081ef5081eef211e20f21f2101e3f211e201011212101201b1ab51219191b31b3181e08aa12a11a101b1109,0x191b31b31e28812132209922b3b32128190139212b3012b32101317171308f21fd1d4b3b389819011b30102201001b1022102e0010e0912021920b3b30107100,0xb10bfb0b0a0e5bfe1b10e0bfbffcb0e2200b1e02081f21fd1d428010b5282b0282fd1cd208f21280028382838b1b1200b10028b1f212e2028b1f212382328001,0x1fccf9322fcd0e230803e000f212e0080302f21e02328208f21038121212121210121b12212e01292139210b3212b321212171213121121121219191b31b31,0xe12a12219191b31b31e229922b3b32122128b3b32919011b3212e21002e010b120b12e20202e232312e01002e1032e29101902b3b321031220022022b22eab7e,0x12e1b7e12ed32e332efe0fd1d52e1b7e12e112e01aa2ecb22b21109902b3b321b4b4102122120e22e1b40b4021202120202e232b4202b3b32b402e4b2b22ef80,0xb2220204402e14bc4b42efd0fd1d62e10a0a2e11212110212121102820219191b321b301e22112112212219191b31b31e12212e119191b31b31e229922b3b321,0x22120b3b32919011b3211b111011b110101312fd1d51a212010219191e20e0fd1d61210010191191e328102b010e010e010901090101310171002020099a212b,0x912e010e0101901b3e62b32b32b32b32b32e00b32b32b32b3b32b3b32b32b32b32b322b322b39b39b32b32b302e0b32b329b39b30b30b322b32e0b3290b3290b,0x3223b322b9b322992e209092e714b1242120212a23202e2a2312e01aa2e411b199b12b3b321b4b4112e012a4aa42e1b4ab4aa2b3b3a2e7b582efc0b22ef00a24,0xe12e14bc4b42fce2ecfcf2e14a4a2e11a2121e022a219191b321b3a1e221e02212e019191b31b31e321219191b31b31e129922b3b3212212ab3b32919411b321,0x6226e02621b1a2e01602e202632626622a236612e01b1a2e0b11a1a2fce22992e0b3b321cfb112992b12fd1d9221b110131b11b1b123102b018201a2fd0c2109,0x113893110b5131717131b111b11121212fd0c21a219191e1afcf121ab11a191191e3b12fd0c22b1fd1d999a212ce12e01cefd0c2b11ce19b11b32b32b32b32b,0x3e62b32e0ab32b32b32b32b32b32b32b122b32e0b3292b3392b3022b3a22b33b32b3b32b3b32b32b39b39b32b32e0b32b329b39b3bfb3ab32992e2b19b1952fd,0x1d55c325335c38fd0a852b05b02523532535e034554885588b1b0b0b1b1383b1b057755b1e0545b1b05385e2b1587b05385385e22e057b0b158533524b22e14b,0x22e042e042e44232e23242e042b14243342e137732e242e142e14426e10066366066afce6e0cd6e606e2d163646e5224686146e0166166b3b3d16e0fd1da664b,0x14b1248100233420fd1d602afcf33044003303f0343124814b1255344344551164466498946b11771155144114e06fd1da46c3422442e1b32b32b3b32422b34,0xb12e0b3002e042e002e202323242b32e0b34b12662e3b3b369963f0143b322b366246969626262626226226e62626b1929260292969962669b79b79629262926,0x6263626262626263926b19269962662e26b1662669692626121212121e22212216161b31b31e2b112101212e012e01062136212b3212b3213121b1122121619,0x1b31b31e269962b3b3212216b1b3b32619611b321b1b11b1b1242100232b100a3303300b1b103b4b1312421b1b1234b132115116596b1b3b3b11771e066b3b3b,0x4b1b1fd1dbb1b11ef20fd1db11b11ef2081e0b11e001ebb01e3b11ecb11e26b1b161e3b11e0b113022c42201012216691545196b1b3b3b11771b1e000ab1bf0,0xb1b100b1b10b1f56b1bfb1b0b1b14466b1b15b1b15b120502fd1d9506b15b1605b18506b15b1605b15f0e5b158525256b15b165b1b05b15b156b15b165e16b11,0xb1614fd1da55c346b1b165af0e5b1b1866b16255b16565b1e05e3b1b165b14a4a2e2ab2f2bf2ba2bd2a1f261ae0b7ab7b244b7e12211ab2d01c51a009900b3b3,0x1b4b41ae1b224242e4a0b2a100212033002203b4a312bebe1aa2ae1b21414ae0b42e011b099b0b0b3b3b01b4b411221aab3b3aa1ab1b2121a21b1122121a081,0xa102212ab51093139010b3212b30131717131a1a1aab211a212b219a1a91b31b31a1e0b4a12e019191b31b31e2b09922b3b3212b41b0ab3b3a919311b3b01022,0xa2e21002120e22200b40312be81aa2a202112e01109900b3b301771120210e422030b40e0b3b30e0b222ab22e0002e0020e22200b403aa22be8aab2b22e0a22a,0x20232e232320e23e10e12e10033be7be73300232022b22bd232b220fd1dc22bd003030202636b2b1636c73e0f2bb23e3223e1f2ba3e1f2b33af2bfd1ddf2bf2b,0xf333f6503030f2b32e1633606603e2f2bfd1de3352335c3c32535c3c3343e2b03e155ab0a3ab1b0b0b13e2b03b05335b055af5b3f660303fd1dcb0b03b0b03b0,0xe03fd1de3303b0030b53e0cd03e122b034ab2242dda2e3ab2b0aab0b0a2bd2ab0fd1dfab4ab412dddd142ab7ab7b21414b7e1b2ab212122a0021109900b3b301,0xb4b41a2a2ae0b122dd8a0b222ab22ddab2e022b22e0b2b02ddab22e2ab22a2bcb2b288a02e2b2b52e1a0b00a3a3b00b002e1b00b43bc7bc7b43b22e1ab0aab0b,0x22b0b4ab4ab02b02e2b42b22b0fd1e022bdb0b0ab0ab02b024afd0ba2427a2e2ab0ab0fd1dfb0e1a77b4ab7ab7fd0ba441414e0b7e1a2b02ab0d01c51b000b3,0xb3b0b01109901b0b41a22a2e3ab2b033b07a2bd2a7f30377312dddd1b72a2b7ab7b2211b7b722a0021109900b3b301b4b41ab2d02c52c5b0aab0b022b0b4ab4,0xae0c5b22e1ab22e0b2d0b2c5b0a3c53b0b0c572d02bd22b0d07f30c53b47c57b43aa2dda0b222a22a2b02a2e2ab22a2ddb2d02e0c52b0aab0b022b0b4ddddb4b,0x2b02e2b42b22b0fd1e122bdb0b0ab0ab02b0245c324235e0a3ab0fd1e0b1ab0fd1e2b0b0b171b1b03133b157755b75b7c31414e0b0b0b7e1a5b05ab0fd1e11c,0x51b00b0b01e1b0b00b0b00b0009b09a01b0fd04f122b0b0828e0b0b2263886c7363c76c7fd0b23883e3b022b0b0872273773e00b1608383b06006603883b0e16,0x336b066b038838e02283e06223e068e2b022b0b087227377363886c7363c76c7fd0b3388330b160b060383806603883b0e26b038386b066b03883b088b0fd1e3,0x8e163886b7382b788b7b2263b76b7fd0b23b7b7860898393262330b16968989b06006603883e1b022b0b0872273773b0e1833b06b0b066b03883886386fd0b23,0x6862868b0b26263636e68363868e23e062b0b06b06383e06b0b066b038836b0b0262b0b06b0867626267638767336336b066b038836866866363368682283e3b,0x22b0b087227377313881b7363b76b7fd0b33b7b7330b11169960b3b301881b0e26b0383b066b038838b0fd1e48e1686262683e06b0b0262b0b06b0867626267,0x638767336386fd0b3363636e683638b0b06b063e16b066b038836336b066b0388368b0fd1e566868638683368662886c7262c76c7b22828e0b0b22668822b060,0xfd1e6b0fd051ab0ab060f3300266068383b06006603883b06b0ab0fd1e7fd1e8b0fd1e9b06b0f33b0f652b02b0b06336b066b03883e022722737732332338b0f,0xd1ea8e0b1338e00f8a3388338e0f8af8a3383837387f303e383e083e0f5bb5b0e0b1a070f30e170803838338fd1e30b5337e133f5bf66b0e1afd1e177af30e07,0x7883838338fd1e48fd1e5337e1337b0b078fd1ea338837738bd837f307383e12e3bdbd22bdbd22abd22bdbd2e18bd828238b1228e00fd0a32288228e0fd0a3fd,0xa32e332323823282e0bdb52e1a0803e180338e133bdbd2e1abd883e188338e133823232823e168628868b0b2626386fd0b2363636e6836383e06b0b0262b0b0,0x6b086762626763876733b0b06b0383e06b0b066b038836336b066b0388368668663633686686262683e06b0b0262b0b06b0867626267638767336386fd0b3363,0x636e683638b0b06b06b03e083b066b038836b03386b066b0388368b0fd1eb6686863868336866286b2268628868b0b2626626626e6826286b0b0fd1ecb0fd1ed,0x6b0b0f65266b063836b0b066b03883e16226762626763876733223e062266233282368b0fd1ee66868636336868388f8a383837387f303e383e08f66b0b0fd1e,0x17f30f30783838fd1eb37737b0b078fd1ee338837738bd837f307383e12e2bd2bd2e18bd828238288fd0a32e23232382328bd22bd83383883823232823e19e20,0x9090990909909090909092989293939e209093930092029b090e1920290e09700930990e2388300900909090e1101008100121e2010190010901b31b31e2010,0x212108b21002120b090010b3212b3010171013131319191b31b31e109900b3b3018810e0fd1efb3b30901980011b301]) c l7 n7
  have l8_3:=lSF2 rd8_3 798 rx7 (dH rP 5390 39 [0x1013101b1100100b0100b510e010e0110b5901108901017101318101013131310010019191e10fd1dc100b010e010e01090110890110fd1ef13101710e499801,0x7710e010e0101901b32b30b32b30b3e22b30b32b30b32b320e0b30b30b30b32b32b3b1b322b3022b320b5b3090b3090b3008b3003b38b32b30b32b32b32b39b3,0x9b32b320bdb32e0b3090b3090b3003b3008b3009923282090910010102812108b21002120b090010b3212b3010107fd1f01010381e201090010901b31b31e231,0x319191b31b31e109900b3b3018810e0fd1f1b3b30901980011b3019e20090909090900909090909092989293939e209093930092029b090e1920290e09700930,0x990e2388300900909090e2220e72020e4220e42208080b22e30202e232320032e0002e10e270e03220e02e332820e0fd1f2220e520203080b00fd1dc0e2fd1f1,0x80070383830387fd0b8003303e10b0b000fd1f2338037730bd807fd0b8038030320202e50bd828230228022bd0e28032e1023232320232328203039b192929,0x933929808989b0b0292b109092939090b1292b0093b7797339e23939e23939393b09b09e03939b09b1939b79b199b1b0b1b1b03883b189b18939393b183b1b1,0x32b1032b138b1fd1af3b13b13e2b13b13383e08e3033032b0e02b12b10b103233b10b00b12b12b0033878733b0e1b13e1b1b0b1b1b03883b133b1b0b1b1b0388,0x3b18b0fd1f33b18383383833b18311811b01331b0d91b0b0118b538118b08fd1f31b1b012b11e381fc61e0b011383881381b03181e08b01d918fd1e48fd1e511,0x38118fd1efb11b0e01e5b1d9b0b11881b10388b0301138381e08b0b118b7b71b01b0f06b052b725b7b22b7e1ab0fd1ddb0b0ab0fd1e71b01b00b1e1113f06353,0x5b0b0afd051512b0105b0209900b3b301b0f061233572275775b0b0fd1f4b0b05c72e0c75b2b133553ab0a052b0520b00533272275775c7c7b1b0b1b0bfb0e0b,0xfbfb0b0fd1e8b0fd1e90b00b00b1e10b0b000b1b10bfb0bfb0e05285c325285b025b1b05b1585885285b02585e08b1b0fd1f4b0b1b0b0fd1de55b0b08fd1ea8f,0xd1ee5058808fd1f2b1b0b0b158853e08b08f6bb1b1b022558b155b1e05b0e05535e03b10588b0505858585858b0b15812fd1f5dd1aa2a0a202aa2e31109900b3,0xb301b4b412e01202112210e422030b40e0b3b3b4b4001b111011b11010131b01a10010019191e20e0100b01010e0191191e30b5100810e010e01090110890110,0xb513101710e499a01b0b910e010e0101901b3e62b30b32b30b32b320e0b30b30b3b1b3b30b3b3b1b32b30b32b32b32b39b39b32b32b3220b32e0b39b39b30b30,0xb30b5b32e0b3090b3090b3003b300b9b300992b72b92090962a6b1b126a6b112b1be1b1a233b1f1c66b1601b183e0160a002320633606603abb3b11b1aab1fab,0x1a2b02b09922b1b3b3b11f1cb112992b1b1f94b1b11b110a1b1ada131b11a1b1a1131313fd0c51a319191a1e0ce1b1b1ab5183310b101aafd0c5109011389311,0xb513171713a1b0e01b11aafd0c5191191e3b1b0b0b1b1f9499ab11b0ce1b1bda1cefd0c5b11ce1931b3e22b3ab32b3bdb3e22b32b1bdab3c0b33b3b1b32ab3b,0x1ac0b32b3b1b3ab3b1ab3b32b32b39b39b3a2b32c0b322ab5b32e0b3090b3393b3033b3aac0b33ab32e0b39b39b33b3ab3b199232c023939ab122fd1f8baab1b,0x2b222ab22fd198ab2e02e2b02a2e2ab22a2bc2e0ae0b0b1a8a8b0b1b072e1b07b48bc7bc7b4b42a2e0aab0aab0b022b0b4d1ab4ad1b0fac2b02b222b22bd2b42,0xb22b0fd1fa22bdb0b0ab0ab02b021b112121b1122aab21b198189b117b3a2bd12b3a7fd0c61817171b41a1a1aab21121219191b31b31a1e0b4aa122a29191b31,0xb311b41e0ab09922b3b3212b41b0ab3b3a919b011b3b016b162b1ba6b1b1b26269a6b196b16b16e6b1b16b1fd0c79b186b192629b06b1b16b162626b16b1976b,0x19ab09b099ab19b16b1b1669a9a96996b166b188b0b06b166b166969b16b161b112121b11b181b1b1212b1b06b1b11b1b3212b3b11b1171b11b411a1b111b11b,0x116161b31b31b11e0b4b01b016b11b19ab1b31b31e26996b1b3b3b118b016b1b1fd1fbb3b3b16b119a6b111b3b1162fd1996b126b162b1ba6b1b1b26262626e6,0xb1262f1c6b1b1ab1fd1fc6b1b0fac22b0b06b1b16b166b1d1abbab1b186226b162626b16b1b176b1b1b422b1e062266282b026b1b1fd1fd66b16b16b16b1b16b,0x16b17fbdb1ce7b17b17b1b1fd0c6b1ceb1e3ce7b17cefd1fab0b0ab1afd0c6b1b18fd0c88b1fd1fbf0e77ab1b0b0b1b1fd1fd88fd0c8b1877b0b1bdc0b17fd0c,0x6b17ceb17b182e2a2bd2e1b1bdce2c02c0b12fd19bb1c02e2b12b12b1c02b12c0bd22ab188b1c0ac0ab128282c02b18b18a2fd1feddab2b22a2fd1fef04042b2,0xfbeb2e04b2b24d4b2b2bc2e3aab0aab0b022b0b4bcbcb4b2e002e1b222a0e033002203bcbc3a22afd1ffb2b2bdb2bcfd200bd2fd1fedd2e0fd1f52e0be2e2324,0x2e3bcfd1f8223be22a2b1a2adf33df2e1377322a2b22e0a2e2ab42f952e1bcf9626e0fd1ff6e0066a6e9d1fac663f356f9586e0a6e2be6e2d122a6861a6e0166,0x166b3b3d16e0fad6644b0fd200fd1e05b0b0050b0a330b0b000b03cd3b00b53b0f03fd1fab0b03f1e12f9681ab125a5ac34334b0e1af0355116b0b066a989b06,0xb117711551b0b011b0e06fadb06b0f0322b0b069696b1626b1626b16b16e6b16b16b1909362b09b0969a96b1b1669b79b796092629b060636260606262606397,0x6b1936996b166b1b7b0b0b76b166b166969b16b161b112121b11210101a103212b1b01063126010b3212b3013171b11311a1b11131316161b31b31b11e0b4b01,0xb016191b31b31e26996b1b3b3b11b0b016b1b1fd204b3b3b16b119611b3b11e3fd2041e2b51ea81e0b11e001e2fd1fb1e2fd0bc1ebb011b11ef10b011b11eeb1,0x1e26b1b161e3b11e1b12b1001023bf3b1e10e0b1afabb1b00b1b100b1b10b1b1f56fd1fcb1b1bffd0ca1f3c2e0b11b16691585196b1b3b3b11771ab1e1b0b1e0,0xf56b0b066b1b15b1b15b1b1050b1f946b1b185b18506b15b1605b15b1f0efd1fd5b15b18fb852f785b1256b15b165b15b15b1b056b15b165b15e0f0e6b11b161,0xb0fad55b0b06b1b165af0e5b1b1866b16255b16565b1e05e3b1b165b11101131b11010131581a510010019191e20e0c31510010191191e35c3105b010e010e01,0x9010901013101710050500598515510e010e0101901b3e62b30b32b30b32b320e0b30b30b3b32b3b32b3b1b32b30b32b328b3a2b39b39b32b32b3220cab32b3,0x9b39b30b30b30cab32e0b3090b3090b3003b3008b30099232820909633656089859326233690b168989f4c600660388352523e1f4c55aa87227577544833a88,0x3e0522533a55f3ba872275775133133110b169960b3b3018813344a3838fd057fae8e15b15353503e05b1505b05c350c3fd0cb5c370503838538c30b55357575,0x35335335e2385c3353535e1c3c355ac37afd0cb783838fae577575c358c35385e28fd056857fd0cb758533522cafd05622caca2e2a2fd0562e18fd056828238b,0x12e1802e0ab12e1caca803e180338e13382282e332323232caca22aca83383883823232823e1144b214e2a2e24e02fd058244a44001e0441014ab209900b3b30,0x1b4411414aa22443e10e066330e03b2b2634b233663e16006603e16364663e04223e143e0433a4faf442e134fd2073e123354c320054b1350c305c3c33404300,0x3303e1523354c32553e04345544b144b13e243f145335a554e034e13fd2073322432e832e34ca2e14b1220ca22caca2e032023232e24ca2e6423e52e04321224,0x2fd0b91202e542fd0b92242fd058b144b14274b44f202e11012afd0b91129902b3b321b42122121242e042fd2092212044fb6140427442724afd0ba2e24e477b,0x44b0441014afd0ba0b3b301109901b441aa141442a24412045c31504235423245c35543b144fd20a44b171b1f143133b157754b0451015ac311044009901c341,0x551414e15a54411442244224f3e2e1b32b3224b32242cab3202e542ca2242b133b137732e1b30b32acab3b329902ca2b722b32b3242e092245b095b1022542e0,0x45b03523b13b152b1742e047757754b0499a9909900b1b104f4c4b794944b0b1b1443323254b02025b1b1300f3b3b103300b1303e1523254b023e042335b1b13,0x52372275335b0433b1b134f9833114f1411381e2331f14414f981b1f1412b11e1388381e18fae1e0304f1438b101138381e53811b01381f1431e141d91b11f14,0xe01e2b144b1184118f14b118b0b0f0611a112f0625102125ab209900b3b301f06f0611b01b05252a4fafa4b1e13f063535a233572275775f06f14f5cf06f06f0,0x222050f2d5b20225225b133553533272275775b0b0bf00f2db1b10f02f0200b1b10bfe1b1b0b1b044b1b1bfbf5882850205c3205c328505b1b1205c328505858,0x585852525285c325b1585b1b05285c325e1b1f14f5cf14b1f144fd20755c34b1f14f14b158853e0b1b1c322558b15b15c34f145535e0358f14b15813e01aa330,0x3202b00b00b01109900b3b30133100100b010e14220e1202203030e0b3b300308800834b1328e0b1b2b232433833033003403e14b500b0200400b00e73080e33,0xe102004242003387473300330e04d34d303884830800800303040310121b112181101131319191b31b31e20121010e031090109210b3212b3010171013001001,0x9191b31b31e209900b3b30184100b3b30919011b301322003310e02210e13120210020e1220303013e01aa330b001109900b3b301331100b010e3b3b3004b122,0x8e0b1b222882082e20232e23232e14b52e10e13e10e12e1003387473342e10e0303002203080e023202e13242082280030302021012121b11221022120b51090,0x109010b3212b3010171013181101121219191b31b31e1012e01910901b31b31e209922b3b32124100b3b30919011b3013e24b23e123f04332334b00e33300440,0x3e1402004404220033202203e100443e32f04233b20e03b0b00e0233002203e64b23e04b00e033004403e10440e04433b64b23e0b64b23e04343e04223224223,0xe22243b144b633b67b6b673e3c722433b6e13e1]) c l7 n7
  have l8_4:=lSF2 rd8_4 798 rx7 (dH rP 4495 26 [0x12be81aa2a202a202e31109900b3b3017712212210e422030b404220e322030b40e0b3b300422be8af6a22ab220b22e20232e23232e10e2330e02203be4342e1,0xe322030b40e0232022d32d3232420b522b5003030202122120b520b51129902b3b321721225252e11120025520e052e150b4502b3b30211212112121100800b,0x51091901b301b301e2a1101121219191b31b31e1001220219191b31b31e209922b3b32124100b3b30919011b3012212be81aa2a2021104b51212e14110e12e01,0x109900b3b301771120210e422030b40e0b3b300a2024b122be8ab1fd20eb22e0a22a20232e232324b5002e142020e422030b40e33e10e12e10033be747330023,0x2022d32d3232420b522b500303020212212210120b520b51129902b3b321721225252112e01120e02152120e152e150b4502b3b3021012121b112200b5109010,0x9010b302b512b300d7101710131e221219191b31b31e101219191b31b31e209922b3b32124100b3b30919011b3019b19a28929ab1b29220e0909393909022920,0x93a797339e22929e229292924929e2092939a90099202e132420a92a909090202002e10b12e10e3a0e72e10e270e030202e20202e2a2a200220e4220e3202e2,0x424200220e4202a22094a0e092e4402020e522030a092be89aa2a202e09909900220377392290e422030be0e4ab2220b2400b582e14202e00e422030a0422bea,0xfd20f2e30232e232320e2330e02203be4300232022d32d3232420b522b500303020259220052e09a922920b599229892002e272352252e152502050e02e150a5,0x2e09920e02e00292299292900b5909e0092090090909a9e009229209e2290909092929e229292920992e24242009209090902029b192a9b1ab2929a99a992929,0xe229292929224b592e09090939390e092e09033974793492e09e2092939a90099202e132420a92a9090902021012121b11221022120b51090109010b3212b301,0x1710131a1101121219191b31b31e1012e019191b31b31e209922b3b32124100b3b30919011b301e32121212121219191b31b31e202e012129191b31b31e2221,0x2e01290129012b3212b32121312171229922b3b32122120b3b32919011b3219292929292a2292e092929392902292e092e09722939e22929e22929292e092929,0xe12929bf9a920992e8b0922909092e594a2e09002e042e002e20232e2324292e094a2e49909902e13773922902e1442924be94a2aa424a4b22442e2990990022,0x3be43404b52e192294220033002203a43004e19e2b192a9b1ab292929299a9a9929292929a9092924929e2092939a94b592e09090939390e092e09033974793,0x99202e132420a92a909090202442cd24ab22e30e133002203be43924be94a2aa2299099002203be439229004e1a42e06633aa64b194a64b194a44af6a44afd,0x20f4e8a4a2299699646643bc4392296e144929292929092909292e092e09092909292e092e0932297229e22929e22929292e092929e1292909092992e7092290,0x9092e1929292929290929a2292e092929392902292e092e09722939e22929e22929292e092929e12929bf9a920992e8b0922909092e19092929b192929090e09,0x2e09a90909090e092e090e09700939e2292990909929292920929e2092909090992e24242009209090902022b43b1f323fd210a022b43b13bb433f32f320312f,0xd2113022b43b1f8cb133bb433f8cf8c0d3f7dabebca3e0b8e0b4e0abebcb4b2b43be7b4bcbc3d1bed1bce1b8b8b4b4bb33bb7bbbb7b4be373bcb4bcb4b8b8b4d,0x1d1f99fb0fd0cdfd0cdfd215f9a7b137377b177b877b47337e3b13737e0b27377bc37373e27373377bcb4b8b4bb33bb7e33377bb33bb7e2337e037c63e273373,0xb12b4b932353b13bb433b42a022afd0ce0ab4b4a7bc71713e1bc11b4b4a0b4b4b213be71b4b43b4e1bcb4b4b8b411bb33bb7bbbb71be373b41b41b4b81b400b4,0xfd217fd218fd0cffd0cffd219fd21a2b1b22b43e013b13bb422d1b4fd2102d10022b423fd21b433b0fb13d16f176f17d13d36363e0223e113e0d33f99433d11d,0x3d313fd217d13d1030302e1636d33d3fd21d3363630606e02a11232e162622b2525f17b26362e0553e0fb0422b83fd218b85b8220503262632626e022b227bc7,0x57533bc55b8b832e0b22b252e05b2b22525b2b22e155b42bb33bb2e152e1b85c0255b455fd21b2e4fd21e212331f03f0e2535b9f033f033e35511b1fd0d0fd0d,0xb13e2f7d3f103133fd21537141f0e323323f031f0e1551fd0d0fd0d0113fd219f035f030305f03fd0d0fd0d0fb13fd21d3e0fd21e433b022fd0d03030f03030,0x3e02e432e6f01c02e1b9f01232e3a23e5f9a3c6342c02e3f012c02e0a3fd21af012f012202f0132e402233212121172171e035215127171212112121172b2112,0x1b4115151212121212e0151a1f0612121e0211025252525152512272e112211221e421e551e95155151551b11fd0d111b1f1011331e031e071e0f0e110113110,0x22fd0d1112211921e05225b225e225252525275525252e0552bbbfbfbb2e15b87e055b82e0525252525525525e02552272e15775522552255225572b2552523b,0x153533b1bb3b033b4255a522571b487b8715b4b45e0b811b4b450b45b21b8373b41b4b8b411bb33bb7bbbb71b8373b41b4e2b811b45005f9bb8b8fd086f7efd0,0x862e032f0632e5f172b22bf2e111bff9bb82205522022b8bf2fd22122022f022e1bf21553551f0e53115fd0d25b1553355b1f101557551351b055355351f0e25,0x25e5115115f7e52255fd0d25bffd2215e522fd0d2552255225e01171b411717171717171b1711b117177b41b41a1a1717113117117101107bbaabb7e11b47e01,0x1b47e017e1c67177117e01a17711771177b21101b11313e0b12fd0d3bb3022d1f17211fd222b801221fd22375b487b47512b41b455b4b81e02b41a5225e0b42b,0xb33bb2e2b42752e1b45c0525b4b222b4525e01221fd22421e4311fd0d4fd22511b171e031e0b11e071e0311011311011f0e1e1b9fd04f1e751fd0d41e3fd0d51,0xe10fd223a1fd2241b04122fd0d411fd04f011901e022afd0d62e21b32b32e4a2b133b13a7c67a33b3202e0b322a2c02e0f17b9b3b7b32e0a2e0ae02fd0d7b32b,0x3202e30929b3b312213113b13152b17a2e0a77177191ab022922b01b0b7b79b79b7e0ae29a9b1b1b9fd2264b04b0aa09090b10b1996b7b76713133bbb411690b,0x1013b771b7b43f17f17b7b733bbabba117abb71937391a13318998e068bb67575bbfb23368b0b1b152825bbb228b98833bb55fd226bb872275225833bb88b08e,0x12123b43e3211511352372273133fd22837141b4322322b01b0113b4b403033b1b13fd229433b03f10fd22a330303030b1331171b411313131313131b1711b1,0x17177b41b41b113171b11131171e00110b133b17b1b171b47e0113731b0b173b18313b111033011b17113b131b1177b51101b175bbb87bb7518bb1bbb41e08b0,0x1b1522533bb55fd229bb8722752258b488bb38318b018bbfd22b881e9fd22a11f101efb081ef30f101ecb1f10f10b11e1fd22b1e18181e1f101e38101e4b41b4,0x11b111b111717171717171b4b4131181b4b41b4b41b41b4171b411b41e0b47e01b41b41b4b417b41b41e0b4fd22cb9b9b87b8fd086717717fd22db9fd086fd22,0xe71771177168bb6337171bbfd22c600b10f17f1713871bbb4388bb1fd22f1fd217f9b800833bb87bbbb718373bb1b4833bb8bbfd2308871bbb47bb7158bb5e0b,0xbb8500501331bb11fd23133bb87bbbb71331f17f1788fd218b85005bb383881b117117b113377171fd22d717e0171131e0b1101177ce1171b911313137173131,0x3177fd2191f7e1717181131e07101107e28fd2303388133177813731713317bb7bb7b13837b9b13e07c6b97b9fd22e73387b13037b98c08338bbaafd0d8bbfd0,0x86bbfd0867e083388388b938383e388fd21aafd086a8338e0303808833883383e11f172e0f171b4b133153513272271771f561b4022bf22010f17f17b1bfb1bf,0xe0fd210fd222b1b1bffd22ff560bf0bffd232f56b0bfb0bfbf0f020f020b10b1e062bb6bbb87535325562b02b12b252e05bbb22e0bbb4fd232bbfd21b232552e,0x152e1bb5c052352e182fd23322]) c l7 n7
  have l8_5:=lSF2 rd8_5 798 rx7 (dH rP 4165 60 [0x5285f0e25285f0e25e2285f0e25b185b158588b1f101f10b11fb1fd21d55fd221fd223b1f10f10b158e0fd23055f0e2028503e0b1b1f1022558b155028205f0e,0xb15f10e055855fd23355f0e58585b058f10b1585028205f0e5b1b112e01f17b42525f17b2232e155255131332e13133fd234371b81b42e30105533223fd231b8,0x5b8220502e33202232e1325225b225e225252525275525252e0552b133b12e15b87e05522525252525525525e02552272e153b15502e05522552e052572b5552,0x525b15b85b1b8b2557cf5b875e275757575b8b87e0535e085bf5b85b8575b45e0ab8b855b4b8fb2bfbfb47b4fd06075775b85bf575b85e27fd235bffd060fd23,0x67577557755b157557b177575fd235533757e0575355b1575577ce5275ce25e2275725252577fd21e55fd2247e183838fd22b522575758fd2335385575755b07,0x2e052725752252e7c027c6f057f05fd23623273382e3c02c02eb72e5c02ed83382ef2003a063633a3669f2d93603a0636391636e036fd2376e133663360636ea,0x336636e53b2bf3636136e0166166b3b366fd238663314b13e01ab13e0a00343b0303a003303313e01ab13535ac33a3e155116c8c8663939fd2376b113311551a,0xc811c3c8c36fd23836c83c8323a233b34b13e0b3ab13e0a0034223033022b3fd0d9b3fd0d9b3b3c83b3233b3ab12636aca322322b3b369963e1b322b366331b1,0xb13e01b1b13e0b1003b13b13033003b103312123b13e2115116596b1b3b3b11331e066b3b33b1fd239331ef4081e081e0b11e001ecfd23911b11ef10b11ef00b,0x11e26b1b161e3b11e1b1b13001003bf3b1e000bfb1b0b1bf0b1b100b1b10b1bf1bf232b11b16691535196b1b3b3b11771bfb1e1bff2da66b1b15b1b15b130503,0x8506b15b1605b153885b15388506b15b1605b185385b1356b15b165e26b15b165b15b15b186b11b161c3fd23855c3a6b1b1658853e066b16b155b16565b1e05e,0x3b1b165b1b2b2f048ab2aab2a4b2a44aa4a44b2ab4b2ab4b2e14aa4b14a4a4b14c84b14b14c84b4bcbc4bcb4b4aab2e04a4aa4c844ab4ab4a4da4e0b244b24f3,0x444b24b44da44da44a4ab44c842e34befd23d44f61433442243bc43224ab14e033442243bc43b2b2a224e42e0b2b2befd23e4b2b24b23e14c9472e14733b4747,0x33b2b222ab242244334c822a3ab432e13232e232324232e232424fd23f22fd2403e32c8266da636afce6e0cd6e006e0cd6e006e2d163646e34a46a6146e01661,0x66b3b366fd241664ada3e04afcf44fa40440043cd340b53f034334fd23f14b13554455116446649a946b11f0341155144114e06fd241464e12424b34b34b3b34,0xe0ada2e344f4a03303f014324fd240b34b126622b3b369963f0143b322b3662e1b2e0be42244334b222f233b2bcfd242b2b23be2e0ae0fd24333fd244c822c83,0xbcbc3b2e0ab2ab2b2a22a4b2a44aa4c844c8b4bcbcb4fd245b2b2fd0dafd246fd2472e2ab288abeb2b2f04ab22e1b2b2ab23e1ac9a72e1b2733b4b27fd248a73,0xb238b2e12a2b2ab1b2b22a2e0ae033ac822a3ab432b22b22b12a3b12a3a2b12c82b12b12c83b42bc3bc2b4b2fd249232b222b22fd0da232b22c8fd24a22fd24b,0x3e32c82422b22022b22f084a2b2b24f26a421b20220a114a4a2e21a1ae12f312a141aa4aafd180b7ab7f8da4e0b7b74c744c7b7b4ab72211af26d01c51a00990,0xb3b301b4b41aa42b224fd2433f75f903fd24caa63c9b063b6b22323c9b22b626f5536c7f913e043df3b633b6c7b6b63e2c9bfa3ae0c9372273e1b03b0036603,0x60633606603e3422b23022b2a24fd2443fa5fd1c16c93b060cdc9fd24db63b2322b622c93b22332630322622cd3b2a223c9372273e16fc036c7fd1c23e043df3,0xb633b6c7b6b63e2b03b00366c9303603603e0cd606603e1c933c9fd24e3e11a1aa2a2b72e4c72b72e2b72a2e011fd24f2fd250a121a2211209922b3b3212b41a,0x2e0a24a342b22fd181f8e323263c9022a2ab06422b2bf022b2a24a3f71f691b06fd2514b22b2b242b2243f95363e0a3c9b06fd252fd24c202a203602fd253646,0xfd245fd24936f86fbc36c7fd1c33e0b63c9b6b633b6c7b6b63e222663e1a3e0c933f333f65036e0ac9c9a63a6633606603e12e13c9fd25433b62b622aa262622,0x322646b2b226b2b226c7b22e0b623b62b6b623232e0663e1b22b2226e1236266232323234fd23f3fd246fd24a23e0f87f7633f8ffd1c43e043f96343f083e622,0xa3b1aa7f08f0873e2fd24d3fd24e3e1f5b3f660303c3a22af08f083fd25143b0003f08003303e1f08f08fd2533fd2543322f0832ec324fd2402fd247fd24b2e1,0xf64f6722fc7fd1c52e432323232e0a2b1a23e5bd2bd2202ca2e0a2e10232323232e4f9c23242e2cf23b22b2f152f15dff02f02df2e1bfcfcfbf2e4f152f154f0,0x2f0242e1b8cfcfb8fd2562e0fd2572e0f0482ef40b222f1524e12e14cf4b82eefd2582ecfd2592e14f024f022e3f042eb32e0c92e872e032e8f152dff02f02df,0x2e1bfcfcfbf2eefd25a2ecfd25b2e1dff02dff022e4422fd1fe4334e02f31244f083fb3432e04aa4e22244fd25d4b7fd25eb2b72fb4f152f154f26a4e7fd2604,0xb74e0ddf048b7fb4f9c4f264fd2614c94e0c944fd262f19f314f194fd2634b74b7f15e0ae04e6fd2644b7fd265fd266b7f26b7f8d4b7b74c744b7e24b7b74c74,0x4c7b7f26f26b74fd26744fd26844b74b7b74c742e04b22e1dddd4f5df044c943434c9472fd26a2f31224fd26b7f0843b7747b73dddd22b7b24f5d2e0f1524b7b,0x74c722b7e22dd22a242b72e2b72f2624242e242424fd26c22fd26d44b74b7b72c723e04fd26efd26f4fd270da44fd2724e02243fd273434df4fd243b14e03f04,0x34b6c94b6b643fd27443fd275f90c74e0b6e144c7c9fd276c9dafd277da4c9fd279b6c9c9b67b62b62b67b63c97b6733fd27afd27b33c7f914c7df4b633b6c7b,0x6b6c73c7fd27c343df3b633b6c7b6b63e2b633b64b6b643df43b6c9b6b6c9b6b63b633b6c7b63e0234f04422f04b64c92b62c94e12243d4434df4fd244b14e0b,0x6c9343f044b6b643fd27d43fd27efd1c1c74e1f044f044b6c94b6e044fd27f44f044b6233b68c7f04b6b232b62c9f04b6c932b624f04b6c9c9b67b62b62b67b6,0x3c97b6733fd280fd28133c7fd1c24c7df4b6c933f04b6c7b6b6c73c7fd282343df3b6c933f04b6c7b6b63e2b6c933f04b64b6b643df43b6c9c9fd283b6b6c9b6,0xc9b63f04b6c933b6c7b6cfcfbce0fd264fd25dfd27433fd27d7f4bf4b743be4773e1bebcfd284cfcffd264befd285bebe23bee02b22fd286fd287faafaa4e024,0x2fd288fd2894343f232f23244773377becfcffd25dc633c67e13be7e037be7e02337373e2737337337377327732c633c67e13be7e037be7277327737c63e27c9,0x33773e07737e027e027e03e04cfcf4bcbc44fd28a433442244be4cf4bcbc4e03347447347743bebebcfd28b4e0bebe4e377cf7e0c077dd773e17c97e02727e43,0x3774cfcf443347e137737373e27373e0733743347e137737737c63e37732e3b2e0fd265ddfd27a33fd2807227377322b2b2fd28c2f522fd2654f5d4334f2322f,0x233bebe3be22b2e0fd28d22fd265fd25efd266fd28e33fd28ff2322f233bebe3bcbcfd290fd291fd06afd06afd292fd2932e0b2e1fd25efd266ddfd275fd27b3,0xe1fd27efd281f2372e1f23733be7be733b2e02fd2942e0fd25efd266fd29533fd296f2322f233bebe32e13232e23bc232bcfd297fd298232fd29922fd06a2fd0,0x6a232cf2f23fd29a22fd29b3e32f232e0a2ab72fd29c2fd29dc7b7b7c72e1b7cfcfb72e4b72fb4424fd06ffd06f42e1b8cfcfb82e7c72b72e2b72cf24232e232,0xcf2fd29e2e1ae0fd29ffd2a0fd2a1fd2a2c7b7b7c7c722c7b7fd284fd28bb7fd28d22b7b7f5dfb4b7e1c722b7e22e1c72b72e2b72cf2b7c92b72c922f192f192,0xb72b72c7fd2a322fd2a4b7e32c722b222fb422fd2a52fd2a64e12e14cf4b82ef02fd2a72e14cf4b82e14b6c94483e02b624df4ab144b643834b6c94b6b643c64,0x3e0422fd2a8442fd2a9244fd2724e02243fd2aa43fd28ef8eb74e0f04334b6e14e1fd2ab33422fd2acb64c92b62c94e12243fd2ad434df4ab144b633b64b6b64,0x3c643fd28ff69b74e13f043b6e144fd2ae44f044cfcfae0b7b7c733c77f4bf4b73773cfe0bebcb7cfcfb7be3fd2af3e0befd2b0fd2b12b22bebec7c7fd0ddfd0,0xdd4242fd2b2fd2b34343f232f232befd2af747b7be87223e2be22bc4b72fd2b42b74fd28a4334f2322f23fd2afbecfcfb4e0b7b7fd27c33fd2827f4bf4b73fd2,0x857e0be38bebcb7cfcfb73fd2afbe3bebefd2b5fd2b6fd0defd0defd2b7fd2b82242b242b242dd43342e137732e342e242e14232e23242e242e1442e04b6c93e,0x34b6b243b144b63e14b6c97b6b673e1433433c7224334223224223e22332b6e13e1224b2b14b6c94483e04b6c944b643834b6c94b6b643c643fd297b24fd2b94,0xfd2bafd26e4fd26f4c72fd2562fd2584424befd2bb4f43243f953e02242243fd2bd432332b6c94b6b643fd2be4344fd2bf44fd256fd258fd25afd245dafd249b,0x64f048833b6c9b63f043e0b6c94b6b6433fd286433fd290fd29833c7fd1c3b6c7fd2c0c9c7c9b6c9b633b6c7b6b6c73c7fd2b53b63c9e0b6b633b6c7b6b63e2b,0x6c9c9b6b6f19b6f19b6b6c9b63b6c9c9fd2c1b6b6c9b6c9b63b633b6c7b6]) c l7 n7
  have l8_6:=lSF2 rd8_6 798 rx7 (dH rP 4668 9 [0x24fd2c22d42f042e442e2cf232242b142b633b62b6b623c6432e442e2b6c92232b6b623242424c9fd2c3b6c7fd2c4b6c9c7b62b62b6c9c9b6b6f19b6f19b6b6c,0x9b632e0b2e0b63e1b64b6b6433fd287433fd291fd29922c7b2b633b6c7b6b6c73c7fd2b63b623b62b6b623232b6c9b6b6c9b6b63b633b6c7b622b22b2fd2602d,0xf33df2e13773fd2c52dd2e2fd260be22fd2c62e3fd2be2e132e1fd2c7242232e1427474487473e044cfcf44cfcf442be24bcbc33433442242e14b2b24e033472,0x27347e0438cfb2cf2244bc224e1322344fd257fd259fd25bfd246dafd24ada4fd267fd26c474f084f08474c93f0438334fd27fc9fd28333fd28874733fd292fd,0x29a33f8ffd1c4fd29efd2a3fd2a7fd257fd2594fd2674f08e1443f0434fd2ae3fd2b2fd2b7343f96343f08e03e644f084f0844fd2bfc9fd2c133f044c93fd2c7,0x434f08f043f08f0843f083e1224f3d224f3d2f3d2f3d2e2f1922f1924f08f042f3d232e0fd247dafd24bc04fd268fd26d4c93e14c933fd289c64c633fd293fd2,0x9b22fc7fd1c52fd2a42e04fd26843343fd2b3fd2b832e1323232324c9232c932423e1b6473e0b6473e0434332234223e04223e04df43b144b63e14b6c97b6b67,0x3e3b74e03433b6e13e32e0b2e14f5ddd4c93e14c9472e14733be74733bebe22b2b22f9c2e04f5d4334f2322f233bebe32e13232e232324c9232c922f192f1923,0x2424f0422f043e32f232e5f9c2e3dd2b7e12e1b7e12ef81c92e032e832e072e0fd2d02e1b7e12e13e0b6832b62b78b6c942b624fd279b6c98b67b62b62b67b63,0xb77b67338833b784b7df4383e0b6c9c7b6b6b73b7b734383b633b6c7b6b63e2b633b64b6b643843b68b6b68b6b63b633b6c7b63e0b6832b6288b6c942b624f04,0xb6c98b67b62b62b67b63b77b67338833b784b7df4b6c93e083c7b6b6b73b7b734383b633b6c7b6b63e2b633b64b6b643843b68c9fd2d1b6b68b68b638b6833b6,0xc7b68822c78b6c9c7fd2d2c7fd276b6c94c922fd25a4b633b6c7b6b6c73c783b68228e1c9f43b62282282b623b62b6b6232323e0b622b67b62b62b67b6387b67,0x33223e0b622b6b62332423b68c9fd2d3b6b68b68b63b633b6c7b6b622fd2d4b622f04b62e0b62e3b628b62b62b62b62b6227b62232e4c92e1b633b62b6b623c7,0x832e3b622b62b6b62e2b62e232b6b62232e1b68b6b62b6b63b632b62b6883388f04fd2d0fd25bfd26c7f08f08783838fd2d1377383837387f083e67f08f0878f,0xd2d3338837738f08837f087383e12f3d2f3d2e58f0882823882288f0422fd26d833838832e132323232823232823e1ab1b27fd242fd248ab1b2e07ab2af79ab2,0xe0aab2ab2ae2b2ab2ab2b4ab4bcb2e0ae0fd2d5b1ae1fd2d6b1c87f34b1f34b1c87b4b4bc7bc7b4b4aab2e0ae3c8af34ab4d1ab4ad1b2fd2d7aab2e3f34b2b4b,0x2b2b4c8fd2d8af34fd2d9ab4abcab4bcc8b4b24fd23d2e1b2e044b14b2b244a4e6bc4b4224e033442243bc43a224e4b2b2befd23e22aa42244334a22b23b4b2a,0x3b2e12aa2b13a2a3b12c82b12b12c82b43bc2bc3b442244334c822a3ab434232e232424fd2da22fd2db3e32c823366fd2d5f384bea46fd2434669f2d9a60cd32,0x366cd0fd2d6fb94be4a9166fd24446e0a6fd2dc6e036e006e0a6ebd1fd2d7663f3566fd245fd249646e0a6e0a6ead16d1b2aa6a61a6e0166166b3b366fd2dd66,0x443e05b0b0050c3a03b040c8a003303af03fd2d8aa3f1e14b13fd246fd24a34fd2da5ac3a5ac3a4c3a44c8a44aa4af03af0355116c8c866a9a9fd2dc6b11f03f,0x311551ac811c3c8c36fd2dda6c8ac8c82f3d2a4d44ab3f1db3f1db3b3c8a442e062e060caa022403303af01fd2d9aa3f58b34b12fd247fd24b24fd2db6acaa6,0xacaa4caa44aa4af01af0122b3b369963f01f013b322b366abebeae6b4fd2deb2ab2b2ab211b199b1c8b3b3c81b4b41aab21aab214a4aa4c844ab4ab4a1ab21aa,0xb3b3ae04c966a4e0a4aa4a46b149a49a46b199649a946b146644bc4b44a4f6aa4fd2e049449a4e9a4a6e144b2b2fd242fd248ab2af79ab2e0aab2ab2ae2b2ab2,0xb4b2bcb2e0ae0fd2e1b1ae1fd2e2b1c8c8f34b1f34b1c8c8b4b4bce1b4b4aab2e0ae3c8af34ab4d1ab4ad1b2fd2e3aab2e3f34b2b4b2b2b4c8fd2e4af34fd2e5,0xab4abcab4bcc8b4b2b2be8ab2e0aab2afd2deb4b2bcab2b2ab2b2ae2b2ab2e1b4b4bce1b4b4ae0fd2e6b1ae1fd2e7b1c8c8fd075b1fd075b1c8c8b4abcb4bcae,0xb2e0ae3c8afd075ab4b2b2b4b2bcb4abcabcbcb4bcbcb4c8bcb2fd2e8aab2e3fd075b2c8fd2e9afd075fd2eaa4aa4a4ddaa1a14aa4ab24e4f1d4e0f1f4b44b4,0x4ab249944b3b341b44114aa4b249944b3b341b441441e1aaf5d1a11a119191b31b311a11a4ab2b21aa1a919a1b3af34f1d1ab3a1e1ab2a49944b3b341b441919,0x1b31b31e24ab3b3a919411b3b411b11a1b11a1a11a11aa14a19191b31b311a11a1aa4ab21b19a1a9b11ab3ab1f1d1b1b3ac8f1f1a1b41a1b44a1ae0b29191b31,0xb31e249944b3b341b4414ab3b3a919411b3b41fd2eb4f04fd2434c966fd2e1fd2e644a4fd2ecfd2ed44a4e4fd2ee4b44f4c4e1da446b146644fd2ef4f32a4e06,0xe1446b1b186b16b16b16b16e6b1b16b1e1fd2f0b1b1a6b1b16b16b16b16b16b1b1fd2f16b1b1b44af4c46b1b16b166b1f32afd2f2a6b1b16b166b14f4c4f4c6b,0x166b166b16b1b16b164daa4fd2444c966da4fd2e2fd2e744a4a4b264a464b24e5d44b44f3b4e06b14e0da46644fd2f34f8ca4e1da46f4446e044fd2f444da46b,0x16b16b16b16b16b16b16b166b166b16e2b1b16b1b16b1b1a6b1b1b26b1b1a6b1b1da6b1b16b16b16b16b16b1b1fd2f56b1b1b44af3b46b1e0da6b166b1f8cafd,0x2f6a6b1e0da6b166b14f3b4f3b6b1b1fd2f766b16b16b1da6b1e06b16bcbe7d1d1bcbcabcabcb8b8b4b4fd2eff7cf7cfd2f3f97fd0e3fd0e3f974b4bc4bcfd2f,0x8b4e2b8b8b4bcfd2f9b2ab2afd2fafd2fbfd0e3fd0e34e0b24b4fd2fcfd2fd4a4ac84c84e0b4e2b8b4b8b4bcb4bcb4bcb4bcb4b4bcb4b4bcb4b1bcbcb4b1bce0,0xb4b8b4fd2feb4f7cb4f97b4fd0e3b4b4bcb4b4fd2ffb4bcb2b4ab8b2b4afd300b8f7cb8f97b8fd0e3b8b4bcb8b8fd301b4bcbcb8b2b4ab4b4f97fd302f7cfd0e,0x3fd303f7cb4bcbcb4fd304b1f7cafd305b1f7cab4bcbcb4f97c8fd0e3b1f97c8fd0e3b1bcbcfd2f84bcbe44b44b8b844b44e6bcbc47d1d1bcbc4b84e9bcfd2f8,0x4b4bcb44e6bcbebc8b8e04b4b44b14a4a4b14c84b14b14c8bcfd2f8bcb4e14b8b444bcb44b444bcb4b4bcb4b4bc4b4b844b4d44d444b4e24e6b84b44fd30644f,0xd30744bc4b4b44bc4aaf9c1e69191b31b311a11aab2aafd308afd309a99af3cb3b3f3c1b4b411aa9191b31b31e29a191ab31ab3f341e2aab3b3a919a11b3b41a,0x484aa466aa46b149a49a46b14a99649a946b146644fd2fe4b44a494a494a4e4a4a9449a4e06e14e0aa4a4866a4aa44fd30a4a14a414a4e5b44b44a1169964b3b,0x341b441144144a466b3b344fd30b44a4abe7ae3b2ae1fd30cb8a11a99af3cb3b3f3c1b4b41b8ab81ab81ab4ae3b3b34a4b2aa4a4ac84a4b4aab4b4ab44bc1b4e,0xb2b214b4e041b4b4b214b44aa4c844b4aab4be7b4e1b8b411fd2f2aafd2f6fd0e4fd0e5fd0e5fd0e41fd2f9b4fd2ffb4b41b41b4b81b4aab4fd30dfd30efd0e,0x5fd0e5fd30ffd310b248664b24fd079a4b246b264b2b24b246b144da44a46b144644da446b146644fd3004d14a4fd311fd2ec4fd2ed4a4b24b24e7fd3124b44e,0x16b246644b24b244fd31344fd245fd249c966a66a66fd0796f436e7d1fd2e36d1fd2e8b2e064dae04a6a64daa4a6f4446644fd2fa4d16aaf44f3cf446a6aa6f3,0xc66ad1afd30da6b2b266f346f3466f446d16daf44fd31466da6da6a6ad16f3c6e24aa6aa6ab26b2da66f346b266b26b2e0c966a66a6e6b2b26b2e264a4a64664,0x4fd2fb4b86aa6f3c66ab8afd30ea6da66da66a6af3c6f3c644b2be44ab244bc54c044a54b445ab845b8b84e8b2b247554b4b2b2554e754b8fd301445c0b4554e,0x5b444fd246fd24af048ac3aac3a4c3a44c8f1faf1f44aa4af03fd2e4af03fd2e9c3e04aa4b14f1f4f1f4b14b14daada4a4fd2f4b1fd2f74f0efd2fcfd3024fd3,0x6f03f0eaac3e04a4af1fe044adaa4fd30bf03afd30fa44f1f4f1f44fd313dafd31444da4da4c34c34f1dda4f1ff1f4f03f1f4a4a4d44a4b14f1d4b14f1d4a4d,0x44f3444f3444f1dda4d44f01fd247fd24bf048acaaacaa4caa44aa4af01fd2e5af01fd2eacae04aa4b14a4a4b14c0fd2fdfd3034fd307f01c0aacae04a4aa4f0,0x1afd310a4da4e0da4ca4ca4a4a4bc4a64b134fd0e664b134fd0e64a4fd3154e8a3e0664b4bcbc4fd04b44643da346b146643bc43a4e0b446e14e2b46b16b16b1,0x6b169696b16b16e6b1b16b1b19b1a6b19a6b19a6b1b16b16b16b16b16b19a6b19a49a99ab19b16b1b1669a9a96996b166b14f4c4b46b166b166969b16b161b11,0xb11b11b11e2b11b116b116b11b31b311b111b11b1a1b1b1b21b1b1da6b1b11b1b3b11b1b3b11b11b41b11b441a16b11b19ab1b31b31e26996b1b3b3b11b4416b,0x1b1fd316b3b3b16b119a6b111b3b116b16b16b16b1b186b1b1b26b16b1b16b1b16e6b1b16b1b16b1b1ab1fd2f06b14daab2b246b1b16b166b1d1af1cab1b1a6b,0x1b16b16b16b16b16b1b1f1c6b1b1b4b1b2b1e06b1b166b14b24b26b1b1fd31766b16b16b16b1b16b16b1ab1ab1c3b1c3b1b1f1fb1ceb1e3f0eceb1f0ecedaac3,0xab1af1fb1b1adaab1fd316f0eaceab1c3f1fb1b1fd317aadab1f0ec3cec3b1f1dc0b1cef1fb1f0eceb1ab1ab1e2ab1f1db1cab1f1db1f1ddab1c0b1c0b1ab1ab,0x1cab1cab1e2c0c0b1c0c0daacaab1aab1c0ac0ab1aab1c0cac0cab1ab1a44b22e24e02fd0e7244af5d114ab209900b3b301b4411414aa224433c926234b22323,0x603f4c34633cd336006603e223234b22664bf4e0372273e343a3223233242234372273e3c93f3b34633606603e166434334fd3183e122f9c112ab222fd319299,0x2b3b321b421121a22fd31a2fd31b4242e0a233c9663b2b2634cd3360633cd336006603e163646634223e143e0433a4e02e134fd31c3322a24a2232e1c9662b2,0xb2632626622323626466223e2233f0434b13c3c334a0430033cd330b53e223e04fd2da3e04224474473e243fd3183e1a224e034e13fd31c3322432e8322f0424,0xb12caca22a232023232e24fd2db2e1423e52e043212f9c1a21e69191b31b31e12e00d00d009900b3b301b4b411009191b31b31e2901910b310b301e200b3b309,6712046337]) c l7 n7
  have l8_7:=lSF2 rd8_7 798 rx7 (dH rP 3678 86 [0x52cf75b2b225522ab2b22a2b8be55b4b4b0bfbfb072275fd31d7e0b85b8353070477b85b8b455b4b85fd31e5b85b80405fd31fb2b2bd223242fd320bd0303020,0x2e0b4fd31dbc202bccfb8b4b8fd0e85b8fd07eb8fd3212b855b433b4b8bcb4b4bb33bb7bbbb73b87e0b83bc532070572b8bcbc5252b8b4b4b8b85fd32252b820,0x5e0fd323b8b8f18b8b8d0505fd324f180f020f020202b8fd0e8b42b255b4b4cfb8b4fd0e8b8b84b4b485cf2e0b85b255b4e00f02f0200220fd0e8b8b433b444b,0x4b4433474473773b8b84b4b4455fd325b8b8f16fd326f161bccfab221500b8fd3275aa0e233b8bccfb85b8b2252cf2005e100b8f184545fd328f184f024f02b0,0x2b02b8fd3272b442b825e02b41fd31eb4cfb41fd322b4e0fd327b85b4b8bc43552254b4225e04b4525b44fd3294f02f024b022b0fd327b8b4e17b4b43b8b83cf,0xb8e0b4b45fd321b85fd32ab8b8f16fd32bf166336b00a600606603fd31fb03a2fd256fd25aab2b22b22020e0d00d00e2f400c40e2220bffd323fd325bf0e0d00,0xe0c50e2220b80fd32a02e100fd32c00b033a0e1b0b000b03cd3b00b53fd320b0352fd257fd25b5c3c325252b0b00e1b0b000f40b0c4b0b00b05fd324fd326505,0xb004c54b0b044f40b0f40b0b04b05fd328fd32b5b0e00fd32cb0022b0b0d1d1b8bc7b8e15b85b8cfb85252fd07eb84545e0fd32db8b8f184e0545fd32ef184f0,0x24f02b02b024e0b8bc542e045b25544fd3294e22244b8d1d1b847b84e0b8b84454454e3262e060e0b0e02b0202e2b02b042fd258b2b2202b0e0202b02e2b22b2,0x204d040c504f4040b002204fd32d4b82e002e100b00b00b0b0fd32f22b00b00b00b002025b05e0c3b0b0b585b0b05b0b05b045b0b054b05e22fd2595c325e22b,0x5b0252525e14c5c54e3f4044b05fd32e4545b04b054b0b0fd32f54b05b05e12e05b0b045b05b045022a2e00e3f0c0b40b4124fd26a14a2a01a142e009900b3b,0x301b44112002c509900b3b301b44100fd3300e0a0a00b000b50e2b40b41a4fd26b14a4a01a1440c50b3b3009901b44110e04c50b30b30e09901b44117fb371b4,0xb47b4b411b4b4a2a2d0b4110b7b700bbbb01fd3317e0b41b4313272477b41b41b4d010032b40e0fd0eafd0ea414141b42421b9b9aa030302020e12be20ab2048,0xb8040e32b5200f0c0b4174714a7a011401109900b3b301771104100b3b31100b8f27f36fd331bc020b2fd25db4b8441b4fd07e440b411b433b4e1bcbb33bb7,0xb4bbf27bbb4773b47e0b43bc130272170b4bcb2b4b41212b4e0b8b4e012141410b4021e0b9b909090b30b34e18142dd241a4b4b81109900b3b304b4433b44b44,0xe0334744f4544773773b4e144b4411441e12e010019191b301b301e22fb41a21a110119191b31b31e10c5009900b3b301b4419191b31b31e200b3b30919011b3,0x1b4b42e2b0b0b42bd2b433b4b2fd260b4e01b41b4221e1b41c51b9b909090b30b344144bc43114b4fd332441a44001e0441014b4fd33309900b3b304b44b444,0x74b44e1fd09044344344b4e14b4144144030a00b00e0fd3340e0b510b5010cd00b9031a4fd26c14a4a01a140040c50e249a90e01b94110e04c500110e4949a01,0xb9410e1200fd0ed20b50b30b30b30b30e122a2e00e2b903b324fd26db34a2a0b3ab342e009904b94b7b32002bd09904b94b7022a2e00e32b5200f0c0b403124d,0xd14a2a01a142e009900b3b301b44112002c509900b3b301b44100101a101a00b5b510010901090b300101b4101b41afd2621a41a110119191b31b31e10c50099,0xb3b301b4419191b31b31e20e0fd335b3b309019011b301e200f0cfd08a100b300b51091901e2afd2631a41a11011b31b319191e10c500b3b3009901b441b31,0xb319191e200b39b301b3011901b4bc7b4e0b9b4faaf27b4e11b41b4fd264b4e01b41b4fd07eb44141e0b4e01c51b9b909090b30b34e1bc14b4fd336441a114b4,0xfd33309900b3b304b44474b44e1f454e1b4e14b41441441e100b5810010e0fd33710e0110b5911901e2afd2671a41a110110010019191e10c50e39a9001b9410,0x10e0191191e30e010e0101901b30b30b300b5b3e30b30b3e10e0b30b30b3e100b58b300b309b390b30b30b3afd268b3a4b3ab3b30b3b39b39b3ab3b70bd00990,0x4b94b79b39b30b30b309091e100b581001091901b300b510b301e2af5d1a41a110119191b31b31e10c5009900b3b301b4419191b31b31e200b3b30919011b301,0x2e04b12f042822beb2b1b20e23e10e12e10033be74733bebe220be202e00e422030be02e10232e2323200232022d32d3232420b522b50030302024b1b2b2f048,0xab1b2b24b2ab200b2a4b0b040aa00440ab4ab4b0e00e24a4a0e14b14b1004b4bcbc4bcb4b400b0e00e7b40b40e0440e04d34d304b04b00b500b500a0a0404a22,0x330220e2302020e020e122030fd3380b1bffd26efd276b1fd2ecfd2f0bff2d00fcbb00e1f400c40e5bffd339fd33abf0e0b00e8fd0ee0fd33b0e4f2db20fd3,0x3c0b2400b58b02004002b020e7fd0ee0fd33d04fd24cfd26ff2dfd2ed44b0b040f02f0200440f2dfd210f2dfd0ee0e24f4040b5004404fd33e4fd0ee00440e04,0xd34d304b04b00b500b500f020f020404422b093390e2342204b0b00e0230042b5240f0c3b0439a4fd27994a4aa9b0944b099049a940b00b1b104b94b794b0b04,0xb09099004404b04b7449e24b0b5890e099b00909b0909e0094ad3b59d30a9b79b79afd2729a49a99a9e34909a9b7b0e0009a90b5004404b94b79e10909b79b79,0xa90a909090404b13fd2737b1fd2eefd2f13f32f32a2a2b0b00e0f0b3c63b50b50b1b1043f38747734f0bcdbc773e30b0b00f38fd33ff380fd3380e0d3d34e02,0x42b5b50e030344020200bebcfd274fd2ef3fd33eb93f0bbb443bb3bb7b4bbbc36363bbfd339bbb9bbbb7bbbb73773e1f38bbb00b00440b003bbbb63630606446,0x43fd340346b176044cd3e1604f1144643cd346006604bb4347b44bc3bbf384fd33a4e17447347e043bc440b4fd33804b0b03b04beb4fd27cfd2f23fd33bb7fd3,0x3fb4b90bbb9b13d47b1d4fd2f53f8cf8cfd211fb9a2a2b0b00e03300b1b103d47e0d43fb93e3477cdd4cd0b0b00b80d40e0d3d3b0b04b9b4242d4b2b5b50e030,0x3440202003b4f0bd4bc030cdfd27dfd2f3bbf0b443f29fd3420cdbb33b4bb3bbf0bbb3bbf0bbbbb7bbbb73bb7e0bb3bc6303e0670bbbbcd6363bbf0bfb9bbb00,0xb00bbf0b440b003bbbbfd343bbe16bb0363bbcd0606443e0643fd344346b14f114e060343cd606604bb433b4434d4434e174473773bbfb94d44e1fd34644bb42,0x3d404b0b03b040cd310fd282fd2f60b9bbb90fd3470b50b54b5cd800cd0b50e0b5b54004de00b50b500b50b54b1fd24dfd24efd27ffd283fd2dcb1fd2f4fd2f7,0x4fd318f72f6800fd1c7f924b0b040b5e10fd074f7dfd237fd074b0e00e24b54b5004fd074fd342fd3434fd346fd074fd07400b0e00e1b50b50fd0740fd347004,0xb54b504b04b00b5b50b5b54e1bc4fd348fd34944fd34a4bcb54747bc4fd2f87bcbcbebe4fd0e84e374474bcbcfd34b4e6cfb4fd34cb4fd0811b8b4b8fd34d205,0x5b4fd34e0211bcfd34fbc2d02fd284b41212b8b4fd350b4fd351b41fd34b1e0b4e2121b9b4b4faab4e01b41b9b909090b30b3b4fd34bcfb8d1d15252b4b4fd35,0x2b8fd3534545e0b8b84e0505b8e05d05fd354f180a0a020244c6fd2febbb93bbb9bb443b9b90a23fd355b4b4fd356bc0fd3570bcc6b4441fd358747b47b44bce,0x4b4b44fd34a40b4bcb5b47fd2857b4fd2f9fd2ff7bcbcbebefd321fd322b4b4bbb9b9bb7bbbb7b4b48b4fd34dfd321b4cc00bcfd359fd35afd0f1fd0f1fd35b,0xfd35cb4b4fd31d07b8b875b825c6fd300bebcbbc63bbc6bb443fd35dfd33efd32d0f5703f29440b003fd35ffd286fd2fad1d1f29f296363fd32dfd323f0bc6c6,0x3b4f0b33f2943f3543e0b4f29f29b4f35fd359f350b00f29f0bfaafaa6f2963f0bf29fd360f0bf0b6363060644b9d4bc2a2bcc6b8445b8f29440202b9b9b4b4f,0x29f0bfaafaad4d46a6d4fd287fd2fbb8b86262b8b83343fd0f243e0fd0f2fd35ab2020f0bf0b6363060644]) c l7 n7
  have l8_8:=lSF2 rd8_8 798 rx7 (dH rP 4394 92 [0x447474744bc4e0fd348fd3494e024bcb54747b84fd3017b8b84bc224b84e374474b88fd34e4e522bc44bebcb8b8f27f36fd33127b4471401f033fd2887f03fd2,0xfcfd3023f03f03f36f36a3a3fd32efd324b9b97f36f367bbf0b3c63fd342bbfd34343f1e4773e1b9fd354fd32eb9f36f36f0bfd358f1efd35bf1e0b00f36f36f,0xd35ff0bfd360f0bf0b4e0b003f27f0bf36f1e0f360f36030344bbf27bbf27faafaaf27f0b2f3d2f3df013fd289c6f01fd2fdfd3033f01f01a2a2f18f18b9b9bb,0x33bb43f5847c63e1b9f18f18b9f58fd35cbd020f0bf0b4e02020303447fd304bbbc33c6bb4733f0b03d437fd3054730f0bb43b431212b4b8b4e25b452b821515,0xb8b4b41b810b4051e0bb33bb7bbbb7b43bc7b4773b4bcbc172b477132b9b909090b30b3b4fd081bb3b436363e0bbb9bbb9bbbb7bbbb737736bb0977672933b43,0x3bbb9bbb09b09440893bbbb6969060644bb33b433bbb8bbf0bbbbb7bbbb73bb7e0bb3bc130bb77170bbbbbc1313bb3b43b4bbb01b01440811bbbbfd361bbe169,0x690b30b3447e3bc7e4d27e807e187ef40ccb4fd322b4bbb4b9bb7e407707bbb9b9bb7e9c67e6bb3bb7b4bbbc36262bbb4fd339bbf0bfd323f35bbb002033bbbb,0x7bbbb737736bb08776703e0b833bb43f35430bb02023bbbbfd362bbbb6363060644bb33b4bbb4bbf0b33bbbb7bbbb73bb7e0bb3bc532a77572bbbbbc5252f0bb,0x8b8bb2055bb3b8343fd0f2430bb05053bbbb636306064473737373737e03e67b1337b133f0bb9fd324b97e1bb3c63bbfd3613f1e7e037f1e7077307e1bbfd362,0x33c6bb3f1e7e037f1e7e003377c637e037707e00773e1703370337e0bb33f4bbbb9bbf27bbf18bbf187e03773bb27c672bbf3df013b93f013f013e67b1327b13,0x2f0bb9f18b9bb33bb3f5877c63c6bd707230bb33bb3f5877c63c6f137270323e1bb03370337c6c64bcb23e04cfcf44fd363433442244be4347bc4bc3bebcbebe,0x4cf4e03347447347743befd3644e7be22f048bcbcb2b222bebe2bcbc2e23232e23232e14fd336dd4fd3403e14fd344472e14733be747332fd3652e04fd336433,0x4d422d43bebe34fd366232fd36722fd07b2fd07b232424fd36822fd3693e32be24bcbe44b44b8b844b44e6bc4747b44bc7d1d1bcbc4b84e3744744774b4bcb44,0xe7b1b27f048ab1b2b247ab2aab2a4b2a44aa4a44b2ab4b2ab4b2e14aa4b14a4a4b1474b14b1474b4bc747b4b4aab2e04a4aa4c844ab4ab4a4fd36a4e0b244b24,0xfd0f444b24b44fd36b44fd36c44a4ab44c84cfb85b4fd3487b83b857b8b44b8454b8cf445b8554b8b544fd36d4e6b8fd349574754b87d1d1b8b85477454e3744,0x7547745b8b84e657cfcf5b8b87a2a25b85b8e035347725255b4b4f11bfbff117f1bf1b75fd3487d27b85b8443b4202b84bc033002203b220b45b85b44fd3334d,0x4d44d444d45b8b85fd36eb8f1bf1bfd36ffd3705b8cf5b845b255b25e3b854545b855b855b85b8b5b8847524fd333b84e55b8fd3497475b855b82525b85b8545,0x45b85e14fd371545b845f1b4f1b5e24fd37244fd37345b84554b8514b4fd363441b4114b4fd36d44b54e6b4fd34a174714b47b4e14b41477414e17447147741b,0x4b44e4f454e1174dd14b47b4b442a21b414b4b44b4313477010114e17447147d2741b43242b44bc014b4b44fd3291440330042b5240f0c3b4024e51b441441b4,0xfd28a1b441b411b41e3b714141b411b411b4b4fd329b414b5b4847104e51b4fd34a7471b4110b41b41041b71b4141e30414014b4d3b51d34b41e14b944b941b7,0x4114b412a151fd374cfb4fd375fd081b4b841fd3642fd3652b41a11b8b4b8fd376b4fd37709900b3b30fd34bb4fd28bb4e0b8b4fd378b4fd3791fd34bb414e3b,0x9b9542e045b25544b44b8fd37a044002204b844d1d1b8b84e0b8fd37b54454b844643fd366346fd36a334fd36efd371644cd3460643cd346006604f0b44d1d14,0x4f99f354fd32544c63443343443b44e8fd37c4e1b9642fd367246b2334b8b8633606604f0b44b44e4b8b8fb0fd0f24b83e04434e13fd36834afd36b3e04fd36f,0xfd37244b90440043cd340b54f0b4347f034fd3063f03f0344fd215f1e4fd326447447443c6344fd346347743f1eb94e2d44e2fd37c4e32442442fd36924afd36,0xc3e04fd370fd37344b903304f0b4e634c6f014fd3073f01f01f9af584f164e0334347c643f58b94e21cf2e0b41a5511fd081b4fd37d09900b3b30fd081b4b43b,0x43b4e04b44e055b8b411433474473773b9b96438346b17604983934604b9446498946006604bb43b43bbb9334e374473773b4334e2f251438341b14b41169960,0xb3b304bb433b4334e374473773bbb443b4344fd37f44bb46428246b14b87604483e0460446438346006604bb4347b44bc3bbc64b4fd33a44fd32533447447347,0xe043bc43343344fd3804e1b9542e045b15544633606604bb433b44b44d4334474473773bbb84b84343e0447b137383377b1ce77f2577b9707e2070373833770b,0x57e13737373737e03e473374b9fd32647e143c634fd37f37737e14fd38033c64377377c637e0373e1724f3d7c6427b13c628327c6b1c0c6c6f254b9b9703e140,0x7c6c6433f4b4b94d44e17e03773f013b9343f013e4c633c64b9f1644334377343343773e2a22a2e640e220c52033002203fd383d03a2fd29cfd29dab2b22b22b,0x22ab2ab22e00e1aa00220b4fd34cfd375b402c52c504c54d4d44b022b0b8fd384fd385b80aa00b2bd0b4b2fd386b4fd387bdc5b12e1ab12e30c50b2b2b50e020,0x22c52b2d0b500a3c530e12e100c53d07c57b43ab2220b22e0a2b22a2b202a2e2a2a2b2d0b22022c5200c50b00fd0830fd0830b00b02e10b0b4b80fd388b4fd38,0x90b8002ab0a20202b22bd20b4b42b2b2fd38a2b40fd38b22bd00a0a0202cfa11a050b22520211fd3840fd3881155b8099114050502030e1bc5050e5202b40522,0x54122515415514b4e00aa00220e0cfb411b4e111fd385b4fd3891fd34db41b8b4b7b71133b9b91b82fd38c2b41ab45001e0b45115b4b8b8b409900b3b3022cfb,0x455b4b42255fd386b4fd38a1fd34eb4144b4b9554e133b9b9a22a7471b4b47d07133b450b8053412b4213033002202212cf71b4b4255112255110b7b7002201f,0xd34f7e0b41b41551500500b2bd1221b9b912fd29efd2d01aa252521b01aa003005511fd3870fd38b0e2a9a90e01b9b9105b010e610fd0f5010b050b95b00e59b,0x9a01b0b910e3b50e0cd030b90220012212e001009900b3b301b4b4112fd29ffd2a11aa2a00a2e009900b3b301b4b4100c50e5b40b40e0c5d0c5a0e0c5c50e0c,0x50e0ac50e0d0d3c5d30c5d0c5b4aafd24ffd250fd2a0fd2a2aafd308fd309fd31afd31ba00a0aa00bda0ab4ab4c5e000ae10e1bde100b4b4fd350fd351fd378f,0xd379b4b40e5b40b400fd38d00fd38e00a0a0bd0b412212e010e1d0009900b3b301b4c51e3a10101a19191b31b31e2009191b31b31e290109010b3010b30101b4,0x101b410e0b3b30919011b301c5d0c5ac500d00ac500d0c50c5d0c5b4a00a0aa00bda0ab4ab40e5b40b400fd38f00fd39000a0a0bd0b41afd2a31aa1e60010019,0x191e10b000fd38d0fd38f0e29a9001b9b9110e010e0191191e3010e01900b5190101e10e010e0101901b3e20b30b3e20b3b30b30e0b30b30b32fd2a4b3a2b3e6,0x9b39b32b32e10fd38e0fd3900990b7b9b9b7b3009b39b30b30b390b39b300b30b30909c5b222b2b22e04c52e0c524d0c54c522b0c5d0c5d04b222fd2a5fd2a6b,0x2e12e342b22e2b22b224c5c54b04fd0834fd0834b04b02e14b04b8fd352fd3534fd37bb8b84242e242424fd39122bd44d44b8b02b02c522b2c522b2c5d0c5b0c,0x522b0c5d0c5d02e1b02b22e2b22b22b02b02e2b22b22b0fd39222bdb0b0fd083b0b8b02b0252fd2a75c325e2c355b0552b05b0252525e10e0b0fd391b0fd3920,0x44004fd0f540b05fd354455b0b005b04b050b054b05e205b00b050b050b05e22e05b0b005b05b00592fd2a99a29ea2929292e10e2990e02204b94b79909909e1,0x929b79b79909e0029d32d3949490a92a90909020293fd2aa79aa3ae02a2b0b0990a989b50b50b1b1037734acda97393b8ab89b0b09ae2030e0d3d34242aa0e0,0x303440202004bf4fd2aba4fd30a4fd050fd05042a24b00e444004404fd3554bf044004242044f404e0b52020e144033202203fd3574344fd39344f40413fd2ad,0x71b4b43b4e1a2a2b0b01103300b1b101fd3567e0b418313fd35777477b4181b0b010030b40e0d3d3b0b041b42421b4b5b50e0303440202001e14b5fd393c41b5,0xcd11b5b54114de10b51b501e3fd2518fd2aefd2d111fd30bfd316481f7311fa911b0141b5b51b501e1b0e01e0004b54b50011fd358fd3614fd37f1e1b0e01101,0xb50b51e204b54b501b0411b5b501b517fd2b071aa7a0a0beb801109900b3b301771b80b810b810b40e1d100b3b3bc00b20e7b40ab1b27fd2b1baab1b2e07ab20,0xb2aab2ab20aa00b2a0ab4ab4b2e00e2a8a80e1fd0f6b1fd0f6b100b48bc7bc7b4800b2e00e7b4d10b40d100aa0e0b2e0fd0f60b4b2b2b40fd39400fd39500a0,0xa0bc0b431aa3be710a11a0b2cf01109900b3b301771cf0cf10cf1030e3b3b3be2020e4202b40fd39622aafd30cc222be8aa20be2abc22a22a23202e23232e00e,0x23e10e12e10033be7be733202e00e42203be0b4fd3960e0232022fd0f82fd0f8232cf20fd39722fd398003030202]) c l7 n7
  have l8_9:=lSF2 rd8_9 798 rx7 (dH rP 4601 99 [0xabeb80cfab8cf515fd399b8ab22b82bea0e05220500224033002203b2235bfcfcf5b8b8bf5e10e1bfbf00fd0f9fd0f905b8b850550b85fd399500b8fd0f9fd39,0xafd39b7171b4011b40b517fd2af71aa7a0e0a0fd396fd32701109900b3b30fd3990f0a10fd32710e1b3b3001b8047ab2215052013fd2b271aa3a0e0a0fd39400,0x30fd397fd3280110e2a9890e01771fd39a0fd0fb10fd32810011030e6a0400b00e9b90b30b30b3b3002020b33fd2b38b3aa3a0a0fd3952020fd398f180b3b309,0x903773fd39b0fd0fcb30f18b3030e342020e1b9041bc1fd31e72552b47b47b412fd2b41b421e621212121e12e0b4d0b4b0b7b7b0b022b01b47b471e00110b71b,0x71b0121e2b701b71021d32d31e2b0b922b9b71b7b7112b0148230b4fd33804b0b048f1cbeb4083180bb8b4fd33bfd32afd39eb40fd39f63364b9b0330610b401,0x6060060660e0fd2b5fd30dd10e0fd217b9fd32a0b40801b90e0fd359b910b40130e8fd3a0002b4d4242554224b78b8bb8b80610b4016062264b9233060060660,0xe1b7110e1fd2b6fd30eb80fd218b9b80e0fd35ab930e2a33a7471b987b0713e141b0b9b014b90b9f4d0013cd310b50013fd2b771fd30fce3f03b9f4df4dfd219,0xb9fd32bb9110f4df4d00b9383fd3470d81fd35b7e0b9181b9fd32b1b9f4d113003f4df4dfd39f0fd3a0b90f4db9f4db92b9f3d2a22a74c6b7b987223e24b72b9,0x2b74b90330e1fd0fe0fd0fe00f4db9a3fd2b88afd310c03f01b9fd21ab9f16b90e03303fd35c7c67b9380b9f1603003002e00e04b12be2822befd3a1b1fd3a20,0x3e10e12e10033be74733202e000bebe220be0e222030be02be2e0be00232022d32d3232420232e232320b522b50030302024b1b2b2fd3a3fd0ffab1b2b24b2a,0xb200b2a4b0b2b04b20aa00440ab4ab4b0e00e248480e14b14b10048bcbc4bcb4800b0e00e7b40b40e0440e04d34d304b0b24bcb00b500b500a0a04041f06fd2b,0x9fd2d21aaf06a00a1a1aa202b0011b00b009900b3b301b4b41100b0d010e9b40b4040b5210012009900b3b301b4b410e02022030b40e0fd3a4004fd252fd2baa,0xfd31144b0fd1ddb04fafab200b2a0aa00440ab4ab40e0b0e000440e04404fd35d4b44b5020b02d000440e04d34d304b0fd3a54fd3a6b00e5b40b400b5b5fd3a7,0xb50b50a0a0404b13fd2bd7b1fd312f1c3d1e1a2a2b0b00e0f57383b50b50b1b10438747734f57cdf57773e0b4b9b40b0b00f35fd39ef380fd3380e0d3d3434,0x34f57cd2323b5b50e032344020200fd2beb2e0b0b0b4b0b2636322f57883b0f5733b033b9b0b4b0fd3a5b0b0f350b002e13e1b0b0fd3a9b0b06363060644643f,0xd3aa346fd3ab440e03344004fd36efd371644cd336643346006604b044b2b244b44bcfd21bf354b04483443343443b44fd3a64e3344344fd3ac4e0b1fd2538fd,0x2bffd2d3c3b1fd313fd31748c3c300c3fcc0b5e104fd1dab0fd1deb0fad4fd2070b5e10c3fb1c3f2cb0e0004deb5c4480b50b50e24b54b50048fd35ffd3624fd,0x380f2c800fd3a4b5fd3a70b50b500b0b0fd32cb0fd32f0e1b50b50f2c0fd39f04b5cd00b50b500b50b5004b54b5004f2cb0fd3a94fd3acb0f2c0b5b50b5b51af,0xd2c01aa11011a1e29191b31b31e10d000d00d009900b3b301b4b41100901910b310b301e001b41901910b310b301e20e0fd3adb3b309019011b301fd241fd254,0xfd2c1fd2ddfd314fd31cf88fd19300fd1c8f930b5e100b5e10f2cfd21dfd238f2cfd32cfd32fc40b5deb5c4b580b50b5e10f2cfd360fd37cf2c00fd3adb50b50,0xb500b50b50f2c0fd3a00e0b50b500b50b50b5b50b5b5924fd2c294a2aa42a29a942e399099002204b94b7402292a2b299202090e033040f0c242b503a4340b59,0x49004404b94b74412d4fd2d41aa2a0a2021a1a2e31109900b3b301b4b412212002b2100221202b210e5f0c202b5030b4009900b3b301b4b410052cf75b2b2255,0xb2b222a2a2550e033002205d47e0b858353a77477b8580550b80d40e0d3d33223e0242b2b2b5b50e0303220202e033642fd3ae246b2450e05345005b8b863360,0x660224b444b44e23344552255335445449afd2c39a49a99a9e74909a9b7ab2a0e2990e04404b94b79909909e10909b79b79909e000a9d34ad3b5949490a90a90,0x90904041afd2c41aa1a1101e39191b31b31e10b200b20809900b3b301b4b41100901910b310b301e2901910b3010b300b51e200b3b30919011b301a22a2e20b4,0x100212033002203b40312fd2c5dd1b4b42b4b4112e011b0b7b7b0b022b01b4b411221b9b9b2bd4141b9b9022a2e21002120e22200b40312fd2c6dd1aa2a0112e,0x1109900b3b301771120210b400b3b3110052fd2c775c3c3255c3b0e0a3b0355b9b07b0b07b0f57383b0e05775b9b0b9b055b9b0b0f57b0f1e0b00b0e1fd3a9b,0xb04343e022b0b00b00b00b0b5303b0cd4e0b2b274754874753345b8b845b8b83343344224224547b84fd3af5b8b84b822554e03347227547e0458b8554e2322,0x34e0be22be8bebefd3b0fd3b122bebe2bebe22be22bc23232e23232e14fd332dd4f073e14f07472e14733be747332fd38c2e04fd3324334d422d43bebe34fd3a,0xa232fd3ae22fd02b2fd02b232424fd3b222fd3b33e32be24b2be74754c074754845ab845b8b84e8b2574754b27554b4b2b2554e37447547e045c0b4554e5b44e,0xb1b27fd3b4fd0ffab1b2b247ab2aab2a4b2a44aa4a44b2ab4b2ab4b2e14aa4b148484b1474b14b14748bc747b48aab2e04a4aa4c844ab4ab4a4fd3ab4e0b244,0xb24fd10044b24b44fd3b544fd3b644a4ab44c8417cfcf1aa7505aa2021155d00d01109900b3b3017710015510e750b454120210e322032b40e0b3b311005b8cf,0x5b845b255b25e3a5054505e1d0e00e144004405b87475e0252505050505e205450545e20fd3b700fd3b805a055405443fd3b234afd3b5747548700533450fd3b,0x705fd36ffd37233044003304b0534754ce3554f0344fd21ef1e554474474438344d5547e0458b9554e0d44e2fd3ac4434434e12442442fd3b324afd3b674c644,0x87003e0440fd3b804fd370fd3733303302e0424e3248ca4c02caca4bd2e14e0334347c67438b9224e03223e34fd0e633232330e04b00e033004403e140024220,0x33002203e10440e0443e023be33b223e24fd0e63e00e03b0b00e13e10b5032b5230f0c3e14b00e03e140b504403e10440e0443313e01aa3303202b00b00b011,0x9900b3b3013310010b010e234220e32203030e0b3b3003e2fd315fd0e633202303030e3202b00e13030e53e100302020e6b5002b5200f0c3030e0b00e530e33,0xe24fd0e63e12324b03e043b00e63e140b00b1b103e203b0b03b000440e1230032b5230f0c3e0200443e115510b005b008505059b05001551e72010219191e20e,0x10191191e3010e01900f28190101e12e010e0101901e2b32200b0100fd08a19191e2b31b312121a110119191e10b32b3b311b300b39b301b3012c5009921241,0x9191e3901e200b010081001001191191e25151a110112010219191e15c5005050059b051551010e01901901e22e010e01019011b01b01e69191b31b31e100110,0x20b00d009900b3b301b0b011009191b31b31e2901910b310b301e20e0fd3b9b3b309019011b301ecb0fd3b91e0b51e4c41101ef7001e6b01e801e3b010e11e20,0x1e001e901e42121121212129191b31b31e2202e0121029191b31b311011012e19922b3b32122190129012b3212b3212123812127fd3ba1220b3b32919011b321,0x12121a1aa003242151504010e15511d00d009900b3b301b4b41d0009900b3b301b4b410e53070e01e2a1a1e29191b31b31e10010211009191b31b31e20d00099,0xb3b301b4b41901910b310b301e0017100b3b30919011b301e301011707171019101b311012117081e271719191b31b310121120fd3ba01019191b31b3110e0,0x9900b3b30e0121020e0b3b3099119b311b3202e7020e12e10e12ef6102e002e832e072e002e10e12e1b100312120b00e4101b00b0e05910e6380077008810207,0x71020e129510e0b30b30062260e26010b470716042236006066022120710b42e001010e2b75502201077001b450052200fd3bb0052525205025e2b1505058520,0x5025e100100100b050e7500500b00e0c40e022550055b00c4050e05e20050e05058505fd3bb5050e0502525e3252525225252525e22fd38c252e1dd2b7e12e15,0xb7b7552e05252525e22f07522352e052e052535257522fd3bc2e15b7b755225155fd3bc551ab91151155fd0fb05b050595e4b05e0b95e045115e1155175b0554,0xd555385e222b051e251519191b110101a1201021e100b0501091191e00e0101e20059b055b00f2805051551900809022119010010e0101b9101b91010e0101e2,0x51512010219191e2b10ce101013080151010191191e40e05050059b0515515b002e010e010e01010e01901900b5101090081701b113131b117101013571b0571,0x30017e010e01373101001e25151771701710117117b9151010101101e1011005750fd3bb5b7b9515751b007b91770171701]) c l7 n7
  have l8_10:=lSF2 rd8_10 798 rx7 (dH rP 4365 32 [0x22b7b97bd227b12e17b1780e1b73782e1b7300b7373002e50202e1077272b7a202e202b72722722b9220e2b70070e02b72b722722070b75252e26bbb1262bbfd,0x3beb0bffd102b0b0fd102b8bbb8040b05b05e02242425572275b07e0b05b8650b073670b05b8b0b0fd3bfb0b0bbb0650b06b05b806062e0b9422b90bffd10300,0xc430b9bbb9010fd3c1b177b1b0b50e0b0b000b1b10b0b07e0b0bffd1045b02b073572b0fd103c45252b000b0fd3c20fd1030e0b0e0fd103c45b05b02b0b0002b,0x55b0b00202005b15c35b05b1b0b0b5500b0e0850b0b05b0005b05fd3bf5b05fd10552525e225252b05b025e1b0b050e0c500c400b00e150fd3c150b00c45b0b,0x5005b0e05e200b02255b0055b0b005b052525252e0be5225223522fd3be52e052e0525752535252552552525252525e122522fd1062f1abfbff1a2e15b8e0fd,0x3c352fd3c45252252e05e22fd3c52e15bfbf55225752b47b452e055b4525b450b452b477b4b8fd31eb4b4bbb9b9bb7bbbb7b4b48b8e1fd3c3b8b4b4b85005fd3,0xc6b8b8f16fd3c7f16b0fd31fb0e12b02bfb0bfb0b022ab2b22a2b8fd3c4b4c5b8fd3c6b80fd32505522b0b00b00b0e0fd3c8b0b00b00b00202e05e2fd3205e0b,0x5755b0c655b0fd3bf55b05575e03b05e2c35e1fd3c555c55fd102b05fd3c750fd32655b05b0fd3c85e522b055b0055b005e17575e275757575575575778b255,0xb4bbb4c6bb7e15b87e055b87e15abb5b257575e0755b25b457575b27e1c6757755b17e0b15a5775577b1775b157757575e27575252525525577b2b855b8bbbfb,0xfbb72275b87e055b87e153bb5bf52525e02552535257527722c6757755b87377535275572277525225225e0b4b2b0bfbfb07b42bd2b4775b47e0b45b8150b477,0x170b45b855221b4a212b8ddb45c55b45b45b45b814151221e142b40b9b909090b30b3225252bbb96bbb1363bb8b0bfb055b0e072275775650977670953b4b0e0,0xb9bbb9949b0b03940b0b069690606b0b05225b0bfb055b0e072275b07e0b05b8150b077170b05b8bbb41bbb1313bb8b0b0b4b0b4bbb4141b0b01140b0b0fd3c9,0xb0b0bbb069690b30b3b0b0772727e0b87e02727e82707e187ef60bafd31eb4b8b4bbb4b9bb7e407707bbb9b9bb7e9c67e652b075b0b22e06bbb1262bb8b0b4fd,0x102b0fd31fb0b8bbb8040b0b05572275b07e0b05b8650b077670b05b85b0b05bf22b03bf242b00b0b0fd3cab0b0636306062257575e27757757575575575b17c,0xe535b15378fd32055b97e1b0bfc6bfb0fd3c95fd0fb7e055f257077507575b0fd3ca5b0c65e0755b05350575b077bd57e057507e00575775507370535772e2b9,0x2bd2e17e0272bf227bd22bbbdca2b92e2b02bf27227227b1c6c0227b122c68bd22b9b0bfbfb0bffd0fc77c6bff05f25707c6bf0b02b02bf22722bf3227822b07,0x7bfb007370bf32e05b153535b177f1e57b05077577050773853770b557752525e22757252525e1b055c57e1b0b0c6b0e057757575b0b05b0b05e22e057e05757,0x751771d0b4110b7b700bbbb01d07e0b41b4512d077572b41b411b4b45252d011c55005e1b42b4200b8f16b41b81b41b45b851b9b9aa0f020f02020200b80fd38,0x81e3b800b8005005e1020250b2252021140c55050e5202b4051b4b4415e122541525140aa00220e0b8b4fd3891e2b8b41b4b8b4b455b4b411b9b91e05b4b8b45,0x11b82fd3cc2b41ab451015b409900b3b3022b2b4fd38a44115e1b0b0b42bd2b45b4b452255b9b9c50fd38b1ac5140110e2c59a90e01b9c515225e00b00e0fd3c,0xd0e0b010c5010c505b90552521b01a0e04c5150e310fd107010b050b950e49b09a01b0b91220e0c50fd38f1c5c510c50e39c59001c5c51e30010e0fd3ce10e01,0x10c5911901e60010019191e1010191191e30e010e0101901b32b32b32b30b320bdb3e60e0b30b300bd0fd390b322b30bd029902b92b7b3e222b309b390b30b30,0xb3e29b39b32b329b39b30b30b30909c5e0fd3925c55e0a5005c5b05c505c5c550c55e22254c5b000c500c50c500c505c505e32b05b0252525e105450b054b05e,0x22e05b0b005b05b0050e09b0b09b0b0a00990e0b0b00b7b0b0b79e32909909e009b0b02bd920b09b79b79e6b0909a9b79e10909b79b790b090b0909090b00b79,0x339b0a990b0989b00b50b1b1037735b02b097592b0af385252b099b0ab0ae00f02500b0e05b05b0b00e0b005b0b00202001331b0b41103300b1b101b07e0b018,0x512b077572b018b4b45252b011b00050b40e0b0e21b45b0512b0b00e0b005b0b0020200b0e0de11d98d9811b0b0b51e000b0b0d9b00011b0fd3c9d9b01e4b0c4,0x11c5c5d911b0b010b01201e6d91d91b0b01b001e1b0b01e1b001b00b01e20d9b0e001d9b011b0b001b0bc1b8cfb855fd3cfa33ab8bc0e43300f18b803b8b8352,0x52b800b82b82055b85fd3cf5d050500b8f180f02f02002205b8b85fd3d0f181771b801109900b3b301771b80bca02b81100505e000b3b3b85050e7b403113cf0,0x1109900b3b301771cf0be11a0b2cf1100bf0e3b3b3cf2020e4202b40fd3d12e7be2e332e002e872e032ef90020e12e1bfcf0b4fd3d10202ecfd3d22e10bf0bf2,0xe17171b4011b4021771fd32701109900b3b30fd3cf0cc00a0fd3d1fd327110e2b3b30011bcb8cfb8505500a33a440e43300440377352522420554004c5550e0f,0x2f02002205b8b8500b8f18b8b8fd3d3f181331fd3280110e2a9890e01771fd3d00f1e0050c32520fd3d2fd328110110505e00e2a0fd3d35050e9b90b30b30b3,0xb3002020b333b3f180b3b309903773f180f58a0ca20202f18b3b300bf0e3f182020e1b9051cfb451fd3227b435b4b47b4177144b8b4fd37d114b7b7474471771,0x52521b41b4e05e0b4242b44fd32911455b4b80f02f0200b42e0b40b05b405b9b7b7b9f16b8f16b81b4b41b9b91b4b41b4fd329b4b4fd3d6b4b9b7b7b9b8f16b8,0xf161b47b471e7b71b41b41b411b411b4112110b71b71b41b41e30b71b701b4b42bd12b4b41e1b9b9b7b9b9b71b7b711b4b4128420b4fd1030fd32522b9b7bb8c,0xfb4fd32afd3d7b40fd3d82b9fd3252a22abf0010b4010e4220e0fd32a0b70e0fd3c6b900f9bb911bf0e8fd3d9005b9b85510b401525225e00e2220e0b40801b8,0xb90e0b8b90110e2b8b95005007571b987fd32671535225e0fd32615b051b9b90b9fd108001f02c4f0210b0001331fd32bb9110fd108fd10800b9383fd3c10d8,0x1fd3c77e0b918fd108fd108f7eb9fd32b11b9115005fd108fd108fd3d80fd3d9b90f16b9fd108b92b9f162722b7b987f16c6322a22abfbff16b72e0b7b9b90f0,0x2f020e1f160f1600f16b9a33af16b90e03303f167c67b938fd086b9f1600b9bf00bf0022b52eb32e002e872e032e202e20e12e1bf0cf02e402ef90b02e10b00b,0x2e11f06b01b00b511b00809900b3b301b4b011b01a52520b0d0110e3b00d05120109900b3b301b0b412005022050b4500fd3da00b133b1b0b50e03300b1b103,0xb07e0b038532b077572b088b8b05252b000b0b8fd3d7fd3c20fd1030e0b0e0bfb0e0fd109c45b05b0e0002b055b0b0020200b9b0ab82fd3db2b2ab2fd32500b8,0x5b0b8b05005b0b050e02202244b0b03e15b05b0b222b4b055225b0b05b0b0fd3dcb0b05b158585b1b0b0b5b0e0f2e50050b0b05b000585fd3ca5b058525252b,0x5b025c35b05b05c352b05b025e100fd3da00c5b0fd32cb0fd32f50e0b00e150fd3d85b0e000b02255b005005b0e0505fd10b5b05fd3dc5b05b0b005b09229b0,0xb0a0e02099002e2b02b79ea29292929909909e10929b79b79909e02092e09b79b790b0b0fd3dd92b09b0090902021ac510d000d00809900b3b301b4c51e79191,0xb31b31e200901910b31b31e2901912b312b321e20e0fd3deb3b309019011b301b0c3b0c3fd32cfd32fb5b0fd3ddf280b0f28b0f280b0fd3c8b0fd10bc300fcd0,0xf28f28c3f2800f28f28c3f280c3fd221c3fd10b00fd3de00c50e1fd10b0fd3d90e0f280bd00f280f280f28f280f28f2812210b200b20b529902b3b321b421e79,0x191b31b31e222901910b31b31e2901910b3012b302bd1e200b3b30919011b30152525252e0be5225223522f0752e052e052575253252552552525252525e2225,0x22fd3cc2f1abfbff1a2e15b8b852fd3db5252252e05e22fd3df2e15bfbf55225e0b95e0fd3df5e0c3fd326505e005b0505b05e545e0b0575538554d55e3b05e2,0xb95fd10cb05b05b0fd3dc5e322b051331b00b00b51109900b3b301771525200b0110e3bfb0550e15022050bf500b3b300b133b15020e0502b003b00e1b0030e5,0x3773525200b005250e050e2b0002e000b050f025b00e7bf0e31017101b110e1b21090109010b300fd3e010b300d61017101b41a11011a1419191b31b31e10010,0xe0c59191b31b31e209900b3b301b44100b3b30919011b30110afd3e112200b21901091b301b301010110381a110112b21b1219191b31b31e101219191b31b31e,0x209922b3b32124100b3b30919011b301]) c l7 n7
  have l8_11:=lSF2 rd8_11 798 rx7 (dH rP 5491 86 [0x10b112200f7ff7f10601060b300fd3e31010b4fd3e01010b4fd10e1e22fd0b91b1216161b31b31e10012016191b31b31e269962b3b321241600fd3e4b3b30601,0x9611b301122121212011221221921a912b31b321a1e0212b112120bd1212e012e010921a9212b3212b321a121a122a12219191b31b31e229922b3b3212212a2f,0xd3e5b3b329219011b321100171017011b3717b31a21271971a9171e0717a10170fd0b81710b3717b301a271b02710971a9017171717b31b31a1219191e20b32b,0x307b39b3a1b30109921271190110afd3e110020b21901091b301b30101e0b41e22212419191b31b31e101219191b31b31e209922b3b32124100b3b30919011b3,0x11221202e0fd08912901290b322d6121b4121b412112112212219191b31b31e12012219191b31b31e229922b3b321221202fd3e7b3b329219011b321107100b,0x300fd3e320fb710901090101710171711011b31b31271a219191e1b31b3101219191e20b32b300b39b301b3010992127119011001b11012121b12212b1fd0b91,0x6b11b16010b3212b301b11b41b11b41101011b1212fd0b916b11b1610b31b301b11e0b4aa12a16191b31b31e269962b3b3212b416b1b1fd3e9b3b3b16b11961,0x1b3011012121b112200b51090109010b302b512b300c1101710131a1101121219191b31b31e100122029191b31b31e209922b3b32124100b3b30919011b30110,0x1a101b110e1b51090109010b300b510b300d6101b4101b41a11011b01419191b31b31e10010e0c59191b31b31e209900b3b301b04100b3b30919011b301e200b,0x5101211008109019001b301b301e2b0141a110119191b31b31e10012102009900b3b301b0419191b31b31e20e0fd3eab3b309019011b301030b110010e04b50e,0x40e0cd0e0b00e0b50e0b00b4031212a01b014001014221109900b3b301b041010e04c509900b3b301b04100fd3eb001e200b0810e0100109019001b300b510b,0x301e2b0141a110119191b31b31e1001010c5009900b3b301b0419191b31b31e20e0fd3ecb3b309019011b3011017101b110e1b51090109010b300b510b300c11,0x17101b41a11011b01419191b31b31e10010e0c59191b31b31e209900b3b301b04100b3b30919011b301e181e6fd3ea11fd3ebfd3ec1e00db1ef50b5b51e10fd,0x3ed1e10b51ef2001eac51e101e20e11e301e5b41b41b7101bb1011b411b41b1121b112b4b41b4b4101010101e001101b4121b4100b7b700bbbb01b4bbbbfd3ee,0x11b4bb2bbf45120b9fd111fd3f000b90b91b7a01a10b7a001a10bb00110bb2001210010102fd3f11210b1fd3f210e1f13f1310901090b300fd11210b41e2a141,0x9191b31b31e10010019191b31b31e209900b3b301bb410e0fd3f5b3b309019011b30141044fd10e44f45410142fd3f6241a441014b4fd3f71109900b3b302242,0x2b42244fd0904e3744bbfd3ee44b4fd10eb4b42242b42122144fd3f944101a101b110e1b5b510e1f1210e1b5110b5900fd114110fd114900b5101b9101b91a11,0x11b014100100119a11901e10010e0c5010e019011901e30e39a9a001b0410e010e010119a001e0fd3e41fd3e51fd3e71fd3e91bdbdfd330fd335f41f411b50f,0xd3fa1fd1140b51fd0881fd3f01fd3f51fd0881f8911fc911bd1fd2091fd3fbfd3fc1fd3fd01e1fd330fd3351bdc5e001fd3fe0fd3ff1e20bdfd40001bdfd3f91,0x1fd401fd40201fd4031e271017171710117117171717170101b41b410101e001101b41017100707070e0b9177017107700170b7b701b47e011b47e11b017701a,0x1077001a10010107fd40410107d6100b300fd10e00f46109010901071e2b31b3171719191e1b31b3101019191e20b30b300b39b301b301099017711901b30b30,0xfd08ab300b5b30b3e60b30e1b30b30b30b3ab30b3b1b30e1b5b30900fd08ab30900b5b300b9b300b9b3ab3b30b3b3b0b34b39b39b3ab3b700b30e0b09b39b30,0xb30b309904b04b70909b422b42e2b4b0e2b477b4b4b0fd406b4b41b01b4b42b02b41c51b0b00b30b34141e009094471044fd11274741014b4fd407441a441014,0xb4fd4080b3b301109904b0477b44b044bd4e57e04b4fd112b4e144b44e01441710474104b4fd4094e01014119912410477b44b44e3744fd3ee44774b48b4b422,0x44b441221441e271719191b31b31e20101170fd40a01019191b31b311071101010e09900b3b3017710d20110e2b3b30919019101901b301b311b317081101017,0x710b40bbb9626201010e220e0b70e31077001b461007760e013b90e04e024200fd40b0e16060060600170101100b70e31077001b451207750201b4bbb952520,0xe1550200b904e05450e160600606001e271717717017101171171b1131b113b91b91010101101e101101310171007700fd40bb7b7b901b97e011b97e11307b91,0x770171077001717701a101b57300131810e070a0e2f160f1607707c60b7b9027c602b7b9a007a7a707b7077c677b97b1727b172b90b90e2b700700b7302780e0,0xb7b70b7b977c6b7b7b9727c6b7207a0b7a007300b730e01012121a12200be1090109010b302fd3f112b300fd40410107d21010381a1101121219191b31b31e10,0x122029191b31b31e209922b3b32124100b3b30919011b3011017101b110e1b21090109010b300fd3f210b300d61017101b41a11011a1419191b31b31e10010e,0xc59191b31b31e209900b3b301b44100b3b30919011b301e30121100800b819191b301b30110710101a1101151519191b31b31e1501250219191b31b31e20595,0x5b35155100b3b30919011b301030a0010010e04b5040e4f130e0f46007d2003bca012121a1401002421010e04c51109900b3b301b44109900b3b301b441001e,0x200100bc810e01091901b300f1310b30110710101a11011a1419191b31b31e10010e0c519191b31b31e209900b3b301b44100b3b30919011b3011010381010b1,0xce10e1f1e10e1fd40d10e1b5109010901071e271710010019191e10101010191191e30e399a017710e010e0101901b32b300f3eb30b302b5b30b3028b32b30b1,0xc0b30e1f13b3090b3090e0b9b3e60b30e1b30b30b3e27b37b39b39b37b370b30b39b39b30b30b30990477b709091e22200b5b51091901b302b512b301e621219,0x191b31b31e10012019191b31b31e209922b3b32124100b3b30919011b301e1b51e281ecb51e10fd40f1e10b51ef40fd3ebfd3ec1101ef1001eab01e101e20e11,0xe301e1017101b110e1b21090109010b300fba10b300d6101710181a11011a1a19191b31b31e10010e0b29191b31b311b41e0009900b3b301b4b4100b3b309190,0x11b301121a101212200be1090109010b302f9e12b300f9f10107fd40a10103811011a21219191b31b31e200122029191b31b3110110109922b3b3212b4100b3b,0x30919011b3010b20122120110029902b3b321b421e3221091901b302bd12b30117101e39191b31b31e19191b31b31e200b3b30919011b3012e000b5002e10b10,0xe7202b5220e0c10e070e03002e0020dd220e4220e22e10202e242420202e2b72f26200220e4202101a1b1101a11011b01419191b31b31e20e1b51090109010b3,0xb510b300d6101b410180010e0b09191b31b31e209900b3b301b04100b3b30919011b3010e1a0e32020ef10b50ed4b0b040e5afd222ab90e54b04b00ec30b10,0xe0b50e4b50e070077003810e07710e0fd11af38b8012120e0b00e01014e02910e29210e0b30b30e280e0b10e110b50e01080e1b5b50e2fd4120e2b50e0fd40b0,0xe080c30e74b0b040e3afd223ab90010fd3ea0e010e3b00e9a0ed4b04b00e35225e00b50e32b520075077005815007710e05855221212050501012219420e2901,0x220b30b322b422b42e3b4b2b033b0b0b42bd2b4b0fd4063b4b43b4b41212b4121b42b42b40021109900b3b301b4414141b9b9b422b42e3b4b2b033b07b42bd2b,0x47f59377312fd413dd1b4a2b4b422b40021109900b3b301b441b42c52c5b4b411b9b95225e0b9b07b9b0fd414b0b0771b0b03138b05775b9b0f1e55b0b01b01c,0x3b95b05b0b011b91c51b0b04141e022b0b00b00b00b00909b0a447475487475434b4a45b7b845b8b84e422422455b8554e0334742f802477547e0458b8b82245,0xb85422b74e0dd2e1dddd2e04fd332be4f0743434f07472fd3f62f80224fd4077fa043b7fd4097d247b7dd38dddd2b7dd2e242b72e2b72f2624fd3322e0fd3cc2,0x4b7b74d422b7e24242e242424fd41622fd41744b74b7b72d4271754c07475184b4dd451a15b4b81149944b3b344b45775e04e3744f6c4477547e045c055b4b44,0x5b451441441b117171b11aa4ab21b198189b117b3ab1f6c1b1b3a7d6181717181a11a11a1419191b31b311a11a4a1ae0b29191b31b31e249944b3b341b4414ab,0x3b3a919411b3b415775b4b8fd37d55b4b8b4bfbfb97b4f1bfd11fb4b47f81577512125b45b4e0441e0b420409900b3b301b421b44fd3335b454b4b94d444b45b,0x4b4511b9b95b445b8fd418b84fd333b84e3fd3f744fd4085b474755a55a5e3b954545b855b855b85525255b954545b85e145454545e24fd41944fd41a45b9455,0x4b8571054874751014fd04ffd416441a451015b9fd41911044009904b05335e044744fd41b447714d531384547e04585544fd224b945b9544114414414e1b344,0xb37b3044874c63b30b342fd41724b3a44b30b34b9fd41a4409902e044fd12124bd4e122ca224e0334347c67438cab92242b92422b7101a101a10e1fd334fd337,0x110fd3ed90110fd11490e1b5101b9101b91a11011a14191910101e10010e0c5911911010e01e20099a0e21b9410e0db9001e09011001a00aafd1e2afd20a0aa0,0xfd41ca0afd225ab9fd334fd3370fd3cdfd3ce0e0fd11400fd40f0e1b90b900fd412aafd11400f12fd41d0b9fd414fd41bb90b5fd3fac100b50fd1140a0a0fd4,0x1e0b9b300b5b30b3ab30b3ab30e1fd0edb3090b3090b300b9b300b9b3e60b30b309b300b30b30b3ab3b30b3b3ab34b39b39b3ab3b700b30e0bd9b39b30b30b30,0x9904b94b709095b152525b17750705357525253705373507052e05052252525e2252525255255245544b7b747227577545452525e025527722b97577552757ef,0x30b1727b172b0b7b0b7e27e63727e00b0b7b7b07e2b07e2b07270727e1b07e3b0707270737e207270727e0]) c l7 n7
  have l8_12:=lSF2 rd8_12 798 rx7 (dH rP 4889 74 [0x79754870059394fd122fd41f449a499b94409900b1b104b0522535484e0534742bd2477547e0458fd226b94b04e2b74497797787e10097907007b17b10e09097,0xe089e27979e2790997997a9a9e0a99a0909979099070990077079970790a9e2099793937373a9a9ae07a7339909900b1b103703b0727e097797b07a4743737e5,0xa3a34b132ab13243b03e27373e24cda0fd420c4304b0b044334744737737e0403e14070424270337e00324334744737e137f6d34f6d3e37739339b099a990990,0xb1b103703b07f385252ab0a7a77577b05927977b0b07b07757e027277606b16b16069696b16b16e6b16b1900609a609a6006060606060976098090990090600,0x669090969960660b7bbbbb760660669690606929892909e13939e089900909393990e192029a90e1920290e09700930909900909009090090090990e23883009,0x909090e23a0636300600948602933094a094a0e47030909e00e199699606603bb430e1bb4009b192929b1939290989b0b0292b009092939090b0292b0093b7,0x797b709e2b09b09e2b09b09a9b7b09b09e2b09b09b79b79b099b0e2b7b0b0b7b0b09b0b09b79b79b7b0b0b7b02b4263fd42186fd422b13f4cb96b009b9862293,0xe1b022b0e072273773b0b008396b9989b06006600bb49b0b0b433b0bbbbb0b048b17cb754b87475cbf074b74fd42333cb33cb4cbcb448458588334554e072275,0x7758334344344cb832b783283b734383e283cb3e5cbf0742cb24fd41fcbf078cb7cb2cb2cb733b77cb7334b7f1a4383e0cbf07f1acbcbb73b7b73cb33cb4cbcb,0x43843cb83cb83e3cb8348876b159a79756b1499fd42444699646644bb5757bbc6484554e074475775b44e38446b16b16b16b169696b16b16e6b1b16b1b19b186,0xb19a6b19a6b1b16b16b16b16b16b1976b19849a99ab19b16b1b166989a96996b166b14bb486b166b166969b16b165b1525b15259595e2959545b05e198509053,0x585252539053935040524250505257534559e2b094959b7545954545e24a94a9594554b05fd423fd4247575944577584c657576363fb2b96509b98670953bfbf,0xf1155b9b4b47f1bf1b757754439046b9989f116006600b0b0944b4bff25bfb4bbbbb9b9131350b2252021101010505e01100b3b3450509900b3b30177140bc51,0x20105020e4202b405225e04152514b47471527521480f02f0200220e01313b4b411b41b4150051100bbbb03300bbbb01771b9b95b157285257b1b27750705b85,0x7525253705373507052e05052252525e2252525255255245544bfbf47227577545452525e025527722bd757755275b1b1332b100ab14f1403300b1b103b4b133,0x4b01b1b134b14115116596b1b3b3b11b041e066b3b3b1b1fd425b1b13e0b1b1300f3b3b1b103300b1303e223234b0342332b1b1322372273e1b0433b1b134fd4,0x263373737373e27373e27b1327b132b0e233b07e137737b2707230b033b07e13b07e037b07270327737b03e27032703e0773707270727e0b143fd42734b1fd42,0x83e0400fd42944b403300b1b104b043b03fd228fd0bb4b03b04e03347447347743b0b04e6fd42a441313b10fd42b0030fd42c01101109900b3b30177140cd010,0x10b00b011030e3b3b3400b000fd42d0e7b40b133b17471b087b0213e141b0e014b403300b1b10e01313b4e011b41103300bbbb01771e0300300bbbbb9d8fd42,0xeb9b9b143fd42f34b1fd430747548700533400fd4293303300b1b104b052524b0fd229fd0bb48354e05347227547e0458b04e2344344fd43144fd425b0b0fd42,0x6f77f7bfcafd1d3fd1dbb0b0f98b0c1e1b0fd04afd22afd239fd04adeb0c4cd8b0b0b5b5b0b0bdb0c1b0fd04ab0fd42ab0deb0fd3b9b0fd3ebfd3ecb0c1e1b0f,0xd04afd42dfd42efd04ab0b0c1b0c1b0fd04ab0fd431b0b0c1c1b0fd04ac11e271719191b31b31e20101170fd43201019191b31b311071101010e09900b3b3017,0x7101010b000b3b3091901900110901b301b3101b301708110107ef80b0e288b07e70770b088b07e2b07e487e2b07e307707e4b177b17e0b5770771e2b1121b11,0x217171717171711b411b4131018104b41b0b4141b717141e27e010431340104b42b5127b40d7131b47b5101b024e1744717b07e01b07b944b9717711771101b1,0x101b1100100b2100fd42b60010b3010b30101710181e2b11b116161b31b31e101016010900b31b31e269960b3b301bbbb1600fd433b3b306019a6011b3011218,0x10121001002120fd42c90010b3212b3010107fd4321010381e131319191b31b31e201019010900b31b3110110109900b3b3018810e0fd434b3b30901980011b3,0x1030a0010e04c410e04cd100410040e470313130101e00e11169960b3b301bb4100b3b3bb400fd43500a01e9fd42d1101ef9001e7fd4331e4fd4341e501e80e,0x11e2fd4351e2b01101e101e201e381e9fd37f1e0b01e001e0d81eefd42e11d81eed81eed81e50d8d801e3d81e0b43b43b0b132b0b132b03b03e2b03b03e2b0b2,0xb00b0230b0e233b0e23bbbb3b0e0232b00b003233b00b00b02b02b0033b07b0730b033b0e23b0b03b0e0fd4363b0b03b033fd0bb3b033b0b03b022b4b0c6c633,0xb022b0e07227377313fd43781b4b13b4b4b0b0081169960b3b301bb41b0e03b43bbbbb0b0fd438b0b0b4b01e2881b0d91b0b01b0b012b011b011b011b0b5d9b0,0x11b0e0fd4361e281818b01b081e3881188b01d91b01b0e01e2b0fd43811d9b011b0d9b0d91b01b0b01e3b0e01b0b00d9b0d90b0e0d5b05b152525b14750405b8,0x585252534053435040524250505257535bf5bf5e2bf54545b055b855b845544bfbf4b044b05bbbb545454545e0b055b04f2544f2545bfb84b8554b057cb754b8,0x7475cbf0748b14b74fd43933cb33cb4cbcb4484558334554e072275775884383344344fd43a4484cb83232883e0cbf0742cb24fd42fcbf078cb7cb2cb2cb733b,0x77cb73383b734383e283cb3e24b7f1a4cbf073e083f1acbcbb73b7b73cb33cb4cbcb43843cb8f07fd43b3cb8383383833cb8371b154b874751b1488411b41169,0x964b3b344bb5775484554e074475775b44bbb444b44144144fd43c44bb41b11b11b11b11b181b1b1b21b1b1fd4306b1b11b1b3b11b1b3b11b1171b1181e2b11b,0x116b116b11b31b311b111b141a16b11b19ab1b31b31e26996b1b3b3b11bb416b1b1fd43db3b3b16b119a6b111b3b117575fd439b4144c6fd43e5775b4c6c6bfb,0xfb455fd429b4b97f1bb4757751313b4b444110469960b3b301b0b0144b4bfb4bfbbbbb9f11fd43fb9b9b4b4114d54d51e18fd43a8fd43b481fd43c1fd43d4fd3,0x7f1e1fd43efd43f1e0404d54d540b0e01e2881d5414fd43114d51bd41e681418d51d5411fd22b11fd0bc41b0141d5e01e24e111b0b01b011bbd541d51e270717,0x1019101b31170b21e271719191b31b3170ba01019191b31b3110e09900b3b300110e0b3b3099119b311b31717e10be0101e0070e1d11109900b3b301771b80b2,0xb3b377010010b80e770a007ab177ab177a77a7707a007707e1bcb200b8b200bc00b80e7b4d1070d10e2a8a80e1fd124b1fd124b100b487e1b4800aa0e0b8fd,0x124e00b47e1b40fd44000fd4410070a0707107fd12510e1bc1090109010b300fba10b300d61071e271719191b31b31e101019191b31b31171e0009900b3b3017,0x7100b3b30919011b301177101101109900b3b301771b80bc7e002110505e000b3b377b8510010e8701e271710010019191e27080101010191191e007101010e5,0x99a017710fd44010100c30e010e010e01010e0190190101090170b3e60b30e1b30b30b30b30b30b30b3e27b37b39b39b37b37b38080b30b39b39b300800b30b3,0xe0990b777b70fd441b30b300ca090990b30b30900b9069696b16b1606b16b16066b16606e2b16b109096090906069096006690909609a9a6069960660b777b7,0x6006060606060976098606606697609060610b18100100b2100fd44260010b3010b301071e2b11b116161b31b31e101016191b31b31e269960b3b30177160b3b,0x30619611b3016060606b10fd4436b10b2606b16b16e6b16b160e260e460060660e4860060606060600760080b20e06006608bbbb8600fd4446606060600606b1,0x7b17b170b1d6b1ce00b1b10b17b17fd3940c30e4fd12600fd43380700c3d600fd44488fd126087780d6c007d607ce07080b10b10e2ca0fba0d6ce0c008b100,0x8b1cab1ca0b1b10b1c0b18fd3950ca0e280b9008808cac0808081e2707171019101b3117081e171719191b31b3117001019191b31b3110e09900b3b300fd4451,0x100fd44600b3b30990101090b301010b303131e070bc0101e0030e11109900b3b301771cf0200b3b377010010cf0e770fd445300a32aa32aa3aa3aa03300730,0x3e1bebe00cf200be00cf0e73be07fd4450e33e10e1fd1272fd127200337e13200330e0cffd127e0037e130fd44700fd4480030307031e121219191b31b31e322,0xfd12521219191b31b3110110110229922b3b3212212e10b3b3291901901212901b321b321212b32172fd3ba107b210e1be1090109010b302f9e12b300f9f107f,0xd40a1e171719191b31b31e201019191b31b3110110109900b3b30177100b3b30919011b301]) c l7 n7
  have l8_13:=lSF2 rd8_13 798 rx7 (dH rP 4401 128 [0x311301101109900b3b301771cf0be1170b211070e3b3b377cf212010e520270fd4462e802e0be2e332e002e872e032ef900e22e1bfcf07fd4460202eb722fd44,0x92e1070bf2e11e13131010e0191191e470ce0101010191191e003101010e5998017710fd44710100fd4490e010e010e01010e0190190101090170fd44ab3e60b,0x30e1b30b30b32b30b32b30b3e13b33b39b39b33b33b3b380c00b30b39b39b300300b30b30e099037730fd448b32b3002090990b30b3090080fd44b9e13939929,0x8929099899009093939090990909090990990090900900900929a020990e2377390e1920290e09700930090090970090e1107fd1261001002120fd44d90010b3,0x212b30107fd4321e131319191b31b31e201019191b31b3110110109900b3b30177100b3b30919011b3017e18e07b47b408700770700a7a7a08700770fd3960fd,0x3d10e78800fd128fd12800fd44a00fd44b0202022080fd44e2208002e20202e23230e7220e4220e632e0002e10e270e03220e02e332820e0fd44f220e5202e90,0x2e002e202e872e032ef3002e10e12e10e32e302e602e10e12e13008383807f9f3800383083e1fd3970fd3d20e4800fd4343807fd44a00f9ff9f00fd44f338037,0x730f9e807f9f03803032e20202e10f9e8282320282e23202323fd398220e23808fd44b0023232820303707171e070bc17170070fd4450101e0001109900b3b30,0xfd4500e0b3b3011fd4500071717011702177101101109900b3b30fd4500e070fd446110e1b3b3fd4501010e11e2707171010e0101191e07081e2717100100191,0x910101170fd44a0101010191191e00e599a00110e2101009119b300b3b377b30807b77b709900808b3e60b30e1b3e67b37b39b39b30b30b3b380fd44b0b30b39,0xb39b3b30e09900b3b309b3b391e271719191b31b31e2b10b21210120801019191b31b3110110110e09900b3b30177108081210020e0b3b3091901901012901b3,0x1b301210b32170e0b1b20200280e8302020e020e62020e030e070e3abfabf0e5bfe10ef80bfbbbbbf0ec30bea0bc0626243a30e320e260e04860e033030e470,0x3006408006006603bb4240e63bb4300fd4510e943a30e53e10ef90d280ec70e2f6d0e63bb430e0fd4520ea2e20020e0b002002002e2b02b00202020e020202e2,0xbf2bf20e8220e22e002e10e070e3fd453220e52020e7a8a80e38e10b10fd4440e280fd44f0010010e980e680ef608bbbb80fd4510fd4520e2b00fd4530ecd801,0xe271719191b31b31e2b10b21210120801019191b31b31e30e09900b3b3017710bc01210020800b3b3091901901010901b301b300d71210b320b5170e2a3a30b1,0x20e020e53e10e620ecbc020e020e53bbbb30e82020e030e07020ec30a0e24a030e4703525243a320550e3600606605bb450e140e23bb430eba0e870e443a30e,0x53e10e120ef503bb430eb1b8cf5100fd450a33ad00040e4330044037735252205500b85fd45050e1bfbf00220577500b8f1877fd454f181212171770bc0030be,0x215101010505001109900b3b301771fd4550fd45609900b3b301771b80e8701e271719191b31b31e201e0001019191b31b31e30e09900b3b3017710fd4570fd4,0x5800b3b30919019011091b301b3101b3017013130070fd4400030fd4470101e2030e1110e29901771fd4540b00e2a077010010fd4540e970b30b30b3b30e3b33,0xb33a0fd4410030fd4480b30b3e0030e1b3b309903773f180200770b300b30f180e1b90636303a00909e00e3990604983930626498906006603773049a49a0e27,0x70e47030070e03be007bc0e04fd129100410040e4713130101e269960b3b30177100b3b3770e030bea0bc063630e83304a0e47030040f6d006006603bb430e1b,0xb40e030a0e2330e030e040e470363630e660040f6d06603bb430e040e0bb400a0034b133ab13343a303f467f46003303e14b500fd3d3b000400fd3d30e5f6d00,0xfd4353070e34f464f460e13e100337e13304f464f4600fd4510fd45233f6d0037e130f13f1307f4603f1e0303030a0e224f3d024f3d0040040f13f1e0c603a00,0x34b132ab13243a303303e14b500f18200400f180e330b90e33e10033c6c64c6320033003c6c64c6303030b8fd456502e005b2550b80e32e000b0071771011011,0x9900b3b30177117170101050509900b3b3017710e1fd459fd4581101101001091901b302bd12b301071771011009900b3b301771e39191b31b31e19191b31b3,0x1e200b3b30919011b30113310110110e2a9890e01771fd4540f1e0050c32520fd4491e10505e00e2a077fd454510010ea70b30b30b3b3002020b333b30b3b30b,0x3b309903773f180f13a0ca20202b3b30bf0e377f182b320b30e2b905b153535b15b00050b0b550050b0b05b00050b0b038530b00b55357575352525e22b05b02,0x52525e1b05050e5fd12900b0507505b0e050b00fd4535b0b0505575752e057b005b05705131350b2252021101010505e01100b3b3774512010509900b3b30177,0x140bc5120105020e4202701313b10fd4420030fd44d0101e0030e11109900b3b30177140bc010010b00200b3b3774010010b00e770172e071b455117b4fd45a7,0xb77b07227e01717737377b41b41b4b43457b4577bbb7b7bb7e1177143347e137737b917e017e0b477b4fd45b7e81e671717171e5b71b717171e2b71b717171e2,0x7e1b9717711771e35151b1131b11312b01b0212121e1b0b915b011810131071b01b711b71e357e05b05b0b05b7b05157571701b0e010b7b00b513b7b03810131,0x17132e017b071b0177117717b47b4fd45a117b7747e352521717e055b42b41b4157b4577b0bfbfb07b42e07e05775bbb7b7bb7e117717b9177177b477b4fd45,0xb7e81e671717171e5b71b717171e3b71b717b41771e17e1b9717711771e3b1121b1121b4141b714141b411b411b41b4121b41b44b41b4b4141b71b4141e24b4f,0x451b14b91b44b14b4f6ed71b41b41b4124e51b4b44b414b9fd12bfd45c44b94b91b74114b41177171144f6eb4b574747b9474b91771e3b4171b4171717171711,0xb411b41b4101b4104b41b4b4141b71e27e0104b91b4401b417101b04e117e111771174dd14b476262c64fd22cb941b9132804b96104486703134e17447147d27,0x41b44464383460046b1640030024e1bb4e0fd45d441771411b944c64e1744717715252b84b8b955824b94463360462640050054e1bb4e01e2b1131b113171717,0xf6e1f6e7171711fd22d11b9131018104b91b9b9171b91411b71e37e0104b9f6efd45e1b97b90b5110b5431138401317101374474fd45d44b9417e114f6eb917f,0x6e71b917714c64d44b74b9424f3db9f3e42b9b54b94e2f6eb94b94b7b9b7b7b94b1b92b9b1424c6f1644b7b74b7b9fd22eb9b7b943b72b78404b9b7b9b944b7b,0x74b7e14b9c64043434043b7b940b724e2b9b94b9b74b74b71e971e071e001e071e281ea71ef0107701e1c61e471e271e9b1121b1121f061f061b7101f06101e2,0x8101310b4b41b4b4101010101e2bb812bb2130013b73120012bb210101017130b7b700bbbb01bbbb10b9d8fd45f00b90b91b7011bb017b172727b177f3873727,0x2780273730e172720e27007e2077007707e1fd3380fd1030e670700bfbf007707e10700c600707070770710e2103b1bfbfb1bf0fd33ab0b0b90e710310031b40,0x10e310e07010fd22fb9fd33b0e0bf0e27e387e2d200770e07b17b10e27e1b57007e2077007707e3fd39e0fd3d70e677007007088007707e10700c6007070707,0xbbb18e1b9b18e000bb1d8fd45fbbd8010b5bbfd380b9b0bbb0b9fd45d00bbd8bbd80e2f0e00808d8f0ed80f0e8f0e808d8f0ed8088fd23088fb8001001fd39ff,0xd3a00fd3d8fd3d90e2880e18e100d80d800bbd808d80d8e108bbbb80bbd808d81b112121b118101213bb712bb21b40013b73100b40d712bbb42b510121017131,0xe2b41b41b7101bb1011b411b4e01b4b4101010101e20b7b700bbbb01bbbb10b900b901b7011bb017b132327b177b87e02327b4003e10e172720e270037373033,0x370337337d40b80e630700330077037730700c6003030703b122b170710e02210330d422b90e2220e01013b80fd231b900b4031010e310e070100b80e130e2]) c l7 n7
  have l8_14:=lSF2 rd8_14 798 rx7 (dH rP 5116 27 [0x52521b01f06b4b0fd3a5b0e3b4b0fd4601b01b008b48535b0b01b01e0233572275775b488152b052130b0b0fd461b0b009090b30b3b4b01fd462f06fd463f06b,0x41ab411b4117b475103105b4b809900b3b30b0b05252b4e04fd3a6b44e3b48535b41b0b01433572275775b9d5fd464b9b91b112121b117101013771272130013,0x7310e01272101001e271717101710117117b41b4101010101e001100b7b70077017710700b9017011701e3fd1f41f5c1e2c1c11c101e1fd3a4fd3adfd3a71fd3,0xdafd3de1fd3ea1b5b50101e2f2ec4f2ec4118fd3dafd3de0c1c101fd461fd464101c10c11e3c1c101c1b10200b10f21b1b0b1f2d0b10c40e2b10b50e1b1f56b1,0xbf0e0b101066915051960b3b3010f56100b1f56f2d06600b10b100b10b1f02b0b0c40e5bfe1b10220e23220200202203070e0bfbffd33c0e67e10e57e10b10b2,0x20e02080ef017e103020e020ef7020e02070bf03b1bfbfb1fd4650fd12cf02b0b0c40e7f56070e0bf0fd1030e6bf0e3fd33d0e25225b0b03558533272275775,0xbf33052b052080b1b0b1bfb0e1fd466b0fd4670b00b00b0bfb0e30b00b00b10b1d5b03f0235007005c4b8b1fd468bffd469bffd46ab1fd46bfd33a00fd46cbfb,0xf0f02f0200b1b10b0b05225443554533472275775fd232fd0ca4e1bfb0b0bfd5d5b1377b1fd46df1c3737377f5783b90c6383fd12c0b50b1b10fd11a3870e4fd,0x11a7e107e20fd11a7fd11a7337c60e030377070700f32b132fd46e8f32b1fd46fb232f32003f323f323033003703e17e0f38cdf38232b9a003f3838330fd12c0,0xe0fd09a2fd09a20033770e1f380fd3c20e6307e0003300fd09afd09a037730fd12c00fd12c003030703030b10e080f570e777003807f3817170e077010e077b9,0x7a7910e29010e0b30b3001012121b11001002120cd1090109010b3212b3010107b5101031e271719191b31b31e101019191b31b311010107109900b3b3017710,0xb3b30919011b30162fd47186b2b12b2b2b02b0beb4b0b22e0b060fd472883e0b060f350023206f5e383b06006600bb40b0b4b0fd460fd466b0fd467b0f352b0,0x2b0bbbb332272273773233233b0b0fd473b0b0525252b05b025e22b05b025e2b1585b158b0b0fd461b0e1fd3a955b0e35bbbb5b0fd473505b0b008e0b0e02255,0xb0b058e1b05b0e055b085b0585885b0e05b0b005b050b0b05d5b048b14b84b87cb75483e053e2cb53835cbf07422422454784fd4745224fd462fd46844b83355,0x7227547e04585335322344fd475448282cb8228e1f07f432e33232e23232cbf07f07fd463f07fd469cbf074fd3aa22fd3db4cb33cbf1a22f1a3883e12e0cb72e,0x1cb73387cb733223e02e3332423cb8f07fd476228383e22824884a4b876b154c074756b144654b8456b146644bb574754b27bbb24b4fd46a44b244557447547e,0x45c054454e0844fd477446b16b16b16b1b186b1b1b26b16b16b16e6b1b16b1b16b1b1ab1fd46b6b14fd3abab2b246b1b16b166b18abb8b1b186b1b16b16b16b,0x16b16b1b176b1b18b1b2b1e06b1b166b14bb486b1b1fd47866b16b16b16b1b16b16626257cfcf5b8b87b8b844560b9aa5b8e060bf32b8204633606600b020f11,0xb4fd46cb4fd36e4fd371b84bbbbbfbf557f1bf1b75f117d27b85b85bfbf5bfbff11f11fd479f11f115b15fd4758fd476585fd477b1fd4784fd38050405fd4794,0x5d54850588405d54d5505b0b0585858d55d545e28d55d5455fd23355fb84d5fd464d54d54fd3ac55fd3dc44d5d545bbbb548844d54bd55bbd545d545d54d555,0x85b05b085bbd545d51b112121b1171012137712721b400137310e01272101001e271717101710117117b41b4101010101e001100b7b70077017710700b901770,0x1a17011b82fd47a2b41ab451015b4b87b475107105b481109900b3b30225e0252e055b45b454422b445b45844334b4772b42bd757751221b9b92e00b120b12e2,0x202e23232e2002e50e12e13030220022020e173730e53e10b1020e020ef5020e737730bc020e020ef7020e02070b122b1303b80b8d422b90e2220e0b8003b80,0xfd234fd12e00d4030e630e4b80e3b1b82fd47b2b2b1b27d47500700533d450e05b8b833033002202252525522554554433472275775e044223223d4bd5b1525b,0x15250575e2750575055b855b87e05352525850bfb838530b8050b82520053575250b8550e6507e0505bf505b85e20f2500f250570557051012121b1100105212,0x581090109010b3212b30101712131e251519191b31b31e101519191b31b31e00171059505b35155100b3b30919011b30152525252522fd47a522fd47b52e1852,0xe052e0525752532525e22252252525e22fd3ae5522cb33cb2e158852252e032525535e02282e15335522522b22b22e1df33df2e13773fd47c2dd2e1772e3fd47,0xc2e432e172c62232e172b422b42e3b422b2b033b07227377312fd47cdd1b4a2b4b42e0021109900b3b3017712277b41b21b9b952775c3c32557e037355b055b0,0x7e1b0c6383b0e05775b9705577c6b07e057757b9b0e0373e0227e3b07fd47d3737f5e7762c686b2b12b2b2b02b42e00220b060c6883e0b0606c6383b06006600,0x77022b0b4b0c6c6b0c6b077b0232e0332272273773b07fd47db07e02e0b2e1bebe2e1fd413ddfd47efd47f3e1fd480fd481772e177337e133bebe22b2b2be2e1,0xfd413fd42133fd437722737e132e13232e23232fd471232e232727fd48222fd4833e3272b2b2be8b4b2b4b4b2b4b4b2b4b2b4b2b4b2b4b2b4b2b4b4b2b4b4b2e,0x5b4e0afd484b1fd09cafd09cafd485b1fb5c8fd09eb1fd09eb1fb5c8b4b4bce1b4ab2b4b2e0b4fd422b4fd09cb4fb5b4fd09eb4e0bcb4bcb4b2e5b4b2b2b4fb5,0xfd486fd09cfd09efd487fd09cb4bcbcb4b4bcbcb4b02b0beb4b0b2263fd47efd47f6fd484b13f4cf4c3e0b0c6c6b022b0e072273773b0b00b030f5e3f5e3b060,0x6600bb40b0b0bbbbb0e022b43e023b0b2b022b0e07227377363fd480fd4816fd485b13f3bf3bb0b00b030b0603f5e3f5e06600bb40b0e0f5ebbbbb0e1fd488b,0xb0fb9b0c3b133fd4828c3b1fd486ce33c3c33b9c33c33b0373f597f593e67e0f1eb5b0833b9070f59e170b003f5e3833b0fd4880b5337e130f1eb0e1b97b9f5,0x9e07b03f5e3b0fd43837e137b0b07b0fd47333f5eb03773b0bdbd37f5973f1e3e12e3bdbd22bdbd2b92bd2e1b0bdf1e2bd23cab122fd4838cab1fd487c022cac,0xa2b9ca2e232323232e1bdb52e1b90b003e1b0033c6e130bd2e1b9b033b03b9c6b9c63b023232bd23e15225e0b055b07e11b0b03138b05775b97f1e5577171755,0x771177b9150757b0e0171e0227707070709097a771013101b11001008100b510e010e0110b590110890101710131a1101171710010019191e10100b01010e019,0x1191e101710e399a017710e010e0101901b32b30b32b30b3e62b320e0b30b30b30b32b32b3b1b322b3022b320b5b3090b3090b300b9b3003b3ab3b30b3b32b32,0xb39b39b32b320b32e0b39b39b30b300b9b30992b72b9209095575577575578757e057575577852525e227572525255755745547e148c684b0755775754b054b0,0x55872e075757e1557752525e22757252525e2b1575b157b055b07e1b0b0c6b0e057757fd47d5057707575b0b058855b075757587e152257e0577057507757757,0x878577b8b85b7b855b8525b2525e1f065b757575e27e0b8b855b7b8b7e17b7fd12f757e1558525253b7f0753b735f077752b825753525753b85b7575b85e27fd,0x489b7fd12ffd48a7577557755b2525b852b8b85b8b85e2bf5bf57575e0b855b87e0535252585f07bf353b8f0757b82527753575253b8b855b8b8fd423bfbffd4,0x397fd130fd130757e15b85bf575b85e0b855b87fd48bbffd130fd48c7577557758585e385258523853857575e245545f07f07c6f07c65f07cb33cb7cbcb75775,0x53525852cbf07538575cb5535e037e057cb2527753575253783cb835373755775577ce775fd489775fd48b5337757e057e053e05857e0575e2757e05375375e0,0x755745547e143834fd43a577575754fd4755385535758377857e0575335224fd0947c6227c08c07c6f05fd48a7c6f05fd48c3e0783e1482e5d42d42e17e02723,0x8282e232323223224224433437734232332e13e2838383837387fa03383383e2fd3b2fd3bcfd3dffd4167fa0fa0783838fd43b37737fa0fa078fd47633883773,0x8f80837fa07383e12e2fd0942fd0942e18f80828238282e232323232fd3b322fd41783383883823232823e11171171b1171b117151519191b31b311a11a177ab,0x8151a9191b31b31e071715c01a5b2189b118981b1b371b1b3b11718171718a59575b3515517ab3b3a919711b3715b1575b1575775775e2757575755b855b87e0,0x585a5b25c05b1b8858b8b157b8b15b17758575758b8b855b4b8fd424b4c6b47b4fd131757e15b85b8575b85e27fd48dc6fd131fd48e7577557755b15b15e2b15,0xb15b15b156b156b1565655b155b145545b1b1ab1c65b16b1b16b166b157755b1585c05b16b15b1b85b1565e26b1b15b16b15b16b15b1575b1586b166b165b176,0xb1556b155778775a775fd48d5787b157e05b17b158775b157757575e277577575755755745547e148c684fd43c577575754fd47754c6557575c37e0c057e0575,0x7757b14f6c7c64b178e07c6f05a7af05fd48e4887b148784b17caca477f4b4d44d44e17e04778ca7ca747ca74787e0c077c04caca4488487784e287ca8ca8477,0x8b17b17b17b17b1b1d6b1ceb1e37ceb17cefd3b5ac3ab1ad6b1b18fd1328b1fd43d8778b1c3d6b1b1fd47888fd132b18778b1d6c0b17d6b17ceb17b18b1e2ab1,0xf6cb1cab1f6cb1d6ceb1c0b18b1ab1ab18b1cab1e2c0c0b18c0fd3b6acaab188b18ac08b188b18cac08b18b18155fd489551a5775105e0f251105750595e475e,0x75e0115e375754535e415517b975b3f05c6b3b3f05f06fd48af06f05b3a7b9c67b30b9f05b9f25b7b70990f05b9b9d42b92d475ca2b92f05b97744774223433,0x43273b7f05b9b71e2b1101013151510010019191e20e0fd3b71510010191191e1017158105b010e010e010901090101310171005050059a515510e010e010190,0x1b3e30b3b30b32b30b32b30b30b30e1b30b30b3e2b1b32b30b32b3f06b3f06b39b39b3f06b3b7b30e0fd3b8b30b309b39b30b300b9b308b3202b3090b3090b30,0x3b320b9b300990b7b9b9b70909]) c l7 n7
  have l8_15:=lSF2 rd8_15 798 rx7 (dH rP 915 104 [0x5e0fd48b5e0fd48d55057755775575757575e475e175e27575538554d55e3c6fd43e5e57f0575f1bf05c6f1bf05f05bffd48cbff05f05fd48eb9b907c6c6b97b,0x9c6bfbfc6bfbff05e02d42f05d4d475ca2ca2f05f05773224433437234477bff05f05bf5775bfbf37bfb4f25b855bf557f1bf1b757756bf6bfb8e14e0004560b,0xf5bfb806600b0b0044f11f25bbbb55f11f11fd48ff11f11b8b85b1535b15357575e27f815f817575755fd23555fd0fb7e053505b05850f81f815f817050bff25,0x3853f11fd48f0b553575750fd36ffd37255b9fd4197b9f817b9bff25bfb9fd43f57e1575f815f11fd4795bff255e2f11fd11ff2557f8175fd0fb5775f1bbfbff,0x5f1b2fd095f3df1b2f05f3df1bb9fd095f1bfd095fd095f1bf05f1bfd095f11fd11ff25bfc6f1bbff05b1bf2f05b1bf2f05bfb9bff05bff05bfe4fd236bfbff,0xd0fcc6e0bf3b92f052f058f050bf3bf3f110bf3f05bdf052bf0fd370fd373b9f05b9fd41ab9bfbfb9bfb9c6b9c6bff11bfbff05bff05f05bfe24b1328e0b1fd4,0x90b2328003483883033003403e14b50e1b020e23e10e142420033874733400b00e73080e0330e04d34d30338433080080030304030e02020b10e020e330e8202,0xe270e030e143830e53e10ef8038430eb4b122b7b122882082e20232e23232e14b52e10e13e10e12e10033b77473342e10e322030b70e023202e132420822800,0x30302021012121b11221022120b51090109010b3212b3010171013181101121219191b31b31e1012e019191b31b31e209922b3b32124100b3b30919011b301e3,0x3131b112101219191b31b31e10b010101009191b31b31e20b012100209900b3b30188190129010b3012b32101310171200b3b30919011b3018b13232b7b13e00,0xe02b02b7b0003e020e1b72b020032b77b773380038383033003803e1b0b00b00b00e530b70e0330e0b0b00388308008003030803]) c l7 n7
  have l8:=(LNa (LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 l8_7))) (LNa (LNa (LNa l8_8 l8_9) (LNa l8_10 l8_11)) (LNa (LNa l8_12 l8_13) (LNa l8_14 l8_15))))
  have n8:971=rd8.length:=by decide +kernel
  have l9_0:=lSF2 rd9_0 971 rx8 (dH rP 7713 83 [0xb22f49b2b222b222b222b2282b228b02b22e2b2b22b22c2b2f51b222b2e1bab2ba2b228b2dbb2b0fd051fd051b0b022b0c0c2c2c02b2b2b02b02e2b22b22b0b5,0x28b082b52bd2b52b52b2b282b2b2c228b0f5222bdb0b0fd051b0c0b02b02b2e08b28b2e08b2e0dbb2e3b5b28b28b2b5b2d7b2b5b2b5b2e08b2e0d2b28b2ef50f,0x53b2e1f61fd0a1fd0a1fa4fb6fd133fd133fb6c0c2c2c0b2e9fb6f4afd0a1fd133f62fb6c0fd0a1c2c0c0c2fb6c08e0ac2bafd0ffab2f49ac2b208800c2a08b4,0xbaaba80b2b2f370b20e680b40ba0b20e68c0080c008800b2fd13408b2ba80f3300f5b008080ba08ab2b2ab1b2e1f55baab1b2e08be8ab2beab2e1f51ab2e1f53,0xab5acdab2ab5ab2b2b5ab5b2f0cab2b4bcab2b4bcab1b28fc0baab1b2e08ab2f37ab2e0ab2ab2ab2ae2b2ab2ab2b4ab4bcb2e0ae0fd180b1a8a8fd181b1c8c8f,0x2fb1f2fb1c8c8b48bce1b48aab2e0aab2f71af86acdacdaf87c8c8af2fe0ac8b4d1abcb4bcad1b2f64aab2e3f2fb2b4b2b2b4c8f72af2ff73ab4abcab4f2fc8b,0x4b2e3f74bab2e08b2ef408f88b2e08b2eebcb2f71b2f65cdcdf66c8f2ff2fc8d1bcbcd1b2f75b2e5f2fb2e2c8fa5cdf2ffbcc8d1cdbcd1d1f2fc8d11aaf761b1,0x18181b11ae1b21b198189b11ab3ab1fd1351b1b3ac8d6181b41a181001aa1aab21aab2109a1a9010b3bd1ab301a1b41a1b41a01a0b21a1a1a19191b31b31a1e0,0xb4aab2f711ae0b29a1a9a1ab3d71ab3fd0a41a1b41a1b41a09900b3b301b4b410ab3b3a919011b301af67b2aa8a8ab2f71b2ae2fd0a4f68ad7fc1ab4ab4ab2b2,0xab2b2ab2b2ae2b2ab2ab4ab4ab2ab2ae2b2ab2ab2b4ab4fd136b2aab2e2b4b2b2b4d7fd193afd0a4fd194ab4afd136ab4fd0a4d7b46006b10b56b1b1c46b1b18,0x6b1089b186b1b1b06b1b1f61606b1b1c46b16b10b5606b16b1606b1b1fd0c76b1b186b16b1b1ba6b1b1b26b19b10609b16b16b16e6b1b16b1b99b186b19a6b19,0xa6b1b16b16b16b16b16b19a6b198af869a9a9ab19b16b1066989a9699606608f4cfd0c786b166b16696906061b1b181b11b11b11b11b181b1b1b21b1b1f896b1,0xb11b1b3b11b1b3b11b11b41b1181001b181b1b1b01b1b1fa4106b11b16010b3b11b1b301b11b41b1181b10101b11b11b116161b31b31b11e0b4af871a1a6b11b,0x19ab1b31b31e269960b3b301b4b416b1b1f77b3b3b16b119a6b111b301600b1b186b10b56b1b1fd1976b1b1b26b10b56b1b1b06b1b1b2606b1b1c46b16b10b56,0x6b16b1606b1b1f1c6b1b180b1060b1b16b16b1b1ba6b1b1b26b16b16b16e6b1b16b1f1c6b10a0fd1986b1b2f64b2f750b2b20b26006066080f1c0b1b186b1b1,0x6b16b16b16b16b1b1f1c6b1b18b1b2b1e06b106608b2b286b1b1fd19966b16b16b16b10606b1cece8e0b1cec3f52b1cec3f4ab1b5b1d6b1ceb1b5b1b5b1ce8c4,0xb18b1ceb5c1b18f0eceb1ce8e1f33b1ce88b18b18b1b1d6b1ceb1e3ce8b18cef72fa5ac3afd193b1ad6b1b18f9d8b1f778ace8b1c3d6b1b1fd19988f9db18c3c,0xe8b1d6c0b1ced6b18ceb18b18b1b5b1f3eb1b5b1c0b1e2ab1fd135b1cab1fd135b1d6ceb1c0b18b1c0c08e0b1c0cabdb1c0caf62b1b5b18b18b1b5b18c0c0b1c,0x8e1f5bb1c088b18b18b1e2c08b18c0f73fbcacaafd194b188b18ac08b188b18cac08b18b182c2a2afbd2c2ba288282a2e2b4c2bafd19b2ba8baab2b2fbe22aa,0x88afd0a722a8ab482fd1252e0fd0a682f438f432e28c0282c0fbf282e282cf2fd0a7f7822f798e32fd0a72aa22be8aaf8bc222ab2f370b22be2bebe22be2fbe2,0x232e232be3be2e1b2e10e23e10e12e10033be7be7330b2e0202e00e422030b402f7b2b22b22be0b52cd0cd2b52f0c2b52b52be3bc2be3be2bc00232022fd137,0x2fd137232cf20fd1a222fa60030302021201212122122122122c21212122819191b31b31121a1102202e0121029191b31b31e22e0fa712e1b212122c21228122,0xb2122890129012b3212b32121b4121b412e29922b3b32122190129012b3212b32121312171220b3b32919011b3212e0c22e282e1be2e0fc22e332e002e872e03,0x22b22ef70b222b22e3020e12e1bf0b402e6b02e0c42e8b82e0cf2e002ecfa82e10bf0bf2e11010281210ac2122100b210281028100c200be1090109010b302fd,0x13812b300fd139101710131a010101a012dd1a219191b31b311b41a1100b200122029191b31b31e220fc3fc41020b2fd1a91090109010b3010b30101b4101b41,0x9922b3b3212b4100b3b30919011b301909298929b1090909809389a39e2090938983900900fd13a0092029a90e1920290e097009390e090990090900909090,0x90fd1aa900b09090909090e090e090089008900990e2388300900909090e110102812108c2100100b510281028100c41002120fc590010b3212b30101710131b,0x1010101801381a319191b31b311818110e01019010900b31b31e20fd1ac100b010900b510900c410b3010b30101810181009900b3b3018810e0fd1adb3b30901,0x980011b301b2b22b2b222b228baba2b2fd12528228ba2fd125288282e28282f7bde2c22b2e0f7b2fa72fc3fc4fd1aa88fd1acfb722fb78baba8288fd1aeb528e,0x2b52d72b52b52d7882bacfba28fd1affc6282fd1b122fd0892fd089282bacfba2fb7fd1b222fd1b38e32fb722b228282b22b2b2c22b2b2de2882b58828b0b52,0xb22b52b52bd28b2ba2b288b22b22e082288282e28282b22b22b2fd1a9b088b0b022b08baba8b0fd1b4282b222b22bd282b2b2ba2b0f8d22bd8e32b020b10e020,0x280e02208080c22e182fbf20202e23283820ea220e4220e5b522080e0f8e220820fd1affc62020b0fd1b420e020e0202020202008200820e032e0002e10e270e,0x3220e02e332820e0f69220e5202e902e002e0b52e082e082e0f8f2e202e872e032202ef7082202202e10e12e10e12e0fd1b12e2b22e002e002e882e082e502e,0x602e10e12e188f33083838e0388f7830387fd139003303383830ce8fd1a20fa80e4800fd1ad30708fd1b2088f8d080b5080fd1390808080808380838080fd139,0xfd13900f69338037730fd138807fd13903803032e20202b528282f3e2e10fd1388282388f5b08282882282f79202323283820c08fa6220e230802fd1b3282bd2,0x80828082838283828023232820303b22b222b222b222b2282b228b02b22e2b22b22b2b22b22b2fc7b2b2deb2282b2b2bab2bab0fd0aafd0aab0b022b0c0c2c2c,0x2b2b2b0fa92b02b222b22bd2b22b22b0b528b082b52bd2b52b52b2b282b2b2c228b0fd1bb22bdb0b0fd0aab0c0b02b02b2e48b2e1c2b28b2ef30deb2e28b2e2,0xfc8fd1bdfd0acfd0acfd1befd0abf7ff7ffd0abc0c2c2c0b2e1b5b28b28b2b5b2d7b2b5b2b5b2e08b2e0d2b28b2f90b2e5f7fb2e2fd0abf91f7ff7ffd1c1fd0a,0xbc0fd0acc2c0c0f7ffd0abc0b2bab2bab2e2bab2bab2bab2bab2c0b2c0fd1c2b2b2fd1c3fd1c4fd0b1fd0b1fd1c5fd0b0fd0affd0affd0b0c0bac2c0fd1c6b2f,0xd0b1b2fd0b0b2fd0afb2c0b2c2b2fd0b0fd1c7fd0affd0affd1c8fd0b0c0fd0b1c2c0c0fd0affd0b0c08e0b2e78e1b2e288b2e08b28bab2e4fd0ffb2fd0ff88b,0x2e0fd1c988fd1cafd0b4fd0b5fd0b5fd0b48baba8b2e188b2e28b2b28e2b28b28e0b28ba8fd0b4fc98fd0b5fca8e3baba8ab2e1fd1cdfc20b2be0b2e00b2e00b,0x50cd0b20b50b20b50b50f0c0b2b4b2bcfd1c20b2b4b2bcccab1b28fcbbaab1b2e08ab2e00b2ab2fd0a2ab2b2ab2b20aa00b2a0ab4bcab2b4b2e00e2a8a80e1f4,0x2b1f42b100b48bce1b4800b2e000b2f920fcc0f7a0f7a0f930c80f420f420c8b4d10bcb4bc0d100aa0e0b2e0f420b4b2b2b40fcd00fd1d300a0a0f420b4b2e2f,0xd1d4b2ef408fd1d5bab2e08b2edbcb2e1f92b2fd1d6f7af7afcec8f42f42c8d1bcbcd1b2fcfb2e5f42b2e2c8fd1d9f7af42fd1dac8d1f7abcd1d1f42c8d1100b,0x2100ba100b2100810a10010e0b2fc710e0b2fc81090109010b3010b301010b4fd1c31010b4f0d10108ba1010b1b210e1b21090109010b300fd13c10b300d6101,0xb410181a0b2101a01ab21aa19191b31b311b41a100b2f9210e0b290109010b3010b30101b4101b41009900b3b301b4b4100b3b30919011b30100b2fd1dbba0b2,0x8ab2b20b2e00b2e00e6b4b20b4b20afd1dc808ab2b2f92b20e3fd1dd00fd1de0b40b4ab2b2ab2b20aa00b2a0ab4fd136ab2b40aa00b2b20b4b2b2b40fd1df00,0xfd1e000a0a0fd1360b460b16008900600b0600fd1bd606060606060606060e0b9fd1c460e08fd13d606b16b16060909b106b1fd1c96b1b16e6b1b96b1b190060,0x9a609a60060606060609a60980fcc909090090600669090969960660b7b9b9b760660669690606100b5100c41008100810b1100100b0100fd1be10600c410600,0xb510b3010b301010b4fd1c510108f821010b1ba1010b1b2100100b2100fd1e160010b3010b30101b4101810101b101b1fd1ca1b1b116161b31b311b41b110f93,0x10106010900b31b31e269960b3b301b4b41600fd1e2b3b306019a6011b30160b10e0600b5600fd1e3600b2600b560e0b0fa960e0b2f90606060606060606060e,0xf1cfd1c660e08fa160e1b10606b10ba6b10b2606b1b26b1b16e6b1f1c6b1b160e260e0b2fcf0e260060660e4860060606060600f1c60080b20e06006608b2b2,0x8600fd1e46606060600606b1cece0880cec3fd1bb0cec3f910b50d60ce0b50b508080b508b9cecefd1c70ce8ce8f2ab1ce08e0f8ab18fc9b1ce80b1d6b1ce00b,0x1b10b18ceb1ce8fcdfd1d90c30fd1df0e3fd13a00fd1e280b900c3d600fd1e488fd13a08c3ce80d6c00ced608ce08080b50f3e0b50c00b10b10e2ca0fd13c0d6,0xce0c008b1c0c00880c0cabd0c0cafd1c10b508080b508b9c0c0fd1c80c08c08f47b1c008e0fd0a3b18fcab1c080b1b10b18c0b1c08fd1d3fd1da0ca0fd1e00e1,0x80b9008808cac080808a2baab22e082282b2282b2288282e28b2282bab2fd1e522b2aac22b22b2adbb088b0b022b08ab48288b0282e282b22b0b528e02b52bd2,0xb52b52b2882b2b4ba28b0fd1e622bd8e32b022b2282b228ab22ab22e082288282e28282ab22b2adb2c2288ab528e02b52d72b52b52d7882baaba28fd1e7fd1e8,0x22fd1e9aa88afd0be22a8ab48fd1ea282e282cf2fd0befd1eb22fd1ec8e32ba22bebe22be8aafd1edc222b28aab2b2ab2e02be2ab2fd1e52b22afd1e7fd1e82b,0x53cd2cd3b52be2b52b52f0c2bc3be2be3bcaa22be8aafd1eec222ab22beab2fd0a22e13232e23be232be2e0ae0fd1eff213e1fd1f0f21f0c72e1f0c733be7be7,0x332a2e0ae033af0c22a3ab43fd1f1fd1f2232fd1f322fd1422fd142232cf2f0cfd1f422fd1f53e32be212212a2212e012122f76921a9210b3212b3212121a121,0xa121212012121212121219191b31b31a1e022a2e0121a29191b31b31e22e19922b3b3212219a129312b3212b3212131217122ab3b32919011b3212e082e0c22e,0xb22e082e282e2c222be2e332e0f212e872e032e2b22e2b22e2fd1e92e0c42e0b02e8cf2e0b82e3b22eab22e6a2abfbfa2e1bfab4bf2fab2ecf942e1bfe12e11,0xaab21a12121a122aabe1a93139a17b3a2fd14312b3a7fbb131717131001aab22dd1a2b21a901a9a10b301ab3bd101b41a1b41a1a101a0121219191b31b31a1e0,0xb4aa122a29191b31b31e209922b3b3212b410ab3b3a919011b301900920898ac49288980b59b1b1389b0389a90988c498980b5009b13b1903898389898928898,0xac2929b1909b1093939e23909839389330f2192029a9a80792029703970793a9a9983939a0909398909900b1b10388308908909090b1031a8f9d181212181331,0xaa212afd1f89a817b3212b37131717131001b1b1381b0381a90189810b301b1b3b110181818181b1101b10131319191b31b3181e08a1a19a13983b31b31e2099,0xb3b30188108f21facb3b38981980811b301200b1e02208e0f21fd1fa2288080b5282b0282fd1ea20382800202b12b12028382838b1b1200b10082288b18f21,0xc22e30232e23823280f210a0fd1fb0afd1f1fd1f222fab0e322030803e02e0072e10703870733223e02e3328208f21fd1fc2280803030202e182e0fd1fd2e0b5,0x2e082e8a2e0fd1fe2e282e872e032e2b12e882e002e882e082e302ea82e2fd1f32e10e12e130802e332e682e103032e138e1ce388fd1e6388fd1eb387fbb387b,0x538388c438388c138383838e038e0f8a83837387fbb3e383e08fd1f4af94a7afbb783838fac37737fbbfbb78fd1fc338837738fd143837fbb7383e1282f3e2b5,0x282e2a2fd1432e18fd1438282328e1c0282bd282fd1ec2838283828382838e028e0fd0a32e13232382328fd1f522a83383883823232823e1ab220b222b2282b2,0x2822fd1ff2c2202a2e2a2a20b2b2fd200f95220f960e2220b40b402ba2b22b2280b528082b52d72b52b52d7b482c2b4c22802a2e2b42cf20fad22fd20400a0a0,0x2022b228282b2ab2b2282b22b22ba2b5a828ab52d72b52b52d728ac22c2a8ab22ab22e2a2a2e2a2a2faefaf22afd207ae1fd0c222ab4ab4afd2082a2e2b42cf2,0xfd0c2fd20922fd20aab4ac2ab42fd0c22b22fd1ffb2b222882b2b2fd125b028e02e2882b228b222b2e022b2b2b088b0b022b08baba82b2b2b0282e282b228282,0xe28282b0f9822bd8e32b022b2b24b1b2b222f7bba4b1b2b222be84b222fd200f954b222faefaf2b2b24b52cd4b22b52b22b52b52f0c4b22bc4b22bc4b122f5cb,0xaab1b2b222ab22ab222b2b22b22b242a2e2a2a2e14aa4b148484b14c82e14c848bcbc4bcb482a2e04a4aa4c822ab4ab4a4f6a242b222b22fd145242b24bc24fd,0x20e22fd20f44a4ab42c8210b1b21a2ba10281ab1b21b11a2ba121ab1b21224ab21b198189b11ab3a2fd14612b3ac8d6181b41a181aa1a120f961012afd2072ab,0x2109a1a9010b3bd1ab301a1b41a1b41a11a12ab21a2a19191b31b31e14a122a29191b31b31e249922b3b3212414ab3b3a919411b3b416b1b16b10b562b1fd210,0x6b1b1b2620b56b190609ab1b18606b16b160606b16b1606b1b1fd0c76b1b186b1626b1626969b1b1b06b1e06e6b16b19b186b192629a6b1b16b162626b16b19a,0x6b19849b099ab19b16b1b166989a96996b166b14b0486b166b166969b16b1610b1b51b12fd211102b51b1b1b21b112121b11b181b1b1212b1f7d6b1b11b1b321,0x2b3b11b11b41b1181b1b11b110101ab1b18106b11b16010b3b11b1b301b11b41b1181e1b1b1b01b1e016161b31b31e141b016b11b19ab1b31b31e26996b1b3b3,0xb11b0416b1b1f99b3b3b16b119a6b111b3b116b1b16b120602fd2086b10b562b1c46b1b1862082b186062b1c46b1620b5606b16b1606b12f1c6b12862626b162,0xb1ba6b1b1b2622b1b06b12b16e62626b1b1ab1fb06b14f6a22b246b1b16b166b18af1c8b1b186226b162626b16b1b1f1c6b1b1822b1e062266242426b1b1fd21,0x566b16b16b16b1b16b16b1ceceb1ceafadb1ceafd2098e0b1b5b1d6b1ceb1b5b1b5b18b18b1b5b18f0eceb1ce88b18b18e0f98b1ce88b1b1d6b1ceb1e38b18fd,0x20eac3ab1ad6b1b18fd1478b1f998ace8b1c3d6b1b1fd21588fd147b18c3ce8b1d6c0b1ced6b18ceb18b182b52f3e2b52c02e2a2fd1462e1b1d6ce2c0282c0c0,0xb1c02fd204b1c02fd20a288b1b528b182b5b182c0b1c028b12b1228bd2c028b12b12b12b12fd20f22ab188b18ac08b128282c02b18b18b2b222be8b2e122b2b2,0x2beb2e122b2b22b22b22b2b232be3b22e23b2232be2e0b2f9ab2b2fd217b2fd218b0b03e1b0e072e1b0733be7be7332b22e0b2f9ab2f55b2f742b22b2b2fd219,0xb2fd21ab033b0b022b03bebe32b2b2b0fd21b232b222b22bd232b223b52b23cd2b52bd2b52b52b23bc2b23be2b2b0fb122bd3e32b02ab2e02e0dd28ab22e0b2f,0x9ab2b2fd21db2fd21eb0b0a3a3b0e072bd2bd22b0f9b7fd148a3b47a7b43ab22ddab2e022ab22a2b22b2b2b02ddab22e2ab22a2ddb2f9a2e0b22b2f7eb2fd221,0x202b2a0b2fd1dbb0aab0b022b0b4ab4a2aab02b02e2b42b22b002ab0a20202b22bd20b4b42b2b2dd2b4b0fd22222bdb0b0ab0ab02b02b2b288babab2b2fd0ff8,0x8b2b288bab2b2fd0fffd0ff88b28b28e2b28b288ba8e0ba8e0f55deb2e1f7edbfd223b58e1fd224b5f30d7bdb5bdb5f30d788bae188f55f74b2e1f7efd221fd2,0x25fd2268e1fb2fd228f30f30bde1f30f3088bae188fd22988b2bdb2bdb28b2ba8f30fd22a8bdfd22b8e3bdba8b28bab2fd0ff8b28b28e2b28b288ba8e0baf74b,0x2b2fd221fd22c88fd22df30bdbdf308baba8fd22e88b2bdb2bdb28b2ba8f30fd22f8bdfd2308e3bdba8]) c l8 n8
  have l9_1:=lSF2 rd9_1 971 rx8 (dH rP 8329 21 [0xb28808ab20880dbb2b20b2fd219de0b508080b50d70b50b50d708b4ba0ba88ab2080b288a8a8088008a08e1fd219fd21a0b2e00fd1db0fd23108080fd2320fd,0xb80bd0bd0fd0b8880bab4ba0808800b2bd08b2ba80fd23300fd234008080bd08b288b2fd1dbb2b2fd21afd23588fd236fd0b8bdbdfd0b88baba8b28b28e2b28,0xb28e2fd23788b2bdb2bdb28b2ba8fd0b8fd2388bdfd2398e3bdba8b183288b18b0b232b138b1fd1c93b1b1b0b1b138388338383b13b13383e083e0b1b0b02b12,0xb0b0b108b5382830288b08fd23ab1b08b17b12b12b173387b1733b0e18fd2258fd2263038808fd231383e0b1b0b0b1b1b03883b1e133b1b0b1b1b03883303838,0x30803b1e03038383838b183b183e3b183b18382832b1b08b23e0b1b0b02b12b0b0b108b5382830288b08fd23bb1b08b17b12b12b173387b1733b138b1fd1ca3b,0x1b1b0b1b138388338383b13b13383e08b0e18fb28fd2283038808fd232b1b03e083b0b1b1b03883b1e133b1b0b1b1b0388330383830803b1e03038383838b18b,0xfd23c3b18383383833b183b128b1b22b182288b18b0b22e0b1b02b128288328382e2382328b1b0b0fd23db0fd23eb1b0b0fd21b22b0b08fd2298fd22e202880,0x8fd237b133b1b022b03883e18b08f6b2e0b172e1b173387b17332b1b1223e02e333282330283820202b12b12038283828b18b0fd23f228383e22828388fc9388,0xf9888383887387fd1483e08383383e08fb1b0b0fd2228fd22a8fd22f38388fd2338fd2387fd148fd148783838fd23c37738ce87b0b078fd23f338837737b5387,0xfd14838388c138388c438383838388bd837fd1487383e122822bd2bd2bd2e2b528282bd8bd828238288fca228bd2828288328382382328bd22bd8fd22b8fd230,0x28288fd2348fd239833838832c088232328238283828382838283e1ab200b2aab2080b2a8ab2ab20aa00bda0ab4ab40b2b2fd2400b2e00e6b40b40fd240de08b,0x2b20db0b508080b50d70b50b50d7b480c2b4c2080aa00b2bd0b4b2c2b40fd24100fd24200a0a0bd0b4ab2a8fbdab2c2c2a8ab2afbdab2c2aab2ab2ae2bdabeac,0x2b4ab4c2ab2b2fd1eddeab2b28adbab5a8a8ab5fd0c5d7ab5bdb5ad7b48ac2b4c2a8fd1edab2e0ae2fd0c5abdab4ab4afd243aab2bdb2bdb2b4b2c2b4fd0c5fd,0x244abdfd245ab4ac2ab4bdfd0c5b4b2bafd19bb2c2bab2e2bab2bab2bdb2bab2c2c0b2c0c2fd246b2b2fd247fd248fd0c8fd0c8fd249fd0c6bdbdfd0c6c0c2c2,0xc0fd24ab2fd0c8b2bdb2bdb2c0b2c2b2fd0c6fd24bbdbdfd24cfd0c6c0fd0c8c2c0c0bdfd0c6c02b2e1fd24dfd21e22b2b2afd24022b2b2afd1ed2b2b22b5b0c,0xd2b2b0b52b22b52b52bd2b2b4b2bcfd2462b2b4b2bcccab122fd24ebaab1b2b222ab22fbeab2e022b22b22b2b2b02f43ab22e2ab22a2bc2e0ae0b0b1a8a8b0b1,0xb0b02e1b0b0b48bce1b482a2e0aab0aab0b022b0b4ab4ab0fd24f2b02b222b22bd2b42b2b2bc2b0fd25022bdb0b0ab0ab02b021aafd2181aa12ab210120b21a2,0xab2109a1a9010b3bd1ab301a1ab4fd2471a1ab4f0d1ab1b2121a2fd0a61b1122aab21b198189b11b0b3a2bd12b3ab0d6181b41a181a1a1aab211a2a2ab219a1a,0x91b31b31a1e0b4aa122a29191b31b31e2b09922b3b3212b41b0ab3b3a919b011b3b016b1b1620b56b1b1fd25162b1b26b10b56b190609ab1b18606b16b160606,0xb16b1606b1e0fd0c7fd2486b1e08fd13d6b162b1ba6b1b1b26269a6b196b1e2b066b16b16e3b1b16b1fd0c79b186b192629b06b1b16b162626b16b19a6b198b0,0x9b099ab19b16b1b166989a96996b166b18b0b086b166b166969b16b16120b51b1b1fd25212b1b21b10b51b1b11b110101ab1b18106b1b1c41b16b10b510b3b11,0xb1b301b11b1b4fd2491b11b18f821b11b12ba121b1b1b21b181b1b1212b1b06b1b11b1b3212b3b11b11b41b11811a1b111b1e2b016b11b161b31b31b11e0b4b0,0x1b016b11b19ab1b31b31e26996b1b3b3b11b0b016b1b1fd253b3b3b16b119a6b111b3b116b1b16b1b1060b1fd2436b1b182b18606b16b160606b16b1606b1e0f,0x1cfd24a6b1e08fa162fbf6b126b162b1ba6b1b1b2626b12b12b1b066b16b16e3b1262f1c6b1b1ab1fd2546b1b0fd24f22b0b06b1b16b166b18af1c8b1b186226,0xb162626b16b1b1f1c6b1b1822b1e062266282b026b1b1f9c66b16b16b16b1b16b16b1ceceb1ceafd241b1ceafd2448e0b1b5b1d6b1ceb1b5b1b5b1ce8c4b18b1,0xceb5c1b18f0ececefd24bb1ce8ce8f2ab18f78b1ce8b1ce8e1fd0a8b1b1d6b1ceb1e0f43b1f43b1b1ce8b18cefd250b0b0ab1ad6b1b18f6b8b1fd2538ace8b1b,0xb0b1b1f9c88f6bb18b0ce8b1bdc0b1ced6b18ceb18b182b52bd2b52c022bd22c02a2bd2e1b1bdce2c0282c0c02c0afd2422c0afd2452882b5b1828b1b528c0e,0xfd24c2c08c08f47b12f79b1c022c02828bdb12f43b1c02b1c02b12c0bd22ab188b18ac08b128282c02b18b18a08088ab2080b288a8b2ab28088008a08e1088b,0x2b20b20b20e580b40b2b20b2e00b20b508080b50d70b50b50b2880b2b4ba0808800b2b208b2b280fd25600fd257008080ba08b2b28e1b2b28e0b2e6b58e1b2b5,0xb2e0b5b2b5b2d788b2bab2b288b288b288b28b28e2b28b28e2b2e3fd25888fd259fd0cbfd056fd056fd0cb8baba8b288b2e28b2b28fd0cbfd25a8fd056fd25b8,0xe3fd056ba82b2b222be84b2e022be84b2e02beb2e12beb2e12b2b22b53b22cd3b52be2b52b52b22bc3b22be3b24b222be8b2e122b2b22b2b222b22b22b2b2323,0x2e23232e14fb3b24f143e14f14472e14733be747332b22e04fb34334d422d43bebe34fd25d232b222b22fd058232424fd25e22fb43e32be220284b2e040b2b22,0xdd284b22dd2822ab2e02e04fb3b24f1443434f14472fd2602fd149224fd2617fd14a43b4747b432b2b22ddab20b220b2e12aa204a2a40202b22bd202b4b2b22d,0xdb4b4ab22ab222a2b22ab242a2e2a2a24fb32e0b224aa4d422ab4ab4a4242e242424fd26222fd26344a4ab42d42388320848ab23288b180b53880308fd258b1e,0x3038383030b1b13b14038383838b1832b1832b13b13b1b138b1b1b03e1b13b13e5b1f1442b124fd264b1f148b17b12b12b173387b17334b0b04383e0b1f14b0,0xb1b1b03883b133b14b1b143843b183b183e3b18330284f148b2b108b53828b183232b183e0b1f1442b124fd265b1f148b17b12b12b173387b173e0883880308f,0xd259b1e03038383030b1b13b14038383838b13b13b1b138b1b1b03e1b13b13e24b0b04b1f143e083b0b1b1b03883b133b14b1b143843b18f14fd2663b1838338,0x3833b1832882880208b2220848b2b22288b180b52b1b120388b228380b5202b12b12028382838b12b12b182288b18b2b22e0b1282b1b03232e23232b1f14f14f,0xd267f14fd268b1f144fd25d22b24b133b1b022b03883e12e0b172e1b173387b1733223e02e3332423b18f14f5d228383e2282388388fd256388fd25a88ce387f,0xd14a387b5383838383838383883838838e0fd0a87387fd14a3e6fd25ec3c3fd2627fd14afd14a783838fd26637737c3fd14a78f5d338837738fd149837fd14a7,0x383e1282f3e2b5282e2f3e2f3e2e18fd14982823288288fd257288fd25b28c028382838283828388282282828bd32323232fb422fd26383383883823232823e1,0x880083380808388383033003803e10b58fd26a0b20080e080e130808fd26b088b208080808080d7080b5083808380803300b5b50388308008003808308033808,0x380808b5380b2380fd26c08080808080b5080d738083808e000838383033003803e1fd26d0b20080e080e1308003300b5b503883080080030308038282282282,0x28282828328382e23232b222b28fd26e28288fd26f8338b022b038832b58e023282e13282382838282bd282b52838283828e02283e328238383838388b2388b2,0x88b538383838388b5388b2383838388383883883e28383e2b2b0b0b28338b0b5b5b03883883388b0e13883883883e38833b5b200b5b533fd270800b5b533fd27,0x180b50fd26a0b50fd26d0b53b20b53b20b5b50b50b50b50b50b53bc0b53bc4b133fd2728ab1b2b233ab200b2343b033b2b53b50b503403e1b0e00e23e10e14b1,0x4b10033bcbc4bc3300b0e00e730b40e0330e04d34d303b0430b500b5003bc0b530403100b510081008100b51013101b110e1b51090109010b300b510b300d610,0x1b4101310a10101010100b2100b290010b3010b30101b4101b41a11011b0149a010901b31b31e10010e0b09191b31b31e209900b3b301b04100b3b30919a0011,0xb301a08088ab2080b288a8a8088008a08e1088fd273fd2740fd2750fd2760b50e0b50e180b40fd277fd2780b2fd279b20fd27a0b508080b50d70b50b50d7880b,0xab4ba0808800b5b508baba80c100c1008080b508ab208e00b2088afd27b0b2ab20fd27c0b508080b50d70b50b50d7880baaba08a08088a8a8088008a08e1fd27,0xdfd27e0fd27f0fd2800b50e0b50e180ba008800b5b508baba80f9d00f9d008080b508a2a2e082282b2282b22882f438b22e28282b222aafd2812b22b2afd282b,0x88b0b022b08aba8288b0b5282b52e182b22b0b528e02b52bd2b52b52b2882b2b2ba28b0f6b22bd8e32b022b228282b2afd27b2fd283afd27a2fd284288b0b52,0x8e02b52d72b52b52d7882baaba28a2a2e082288282e28282fd28522ab088b0b022b08aba8b0b5282b52e182cf2b0c122c18e32b022b5cd22b584afd286fd2872,0x2b584afd288fd27b2b50b5fd273fd2742b50b5fd27dfd27e2b52b22b52fd2850b5b52b52b52b52b52b53be2b53bc4b122be8ab1fd289c222ab220b22e20b52b5,0x3b2b52e13232e10e23e10e12e10033be74733202e00e422030be0e0232022d32d3232420b522b5003030202922929092902292e0929228922b29228922fd28a9,0x202292e092e09a229a9e229292929292929292092929292202e0929029e1292909092e1992e690929092e092e0922392279220922909092e482e0fd28b2e0b22,0xe082e7b52e4382e10b52e872e032e3fd2752e0fd27f2e7b02e8cf2e0b82ebb02ea020e12e1bf0cf0202ecb02e10b00b02e19028900fd28c900fd27a902890929,0x29b192200b59090909090202b5920e0c19007900390a90900fd27690900fd280209a209a90020902090209a209a9a9909929290909a09292929200922029e109,0x2909090992e2424200920909090202b4b422be8b4b4bcc022b4b22beb4b2bcbc2e23232e23b2bc3b22bc2bcbc2e0b4e0fd28df103e1fd28ef10fd0d072e1fd0d,0x73bc38bc7bcfd28f7fd29033b4bcb4c02be282be28b4bcb4c02b42e0b4b4fd29133b4fd0d022b43bcb4b4fd2923b4bcd1bc2be2beb4bcd1bcfd293fd294232f,0xd29522fd14b2fd14b23bc2b8fd29622bc2b22be2b2fd0d0fd29722fd2983e3b52cd2b53cd32bc22bc2b52be2b53b2b21121b411515121212121212121212b412,0x1212e0b4252121b42a1f06121211b411b411b412121052e05252525125521125252122f10122312e012e012123812127fd29912122c012281228122b22fd29a2,0xe11f06f061102e11a122112e2121a252522852522c022bc5225223522f1052e052e052527fd29b525238522b252285228522c05225b225e2252525252b252525,0x2e1522b42fd29cbfbfb42e15b8b4b4fd29d55b82e15b82fd29e5252252e05525525525252522fd29f2e15bfbf55b02e15b8522552e2525b221b412121b4122b4,0xb4bc1b4a313af10172b42fd14c12b4b47fd14d131b47fd2a0171b43810b4c01b42810281b4b4c01b41b41b4b4fd13611212121212121ab41a1b41b4e1122b42a,0x1a1b41211b411b411b4b4fd136101b410b4fd136fd2a12a2e21b42b4fd2a211b42b22dd1b4fd0d4fd2a322fd2a4a1ab41102a201a12b41102bd201b41aab1832,0x88b18b9c032b138b1b93b13b13e2b13b133b183b1383883e0b1f10a2b12afd2a5b1b48b17b12b12b173387b1733b108b5382830288a8c0fd291afd29ca383e0b,0x1b4f10b1b1a38e0fd2a638fd0c7303880b133b1f10b1b1f1038e0fd2a738fd0c738388b0b183b183e303830383b183803b130b1b13b1b1181212181331b4b421,0x2b4fd2a8b1b4817b1212b17131b47fd2a9171838108b5182810281b48c01181b411313131313131b181b118188b41b41b1b413383b41b111811b411b4101810b,0x133b1f10b1b1f1018e0fd2aa11b438381b0b18f10fd2ab3b1838138381103830181b181103b1301b11b1b17b27ba77c2b28e07fd290b47b4fd2ac787b47e2b27,0xba77c2c0c2b47bab4c27b47b478787e3babafd292b4fd29db4fd2a688b47b4fd0d87b4c07ba7b4c2c0fd2ad88fd2ae7fd0d8fd0d87b477b47fd2af8fd0d8fd2b,0x787787e1b128b1f1c2b182288b18f10c02e33232e23b183b128288b1f10f10b4f10fd2b1b1b4fd293fd29422fd29efd2a1b133b1f1022f1038e0fd2ad38f1c2,0x28803e02e0b172e1b173387b1733b108b5282820288f108c0223e02e33828fd2b222f1c28282b0b18f10fd2b3228383e202820383282202b1202b13b1b15252,0x5252522b4522fd2b452e1852e052e052527fd2b5525238522b552285228522c05225b225e22525252528525252e0fd2955522b133b12e158e0fd2ae55b82e150,0x2252e03252552552552525252282e15335502e158522552e2525b127b22ba27c2b27fd290b87b8fd2b68e0787b872277b22b227c2c0c2b22bab2c22e28282e3b,0xabafd29622fd2a2fd2a788fd2aa7227c022c0fd2b2282e3c02b222b2c07fd2b722fd2b8782282e18388ce383837387ce3e3883838388fd297fd29afd29ffd2a3,0x7fd14dfd14d783838fd2ab3877fd2af38ce38388ce7fd14dfd14d78fd2b333883877fd2b738ce38388ce8fd14c837fd14d7387b538387ce3e283838383882e2f,0xd0d62fd0d62e18fd14c828232b528282c08288c02e232323883828288fd29822fd2a4833838e0fd2b038c028288c082323828fd2b822c028282c03e282828383,0x883b2b2ab1b2b233be8ab1b2b233be8ab23beab23beab23b2ab23b23b53cd3b23b5ab23b5ab53be3b2bcab133be8ab1b2b233ab23beab2e03a3a3e2a3a33b23b,0x23b2bcb2e0ae0fd2b9b13e1fd2bab1c87fd0d9b1fd0d9b1c8733bc7bc733aab2e0ae033ac8afd0d9a3ab43b2fd2bb33b2e3fd0d9b23b2b23c8fd2bc3fd0d9fd2,0xbd3e3bcc831b10b213a81b1ab213081aa1a10101a1aab21aab2109a1a9010b3bd1ab301ab41b113131b11ae1b21b193139b117b3ab1fd14e1b1b3a7d61317171,0x31a1a1aab211a1a19191b31b31a1a1ab4aa1ae0b29191b31b31e2a99ab2b3b3b21b4b41aab3b3a919a11b3b416b1b16b10b563b186b1b1b263086b19060986b1,0x386b138606b16b160606b16b1603b186b163b186b1b1b2636986b1963636e6b13b13b189336b19a6b19a6b1b16b16b16b16b163976b193a9a9983936b1b16693,0x9896996b166b138836b166b16696936b161b10b513b181b1b1b213081b1b11b11010181b1381b138106b11b16010b3b11b1b301b181b113131b11331b1b1b21b,0x1b1fd2be6b1b11b1b3b11b1b3b113171b1131181b11131316161b31b31b11b11b18a1a16b113983b31b31e26996b1b3b3b118816b1b1fd2bfb3b3b16b11986b1,0x11b3b116b1b16b13060386b10b563b186b1b1b263086b133886b13388606b16b160606b16b1603b186386b136b163b186b1b1b26363636e6b13b13b186b1b1ab,0x1fd2c06b1b2fd2bbab2b2a6336b166b13883e16b1b16b16b16b16b163b176b13e083e06b1b166b138836b1b1fd2c166b16b1636336b16388b1ce38b1ce38b1ce,0x38b1ce38b1b538b1ce3838383838388b138b1ce3b13b13b138b1ce3e3838388fd2bcac3ab1ad6b1b1383b1fd2bf3773b1c3d6b1b1fd2c1338b13773b1d6837d6,0xb1383e1b1b538b1c038388b1c038b1c038b1c038b1c03838383838388b133b1b1ab1fd14eb1cab1fd14eb1d6838b13b138b1c03b13b13e3838388fd2bdacaab1,0x33b13883b133b13883e2ab2b2fd2c24b2be8ab2faefaf4b2b2f534b54cd4b24b54b24b54b54f0c4b2b4bc4b2b4bcb2b2fd2c3fd2c4ab1b2b24b2ab2aab2a4b2a,0x44aa4a44b2ab4ab4b2e04aa4b14a4a4b14c84b14b14c84b4bcbc4bcb4b4aab2e04a4aa4c844ab4ab4a4fd2c54e0b244b24fd14f44b24b44fd2c644fd2c744a4a,0xb44c84b2b2fd2c3fd2c4b2b2fd2c8fd2c922be8b2b2fc0f882beb2b2fcbfd1d52be2bebe2f5c2be2fd24e2be3fd2722f043f042be2f082be2f312be3be2be3be,0x2be2e0b2e1fd2cafd2cbddfd2ccfd2cd3e1fd2cefd2cff0872e1f08733be7be733bef55bef742be2b2e22fd2d02e0fd2cafd2cbfd2d133fd2d2f0822f083bebe,0x32f7b2b22b22be3b52cd3cd2b52f0c2b52b52be3bc2be3be2bcfd2d3fd2d4232fd2d522f312f31232cf2f08fd2d622fd2d73e32be2fd2d8fd2d9fd2dafd2c8fd,0x2c2fd2c9c2fd2dbfd2dcfd2ddfd2defd2dff048f048fd2e0fd2e1f08f08f31e1f08f08be8fd2e2fd2e3fd2e4fd2e5be8fd2e6fd2e7bebefcbfd1d5fd2e8fd2e9,0xfd2eafd2d8fd2d9fd2dbfd2dcfd2ebf04f04fd2ecf08f31f31f08befd2edfd2eebefd2efbefd24ebefd2f0f04f04bef08bef31bee2fd2f1fd2f2f04f04fd2f3f,0xd2f4f08f31e1f08befd2f5fd2f6bef08fd2f7f04f31fd2f8f04bef04fd2f9f04bef31f08bebaba88babafd2fafd2fbfd2dafd2ddfd2fc88fd2fdf08f31f31f08,0x8baba8ba8ba8e2ba8ba8e2fd2fe88fd2fff08f31f31f088baba8f08fd3008f31fd3018e3baba8ab2e1be8ab2e0abeab2e0afd1edab2e0ab2e0ab5acdab2ab5ab,0x2b2b5ab5b2f0cab2b4b2bcfd302ab2b4b2bcccab1b2e1fd2c8fd2c9b2b2fd303fd304ab2e0af8bab2e0afd1eeab2e0ab2e0ab2adaab2afd289ab2b2f1dab2b2f,0x1fab2b4bcab2b4bcb2e0ae0fd305b1ae1fd306b1c8c8f1db1f1db1c8c8b4b4bce1b4b4aab2e0ae3c8af1dab4ab4ab2fd307aab2e3f1db2b4b2b2b4c8fd308af1,0xdfd309ab4abcab4bcc8b4]) c l8 n8
  have l9_2:=lSF2 rd9_2 971 rx8 (dH rP 8017 69 [0xfd2c8fd2c9fd2fabab2b2f8bb2b2fd30ab2e2dab2fd30bb2f1db2f1fb2bcfd30cb2bcfd30db2e0fd30efd30ffd310fd311fd312dae1fd313fd314f1ff1ff1de1,0xf1ff1fbcc0fd315fd316fd317fd318bcc0b2fd319b2e0fd30efd30ffd31adadafd31bf1ff1df1df1fbcfd31cfd31dbcfd31efd31fb2dab2fd320f1fb2f1de0b2,0xbcb2fd321b2f1ffd322daf1dfd323dabcdafd324dabcf1df1fbcb2c2b2c2b2e2dab2c2b2f1db2f1fb2c0c2b2c0c2fd2c2b2b2fd310fd325dadafd326f1ff1df1,0xdf1fc0c2c2c0fd327b2dab2f1fb2f1db2c0b2c2b2f1ffd328daf1dfd329dac0dac2c0c0f1df1fc02bebefd2fa4b2e42befd1e7fd1e82b53cd2cd3b52be2b52b5,0x2f0c2bc3be2be3bc4b222be8b2b2fd303fd304b2b22b2b22e23232e23232e14fd32add4fd32b3e14fd32c472e14733be747332fd32d2e04fd32a4334d422d43b,0xebe34fd32e232fd32f22fd0e72fd0e7232424fd33022fd3313e32be22b22b22b22b22b2b2fd3322b5b0cd2b2b0b52b22b52b52bd2b2b2fd3332b2b2bcb2b222f,0xd2d8fd2dab2e122b2b222b2b22e3b02b22e2b22b22b2d0b2d0b0b0f40c4f40c4b0e12e1b0b0b8b8fd334fd335fd336fd337b8b82b22b2b2d0b2d0b0b0f40e1b0,0xe12e1b0b0b8b8fd338fd339fd33afd33bb8b8b0fd33c2b02b222b22bd2b22b22b0fd33d22bdb0b0f40b0b8b02b022b22e0b2e0dec42b2b22b02b02e2b22b2b22,0xfd2d9b2b22e2b02b22e2b22b22b2d0b2b0f40f40b0b022b0b8fd33efd33fb8b0fd3402b02b222b22bd2b22b22b0fd34122bdb0b0f40b0b8b02b022b228282b2e,0xde2b2b22b5b0828b0b52b22b52b52bd28b2f0a2b2b28b22b22e2b02b22e2b22b22b2b22b2b2d0b2b0c4c4b0b022b0b8f0af0ab8b0c42b02b222b22bd2b22b22,0xb0c422bdb0b0c4b0b8b02b020b2abe0beab20b2e00b50cd0cd0b50f0c0fd342b5f410b50fd343f0cf240bcb4fd3440fd345b4bc4afd2caddfd2dbfd2ddaafd30,0xefd3104ddab200b2a4ab2f9aaa4fb30aa00440ab4ab4b2e1004a4a0e14bd4bd004b4fd346fd3474fd348b4b400b2fd349b2d0b2d00e5b40b40e04a4a0e14fd15,0x14fd151004b4b2fd34a4fd34bb4b40fd34c00fd34d00a0a04040a0afd34edbdec40fd349fd3320b50e0b500fd34fb5f410b50fd3500b40b4afd2cbfd2dcafd30,0xffd32aaf7100f92a0aa00fd151a0ab4ab4d0e00aa00fd151fd1510b4fd351fd352b40e5b40b400fd35300fd35400a0a0fd1510b40b2a808ab20b2b2fd34efd35,0x5de0b508080b50d70dbb5db0b50f12d7c108b4f0d0d2b48ab200b2aab2ab20aa00bda0ab4ab4fd34efd3550b2b2d0b20e5b40b400aa00b2bd0b4b2f0db40f120,0xdb00a0a0bd0b40b5b5beb5fd356b5b2b5fd3570b54b1fd2ccfd2cdfd2defd2dffd305b1fd311fd3124fd32bfd180f6500fd1d6fd1ef4b0b040b5b500440f38f,0xd28dfd2b9f384b5cd80b5fd358fd3594b5fd35afd35b0b5b50b50b50b50b50b5b5fd35c0b5b5bcb0e00e04deb5de4b50b50b5004b14b1004f38fd35dfd35e4fd,0x35ff38f3800b0e00e7f380fd3600e0440e04d34d304b04b00b500b500b50b504040b5b5be0b5b5b24b5cd80b50cd0b50de00b5b54b200b5b54de0b5b50b50b50,0xb50b50b5b5fd3610b5b5bc4b1fd2cefd2cffd2e0fd2e1fd306b1fd313fd3144fd32cfd181f6600fcefd1f04b0b040b5b500440fb9fd28efd2bafb9b0e00e1b50,0xb54b54deb5de004b14b1004fb9fd362fd3634fd364fb9fb900b0e00e0b500de0e2fb90fd36500b50b544de0e04d34d304b04b00b5b5fd36600b50b50b5de0b5b,0x50404bcbcbe7fd2e2fd2e3bcbcfd315fd316be7bcbcbebcbcbebcbebcbebcbebcbebcbebcbebce2b2bebebcb2bebefd334fd33efd335fd346fd351fd347fd35d,0xfd35ef0bc6f0bc6fd362fd363f367f27e1f367bcccbcccccfd3677d2bce28fd368fd369fd36afd334fd33efd346fd351fd36bf0bf0bfd36cf36f27f27f36bccc,0xe0fd36dbccce1fd36eb2bcbcfd36ffd370f0bf0bfd371fd372f36f27e1f36bccce0fd373bccce0b2fd374fd345bcb2f36fd375f0bf27fd376f0bbcf0bccbcfd3,0x77b5f0bcdfd378b5f0bcdbcf27f36bcf36f0cf27b5f36f0cf27b5ccccfd367bc7bc7bc7bc7bc7bc7e7b2787b278ccfd379fd335fd347fd37ac6c6fd37b7f27f2,0x77bccc77fd37cbccccc7ba7b2bc8fd37dc6c6fd37e7f27f277bccc77d2bccccc7b27d2bc87fd37fc6f27fd3807bc77bcc6b5787b5c687e2d77b57d77b57ccd24,0xb2befd381befd3824bebcfd383b2fd3844bcbc8fd385fd386fd387fd3884fd389fd38afd38b4b54cd4cd4b54f0c4b54b54f0cccfd367cc4bcbe7fd2e4fd2e5bc,0xbcfd317fd31847bcbcbebcbcbe4bebc44bebc4bc44bebcbcfd28fbcbcccfd336fd33ffd3374fd352fd3484fd35f4c64c64fd364474f454f45474bcccfd3677d2,0xbcccbcccfd38cfd38dfd38efd336fd33f4fd3524d4d44d444d4bcccccbc4fd38f4e0fd39044f454f4544cc4bc4fd39144fd39244d44bcbc4d447b27d28ba787d,0x2b2c2d2d2f0ad2d2f0d7b5c6878c6b57d77b57b57d77d2ccbc7bc7bc7bc7bc7bc7e4fd29077ccccfd393fd337fd348fd394c6c6fd3957f45f457bc77bcfd396c,0x6c6fd3977f45f457bc77bc7fd398c6f45fd3997bc77bc7e1aa22fd2e8fd2fbaab2b222ab2220b22e0a2b22a2b22b22b22b22b202a2e2a2a2e10e0b2fd39ab2fd,0x39b00ae10e12e100b4b4fd368fd379fd38cfd393b4b42b22b200b2fd3490fd34eb20b00fd0f50fd0f50b00b02e10b0b4b80fd39cb4fd39d0b82b2b2002ab0a20,0x202b22bd20b4b42b2b2fd39e2b40b52b20cd2b52bd2b52b52b2b4bc2b2b4fd39f2b20fd3a022bd00a0a0202afd2d0fd2e9afd319fd32da00aa00a0aa00bda0ab,0x4ab4b2e0fd3a1fd3a2fd3a3fd3a40aa00bdbd0b4fd369fd38db40fd355fd3490e5b40b400b50e0b500b50b50b40b400fd3a500fd3a600a0a0bd0b4b22fd2eab2,0xb22e3b222b22b02b22e2b22b22b2fd349b2b2fd3a7b2fd3a8b0fd0f5fd0f5b0b022b0b8fd36afd38eb82b2b2b02b02e2b22b22b02b02e2b22b22b0fd3a922bdb,0xb0fd0f5b0b8b02b024b1fd2d18fd2ebfd2fcab1fd31afd325480b5abeab20b5af8600fcca4b0b040aa00440afd291ab90b50b54deac44cd880b50b5b0e00e24,0xde8c4480b50b5004b14b10048fd36bfd37a4fd394b980b5cd0b54ab2fd3aa0b54afd35afd35b0b5b50b50b50b50b50b5afd3ab0b5abc00b0e00e0deb50b50b50,0xe1b90b90e0440e04d34d304b04b00b500b500a0a04040b5abe0b5ab24b5fd3acc40b5cd00b5b54b200b5b54de0b5b50b50b50b50b50b5b4fd3ad0b5b4bc4b1fd,0x2d28fd2ecfd2fdab1fd31bfd32648af8700f93a4b0b040aa00440ab4ab4b0e00e248480e14b14b10048fd36cfd37b4fd395b4800b0e00e0b50b50deb50e1b40b,0x40e0440e04d34d304b04b00b5b5fd3ae00b50b50ade0b5a0404aabe7fd2edbaaafd31cc2be7abc00bcaabeabe0aa00bea0ab4ab4ab2fd3affd3b00be0b2abefd,0x3b1fd3b2fd338fd339f0a0e2a8a80e1fd152f13fd152f1300b48cc7cc7b48fd3b3fd3b4f0af0a00fd39cfd338fd3390e7b4ccbcb4fd3b50bc0bcbc00aa0e0fd1,0x52e10b4ccccb4cccc0b20fd345fd3b6b20fd3b700fd3b800a0a0b50cd0b50cd0cc0b40f0c0b50f0c0b5b4ccfd3b5b4b2b4beb4beb4b2cc7ccccb4b4ccbafd3b9,0x7b2b2b48bc8b4bcbcccccb4b4b2fd3bafd3b9b2b4b4fd38afd38bb9b5b4cdb9cdb4b5f4df0cb4b5fd0feb5b4f0cb4fd3b5ccb4b4be7fd2eebab4b4fd31dc2be7,0xb4bcb4b4bcb4b4beb4beb4b9b4beb4beb4beb4b4fd292b4b4ccfd33afd33bf0ab4e0fd360d8b98b98fd365d8f4d7fd0fed8fd0fed8f4d7b48ccfd36d7fd37ccc,0x7b4cc8bab4b4fd39dfd33afd33bb4b4b9b4b9b4f4db4fd0feb4b4bcb4fd3b5b4ccbcfd3bbfd3bcb9b9fd3bdfd3bef4dfd0fee1f4db4ccccb4f4dfd3bfb9fd0fe,0xfd3c0b9b4b9b9b4b4ccccb44b1fd2d38fd2f1fd2feb2b1fd31efd32748b2b200b2fd1f10b5b5beb5fd3c1b5b2b5fd3c20b54f6ab0fd21bb0fd24f4fd25d0b5b5,0x440b2fd293b2f35b0e00b50b54deb5c44cd880b50b50e24de8c4480b50b5004b14b10048fd36ffd37d4fd396f3580b50fd3c3b5fd3c40fd358b5fd3590b500,0xb0b0fd33cb0fd3400e7f350fd3bb04b5cd0b5b50b50b50b50b50b5b5fd3c50b5b5bc4b2b54b50b50b5004d34d3004f35b0fd3c64fd3c7b0f350b5b5fd3c800b5,0xb50b50b50404fd2c5fd2d4fd2f2fd307fd31ffd32ef64f7500fcffd1f20b5e100b5b500d3d30f35fd294fd2bbf35fd33cfd340c40b5deb5c4b580b50b5de8b5,0x80b50d3d30f35fd370fd38ff3500fd3c9b50b50b50e5f350fd3bc00b5b500b50b500b50b50b5b5fd3ca00b50b50b50b50d30d32b52b22b52b24b5fd3cbf5a2b5,0xfd3cc2b50de2b5b20b5b52b52b52b52b52b5b5fd3cd2b5b5bc4b122fd2f3fd2ffb2b1b2b222b2b220b222b22b22b22b202b52e2b22b22e10e248480e12e1004,0x8fd371fd37e4fd397b882022b22b20e4220b80fd3bd00b50b52b54b2b5202d32d3204fd0f22b24fd3ce2b20b522b500b50b502020b50b5e0fd3cf00fd3d00b50,0xb5b500b50b500b50b5b2fd2d5fd2f4b2fd320fd32fb2b200b2fd1f30b5b500d3d30b2fd295b2fd0f2b2e00b58b5800d3d30fd0f2fd372fd390fd0f20e5fd0f2,0xfd3be00b500b500b50b50d30d3b2b222fd2f5bab2e122b2b22b2b222b222b22b02b22e2b22b222b22b22b22b22e0b2fd34ab2b0b0f578f578b0e072e1b07b88,0xcc7cc7b88b2fd3d1b2f0d2b22e0b2fd34ab0f57f57b0b022b0b8ccccb8b2cc2b22b2b2fd3d2b0fd3c62b02b222b22bd2b2b2bcb2b22b22b2b2b0fd3d322bdb0b,0xf57b0b8b0b52b22b5b0cdb02b022bd2b52b22b5b2ccb24b2b8fd3d4befd3d54beb2fd3d6b2fd3d747cccc4b8ccba47fd345d248bc84ccb8b8fd3d8fd3d94fd3,0x45b8b8fd387fd3884bcbc4b54cd4cd4b54f0c4b54b54f0cb2e04b2cf7fd2f6bab2b2fd321c247b2b2cfb2b2cf4bcb2b2bc44cfb24b244cfb2b8fd296b2b8ccb2,0xe04fd34bf0d4d548484d5474bd4bd4748ccfd3737d247b8cc8bab2fd39eb2e04fd34b4d4d44d444d4b8ccccb84fd3c74e0fd3ce44fd0904fd09044bcb2e1bc4f,0xd3da44fd3db44d44b8b84d44fd2c6cefd2d68fd2f7fd300fd308cefd322fd328fd3308f72fa5fd1a2fcdfd1d9fd1f4fd20efb1fd250fd25eb5f24e1b5b5cdcdb,0x5f1efd297fd2bcf1efd33dfd341c4fd34cfd353f12b5b5f24e1b5e1cdde8c4cd8b5fd366b5c1f1e8fd375fd37ffd391fd398f1e8fd3a0fd3a5fd3a9fd33dfd34,0x1fd34cfd353b5f24e1b5b5cddecdb5fd3aef1efd3b7fd3bff1eb5f24e1b5b5fd3c8b5fd3cacdcddeb5b5f1efd3d3fd3daf1eb5f41deb5f24f24b5f1ef24b5cdb,0x5cdb5fd0edb5fd0edb5b5fd0edf3eb5b5fd0edf3eb5fd0edb5fd0edb5b5bdb5b5bdb5f41deb5fd0edb5f58fd2c7c0fd2d78fd2f8fd301fd309c0fd323fd329fd,0x3318f73fbcfa6fd1d3fd1dafd1f5fd20fbdbdfb4b5cdcdb5f58fd298fd2bdf58bde0fd34dfd354dbb5b5cd8cd8b5b5f588fd376fd380fd392fd399f588bdfd3a,0x6bde0fd34dfd354b5cdcdb5f58fd3b8fd3c0f58b5b5cdcdb5b5f58bdfd3dbbdb5cdb5cd0b53be0b53b200b5b533fd3dc800b5b533fd3dd80b50fd3de0b50fd3d,0xf0b53b20b53fd3e00b5b50b50b50b50b53b5cd4b133fd2f98bcb1fd324c233bcbc00bc343b030b533bc003403e1b0e00e23de38330b50b5004b14b10033cc747,0x3300b0e00e1de00b50e130b90e0330e04d34d303b0430b500b500b53b53b5bc04032e1b2b2fd3322b2b2c42b0202e2b22b4a202e202a2e2a2a20d0b20e2220b4,0xb400f28202b222b22bd2b42b420fd3e122bd00a0a02021012121a00b2fd3321090109010b302bd12b300f5f101b4101b41a12101212121a10101a19191b31b3,0x1e100b2fd349202b290109010b3012b32101b4101b4102b20d009922b3b3212b4190109010b3010b30101b4101b410e0b3b30919011b301022ab2fd349b20dbb,0x2c40e22bd20fd3e20b40b42e2b222b2202a2e2a2a22b2b202b02e2b42b220202e2b42b420fd3e322bd00a0a020290929a929e2b09b09b19090989e20909a9b79,0xe192029b0900f5a90e1920290e09a009a00b000909009009090090909090b000990e2b7b0b0b790909090e090e09008900b990e0900909090e11012121a1001,0xe02b21200b0fd3e4100b51028102b5100c490010b3212b30101b4101b41e2b01b01b110101819191b31b31e100b000101009010900b31b31e20b0009900b3b3,0x1b0b01900b510900c410b3010b301018101b410e1fd3e5b3b309019a0011b301e3a1a1a10101719191b31b31e2a0b21210120fd3e600fd39c00101009191b31,0xb3110b4101010e0f0a009900b3b301b4b410fd3e70fd3e81210020b290109010b3010b3010108ba10107fd3e910100ba120b2100d2120800b3b3091901901010,0x901b301b301210b321b401a12121a1b4e0fd39312b421b41b4b4f0d001ab7a10e012b42101001e2b41b41b4171b4171b7101b41011b411b4e0fd39db4b41b41b,0x4b4010101011b41010b4b4f0ab40b7b700b8f1601b4b410b918081b4071b40d817181717180b900b901b7011b401020200220fd3ea0a0b22e4b12020280202e2,0xa2a20e7b020e8220e4b00e0c42e0002e10e2fd3eb0e0b42b00c4220e02e3b02b020020e0202020202008200fd3ec20e1fd3ed220e52025a5b82fd3ee525b2ab2,0xb8fd39350b405b85b4b45b8b2f0ab005ab9a50b0052e05052252525e2b2575b25752525252552552b2fd39eb25b2b4b2b4f0db2b0b4b9b0b022b05b4b455b2b2,0xb05b0525255b45252b4b0d558b085b2275b22bd5758575758b0fd3ef22bdb05b9b0552b059e229290929a929b190909a9e2292929200b0209090909090900990,0x9900929090900929b02e0b00f2809292e3b72b0290089220092e090e09a009a920b290920b5209020900b9900b990e1fd3f09209009090202a202e202a2e2727,0x22b2b2c2282b228b2bab2220e3220b40700f0db202b02e2b42722b2b20fd3f122bd0070a0b5282b50802022bd2b52b22b57f39b21a12121a1b410101b45b2125,0x21b41b4b48001ab7a10e012e0101221e25151b4171b41712121212112112b4b4b25b41b41b4b401010121e001105b2b405b7525251525120b91b40b91b4271b4,0x2bd171b4127b212b4b20b922b901b70112017b278787b27bab4f397d2b487bab4b27b2b487b5b4878b4b57d77b57b57d77b2b2b47b47b47b47b47b47e4fd2997,0x7f39fd39fb4b2b4b9b4b9b47b4bd7b47fd3e97b4f39fd3ecb9b9b27b2bd7b47b27b4b27fd3f2b9bdfd3f37b477b47e1a00aab0b0c3ace080cea80f5ff5faf5f0,0xaa0afd29aab9fd3a0fd3a5fd3a9b0fd3e10fd3e30f12fd3e30e3f2e00fd3e5b90b90b0c4fd3e10b0b000fd3edb0b0f2e0b9b0fd3efb00b50f5f0f5f0b50fd3f,0xb5c1080f2e8c40b5b980fd3f1b9fd3f2080bdbd0f5ff5f0b9f5f0a0a2e20202e2b52bd2b52bd0bdf2e2bd2b9a202e3c0282c02802a2a2a2bdfd3a6bd2bd0bd0,0xdbbd0e1b90b902bdbd02b02b92bd20b528082b5b982bdb9fd3f3280a0a0e02020a0e82020b00e0b50028002b50e080e32020e1a0e1b0e10b10e230e1b40e2b7f,0x6f06b700b00ef40b00e6b7b0b0b70ee30e070ebb40e1b2b2be8fd2fabab2b2fd2c2c2be8b2b2beb2b2beb2e1b5cdb2b5b2b5b5beb2bcb2bcb2e0fd34efd355d,0xbb5b5cd8cd8b5b5f0cd7b5e1f0cd7bc8cce1bc8b2fd332b2e0fd34efd355b5cdcdb5f0cb5b5f0cbcccccbcb5b5b2cdb5b5bdb5e1b2bcb2ccb2b5deb5b5deb5b5,0xcdb5cdbcb5f0cb5a202e3b2282b22802a2e2a2a2b2fd332b22b20b20dbb20e2220b40b402b2b202b02e2b42b220b528082b52bd2b52b52b2b482b2b4f39280f2,0xe22bd00a0a02022b12b22b02b1b0b0b5200b0e08220b5b0b022b0b2202b12b1202b0b0fd3f42b0b0fd104b2202e20b022b0b222022b02e3b22b22b0b020e0b00,0xb00c40c40b00b000c400220b80fd3f500b00c422b0b0220b20022b0220b222b02b02b02b02e10b02e10b00b0b0fd3f60b0b0b80b0b0fd3f722b00b00b0c40b0b,0x2025b257575b2e0fd3335b2b25b2b0c65b2b0fd3f4572bd5b22752b2b2527b25b85b2b8852525e225252525525525b2e0525b252b8fd3f8b2b25b2b2d0b2b0,0xfd102fd102b0b022b05b8e0fd3f955b8b8f0ab8fd3375b8b0fd3fa5b05b225b22bd5e025525b2525b252b0fd3fb22bdb05b8b055b0b8c4b0b05b852b055b022b,0xb052522b27b27b27b27b27b27e4fd29b77f0a7b2fd3fcc2787b278fd3fdbafd333b2b2fd3fefd3ffc6c6fd4007bdbd7b8f0a77fd401b8b8f0a7ba7ccb88fd40,0x2b2c6b27b2bd7b87b27b2b2b887b27bab2b27fd403bdbdfd4047b877b8b8b5787b5b887e2d77b57d77b57b2b22b228282b2e0cc2b2b22b5b0828b0b52b22b52b,0x52bd7b2f0ab22b22e2b02b22e27272b222b2b0c6c6b07227b877b8b02b02e2b22727fd40522bd7b077b87272c5b2d0fd39b2a2b22b22ab2b2fd34e20020b0a2a,0x202bd2b2202b4b2fd3fe2b2b4b40b22e1ab22e0b2d0b20b00c40d00b00b02d02bd220d0b0f4e0d0b4fd4060d0b4b8ab2220b22e0a2b22a2b202a2e2a2a2b2d,0xb2d0202b20b00fd1070fd1070b00b02e10b0b4b80fd407b4fd4080b8002ab0a20202b22bd20b4b42b2b2fd4092b40fd40a22bd00a0a0202c5d0d0fd3a4c5b2c,0x5ad0d0fd3550ac500d0c50c5d0c5b40a0a0b2b20d00e0f2800d0bdfd1570d00d00b40b4a00a0aa00bda0ab4ab40e5b40b400fd40b00fd40c00a0a0bd0b4c5b2d,0xfd3a82b22e0b22b2b22b02b02e2b22b2c522b2b2d0b2c5d0c5b0c52d02b0d0c5d0c5d02e1b02b22e2b22b22b02b02e2b22b22b0fd40d22bdb0b0fd107b0b8b0,0x2b02b0b1b08b08b0b1020b5b0e0c4b02880b00b5b0b0b50e2b0b08c4b080b00b500b0b1b0b100b08b0fd3ffb0e080b0b02b0b202a00ab0e10b0b000b0b00afd2,0x9cab90b0c40b0e02b202b0e0fd40e0b0b00b002020b00b0b0fd40f0b0b0b8b0b00e1b00c4b00b00b00e1b90b90e0b0b00e0b0e10b0e10b000b000b00b00b00b0,0xe1deb0b1b08b08b0b1b0b0b50e2b08b080e1b0b1b0b100b08b0fd400b0e080b0b0202b0b20b0c400b0d0b02002b2b0b00b0b00b002020b00b0b0fd4100b0b0b8,0xa00ab0e10b0b000b0b00ab4ab4b0b00e1b00b00b00c4b00e1b40b40e0b0b00e0b0e10b0e10b0b0fd41100b00b00b0c40b0b00b00b0aab87b87aafd338fd339cc,0xe2a8a80e1f18f13b8f1300b48b87b87b48fd412fd413cccca00aab8ab80aa00cfa0ab4ab4ab2fd414b2020b2a2fd415fd416fd338fd3390e1fd4070e5b4f0ab,0x8b4fd4170b80b8b800aa0e0b8fd158f18fd1580b4b8b8b4fd418fd419020d0b820fd41a00fd41b00a0a0b00c40b00c40f180b40b0020b002b4f0afd417b872b2,0xb4b4f0abafd41c7fd337ccb4828b4b2b42b42b4b2b4b8b8fd41cfd337b4b42b2b82b4b4fd41dfd41eb9b0b4c4b9c4b4b0fd108b0b42f162b4b0b4fd417f0ab4b,0x4b87b87b4b4fd33afd33bccb4e0b8d8b98b98fd3f5d8b87f16d8b8d8f167b48b8fd3f97fd401b87b4f0a8bab4e2b8b4b8b4b9b4cfb4cfb4cfb4b4fd29db4b4f0,0xafd33afd33bb4e1fd408b9b4b9b4fd108b4f16b4b4b8b4fd417b4f0ab8fd41ffd420b9b9b8fd421f16b8fd159f16fd159b8b4b8b8b4fd108fd422b9f16fd423b,0x9b4b9b9b4b4f16f0ab42b128282b1b0b0b5b0e0f2e20020b082800202b12b12028b0fd4022b0b08b22020b022b0fd424b0b2b0b22e0b22b02b02b202b02e2b22,0xb220b00fd4250c40b0b0fd33cb0fd34020e0b00e2220b80fd41f0b0e02e00b02e10b00b0b0fd4260b0b0b822b0e0220b2202b02b020b0fd1092b0b0fd4272b00,0xb0b0fd42822b00b00b00b00202b0b2b0b2fd33cfd340b5b0fd429f280b08b0800b0b00b0fd3fab0fd109b200fab0f28f28b2f2800c4b200bdb20b2fd29eb2fd1,0x900fd42a00d00e5fd1090fd42000b2b200bd0bd00f280f280c4f28fd42b00c40c40c40c40bd0bd22b2b2c4282b22e1b2b2b52b0b28280b22e2b22b22e20b2fd,0x42c2b20b20b2c422bd2b222b22b2b220202b22e2b22b220e2220b80fd42100c422bd00c40b802025b8b2f395b25b82fd42d525b2e0b8fd3375b8b8d05b85b8b2,0xb0b05b8b8c45b0e052e05b05225b257575b2e0cc5b2b25b2b0858b0d5572bd5b2275857575852525b255b2552525252552552b2b25b2b2fd409b2b0fd10cfd10,0xcb0b022b05b8b85b0fd4275b05b225b22bd55b85252b2b0fd42e22bdb05b8b0552b05]) c l8 n8
  have l9_3:=lSF2 rd9_3 971 rx8 (dH rP 7763 126 [0xb0cec38b08c3cefd33dfd341deb0fd3e1f2eb0b5b0f4eb0f4eb0b5b0b5b0c48c4b08b0fd3f7b5c1b08fd3fbfd403b0fd405fd0fb8c3fa8c3f94c3b0b0c3b0f4e,0xf4ec3f4eb0b0c4c3b0c3fd29fc3fd0fbfd33dfd341b0fd3e1fd40afd40bfd40db0f4ef4eb0b0c4e0b0fd411fd0fbfd41afd422fd0fbb0b0f4eb0f4eb0b0fd428,0xc4fd42bb0b0c4b0c4fd0fbb0fd42eb0b0bdbdb0f4ef4eb0fd0fbf4eb0c4b0c42b52bd2b52bd2e2bd2bd2bd22bd2b0bdc42bd2bd2c028282c0bdbdde2bdbd2b5b,0x828b0b528bdfd4042bdbd8ca2ca2e2b02ca2ca2ca2bdbd2bdbdfd40cbdb0c4c4b0fd0fcfd41bfd423fd0fcb0c42b02bdbd2bd2b0c4b0c4002b5b03b0800b0b5,0xb03280b0b0202b0b20b00fd42f0b00fd4300b0b0202b0b00b0b00b002020b0e0c4b0b1b03b03b0b1b0b0b50e2b0b038b030b00b500b0b1b0b100b03b07b07b03,0xb800bfb0e10b0e0b800b0b00bfe1b0b00e1b000c400b00e1bf0b90e0b0b00e0b0e10b0e10b000b000b0e2b80b00b0100810a100f9600b2fc81090109010b300d,0xb10b300f121010b4fd4311010b4f0d10afd4321010b1b210e1b21090109010b300fd43310b300d6101b4101b41a11011ab21a419191b31b31e10010e0c59191b,0x31b31e209900b3b301b44100b3b30919011b30110afd43210281a1aab2122aabe1a93139a17b3a2fd43412b3a7fd435131717131001a101a0fd1dc11a212dd19,0xa1a91b31b31a1e0b41aab2101a0fd1db1a1a2b21a2dd109a1a9010b3bd1ab301a1b41a1b4aa122a29191b31b31e209922b3b3212b410ab3b3a919011b301100b,0x210a100b220fc3fc41090109010b300db10b300f12101b4101b410102810afd43612200be1090109010b302fd43712b300fd438101710131a110112dd1a21919,0x1b31b31e100122029191b31b31e209922b3b32124100b3b30919011b3011aa810b1b21a10afd4361ae1b21b19a1a9b11ab3ab1fd4391b1b3ac8d61a1b41a1b41,0x1aab2101a0b21a1aab21aab2109a1a9010b3bd1ab301a1b41a1b41a101a0b211aa1ab219a1a91b31b31a1e0b4aa1ae0b29191b31b31e209900b3b301b4b410,0xab3b3a919011b30110081010afd43a1010afd43b100fd43c00fd43dfd43e90010b300db10b300f121010b4fd43f1010b4f0d101a101b110e1b5b5900f5a10900,0xb510b300b510b300c1101b4101b41a11011b01419191b31b31e10010e0c59191b31b31e209900b3b301b0410e0fd440b3b309019011b301909a909b190090080,0xb5b5900b590900f5a90e1b590e1c1900b9900b99a9909909a9a909b0949e20909a9b790909090e090e0b099099009090909009a009a90e2f1290e1db90e09a0,0x9a0099a0e24b04b700900909090e2fd433afd4340fd437afd4390bdbdfd342fd34ff41f410b50fd1140fd1140b50f12dbc10fd10eb4fd4410fd442b4fd10eaf,0x6800fd1ddaabdafd2600aa00bda0ab4ab4fd342fd34f0bdd0e00e5b40b400aa00bdbd0b4bdfd443b40fd444dbfd44500db0db0a0a0bd0b40d6afd4350fd438ad,0x60fd3e2f5f0dbe0fd343fd350f240c10fd08a0fd08a0c10fd112b4fd4460fd447b4fd112afc100fd1dea0f12a0af9bafd2610aa0ab4ab40e1fd343fd3500fd3e,0x2d0e00e1b40b400db0f120f120e0fd4480f120b40aa0b4fd449fd44ab40a0a1b417171b41b4e1fd3441b40b91b40b9170b4fd111fd4411b40b47fd44610b4f0d,0x107d21b41b4b481b411b411b41b41b7101b41011b411b41a1b41a1b4e01b4e0d001010101e001101b4101b4100b7b700fd111fd11101b4e0fd44b11b4b4b2b4f,0xd3481b40b900b901b7a01a10b7a001a1b40110b4bd001b4100b47b47b47b47b47b47e4fd2a077f0d7b2787b278fd344b4fd406b4b9b4b9b47b4fd1117b47fd44,0xc7b4f0db487b27bab4f0dfd44db9b9fd44e7fd111fd1117b4f0d77d2b4b4f0d7b27ccb487fd44fb9fd111fd4507b47fd15a7b4f0db4b5787b5b487e2d77b57d7,0x7b57d2d210081010afd4511010afd452100fd45300fd454fd4551090109010b300db10b300f1210b41017101a10e1fd3451090109010b300fd44210b300fd447,0x10107d210b4f0d1a11011a1419191b31b31e10010e0c59191b31b31e209900b3b301b44100b3b30919011b3010b27d28ba087d2b2c20d2f39d2d2cc0b508080b,0x50d70d2b5db0b50d2d7c17d2f0da007a7a707a007707e1fd3450d00e6b40700aa00fd15bfd15b0b477b40fd45600fd4570070a07079098909b1900f2e90e1b59,0x90909090e1b590e1c1900b99008909a9a909a99099b0949e20909a9b790e19a009a90e190e090e09a009a0090e0b09009090090909090990e24b04b70090090,0x9090e1100b5100c41008100b51018101b110e1b510900c410900b510b300b510b300c1101b41018101a101a10010e0b2fd45810e0fd43dfd43e90010b3010b30,0x101b4101b41a11011b01419191b31b31e10010e0b09010900b31b31e209900b3b301b0410e0fd459b3b309019a0011b3011017101a10e1cc1090109010b300f6,0xf10b300f4f10107fd44c10108ba1008100b2100d2100ba1a11011a1a19191b31b31e2a0fd45a10101a0fd45b0010e0fd4079191b31b3110b4101010e09900b3b,0x301b4b410fd4540fd45510100b20fd45c00b3b3091901901010901b301b301010b301b401b4b4f391a1b41b41a1b4e0fd3481b4b4b21b4001ab7a10e01b4b4bd,0x101001b417171b41b4e1cc1b408180b9170b4d8f601b40b47f48181717181b411b411b41b41b7101b41011b411b4e01b4e0fd408010101011b41010b40b7b700,0xfd160fd16001b4b410b900b901b7011b4010e080e0b10e3b50e0c40e080e0b500b5b50e2c40e2b50e2b50e2c10e0fd44d0e080b20e4dd0fd45d0a0fd45e004b0,0xb040e5afd2a1ab90e2fd43c0e0fd45f0e5b00eba0ebfd4600e0b40b20e64b04b00e0fd4610edde202b2202a20e020e020a0e020202020200fd462200b4002e10,0xb12e000b5b50e7202b5220e0c10e0fd44e0e080b22002e20202e2a2a2002e0020e2220e4200b202e1424200220e4202b4b22e1b4b22e0b2fd34ab2b0b0b98b48,0xb0e072bd2bd22b0fd4497fa2b48b47b47b48b2fd463b2ccb4b22b4b22e2b02b42e2b42b422a2b22a2b2b2fd34a2e0b22b0b4b9b0b022b0b4e1b2fd464202b2b4,0xb02b02e2b4b2b4b2b22b42b4b4b0fd46522bdb0b0b9b0b4b002a20b0ab02b02202b2202bdb2f0db2470d24b8f0dba47fd348cc48084ab8fd466ddfd4674ddb4,0xfd468afd4694fd348b4b80fd45340b8b8fd46afd46b4b4b4404a4a40404bd4bd40b2e04b2b4747b4b2b4b2b24fd34bcc4d548484d5474fd443bdfd1624bd4fd4,0x4a7f5048b4fd44b7d247b4f0d8bab4b2b4b4b2b44b2b444b9b44b444cfb4b4fd2a2b4b4f0d4fd34bb4b2b2fd409b24b4b94d444b4e24e6b4b2b2b4b2b44fd46c,0x44fd46d44b94b4b44d440cea808ace0fd3e3f2efd34cfd353de0b50fd46ef12fd46f0f120f12b5c10fd440b5c1080f5a8c40b508b9fd44f0fd456b98afd19300,0xfd1dfaafd222afd2620f12f12af1200aa0afd2a3ab9fd34cfd3530fd3e3fd40afd40bfd40d00f120f120e0f5a00fd459b90b900f12f1200fd461aaf5a0b9fd46,0x5fd46cb90dbdb0f12f120b9f120a0a0b50f3efd470fd1640b5dbc10f3e0db0a0e2bd0bd0dbf120db0b90c0a808ac00bdbdfd34dfd354de0b508080b508b9fd45,0xfd457b98afd19400fd1e0aabdafd2630aa0afd2a4ab9fd34dfd3540bdbdfd40cbd0e1b90b900aa0b9bdfd46db90a0a0e0b50e080e0b50e080e0b90e0a0e8b9,0xe0b90eaa0e030e0b10e2b50eab50e2c10e070e030fd1360e14b0b040e1b40e2b7b4ab70e3b00ef404b04b70e9b40e1a2a2e3b2282b228b02a2e2a2a2b2fd3aa,0x22b2aac42b228adbb0aab0b022b0b9ab9a2b5b5b0b52b02b52e1b92b22b0b528b082b52bd2b52b52b2b982b2b9fd47128b0f2e22bdb0b0ab0ab02b02ab2b08a8,0xb0b2a8b0b2adbb0c4b0b5b5b0b5b08b08b0b5b0d7b0fd165b5dbb0b5b0c1d7c1a8b0fd472ad2b08ae2b0b0fd264b0aab0b0b5ab0afd2a5ab9fd35afd35bb0b0f,0xd40eab0aab0b0ab5b0b9ab9ab0b5b0e0b5b0e1b9b0fd473b0b0c1b0b0c1b0b0ab0ab0b5b0b5a7a7a7a78787e7b2787b278fd3abafd40faa8f838ac17ab578fd1,0x3d77fd4748ac47ba78e0b588b57b5b578778fd475fd4767b27d2fd477b27c18b5c178b577b58ab5787b58877b577b57d77b57d77b57b5b590979a909e28989e2,0x90989b79b10fd4789090980fd47990e19a009a90e190e090e09700989008090990090900909008009090e0990e2b7bbbbb70fd47a90900b0009009090990909,0x90e49090e1b90ab1b78e0b7b1070b5b7b4ac4b77880808b788bbfd394b7b0bbb0b7b900b7b48c4b780b40b500b7b1bbb10e3b4b77b7b407a008a8a80b7b7008,0xa0b78fd2a68b7b90880d8b7b90d8b7b90b4b4070b90d80708b7a7fd47407b7a8bab90b900b48080b40e1b780e180b7b700bbbb0b7bbbbb70b900b900b70b70bb,0xb7b0b082b0b282f4c8b98b08b08e2b08b08e2b0b188b0b18e2b0e02b02b0e37b02b02b0788b07b0788b00b0b5b0b02b2b002b5b0e0fd47bb0e18fd1678e0b0e,0x38bbbb8b0fd47cb00b0e00b088b0e28b08b0b08e2b0b08b0b08e2b0088b008e0b0b08b00b0b1b00b0b1b0d5b04b18fd47d8fd47e48c6fd47fb1fd480470b54b8,0xafd48147ad24b80b54fd394b9040fd482fd48348840484840404b14b140b0e04b287b9b247fd0c78b9848b044884b0448e0fd2a788fd13d8e04d54b24b24fd47,0x34d5d5474bd4bd4748bb747884b0b048fd1688e04d5b044b08bbbb84e68b0b08b084d544d54484884b04b22b22e3b2282b228b02b22e2b22b22b22b22b2fd458,0xb2de282b2b2c4b0c4c4b0b022b0b8fd484fd485b82b5b5b0b52b02b522b52b52b22b22b0b528b082b52bd2b52b52b2b282b2b2fd48628b0c422bdb0b0c4b0b8b,0x2b02fd487b2b08b0b2fd4888f89fc5fd1e1fd1f8f7db0b0fd265b0cdcdb0b0b5b5b0fd0bbfd2a8fd2befd0bbdedeb0c4cd8b0b2b0b5b5b0b5b08b08b0b5b0d7,0xb0b5b0b5b0d7fd0bb8b0fd489fd48ad2b08deb0fd3e4b0fd43dfd43eb0cdcdb0b0b5b5b0fd0bbfd48bfd48cfd0bbb0b5b0e0b5b0b0b5b0b5b0fd0bbb0fd48db0,0xb0dec1fd48eb0b0deb0deb0cdb0cdb0b5b0b5b47b47b47b478787e4fd2a977f827b2787b278fd3adb4fd410b4b588b47b4b5787fd48f78f8288787bab4c4b588,0xb57b5b5787fd49078f82b4fd4917b27d2b4b27c18b5c178b577b58b4b5787b58877b577b57d77b57d77b57b5b51017101a100100fd484100fd48b90010b3010b,0x3010107fd48f10108ba10081008100b5100c41e281819191b31b31e2b10fd4921010180fd49301019010900b31b31108101010e09900b3b301bbbb10fd494101,0xb00e0fd495b3b309019a001900b51010900c41b301b301010b301b4018e01b118181b1188bbfd3951b0bbb01b40b40b518b7b48c410e01b1bbb1101001b417,0x171b41881b4b4fd4851b4b4fd48c0b4b9170d81b407181717181e28181b710181011b411b4b41b410b4180b48010118101080b7b700bbbb01bbbb10b9d8fd496,0xb90b91b7b40b411bb01b0b08282b0b28e0b0e02b02b0e37b02b02b0788b0b07fd490b078b08bab00b0b5b0b02b2b002b5b0e0fd497b48b48b08b08e2b08b08,0xe2b0b188b0b188b0e38e0fd1678b0e18bbbb8b0fd498b00b0e00b088b0e28b08b0b08e2b0e0fd4998b0b08b088f828b08b0088b008e0b0b08b00b0b1b00b0b1b,0xd5b0470b54b8d5fd49a47d5d24b80b54b18fd49b8fd49c48b4fd49db1fd49e4fd395b4040fd49ffd4a048840484840404b14b140b0e04b28747b4b28e04d54b,0x24b24fd48d4d5d5474bd4bd4748bb74788b48b4848b044884b0448e0fd2aa88f824b0b044d58e0fd1688b044b08bbbb84e68b0b08b084d5d5fd4a144d54d548f,0x824d5884b04b5c1b5c1c4e0b5c1c1b5c1fd48eb5b5c1b5c1b5b5c1b5fd0bcf77fd1adfd1e2facf99fd23cfd253fd266b5c1e1b5fd0bcfd2abfd2bffd0bcfd3ae,0xfd3e5fd411fd459b5c1e1b5fd0bcfd495fd496fd0bcb5c1c1b5fd0bcfd499fd4a1fd0bcb5c1c1b5fd0bcc1a007a7a707a007707e2bae0fd3af0fd4140e6b4c2c,0x7fd4a20c00c0c00aa00fbafba0b477b4fd4a3fd4a40b20fd4a5fd4a6b20fd4a700fd4a80070a0fd4a90fd1260fd4aa0fd12607070d60fba0d60fba7c2fd4a2b,0x2c2b2bab2e2c2b2c2b2c2b2c2b2c0b2c0fd3b0b2b2fd45afd478fd126fd126fd492d6fbafbad6c0c2c2c0fd4abb2fd126b2d6b2fbab2c0b2c2b2d6fd4acfbafb,0xafd4add6c0c2c2c0c0c2c2c0700a7a7a087007707e2bac2c2fd3b10fd4150e68ba87fd4ae0808808800f9ef9e08778fd4affd4b00fd4b10fd4b2fd4b3fd4b40f,0xd4b500fd4b6007080fd4b7080fd4b80807070f9f0f9e0f9f0f9e7bafd4aefd4b98ba8ba8ba8ba8e2ba8ba8e1fd3b2fd3e6fd416fd45bfd47988fd493f9ff9ef9,0xef9f8bae0fd4b98fd4ba88fd4bbf9ff9ef9ef9f8baba8f9ffd4bc8f9efd4bd8e3baba87e1b4baba7b47b40a7007707babac4a007a7a707a007707fd4a20ba07b,0xafd4aefd4b9fd3b50fd4170e7baba0aa00fd169fd1690fd4be00fd4bf0fd4c000fd4c10ed70ba0a0c200a8a80e58e10b10fd4ab0e280fd4ba0ef6080e680eb70,0xe080e0b50e0fd4c20e0b50e0fd4c30f830e68bbbb80fd4c40fd4c50e2b00fd4c60e0fd4c70efc0d80e170e0a0e780eb70e08020b50e0fd4c8020b50e0fd4c90e,0x1a8a80e58e10b10b2020e020fd4bb0ed80e9f830e28bbbb80fd4ca0fd4cb020e020b20ef7020e020d80a007aa77aa77a7a707a007707e2bcfd4a3fd4a40be0bc,0x7befd4affd4b0cccc00fd418f0a00cc00fd4180e7b4ccbc7fd4be0bc0bcbc0e2a8a80e1f13e100b487e1b48fd4ccfd4cdf0ab200aa0e0f13e10b47e1b40fd4ce,0xfd4cf0d20d2fd4ccfd4cd0fd4d000fd4d10070a0fd4d20f6d0fd4d30f6d07070f460f130f460f137ccfd4bebcbebcbebcb2be8bcb2be8bcbebcbebcbebcbebc,0xbebcbebce1ccdeccbafd419b2bc8ccfd3e7fd3e8fd419fd454fd455fd47af6df6dfd494f46f13f13f46bcccccbcd2e0fd4d4b5f6d8f6d8fd4d5b5f46d7f13b5f,0x13b5f46d7bc8cce1bc8fd4c4fd4c5f6df6dfd4cafd4cbf46f13e1f46bccce1bcf46fd4d6f13f13fd4d7f46bcccccbcbcf13ccbc1e271719191b31b31e270b212,0x10120fd4b1170c21010170ba01019191b31b311071010100100f0d09900b3b3017710fd4ce0fd4cf10020b20f0a0e0b3b309190190101090901010901b301b30,0x1210b32b301010b30170170fd3e9100d210107ba10107c2100f3900cc1090109010b300f6f10b300f4f107fd44c100b21e271719191b31b31e270fd4a5101017,0xfd4b201019191b31b31107101010e09900b3b3017710d20d2100fd4d80fd4d900b3b3091901901010901b301b301010b30170aa7e1aab8f0a0e1fd3b6cc0e2a,0x8a80e1f18f13b8f1300b487e1b48fd4ccfd4cdcccca007a7a707a007707e2b2fd4a6b2020b272fd4b3fd4b4fd3b600b80e7b4f0ab87fd4bf0b80b8b800aa0e0b,0x8fd16af18fd16a0b47e1b4fd4ccfd4cd020b20fd4d80fd4d90fd4da00fd4db0070a0b00fd1290b00fd12907070b0020b0027f0afd4bf2b228282b22b2b2ba28b,0x2de2b2b22b5b0828b0b52b22b52b52bd28b2f0a2b2b28b22b22e2b02b22e2b22b22b22b22b2fd45cb0fd129fd129b0b022b0b8f0af0ab8b0fd4c62b02b222b22,0xbd2b22b2b2f0a2b0fd4dc22bdb0b0f0ab0b8b02b02a007a7a707f4f7f4f007807e2cefd4a7fd4ac080ce78fd4b5fd4bcfd3b70fd41a0e4f8300fd4958f2a87fd,0x4c0080880f4ff4f00fd4c788f8308778fd4d0fd4d60fd3f10fd456fd4dafd4dc0f6ff4707f4f07f2a0b50f4f0b50f4f07080b5080b5087f2afd4c0080a0e2f6f,0xf6f0f6ff2a0c6080b50f3e0b50f3ea008a8a808808e1ac0fd4a8fd4ad080c088fd4b6fd4bdfd3b80fd41b0e28f478b9fd4c10808808808c6c68fd4d1fd4d70b,0xd0fd457fd4dbbd08080b5080b508b9f47fd4c19e279790979a909e209097979b10fd4a99090980fd4b70909909090909909900909008009090e19a9a0e0990e2,0xb777b70fd4d290900b090e190e090e09700989008009009097009900f83900b590e49090e1b9010107ba10107c21008100fd4dd100fd4de90010b3010b30107f,0xd48f10081e271719191b31b31e2b10fd4aa1010170fd4b801019191b31b31107101010e09900b3b3017710fd4d310100b000b3b3091901900b510900f831b301,0xb301010b301707e0b27e2ba7e2c277f0af0a77b47e087e0c67e8fd37c7e7bc77fd4dffd4e07e1d2d27e0c67e0c67eff0ccb4fd41cb4bbb4b9bb7e6cc7bbb9b9b,0xb7e9c67e61b412121b41b4b477fd4dffd4e0772b21b41b4b4f0d7b01b47b91b07b012721b01b4b41e27171b4171b4171717171711b411b4e01b4b411b41b4181,0xb4b71b7171b411b41b41b4b47e0b9b7b7b97b8f16717e11b7b918b781b4771b4b4d817181717187b9b7b9b9717711771b42b42e3b2282b228b02b42e2b42b42b,0x2fd3ba22b2b4b4ba2b228b4dbb0b4b9b0b022b0b4e12b2b2b02b02e2b42b2b2f392b0b528b082b52bd2b52b52b2b482b2b4f3928b0fd4e122bdb0b0b9b0b4b02,0xb027e0cc7e7cccc77b47e087e0c67e8fd4017e02727e1b87e12b277fd4e2fd4e37e0c67e0b07e02727ef90fd3b9b4b8b4bbb4b9bb7e6f0a7bbb9b9bb7e9c67e6,0x1b41b41b41b41b4b41b4b4b277d2d21b477fd4e2fd4e37b91b47b91b47f6e1b47fd12b1b41b4b41e2b4171b41717171717171711b411b4181b41b41b4e01b4b4,0x1b71b7171b411b41b41b4b47e01b4b7818b7b917b4b4d8f601b47b47f4818171718b9b7b7b97fd12bfd12b717e117b9b7b9b9717711771b4e2b2b48b4b2b48b4,0xddb4ddb4b9b4ddb4ddb4ddb4b4fd2acb4b4f0db48b4b2b4bab4dbfd38afd38bb4fd41dfd41eb4b9b4b9b4f6eb4fd12bb4e2d2d2ccb4b5b98b48b9b5b4d7fd12b,0xfd4e4b5dbb4b5f6efd4e5d7c1b48b4f0db4d2b48fd4e6b9b9fd4e7f6efd12bfd12bf6eb4f0df0dd2d2b4f6efd4e8b9fd12bfd4e9b9b4b9b9b4b4fd12bf6eb4]) c l8 n8
  have l9_4:=lSF2 rd9_4 971 rx8 (dH rP 4532 54 [0x7e0807e007e00788077b9077b907b407070707e1fd4747b17e2b17787e0b07e0b9778f8477070b5007b17b10e27007e2077007707e3b90b90e0b400b40e1770e,0x170b7b7007707e10700b90070707071b118181b11887c61b07b01b418e0070b518778f84001b17b1101001e27171b4171b4171710171011b411b4b41b4118181,0xb41b40b410b41010118101081b4b4c6b4c61b40b7b700bbbb01771077170c61b407181717180b97fd4ea00b9071770711701bbb18e1b9b18e0070b5bbb4d8fd4,0xebbb7d8fd4ec0b40b5bbfd396b9b0bbb0b9fd4e6008e10e1bbb1bbb10e2f1c0080b487d8baf1cb4d8c207f1c8f1c8088008bb088fd2ad88fa10d80b40fd4ed0b,0x4fd3bbfd3bc0fd41ffd4200e6880e18e10d8d8070d80d80708bbd87fd4ee078d88ba8f848e00d80bbbb08bbbb80d8d8fd4ef00d80d808080bb08072b5bbb4d8f,0xd4f0bb7d8fd4f10b42b5bbb18282b9b18e0bbfd397b92bb2b9fd4e7008e10e1bb2bb20e3b48707b8b40d80b40b40fd4f28e00d8d8070d80d80708bb70788b800,0x8b88b88088008bb088fd2ae88fd16cfd3bdfd3be0b8fd4210e6880e180d88e0f8480bbbb08bbbb80d800d8008080bb087ce78787ce8e07fd398b9fd4e17fd405,0xb9fd4e87b57f487f487b57b58f848c478b9fd4eab5c17fd4c0f2ace7b97ce7ce7e0f487f4878787e0fd2af77f2afd3bfb9fd422b97b9f487b98f848b9fd49688,0x7fd4c08f2a87f48f487d8fd4ef88f84d88778d8f60f4777f4877f2a8778c6b5b9f3ec6f3eb9b5c0c08e1b9c08e0c6fd399b9bdc6bdb9fd4e9b9b58e1b9b5b9fd,0x4c1f47c088c0d8b9b9f60d8f60d8f60d8f60f2a8c6c68c08b98c08c08e4fd2b088f47fd3c0b9fd423b9b988b988b9fd4c18f478d888d88c6c68e2fd3c1fd3eaf,0xd424fd45dba88bab588b5c1b5b5c18baba8ba88bab588b5c1b5b5c18baba8e2ba8b58e2b5c18b5c18e3b5ba8b2c2b2c2b2e1b5f43b2b5b2b5b5c2b2c0b2c0fd3,0xc2b2b2fd45eb5f43f43b5d6b5b5d6c0c2c2c0b5b2f43b5d6b5b5b2c0b2c2b2b5f6bb5b5f6bb5b5f43b5c0c0b5c2b5a00aafd23dafd267ab2080b2a80aa00b5a0,0xab4ab4fd3c3fd3c9fd3c40fd425fd42a0fd43c0b5b50b50e0b50e1b40b40f2ec4f2ec40b208fd425b2fd42a0aa00b5b50b4fd4f3fd4f4b40b508080b50d70b50,0xb50d7b480fd4c2b4fd4f5080f2ec1fd4f600f2e0f2e0a0a0b50b4fd4f7b208fd4f880b20b5b5c480b2c4b20c40b508080b50d70b50b50d7fd0ca80fd4f9fd4fa,0xfd4ec08fd19800fd1fbfb0fd23efd254fd2680c4c400b5b50fd0cafd2b1fd2c0fd0cafd358fd3590c40fd45f0b50e0b50e1fd0ca0fd4ed00c4c400b5b50fd0ca,0xfd4fbfd4fcfd0ca0c400c400c40c40b50b5f1c7f1c7f1c7f1c78787e7b2787b278fd3c5fd3ebfd426fd460b588b57b5b578fa177fd4ee8fd4fdfd4fe7fd4c27f,0xd4ecfd4fffd500b588b57b5b578fa177d28fa1c47b278e07c18b5c178b577b58b5b5787b58877b577b57d77b57d77b57b5b5b22b22b0b022b0bab0b2b0b22e38,0x282e282822b1282b128b0e0fd4f3b0fd4fbb0e0fd3c622b0e088b0b022b08bbbb8b0fd501202b0b008e02e0b072e1b0788b07b078e3228e02e38b08b0b028288,0xb0e0fd50222b08b08e1b0028208e02b02202b1202b1b0d5b04b18fd5038fd50448b2fd505b1fd5064fd396b8040b8fd507470b54b8d5c447884808488404b88c,0x4484b80b5404b14b140b0e0b28b284b287d5bab2b2d5c24748b044884b0448e0fd2b288fa14d5d5fd4f4d5fd4fc4d54fd3c7b0b0fd42744884b044b08bbbb848,0x84b2b2474bd4bd4748bbd57d2478d58ba4b28484b24e28b0b08b084d5d5fd50844d54d5484884b04fd199f69fd1e4fd1fcb5c1e1b5fd215fd23ff9cf5db5c1e1,0xb5fb8fd2b3fd2c1fb8b5c1fd4f6c1b5c1fd3c8fd3cafd3edfd428fd42bfd461b5c1c1b5fb8fd4c7fd4effb8c4e0b5b5c1b5c1b5b5c1b5fb8b5c1e1b5fb8fd502,0xfd508fb8b5c1c1b5fb8c1ab200b2aab2080b2a8ab2ab20aa00b5a0ab4ab40b5b5fd3ccfd3d00b2b2fd42cb200b50e0b500b50b50b40b40fd3ccfd3d0de08b2f5,0xab2c40db0b508080b50c1d7c10b50fd165b5db0d7b480fd4c8b4fd509080aa00b5b50b4b2fd50ab40c100c100a0a0b50b4b2b2080b2fd50b8b2b200b2fd1feb2,0xe10cdb200b5b50b2fd2b4b2fd12e0b5b5dede0b2b280db0b508080b50d70b50b50d7fd12e80fd50cfd50dfd4f108de0b2e000b50e0b500b50b50fd12e0fd4f20,0xb2cd00b5b50fd12eb2fd50eb20de00de00cd0cd0b50b5b27b27b27b278787e4fd2b577fd16c7b2787b278fd3cdb2b2fd462b588b57b5b578778b8fd50f7fd4c,0x87fd4f1b8fd510b588b57b5b5787b278b288787bab2b27c18b5c178b577b58b5b5787b58877b577b57d77b57d77b57b5b558e05b15b82fd511525b2b1b24fd39,0x750405b8588405848504052e0505225b257575b25b2b2fd50a5b2b2fd50e5884b2d5572bd5b2275857575852525e225252525525524fd3ce55b244884b022b05,0xbbbb54b2584b28252558525284d522bd4584552b05b2b222fd512bab2e122b2b22b2b22e2b02b22e272722b22b22b22b22e0b2b22e1b2b2b0b0c68c68b0b0772,0xe177b887e1b88b2fd513b2f0db22e1b2b0c6c6b07227b87e1b82b22b22b22b2b2fd513b02b02e2b2b2bc7b22b22b2b27fd51422bd7b077b8b0fd5152b22b2b0f,0x5e72722bd2b22b22bd7ccb2e0be8fd516bab2b2fd517c2be8b2b2beb2b2beb2e2beb2beb2bdb2beb2bcb2bcb2e0ccdeb2e08fd464dbfd518b5f5e8f5e8fd519b,0x5f59d7bdb5bdb5f59d7bc8cce1bc8ccb2e1fd464fd47cf5ef5efd498f59bdbdf59bccce1bcfd501b2f5eb2bdb2bdb2bcb2ccb2f59fd51abdbdfd51bf59bccccc,0xbcbcbdccbdb4b22e1b4b22e0b4b22e1b2b2b0b0b98b48b0b0772e177b487e1b48b2fd513b2ccb4b22b4b22e2b02b42e272722a2b22a2b2b22e1b4b0b4b9b0722,0x7b47e1b4b2fd513202b22b22b2b02b02e2b4b2b47b22b42b4b47fd51c22bd7b077b4b002a20b0a7272202b2202bd7f0db20b2a808ab20b2b20dbb2b208fd3d2d,0xe0b508080b50d70b50b50d708b4f0d0d2b48ab200b2aab2ab20aa00bda0ab4ab4fd3d20b2e00e6b40f0db4f0d00aa00b2bd0b4b2f0db40fd51d00fd51e00a0a0,0xbd0b472d227b27b87b8b2bab27b87b072277bab2c4b22b22e2b02b22e4b222b2b222b2b0c6c6b07227b222b2b02b02e3b2b27fd51f22bd7b022b02e1c37c37c3,0x7b07e0fa27fa278787e3ce787ce78fd3d3b0b0fd4657fa2fa27b08fd1678b0fd4998778fd514fd51a7fd3f17fd405fd51cfd51d7b0b07b0fd50288fd167b08f2,0xa87fd51f8e2b0bdbd77fa277f2a7b57fa27b57fa28778b0b5fd520c1787b588fd167c47f2afd51f2e2bd2bd2e1b0bdf2a2bd282b52bd2b52bdca2ca2e2828282,0x822c0282c028bd22bdb088b08c6c68bdfd51b2bd2bdbdfd51eb02828bd8bdbd2828e3b0b5282b588bdf47bdb22b22e2b0b022b0b2228282e272722b1282b128b,0x22b0e1c6b0c6b0e088b072278778b0fd515202b0b00b0b0228822b02282e38b087b0282882e0772e177887e18e37b07fd52022b07787e18282b2202b5887272,0x202b1202b17c6b07d2bac27d2b8fd5217d2b8fd5228e07d28878b8fd5237d27f807d27fa07d2baba7ba7b87b878787e4ba77bafd3d4b8b8fd466fd47d88fd49b,0x7f80f8078778fd50388b87b8f807887d28fd08187fd5248f80fd525787787e1ba8ba8ba8ba8e2ba8ba8e2fd3d5fd3eefd42dfd467fd47e88fd49cfa0f80f80fa,0x8baba8fd50488fd511fa0f80f80fa08baba8fa0fd5268f80fd5278e3baba87bae07d2b8fd5287d2b8fd529c0e07d2b8fd1327d2b8fd52a7d27f6c7d27d67b2e,0x7b27b27b27b27b27e4c277c2fd3d6b2b2fd468fd47fc6c6fd49d7f6cf6c7c077c0fd505b2c6b27b2f6c7c0c07b2e0c07fd52bc6f6cfd52c7c077c07e1b2c2b2,0xc2b2e2c2b2c2b2c2b2c2b2c0c2b2c0c2fd3d7b2b2fd469fd480fd132fd132fd49ed6f6cf6cd6c0c2c2c0fd506b2fd132b2d6b2f6cb2c0b2d2b2d6fd52df6cf6c,0xfd52ed6c0c2c2c0c0c2c2c05a5b8b8fd5215b85b8afd52877d2d2770d25b85b8b8f0a5b4b4705a7a50705b87d2505b8b857575b2575b2575e2757575755b855b,0x87e0b8b855b4b8b9b4b9b47b4fd16d757e155b85b25b258b9d558b985b8775bdb8bd5758575758b85b9575b855b45b85b8b47fd52fb9fd16dfd530757755775a,0xaab2080b2a8ab8ab80aa00cfa0ab4ab40d2d2fd3d8fd3d90b80fd4530e5b40f39b4f390b8ba0b2b8b2080b508080b50d70b50b50d7b480b2b4f39080aa00b8,0xfd16d0b4b8b8b40fd53100fd53200a0a0f390b45b85b8b8fd5225b85b8b8fd5295b8b8f3977d2d25b877d2d25b8b87d25b87f255b87d25b87d25b85b8b85b257,0x5b25757575e2757575755b855b87e0585b25b25b85b8b8858b8d557b8bd5bd7758575758b8b855b8b8fd482c6c6fd49f7fd11ffd11f757e15b85b8575b855b85,0xb85b8b87fd533c6fd11ffd534757755775b8b2b88b8b2b88b8cfb8cfb8e2cfb8cfb8cfb8cfb8b8fd2b6b8b8f0ad2d2ccb88b8b2b8b2b8bab8b5f258b88fd535b,0x5b8d7fd11fb5b8b5f81d7b88b8f0ab8b2b88fd387fd388b8b8fd46afd46bfd483f25f25fd4a0f81fd11ffd11ff81b8f0ae1b8fd507b8f25b8f81b8fd11fb8e2f,0x81fd536f25fd11ffd537f25b8f25f0ab8b8f0af0ab85b15b88fd523585b8b1fd52a7c650705b858858e0770b558778d2705b17b1505b0b057575e2b2575b2575,0x757575755b855b845545b8b8c6b8c65b848847447577558585b85b24b854b857545585b05b087e0574bd5bd77585757587c644c6757e1557757ce7fd5248fd52,0x6787fd52bcefd52d7fd398fd52ffd5317fd456fd533fd5368e07b57f507f507b57b58878c6b57fd51ff2ace7ce7ce7ce7e0f507f5078787e0fd2b777f2afd3da,0xfd3effd42efd46c7f50f507d58fd1688d5fd4a187787f50f507d5fd50888fd168d5887fd51f8f2a8d5fd162f4777f5077f2a8778bdb5fd121f3ec6f3ebdb5c0c,0x8fd5258fd52788c0fd52cc0fd52ec6fd399fd530fd532c6fd457fd534fd5378e0c6b58e1c6b5bde0c088c0bdfd121bdfd121bde1d5fd162f2a8c6bd8c08c08c,0x8c08e4fd2b888f47fd3dbbdbdfd46dd588d58c6c68d588bd88bdbd8bd8e3003380808388383033003803e10b58fd3de0fd42f0080e080e1308e008fd538088b,0x208080808080d7080b5083808380803300b5b503883080080030308033808083880038383033003803e108b5380b2380fd5390808808088ba0808b5db0808d7c,0x138083808fd3df0fd4300080800c180e1308e0003300b5b503883080080030308038282e382828283232e23232b222b98fd53a28288fd53b8338b022b038832b,0x58e023282e1328e02382838282bd282b52838283828e02283e32828383383838388383e28383e388fd53c8fd53d38fd3e0b0b0b98338b0b5b5b0388388b53838,0x383838e0b5db38e0d7c138383838e03388b0e138e13883883e3883]) c l8 n8
  have l9:=(LNa (LNa l9_0 l9_1) (LNa l9_2 (LNa l9_3 l9_4)))
  have n9:297=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 297 rx9 (dH rP 2697 44 [0xb2c2c2bae0b2c2b2f49b2c2b2f51b2c2f9dc4b2c4c2c1b2c2c2dbb2c2c2c1b2bac0c2b2c2c0bae0f52b2c2babab2e2bab2bab2bab2bab2c2c0b2c0c2f53f61b2,0xb2fa4f4af62f9df9df37d6fd135fd135d6c0c2c2c0f33b2f9db2d6b2fd135b2c0b2c2b2d6f5bf9dfd135f55f9dc0f9dc2c0c0c2c2c0babaf52baba8ba8bae08b,0xabafc08e2ba8ba8e0ba8ba8bac2bafd180fd181f71f86f8788f64fd139fd138fd138fd1398baba8baf728babaf738ba8c18c48c48babac18babadb8ba8ba8ba8,0xba8baf7488f88fd139fd138fd138fd1398baba8fd139f658fd138f668e3baba8b2c2c2bae0b2c2b2f75b2c2b2fa5b2c2c2c4b2c4c2c1b2c2c2dbb2c2c2c1b2ba,0xc0c2c2fbcb2c2c0c2baf0fb2c2bae1fd0ffb2b2f76b2c2b2b2bab2bab2bab2bab2c0c2b2c2c0f67f68b2b2fc1fd193fd194fd13afd13af89d6fd13cfd13cd6c0,0xc2c2c0f77b2fd13ab2d6b2fd13cb2c0b2c2b2d6fd197fd13afd13cfd198d6c0c2c2c0c0c2c2c08bae1c28babafd1998babafbd8ba8c48c48c18babadb8babac1,0x8ba8ba8ba8bae08bae0fd0ffba8ba8e2ba8ba88ba8e0bafd19bfbefbff78f7988f8bfbbfd143fd143fbb8baba8f7b88fd1a2fbbfd143fd143fbb8baba8fbbfa6,0x8fd143fa78e3baba8b2c2c2b2c2c2fc2b2c2c2fa8b2babab2c2c2c4b2c4c2c1b2c2c2dbb2c2c2c1b2bac0c2b2c2c0bab2bab2bab2bafc3b2c2b2bab2bab2bab2,0xbab2bab2c0b2c0fc4b2b2fd1a9fd1aafd147fd147fc5d6fd146fd146d6c0c2c2c0fd1acb2fd147b2d6b2fd146b2c0b2c2b2d6fd1adfd146fd146fd1aed6c0c2c,0x2c0c0c2c2c0b28bab2f768b2bafc3b2ba8ba8baba88ba8fd16f8b28b288ba8e0bafd1afb2b2fc6bafd1b1bafd1b28ba8babafd1b3bafd1b4f8d88f8efd148bdb,0xdfd1488baba8b2c2baf6988b2bdb2bdb28b2ba88c18c48c48babdc18babddb8ba8ba8ba8ba8bafd148f8f8bdfc78e3bdba8b2c2c2b2c2c2fa9b2c2c2fd1bbb2b,0xabab2c2f6bc4b2c4c2c1b2c2bddbb2c2bdc1b2bac0c2c2fc8b2c2c0c2baf0fb2bafc0b2c2bab2c2b2bab2bafd125b2baf6bb2f6bbab2bdb2bab2c2c0b2c0c2fd,0x1bdb2b2fd1bef90f6bf6bf91d6bdbdd6c0c2c2c0fd1c1b2f6bb2bdb2bdb2c0b2c2b2d6fd1c2bdbdfd1c3f6bc0f6bc2c0c0bdc2c08baba8bab2fd1c48bab2fd1c,0x5b2bac28ba8c48c48c18bab2db8bab2c18ba8ba8ba8bab28b28b2ba8bab2bafd1258e1b28b28e2fd1c6b2b2fd1c7fd1c888fd1c9fd14afd149fd149fd14a8bab,0xa8fd1ca88b2fd14ab2fd149b28b2ba8fd14afc98fd149fca8e3baba88c4c4b5c28fd1cdb5c28fcbb5c28f92b5c28fcc8babab5c28c1b5c28c18ba8c28c28bab2,0x8b28b28b288bac48c48bab28b58e2f93b2b2fcdb588b5d6b5b5d68c2c28b588b5d6b5b5b28b2c28b5c18b5c18e0c28c288b5c288c4c48babafd1d38babafd1d4,0x8babafd1d58babafd1d68bac28bab5c18bab5c18ba8ba8ba8baba8ba8ba8ba88ba8c48bac4ba8b58e2fcefcffd1d9fd1dab588b5c1b5b5c18baba8b588b5c1b5,0xb5c18baba8b5c18b5c18e3b5ba8c08bac0c28c08c08e2c08c088baba8ba8ba8babafd1dbfd1dcfd1ddfd1defd1df88fd1e0fd14dfd14cfd14cfd14d8bae0fd1e,0x18c0c28ba8bac0c2fd1e288fd1e3fd14dfd14cfd14cfd14d8bae0fd1e48c0c28ba8bac0c2fd14dfd1e58fd14cfd1e68e3c28c48ba8c48baba8c0c28ba8bac0c2,0x8baba8babab2c28bab2c28bab2c28bab2c28ba8c28c48c48bab2c28bab2c28ba8babab28bab2c28b28b28e2b28b288ba8ba8babafd1e7b2b2fd1e8fd1e988fd1,0xead6fd14efd14ed68baba8fd1eb88b2d6b2fd14eb28b2ba8d6fd1ec8fd14efd1ed8e3baba8fd1eec2fd1efbafd1f0fd1f1fd1f2c2fd1f3fd1f4fd1f5baf53f61,0xfd180f67f68fd19bfc4fd1affd1bdfd1c6f93dedefcef24f41f41f24ccfd1dbfd1e7ccfabf94fd1f8facfd1fafd1fbfd1fcc1dec4dec4fd1fdc1f24c1f41dbf4,0x1dbf24c1ccbafd1fefd1fffd200f95ccbaf96fadfd204fabf94facfd1fafaededefaff24f41f41f24ccfd207fd208ccfd209fd20adedef98f5cf24f41e1f24cc,0xf6afd20eccf24fd20fdef41fd210deccdefd211deccf41f24ccb2fd181b2fbeb2e2c2b2bab2c2b2bab2f2eb2fcfb2bdb2f5fb2fd1dcb2f39f96fadfd204b2f7d,0xf99fb0f99fd1fbfb0fd215f2ef2ef9af5fbdbdf5ff39fd217fd218f39b2fd1f8f7dfd219b2f2eb2bdb2bdb2f39b2fd21ab2fd21bc1b2c4f2ec4b2c1bdc1b2dbb,0xddbb2c1f39bab2fb1fd21dfd21eb2baf5ff9bbdbdf7ef2ef39f2efd221f2ef5fbdf5fbdb2c2b2bab2bab2c2fabf94fd222b2f7dfd223b2c1c4c4b2c4fd224c1b,0x2c1bddbb2dbbdc1b2bafd225fd226b2fb2f0abab2f71b2fbfb2e2c4b2fd1d9b2bdb2f4eb2fd1ddb2f0afabf94b2f7dfd228fd229fd22afd22bc4c4fd22cf4ebd,0xbdf4ef0afd22dfd22ef0afd22ffd230b2c4b2fd231bdb2fd157bdfd157b2f0ab2fd232b2f4efd233bdbdfd234c4f0ac4fd235c4f0abdf4ebdfd236c2fd237baf,0xd238bafd239c2f99fb0fd223facfd1fafd222fd23ac1f5ac4f5ac4fd23bc1f12c1dbfd23cdbfa3dbdbf12fd23dc1f3af0dbafd23efd23ffd240fd241f0dbafa4,0xf4af86fc1fd193f78fd1a9fc6fd1befd1c7fcdf5af5afd1daf12dbdbf12f0dfd1defd1e8f0dfacfd1faf99fb0fd228fd229fd22afd242f5af5afd243f12dbdbf,0x12f0dfd244fd245f0dfd246f5af5afd247f12dbdbf12f0dfd248fd249f0df12fd24adbdbfd24bf12f0df5afd24cf0df12dbf12dbb5c2c1bac1c2b5baf62f87fd,0x194f79fd1aaf8df90fd1c8b5c4c4b5c1b5b5c1fd13dfd1dffd1e9fd13dc4e0b5c1c1fd24db5c1c1fd24eb5c1c1b5c1b5c1b5c1b5c1b5bac1fd24fb5c1c1bafae,0xfd215fd22bfd242c4f70c4e0b5c1c1b5b5c1fd13dfd250fd251fd13db5c4c4b5c1b5b5c1fd13dfd252fd253fd13db5c1b5b5c1b5b5c4b5c4c1b5c1b5b5c2c1ba,0xb5bac1c2c4e0b5c1c1fd254b5c1c1f9cb5c1c1b5c1b5c1b5c1b5c1b5bac1fd256b5c1c1baf37f64f89f8bfc5f8ef91fd1c9b5c4c4b5c1b5b5c1f82fd1e0fd1ea,0xf82faff9afd22cfd243b5c1c4e0f70c4c1b5b5c1f82fd257fd258f82b5c4c4b5c1b5b5c1f82fd259fd25af82b5c1c1fd25bb5b5c1b5c1b5c4f70b5c1c4c1b5c1,0xb5c2bac2bac2bac2bac2bac2bac2bac2bae2c2c2fb3fd25dbabac2c2babafd25efb4fd207fd217fd22dfd244fd250f83f83fd257f4ff6ff6ff4fbaf0fbaf0ffd,0x260bae2fd261f83f83fd262f4ff6ff6ff4fbaf0ff0fbafd263fd264fd265fb1fd266fd241fd267fd268f4ff5df6ff6ffd26af4fbaf83f0fbafd26bc1f83c4fd2,0x6cc1f83c4baf6ff4fbaf4fc1f6fdbf4fc1f6fdbf0ff0ffd260c2c2bae1c2c2bae0fd26df95fd26efd26ffd270fb2fd271fd272fd273c1f84c4f84c4fd274c1f4,0x8c1f60dbf60dbf48c1f0ffd260f0fc2bac2bac2bac2bac2bac2bac2bac2bae0fd1e1babaf0ffd208fd218fd22efd245fd251f84f84fd258f48f60f60f48babaf,0xffd260baf0fbafd275f84f84fd276f48f60f60f48baf0ff0fbaf48fd277f60f60fd278f48baf84f0fbabaf60f48baf33f74f77f7bb5c2c1bac1fd279c1c2c1f,0xd27ab5bafd1acf69fd1c1fd1cab5c4c4b5c1b5b5c1fa1fd1e2fd1ebfa1b5c1c1fd27bc1fd27cb5c1fd209fd20afd219fd22ffd230fd246b5c4c4b5c1b5b5c1fa,0x1fd261fd275fa1c4e0b5c1c1b5c1b5c1b5c1b5c1b5bac1fd27db5c1c1bac4f70c4e0b5c1c1b5b5c1fa1fd27efd27ffa1b5c1c1fd280b5b5c1b5c1b5c4b5c4c1b,0x5c1b5b5c2b2bab5bab2c2b5c1c1fd281b5c1c1fd282b2c4c4b5c1c1b5c1b5c1b5c1b5c1b5bac1fd283b5c1c1bab2f88b2fd1a2b2e1b5c4b2b5b2b5b5c1b2fd1e,0x3b2fd16cf98f5cb2b2fd231fd247b5c4c4b5c1b5b5c1fd16cfd262fd276fd16cb5c1b2c4c4f70c4bdb5b5b2fd16cb2fd284b2b5c1b5b5c1b5b5c4b5c4c1b5c1b,0x5b2bab2bab2e2bab2bab2bdb2bab2bab2bab2c2b2bab2c2b2baf6ab2b2fd248fd252fd167fd167fd259fa2bdbdfa2baf0ff0fbafd285fd286b2fb1b2fb2fd287,0xfd288fd27eb2fd167b2bdb2bdb2baf0fbaf0ffd289b2bab2babafa2fd28abdbdfd28bfa2bafd167f0fbafd28cc1b2c4b2c1fd167c4babdfa2bdbdc1b2dbb2c1b,0xddbf0ff0ffd289d2c2bafd28dbafd28ebabac2fd28fc2fd290d2f95fd291fd292d2fd241fd293fd294bae0d2c1fd168c4d2c4fd295c1d2c1fd162dbd2dbf50c1,0xf0ffd289f0fc2bac2bac2bac2bac2bac2bac2bac2bae0fd1e4babaf0ffd20efd21afd232fd249fd253fd168fd168fd25af50fd162fd162f50baf0ff0fbafd27f,0xfd168fd168fd284f50fd162fd162f50babaf0ffd289bad2baf50fd296fd162fd162fd297f50bafd168f0fbabafd162f50baf5bf65fd197fa6fd1adf8ffd1c2fc,0x9c1f3ae1c1c1c4c4c1f2afd1e5fd1ecf2afd20ff9bfd233fd24ac1f3af3ac1c1c4f70c4c1fd25bf2af5dfd277f2ac1f3af3ac1c1fd280c4c4f70c1f2afd28afd,0x296f2ac1fa3fa3c1f3af3ac1f2af3ac1c4c1c4c1fd164c1fd164c1fd164c1fd164c1fd164c1fd164c1fa3f3ac1fd164c1f47f55f66fd198fa7fd1aefc7fd1c3f,0xcac1c4c4c1f47fd1e6fd1edf47fd210f7efd234fd24bc1c4c4c1f47fd26afd278f47c1c4c4c1f47fd28bfd297f47c1c4c1c48c28ba8ba8c2b5c18fd298b5c18f,0xd299b5c18fd29ab5c18fd29b8babab5c18c1b5c18c18c4c4c28c28c28c288c288c28c28b58e2fd211fd221fd235fd24cb58f708b5c1c1b5b5c18f0ff0f8b588b,0x5c1b5b5c18f0ff0f8b5c18b5c188ba8c48c4ba8b5c18]) c l9 n9
  have n10:27=rd10.length:=by decide +kernel
  have l11:=lSF2 rd11 27 rx10 (dH rP 62 62 [0xf49f51f52f53f61fa4f4af62f37f70f70f33f3afa3fa3f3af0ff5bf55f0ffc0fd180fd181f71f86f70f70f87f3afa3fa3f3af0ff64f72f0ff73f70f70f74f3af,0xa3fa3f3af0ff88f65f0ff3af66fa3fa3f75f3af0ff70fa5f0ff0ffa3f3af0f]) c l10 n10
  exact lSr2 rB l11

def T_raw:=4547858394547550408
def wit:Circuit:=⟨[⟨.not,[0]⟩,⟨.and,[1,2]⟩,⟨.and,[3,4]⟩,⟨.or,[8,5]⟩,⟨.and,[7,9]⟩,⟨.not,[10]⟩,⟨.or,[1,8]⟩,⟨.or,[6,12]⟩,⟨.and,[2,3]⟩,⟨.or,[0,7]⟩,⟨.or,[15,9]⟩,⟨.and,[13,16]⟩,⟨.or,[14,17]⟩,⟨.and,[18,11]⟩],19⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):14 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=14) (p0:=32) (p1:=33) (p2:=35) (p3:=39) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 12;exact rL) h hlt
end PEqualNP.Outside.V_meta_127837__k14
theorem PEqualNP.Outside.V_meta_127837__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4547858394547550408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4547858394547550408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127837__k14.upper, PEqualNP.Outside.V_meta_127837__k14.lower⟩
