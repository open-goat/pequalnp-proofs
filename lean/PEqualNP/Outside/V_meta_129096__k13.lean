import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129096__k13
abbrev F:=List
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
lemma g3 {u target k S} (h:es u target k S):∀ a ∈ S,ei a:=by
  induction h using es.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
lemma gC {u target k S} (h:es u target k S):S.card≤k + 1:=by
  induction h using es.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
lemma eB (i):bit i zero=false:=by simp only [bit,zero];exact Nat.zero_testBit _
lemma eK (i):bit i one=true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
lemma fk (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
lemma f6 (i d) (a b:Sig):bit i (bin d a b) =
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
def gv (w:F Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (f3 false) one
  | .or=>xs.foldr (f3 true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def eZ:F Gate→F Sig→F Sig
  | [],w=>w
  | g::gs,w=>eZ gs (w++[gv w g])
def ep (w:F Sig) (v:Sig):Prop:=v ∈ w∨¬ei v
def fy (u:Bool) (w:F Sig) (v:Sig):Prop:=ep w (nrm u v)
lemma hF (a:Sig) :
    bin 0 a one=a∧bin 1 a zero=a∧
    bin 0 a zero=zero∧bin 1 a one=one∧
    bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a∧
    bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a∧
    bin 0 one a=a∧bin 1 one a=one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply eA <;> intro i <;>
    simp only [f6,eB,eK,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
lemma jK:neg zero=one∧neg one=zero:=by decide
lemma fD {w:F Sig} {a:Sig} (h:ep w a) :
    a=zero∨a=one∨a ∈ w∧ei a:=by
  by_cases hz:a=zero
  · exact Or.inl hz
  by_cases ho:a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def fu (u:Bool) (w:F Sig) (z:Sig):Prop :=
  ∃ d a b,ej u d∧a ∈ w∧b ∈ w∧ei a∧ei b∧a≠b∧z=bin d a b
lemma jo {u w a b} (d:Nat) (hd:ej u d) (ha:ep w a) (hb:ep w b)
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
lemma fK {u} (w:F Sig) (i:Nat):fy u (w.map (nrm u)) (w.getD i zero):=by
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
lemma jM (u:Bool) (w:F Sig) (g:Gate)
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
lemma gE {u target} {w:F Sig} {z:Sig} {k S c} (h:es u target k S)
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
lemma jZ {u target} (gs:F Gate) (w:F Sig)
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
lemma jN (i) (w:F Sig) (j:Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (eB _).symm
  | some a=>rfl
lemma k0 (i) (g:Gate) (w:F Sig)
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
lemma gO (gs:F Gate) (i) (w:F Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (eZ gs w).map (bit i) =
    gs.foldl (fun (l:F Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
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
noncomputable def ga {R} (xs:F (ed R)):Nat:=(xs.map f0).sum
def e4 {R} (u:Bool) (pool:F (ed R)) (v:ed R):Prop :=
  v ∈ pool∨e8 v∨(u=true∧inv v ∈ pool)
def gg {R} (u:Bool) (pool xs:F (ed R)):=∀ a ∈ xs,e4 u pool a
def eg {R} (u:Bool) (roots:F (ed R)):Nat→F (ed R)→Prop
  | 0,b=>b=roots
  | p + 1,c=>∃ (op:Bool) (bank:F (ed R)) (a b:ed R),eg u roots p bank∧e4 u bank a∧
      e4 u bank b∧c=eh op a b::bank
theorem eg.start {R u} {roots:F (ed R)} : eg u roots 0 roots:=rfl
theorem eg.two {R u} {roots:F (ed R)} {p bank a b} (op:Bool) (h:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b):eg u roots (p + 1) (eh op a b::bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem eg.ind {R u} {roots:F (ed R)} {motive:∀ p bank,eg u roots p bank→Prop}
    (start:motive 0 roots eg.start)
    (two:∀ {p bank a b} (op:Bool) (h:eg u roots p bank) (ha:e4 u bank a)
      (hb:e4 u bank b),motive p bank h→
      motive (p + 1) (eh op a b::bank) (eg.two op h ha hb))
    {p bank} (h:eg u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def kept {α : Type} (save:Bool) (x : α) (xs:F α):=if save then x::xs else xs
def Run {R} (u:Bool) (goal:ed R):Nat→F (ed R)→Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs=>∃ (op:Nat) (ka kb:Bool) (a b:ed R) (rest:F (ed R)),ej u op∧(a::b::rest).Perm zs∧
      Run u goal s (fY op a b::kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:ed R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:ed R} {s:Nat} {xs zs:F (ed R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:ed R} {s:Nat} {a b:ed R} {rest:F (ed R)} (op:Nat) (hd:ej u op) (ka kb:Bool)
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
theorem fg {R u} {bank:F (ed R)} {a} (hu:u=true) (h:e4 u bank a):e4 u bank (inv a):=by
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
theorem j9 {R u} (roots:F (ed R)) {p bank a b} (op) (hp:eg u roots p bank)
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
theorem gh {R u} {bank:F (ed R)} {d a b} (hd:ej u d) (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ op x y,fY d a b=eh op x y∧e4 u bank x∧e4 u bank y∧f0 x=f0 a∧f0 y=f0 b:=by
  rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,fg hu hb,rfl,hG b⟩
  · exact ⟨false,inv a,b,rfl,fg hu ha,hb,hG a,rfl⟩
theorem hH {R u} (roots:F (ed R)) {p bank a b} (d) (hd:ej u d) (hp:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ q next,eg u roots q next∧e4 u next (fY d a b)∧
      (∀ v,e4 u bank v→e4 u next v)∧q + f0 a + f0 b≤p + 1 + f0 (fY d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=gh hd ha hb
  rw [e,← cx,← cy]
  exact j9 roots op hp hx hy
theorem fL {α : Type} {k:Bool} {x a : α} {xs} (h:x ∈ kept k a xs):x=a∨x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem g5 {R u} {goal:ed R} (nc : ¬e8 goal) {s ws}
    (h:Run u goal s ws) (roots:F (ed R)) {p bank}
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
theorem hJ {α β : Type} (f : α→β) (d:Bool) (a : α) (l:F α) :
    (kept d a l).map f=kept d (f a) (l.map f):=by cases d <;> rfl
theorem fv {α : Type} (k:Bool) (a : α) (l:F α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem fM (k:Bool) (a:Sig) (l:F Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
lemma f7 (a b:Sig) (U:Finset Sig) :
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
theorem hK {u} {T:Sig} {k S} (h:es u T k S) (v:F Sig)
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
theorem fb {u} {bank:F (ed Row)} {a} (h:e4 u bank a) :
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
theorem gi {u} {roots:F (ed Row)} {p bank}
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
theorem jq {u} {w:F Sig} (h:w.all et=true):w.map (nrm u)=w:=by
  have e:w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact j6 (by have hw:=List.all_eq_true.mp h a ha;simp only [et,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem jc {u} {roots:F Sig} {p bank T} (hp:ei T) (nT:et T=true) (nR:roots.all et=true)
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
theorem fN {u T k S} (h:es u T k S) (roots:F Sig) (a:Sig)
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
def kh (u:Bool) (roots:F Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e6 T)→L≤p
def e7 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop:=∀ k,k≤cap→¬es u T k S
def fZ (T:Sig) (roots:F Sig) (a:Sig):Prop :=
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
def ex (R:F Nat):F Sig:=R.map fun i=>W (xN i)
def Lw (u:Bool) (R:F Nat) (T L:Nat):Prop:=kh u (ex R) (W T) L
def bOK (T:Nat) (R:F Nat) (E:F (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0)&&(E.map Prod.fst == R) && !R.isEmpty&&decide (ex R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev kq (T:Nat) (R:F Nat):Prop :=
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
def eD (ws:F Sig) (a b:Sig) (d:Nat) (ka kb:Bool):F Sig :=
  bin d a b::kept ka a (kept kb b ((ws.erase a).erase b))
theorem gG {l:F Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset=l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem jB {u} {T:Sig} {cap:Nat} {ws:F Sig} (hn:ws.Nodup) (out:T ∉ ws)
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
def eR (rest:F Nat) (a b z:Nat) (ka kb:Bool):F Sig:=W z::kept ka (W a) (kept kb (W b) (rest.map W))
def f1 (z:Nat) (l:F Nat):Bool:=l.any fun x=>Nat.beq x z
def ez (rest:F Nat) (a b z:Nat) (ka kb:Bool):F Nat :=
  z::(bif ka then a::(bif kb then b::rest else rest) else bif kb then b::rest else rest)
theorem fG (rest:F Nat) (a b z:Nat) (ka kb:Bool) :
    ((ez rest a b z ka kb).map W).toFinset=(eR rest a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gj (rest:F Nat) (a b z:Nat) (ka kb:Bool) :
    (ez rest a b z ka kb).length=(eR rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem je {rest:F Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ ez rest a b z ka kb) :
    x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [ez,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gH {rest:F Nat} {a b z:Nat} {ka kb:Bool} (nk:(eR rest a b z ka kb).Nodup) :
    ((ez rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((ez rest a b z ka kb).map W).toFinset.card=(eR rest a b z ka kb).length:=by
    rw [fG,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gj]
def nth:F α→Nat→Option α
  | [],_=>none
  | x::_,0=>some x
  | _::xs,n + 1=>nth xs n
theorem gd:∀ {l:F α} {n:Nat} {x : α},nth l n=some x→x ∈ l
  | [],_,_,h=>by cases h
  | _::_,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _::_,_ + 1,_,h=>List.mem_cons_of_mem _ (gd h)
def asc:F Nat→Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x::y::l=>Nat.blt x y&&asc (y::l)
theorem jQ {l:F Nat} (h:asc l=true):l.Pairwise (· < ·)∧∀ x ∈ l,x < 2 ^ 64:=by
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
theorem jC {l:F Nat} (h:asc l=true):l.Nodup∧(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=jQ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ki (h2 x hx) (h2 y hy) e⟩
def LN (u:Bool) (T k:Nat) (Ws:F (F Nat)):Prop :=
  ∀ s ∈ Ws,e7 u (W T) k (s.map W).toFinset
theorem LN0 (u T k):LN u T k []:=fun _ h=>by cases h
theorem LNa {u T k D1 D2} (h1:LN u T k D1) (h2:LN u T k D2):LN u T k (D1++D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
lemma eJ {z:Nat} {s:F Nat} (hnot0:W z≠zero) (hnot1:W z≠one) (hfresh:W z ∉ s.map W) :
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
    (nc : ¬e8 (e5 rows goal)) {roots:F (ed S)} {p bank L}
    (hp:eg u roots p bank) (hs:gg u bank (ws.map (e5 rows)))
    (hl:∀ q bs,eg u roots q bs→e4 u bs (e5 rows goal)→L≤q) :
    L + ga (ws.map (e5 rows))≤p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=g5 nc (gS rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SD:=Nat × Nat × F Nat × Bool
def SP (u:Bool) (R:F Nat) (T:Nat) (s:SD):Prop :=
  (∃ (f:Row→Row) (roots:F Sig),(∀ r,bit (f r) (W s.1)=true)∧
    (∀ a ∈ ex R,e4 u (roots.map e6) (e5 f (e6 a)))∧
    ¬e8 (e5 f (e6 (W T)))∧
    ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e5 f (e6 (W T)))→s.2.1≤p)∧
  ∀ v ∈ s.2.2.1,v ∈ R
def gk:F Nat→Bool
  | []=>true
  | x::xs => !(xs.contains x)&&gk xs
theorem gI {l:F Nat} (h:gk l=true):l.Nodup:=by
  induction l with
  | nil=>exact List.nodup_nil
  | cons x xs ih =>
    simp only [gk,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def eQ:F Nat→Nat→Nat→Nat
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
theorem hS (vs:F Nat) (w r:Nat) (hw:w < 64) (hv:∀ v ∈ vs,v < 6) :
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
theorem eS (vs:F Nat) (w r i:Nat) (hi:i ∉ vs) :
    (eQ vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil=>rfl
  | cons v vs ih =>
    have hne:i≠v:=fun h=>hi (h ▸ List.mem_cons_self ..)
    have hni:i ∉ vs:=fun h=>hi (List.mem_cons_of_mem v h)
    rw [eQ,ih _ _ hni,ey,fl,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem fm (vs:F Nat) (w r j:Nat) (hj:j < vs.length) (nd:vs.Nodup)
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
def hU (u:Bool) (R:F Nat) (T:Nat) (R':F Nat) (G d:Nat) (vs:F Nat) (w:Nat) (flip:Bool):Bool :=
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
def av (u:Bool) (d:Nat) (P:F Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0||Nat.beq m d||P.any (fun x=>Nat.beq x m||(u&&Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0||Nat.beq m d then 1 else 0
def hV (d:Nat):F Nat→Nat
  | []=>0
  | v::l=>Nat.add (cn d v) (hV d l)
def jf (u:Bool) (P:F Nat):F (Nat × Nat × Nat)→F Nat
  | []=>P
  | c::cs=>jf u (bif gR u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def hX (d:Nat) (vs:F Nat):F Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row→Row) (v:Nat):ed Row:=e5 f (e6 (W v))
def PS (u:Bool) (f:Row→Row) (bank:F (ed Row)) (P:F Nat):Prop:=∀ v ∈ P,e4 u bank (RF f v)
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
theorem jD {u} {f:Row→Row} {roots} (cs:F (Nat × Nat × Nat)) {bank p P} (hr:eg u roots p bank)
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
abbrev fB:=Nat × Nat × Nat × F Nat
def avD (u:Bool) (d:Nat) (P:F Nat) (m:Nat):Bool :=
  let dm:=Nat.xor d m
  P.any (fun x=>Nat.beq x m||(u&&Nat.beq x dm))
def fp (u:Bool) (d:Nat) (P:F Nat):F Nat→Nat→Option Nat
  | [],acc=>some acc
  | v::vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0||Nat.beq m d then fp u d P vs (Nat.add acc 1)
    else if avD u d P m then fp u d P vs acc
    else none
def g6 (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def gV (u:Bool) (k:Nat) (rest:F Nat) (a b z:Nat) (ka kb:Bool) (c:fB):Bool :=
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
    ∀ (l:F Nat) (acc s0:Nat),fp u d P l acc=some s0→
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
theorem k5 {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:F Nat) :
    hV d l≤ga (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ff];exact Nat.add_le_add (jS dom v) ih
theorem gJ {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:F (ed Row)) :
    g6 d ka a + ga l≤ga (kept ka (RF f a) l):=by
  cases ka
  · simp only [g6,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (jS dom a) _
theorem jt (f:Row→Row) (rest:F Nat) (a b z:Nat) (ka kb:Bool) :
    ((eR rest a b z ka kb).map e6).map (e5 f) =
      RF f z::kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def k6 (u:Bool) (_R:F Nat) (T:Nat) (c:fB):Prop :=
  ∃ (f:Row→Row) (roots:F Sig) (bank:F (ed Row)),(∀ r,bit (f r) (W c.1)=true)∧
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
def mC (u:Bool) (Z:F SD) (c:Nat × F (Nat × Nat × Nat)):fB :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,jf u (hX s.1 s.2.2.1) c.2)
theorem cG {u R T} {Z:F SD} {C:F (Nat × F (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,SP u R T s)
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
def fF (vs:F Nat) (src dst r:Nat):Nat :=
  if tbF (eQ vs 0 r) src then Nat.lor (eQ vs 0 r) (Nat.pow 2 dst) else eQ vs 0 r
theorem jU (vs:F Nat) (src dst r:Nat) (hv:∀ v ∈ vs,v < 6) (hd:dst < 6) :
    fF vs src dst r < 64:=by
  have hq:eQ vs 0 r < 2 ^ 6:=hS vs 0 r (by decide) hv
  unfold fF
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem gW (vs:F Nat) (src dst r i:Nat) (hi:i≠dst) :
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
theorem gX (vs:F Nat) (src dst r:Nat) (hd:dst ∉ vs) :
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
def gl (u:Bool) (R:F Nat) (T:Nat) (R':F Nat) (G d:Nat) (vs:F Nat)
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
def eT (l:F Nat) (v:Nat):Nat:=l.foldl (fun v i=>fi i v) v
theorem gL:∀ (l:F Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (eT l a)=W (eT l b)→W a=W b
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
def j0 (T:Nat) (l:F Nat):Bool:=l.all (fun i=>Nat.blt i 5)&&Nat.beq (eT l T) T
theorem ji {u T k} (l:F Nat) (hT:j0 T l=true) (s:F Nat)
    (h:e7 u (W T) k ((s.map (eT l)).map W).toFinset):e7 u (W T) k (s.map W).toFinset:=by
  simp only [j0,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:F Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:F Nat)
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
def jV (_:F Nat) (_:KwM):Bool:=false
theorem jW {T k:Nat} {l:F Nat} (_nd:(l.map W).Nodup) (_size:l.length=k + 1) (_lt:∀ x ∈ l,x < 2 ^ 64) (q:KwD)
    (hT:k7 T q=true) (_h:jV l (mK q)=true):e7 false (W T) k (l.map W).toFinset:=by
  cases hT
def oL:F Nat→Nat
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
def eO (blkM pow2N:Nat) (w:Nat):F Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then blkM else 0) (Nat.mul (eO blkM pow2N w ms) pow2N)
theorem j1 (N w:Nat):∀ P:F Nat,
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
theorem j2 (N w:Nat):∀ (P:F Nat) i j (hi:i < P.length) (_hj:j < N),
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
def ef (w:Nat):F Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then 1 else 0) (Nat.mul (ef w ms) 2)
theorem ft (w:Nat):∀ Q:F Nat,ef w (Q.map (Nat.pow 2)) < 2 ^ Q.length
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
theorem g9 (w:Nat):∀ (Q:F Nat) j (hj:j < Q.length),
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
theorem gn {T k:Nat} {uB:Bool} {P Q l:F Nat} {mask:Nat}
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
def go:Nat→F α→F α→F (F α)
  | _,acc,[]=>bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x::xs=>acc.reverse::go 15 [x] xs
  | n + 1,acc,x::xs=>go n (x::acc) xs
def t16 (l:F α):F (F α):=go 16 [] l
theorem jF {l:F α} : ∀ {k:Nat} {acc:F α} {b:F α} {x : α},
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
theorem jG {l b:F α} {x : α} (hb:b ∈ t16 l) (hx:x ∈ b):x ∈ l:=by
  rcases jF hb hx with h | h
  · cases h
  · exact h
def fR (cs:F (F α)) (i:Nat):Option α :=
  match nth cs (Nat.div i 16) with
  | some blk=>nth blk (Nat.mod i 16)
  | none=>none
theorem g2 {l:F α} {i:Nat} {x : α} (h:fR (t16 l) i=some x):x ∈ l:=by
  unfold fR at h
  cases hb:nth (t16 l) (Nat.div i 16) with
  | none=>rw [hb] at h;cases h
  | some blk=>rw [hb] at h;exact jG (gd hb) (gd h)
abbrev Tb:=F fB × F KwD × F (F Nat) × F Nat × F Nat
def Tb.cuts (t:Tb):F fB:=t.1
def Tb.kws (t:Tb):F KwD:=t.2.1
def Tb.perms (t:Tb):F (F Nat):=t.2.2.1
def Tb.mts (t:Tb):F Nat:=t.2.2.2.1
def Tb.xts (t:Tb):F Nat:=t.2.2.2.2
def gZ (u:Bool) (k n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (rest:F Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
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
def en:F (Nat × Nat × Nat × Nat)→F Nat
  | []=>[0]
  | (_,_,_,kw)::ws=>match en ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def fS (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (prefWs bsWs:F Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:F Nat):Option (F Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h::hs'=>if gZ u k n0 n1 nl cuts kwms perms nx (prefWs++bsWs) a b z ka kb h then some hs' else none
    | []=>none
def eo (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:F Nat):Option (F Nat) :=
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
def eV (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s:F Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:F Nat):Option (F Nat) :=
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
def jj (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s:F Nat) (a ua va kaM:Nat) (prefWs:F Nat) :
    F (Nat × Nat × Nat × Nat)→F Nat→F Nat→Nat→F Nat→Option (F Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM)::bs,_::bsWs,_::sfs,prefK,hs =>
    let sfAfter:=match sfs with | x::_=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs'=>jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b::prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def jH (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s:F Nat) (prefWs:F Nat) :
    F (Nat × Nat × Nat × Nat)→F Nat→F Nat→Nat→F Nat→Option (F Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM)::as,_::asWs,_::sfs,prefK,hs =>
    match jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs'=>jH u allM k rlen n0 n1 nl cuts kwms perms nx s (a::prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def kt (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:F Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=eO blkM pow2N w PM
  let vw:=Nat.mul (ef w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def k8 (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:F Nat)
    (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s hs:F Nat):Option (F Nat) :=
  if !(asc s && !(f1 T s)) then none
  else
    let winfo:=s.map (kt u blkM pow2N repM allM PM QM)
    jH u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (en winfo) 0 hs
def fw (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:F Nat)
    (cuts:F (F fB)) (kwms:F (F KwM)) (perms:F (F Nat)) (nx:F (F (F Nat))) :
    F (F Nat)→F Nat→Bool
  | [],_=>true
  | s::ss,hs =>
    match k8 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs'=>fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TP (u:Bool) (R:F Nat) (T:Nat) (t:Tb):Prop :=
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
            have hgen:∀ kr:F Nat,(kr.map W).Nodup→((kr.map (eT l)).map W).Nodup:=by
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
def fT (u:Bool) (P Q:F Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.2 < 2 ^ (P.length * Q.length)∧
  x.1 < 2 ^ 64∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i]∧
    x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j]))∧
    x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def e9 (u:Bool) (P Q:F Nat) (mask:Nat) (l:F Nat):Prop :=
  mask < 2 ^ (P.length * Q.length)∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j)=false→
    if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem gq (u:Bool) (P Q:F Nat):e9 u P Q 0 [] :=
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
theorem k9 (u:Bool) (P Q:F Nat) {w:Nat} (hw:w < 2 ^ 64) :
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
theorem gM (u:Bool) (P Q:F Nat):∀ (ws:F (Nat × Nat × Nat × Nat)),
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
theorem gr {u:Bool} {P Q:F Nat} {z kz:Nat}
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
theorem h6 {u:Bool} {P Q:F Nat} {z uz vz:Nat}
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
theorem eF (rest:F Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest++z::kept ja a (kept jb b [])).map W).toFinset=(eR rest a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem fU {u:Bool} {R:F Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:F (F Nat)} {s:F Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':F Nat} {extra:F Nat}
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
theorem h7 {u:Bool} {R:F Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:F (F Nat)} {s:F Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':F Nat}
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
theorem j3 {u:Bool} {R:F Nat} {T:Nat} {t:Tb} {k:Nat}
    {next:F (F Nat)} {s:F Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:F Nat}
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
theorem ju {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:F (F fB)} {kwms:F (F KwM)}
    {perms:F (F Nat)} {nx:F (F (F Nat))} {s:F Nat} {P Q:F Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:F (Nat × Nat × Nat × Nat)) (wsWs prefWs:F Nat) (prefK:Nat) (hs hs_out:F Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ w ∈ ws,∃ (pW bW:F Nat) (kRest:Nat) (hs' hs_r:F Nat),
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
        have:∀ l:F (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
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
theorem kc {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:F (F fB)} {kwms:F (F KwM)}
    {perms:F (F Nat)} {nx:F (F (F Nat))} {s:F Nat} {P Q:F Nat} :
    ∀ (ws:F (Nat × Nat × Nat × Nat)) (wsWs prefWs:F Nat) (prefK:Nat) (hs hs_out:F Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jH u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1→
      (∃ (pW bW:F Nat) (kRest:Nat) (hs' hs_r:F Nat),
        (x.1::y.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
        e9 u P Q kRest (pW++bW)∧
        eV u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r)∨
      (∃ (pW bW:F Nat) (kRest:Nat) (hs' hs_r:F Nat),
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
        have:∀ l:F (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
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
    ∀ (Ws:F (F Nat)) (hs:F Nat),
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
def jX (t:Tb) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:F Nat):Bool :=
  Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length&&Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ew t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2))&&(QM == t.xts.map (Nat.pow 2))
def DC (u:Bool) (R:F Nat) (T:Nat) (E:F (Nat × Nat × Nat)) (t:Tb)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:F Nat) (cuts:F (F fB)) (kwms:F (F KwM)):Prop :=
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
    (hs:F Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LN u T k next) (hnl:nl=next.length) (hnx:nx=t16 next)
    (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
    LN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact fV hB ht hI Wpart hs h
def jl (cs:F (F Nat)) (i:Nat):Nat :=
  match fR cs i with | some v=>v | none=>0
def kp:Nat→Nat→F Nat→F Nat
  | 0,_,a=>a
  | k + 1,w,a=>kp k (Nat.div w 16) (Nat.mod w 16::a)
def uWs (lk:Nat):F Nat→F Nat
  | []=>[]
  | [w]=>kp lk w []
  | w::ws=>kp 128 w (uWs lk ws)
def h8 (v:Nat):Nat→F Nat→F Nat
  | 0,acc=>acc
  | n + 1,acc=>h8 v n (v::acc)
def fW (pal:F (F Nat)) (prev:Nat):Nat→F Nat→F Nat→F Nat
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
def dH (pal:F (F Nat)) (tokens lk:Nat) (ws:F Nat):F Nat :=
  fW pal 0 tokens (uWs lk ws) []
def fO (T:Nat) (x:Fin 6→Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def h9 (T:Nat):Nat:=if T.testBit 0 then T^^^full else T
def ec:F Sig:=ex [0,1,2,3,4,5]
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
theorem jJ (g:Gate) (hg:g.op=GateOp.and∨g.op=GateOp.or) (a b:F Bool)
    (hle:∀ i,a.getD i false=true→b.getD i false=true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false)=true→
    g.op.eval (g.inputs.map fun i=>b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem eG (gs:F Gate) (hgs:∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or)
    (a b:F Bool) (hlen:a.length=b.length) (hle:∀ i,a.getD i false=true→b.getD i false=true) :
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
lemma f5 (gs:F Gate)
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
lemma gc (gs:F Gate) (h:gs.countP el=1) :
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
lemma fx (gs:F Gate) (a:F Bool) :
    (gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length=a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
lemma fj (p q:Nat) (hle:p&&&q=p) :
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
lemma gx {wa wb:F Bool} {va vb:Bool} (hlen:wa.length=wb.length)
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
lemma fd (g:Gate) (hg:g.op=GateOp.not) {wa wb:F Bool}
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
lemma fq (gs:F Gate) :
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
      let stepW:=fun (w:F Bool) (q:Gate)=>w++[q.op.eval (q.inputs.map fun j=>w.getD j false)]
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
theorem zN {P:SD→Prop}:∀ s∈([] : F SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:F SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)
def uCO:Nat→Nat→F (Nat×Nat×Nat)
| 0,_=>[]
| k+1,v=>(v&&&3,(v>>>2)&&&15,(v>>>6)&&&15)::uCO k (v>>>10)
def uC (l:F Nat):F (Nat×F (Nat×Nat×Nat)):=l.map fun v=>(v&&&63,uCO ((v>>>6)&&&7) (v>>>9))
def K0:=t16 (([]:F KwD).map mK)
def R3:=[0,1,2]
def R4:=[0,1,2,3]
def R5:=[0,1,2,3,4]
def R6:=[0,1,2,3,4,5]
def mDGo (W:F (F Nat)) (p c:F Nat) (a:F (F Nat)):F Nat→F (F Nat)
| []=>a.reverse
| x::r=>if Nat.blt x 16 then let s:=c.reverse++(if Nat.beq x 0 then [] else p.drop (x-1));mDGo W s [] (s::a) r else mDGo W p (jl W (x-16)::c) a r
def mD (W P:F (F Nat)) (t k:Nat) (ws:F Nat):F (F Nat):=mDGo W [] [] [] (dH P t k ws)
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:F SD} {C:F (Nat×F (Nat×Nat×Nat))} {mts xts:F Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:F Nat) (C16:F (F fB)) (h1:C16=t16 t.cuts:=by rfl) (h2:K0=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K0:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:F (F Nat)) (nl:Nat) (nx:F (F (F Nat))) (hs:F Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by decide +kernel) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def WD:=[[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffffffff00000000,0xffff0000ffff0000,0xcccccccc00000000,0xcccc0000cccc,0xffffff00ffffff00,0xf000f000f000f0,0xfffffffff0f0f0f0,876173328588,0xf0f0f0f00000000,0xff00ffccff00ffcc,0xcc00cc00cc00cc,0xa0a0a0a0aaaaaaaa],[0x22222222aaaaaaaa,0x3333333300000000,0xfff0fff0fff0fff0,0x8888888888888888,0xfcfcfcfcfcfcfcfc,3435973836,0xf0f00000f0f0000,0xaa00aa00aa00aa,0x2222222222222222,0xff000000ff000000,0x3333000033330000,0xff0fff0ff000f000,0xffccffccffccffcc,0xc0c0c0c0c0c0c0c,0xffaaffaaffaaffaa,0xff000000ff00],[0xaaaaaa22aaaaaa22,0xf0f0f0f000000000,0xfcfcfcfcf0f0f0f0,0xcccccc00cccccc00,4042322160,0x4444444444444444,0xaaaa0000aaaa0000,0xeeeeeeeeeeeeeeee,0xaa00aa00aa00aa00,0xf0f0f0f0f000f000,0xccccccccc0c0c0c0,0xffffffffff00ff00,0xf0f0f0f0f000f00,0xc0c0c0c0c0c0c0c0,0x30303030f0f0f0f0,0x5500550055005500],[0xffccffccff00ff00,0xff0fff0fff00ff00,0xffff333300000000,0xff000000ff0000,0xaaaa0000aaaa,0x33333333f0f0f0f0,0xffffffff0000cccc,0xf000fc00f000fc,0xff00ff00000000,0xcfcfcccccfcfcccc,0xfcfc0000fcfc0000,0xffffaaaaffffaaaa,0x5555000055550000,0xf030f030f030f030,0xf3f3f3f300000000,0xff00ff00f000f0],[0xf0f0f000f0f0f00,0xcfcfcfcf00000000,0xffffffffcccccccc,0x7070707070707070,0xffcc0000ffcc,0xf0f0fcfcf0f0fcfc,0x303000003030000,0xf0fcf0fcf0fcf0fc,0xff33ff3300000000,0xcccc0000cccc0000,0xfc00fc00fc00fc,0xf0f0f000f0f0f0,0xf0f03030f0f03030,0xffffccccffffcccc,0xfffff3f3f0f0f0f0,0x3300330033003300],[0x3333333330303030,0x20202020aaaaaaaa,0xcccccccccc00cc00,0xffffffff0c0c0c0c,0xff55ff00ff55ff00,0xaa88aa88aa88aa88,0x5544554455445544,0xf0f0f0fcf0f0f0fc,0xffffff3300000000,0xc0c0c0c0cccccccc,0xffffff0000000000,0xf050f050f050f050,0xf000f0c0f000f0c0,0xf0f0f000f0f0f000,0xcccccccc000000cc,0x3f3f3f3f00000000],[0xa0a0a0a0a0a0a0a0,0x3030303030303030,0xcc00cc00000000,0xffffffff00cc00cc,0xc0c0c0ccccccccc,0xaa00ff00aa00ff00,0xff00cc00ff00cc,0xff0cff0cff0cff0c,0xc000c000c000c,0xffffffff000000cc,0xcccccccc0c0c0c0c,0x8888aaaa8888aaaa,0xcc00cc00cc00cc00,0xaaffaa00aaffaa,0xff0fff0f00000000,0xbbbbaaaabbbbaaaa],[0xf0c0f0c0f000f000,0xffffffff00f000f0,0xc0c00000c0c,0xfff0fff0ff00ff00,0xc0c0c0c00000000,0xffff3333ffff0000,0xffaa0000ffaa0000,0xdd88dd88dd88dd88,0xfcfc0000fcfc,0xaaa0a2a0aaa0a2a,0xa000a0aaaaaaaa,0xccccccccf0f0f0f0,0xf000f0c0f000f0c,0xffff0000cccc,0xa000a000aa00aa,4294967040],[0x3333330033333300,0xffffffccffffffcc,0xfff3fff3f0f0f0f0,0xaa22aa22aaaaaaaa,0xffffffffffffff00,0x5050505050505050,0xf0f05050f0f05050,0x333333ff000000cc,52428,0xf0f0f0f00000c0c,0xffc0ffc0ff00ff00,0xff00000000,0xfafafafafafafafa,0xee00ee00ee00ee,0x3333222233332222,0xddccddccddccddcc],[0xffaa0000ffaa,0xffccff00ffccff00,0xa000a00aaa0aaa,0xfffffffff0f03030,0xffffffffc0c0c0c0,0x20202020a0a0a0a,0xffff3333f0f03030,0x333333ff00000000,0xc0c0c0c0ccc0ccc,0xf3f3f3f3f0f0f0f0,0xf0f0f0f0fcfcfcfc,0x3322332233223322,0x3030f0f03030f0f0,0xffffaa00ffffaa00,0xfffffff3f0f0f0f0,0xffffff33f0f0f030],[0xffc0ffc0ffc0ffc0,0xccfcccfc00f000f0,0x20202020a0a0a0a0,0xfcfcfcfc00000000,0xc0c0c0c000000000,0x5050f0f05050f0f0,0x22aa22aa22aa22aa,0xff88ff88ff88ff88,0x50f050f050f050f0,0xfffffff0f0f0f0f0,0xf0fcfcf0000cccc,0x3333333333003300,0xa0a0a0a0a0a0a0a,0xff550000ff550000,0xff00cc00ff00cc00,0xffaaff00ffaaff00],[0xa2a0a2a0aaa0aaa,0xf0f0f030f0f0f030,0xffffffffa0a0a0a0,0xffcfffcfff00ff00,9570298100361898,0xc000c000c000c0,0xfc00fc00f000f0,0xff00ff00fff0fff0,0xf0f0fcfc0000cccc,9570295248191658,0xcfcfcfcfcccccccc,0xffccffcc00000000,0xcc0ccc0ccc0ccc0c,0xf0fff0fff0f0f0f0,0xf000f000f0f0f0f0,0xaaaa8888aaaa8888],[0xaaaaaa00aaaaaa00,0x5454545454545454,0x303ff000303ff00,0x8b8b88888b8b8888,0xffaaaaaaffaaaaaa,0xff005500ff005500,0xff33ff00ff33ff00,0xffccccccffcccccc,0xfff0fff00f000f00,0xf0c0f0c0f000f00,0xfcfcfcf0fcfcfcf0,0xff00ff000000cc,0xa2a2a2a2aaaaaaaa,0xff33ff33ff00ff00,0xff00ff00cc00cc,0xc0c0f0f0c0c0f0f0],[0xf0f00000f0f00000,0xffcc0000ffcc0000,0x5555550055555500,0xff44ff44ff44ff44,0xff330000ff330000,0xffcc00ccffcc00cc,0xff00ffaaff00ffaa,0xaaaaaa00aaaaaa,0xfffffffff030f030,0xa0a02020aaaaaaaa,0xfffffffff0f0f000,0xffffff33ffffff00,0xf0003000f00030,0xf0fcfcf00000000,0x2a2a2a2aaaaaaaaa,0xfffff0f0fffff000],[0xf3f3f3f3f300f300,0xfff3fff300000000,0xffffffff30303030,0xffffffffcccccc00,0xfffffff0fffffff0,0xf0f00000f0f0,0xffff00aaffff00aa,0xf000f000f000f000,0x55ff550055ff5500,0xee44ee44ee44ee44,0x88aa88aa88aa88aa,0x88cc88cc88cc88cc,0xfff0fff00f000f0,0xffffffcc00000000,0x30003000f000f0,0xcccccccc00c000c0],[0xffffff33ff00ff00,4278255564,0xc0c0000cccc,0x3333ffff0000cccc,0xff000000cc,4244438268,0xf0f0f0f0f0fcf0fc,0xc0c0c0c0c000c00,202116108,13369548,0xcc00cc00cccccccc,0xf0faf0faf0faf0fa,0xf3f3f0f0f3f3f0f0,0xaa00aaaaaa00aaaa,0xf0c0f0c0f0c0f0c,0xff222222ff222222],[0xaaffaaaaaaffaaaa,0xff22ff22ff22ff22,0xccccffccccccffcc,0xcc88cc88cc88cc88,0xddddccccddddcccc,0xbbaabbaabbaabbaa,0x5555444455554444,0xa0a0a020aaaaaa22,0xf0f030300000000,0xf000fc000000cc,0xf0f0fcf000000cc,0xfcf0fcf00cc00cc,0xc000c000cc00cc,0xf0f0fcfcf000fccc,0xff00ffffff00ffcc,0xf0f0f00ffffff00],[0xf0f0fff00000000,0xfffffff000000000,0xffffffff000c000c,0xfffff3f3ffff0000,0xff00ffcc00000000,0xf0f0f0f000c000c,0xcccc00000000,0xfcfcfcfcfcf0fcf0,0xf0f0f0fcccccccc,0xf0f0f0f0f0f0f00,0xff00ff00ffccffcc,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0xcccceeeecccceeee,0xff00aa00ff00aa,0x7777222277772222],[0xaaaaffaaaaaaffaa,0xf0f0c0c0f0f0c0c,0x55ff000055ff0000,0xff0fff00ff0fff00,0xcc00ff00cc00ff00,0xeeaaeeaaeeaaeeaa,0xcceecceecceeccee,0x3300ff003300ff00,0xffa0ffa0ffa0ffa0,0xff00aaaaff00aaaa,889058230476,0xa020a020aaaaaaaa,0xcf00cf00cc00cc,0xfcf0fcf00000000,0xaa0022aaaaaaaa,0xff33ff33f030f030],[0xfffff3f300000000,0xfff0ff30fff0ff30,0xaaaa2222aaaaaaaa,0xff003300000000,0x33333333ff00ff00,0x3c3c3c3cf0f0f0f0,0x3f3f3f3ff0f0f0f0,0xcccccc00ffffff00,0xfcfcfcfcfc00fc00,0xff0cff0cff00ff00,0xf0fc0000f0fc,0xf0f0f0f0f030f030,0x33f333f300000000,0xf0f0f0f00000c0c0,0xfcfcfcfcfcccfccc,0xfffff0f0ffff0000],[0xf0f0f0f030303030,0xf000f00000000,0xf000f000000000,0x7700770077007700,0x4c4c4c4c4c4c4c4c,0xfafaf0f0fafaf0f0,0xdddd0000dddd0000,0xfa00fa00fa00fa,0xff888888ff888888,0xdddddd00dddddd00,0xfcfcfc00fcfcfc00,0xff444444ff444444,0xeeeeaaaaeeeeaaaa,0x7777000077770000,0xf0f0a0a0f0f0a0a,0xbbbbbb00bbbbbb00],[0xeecceecceecceecc,0x2222aaaa2222aaaa,0xaaaa2222aaaa2222,0x8888cccc8888cccc,0xcccccc00cccccc,0xcccc8888cccc8888,0xaaaa00aaaaaa00aa,0xccc0ccc0ccc0ccc0,0xffff8888ffff8888,0xeeee0000eeee,0x7744774477447744,0xffffcc00ffffcc00,0xc000c00ccc0ccc,0xf0f0f0300000000,0xfffffffff0f0f0fc,0xfffffffff0f0f030],[0xfcf000000cc,0xffffffff00f00030,0xfffffffff000f0c0,0xff00ffcfff00ffcc,9007336704835754,0xf0f0f0f0000000c,0xcccccccccccc0000,0xfffffffff0f0fcfc,0xff30ff30fff0fff0,0xc0c00000cccc,0xc0c00000ccc,0xcfcf0000cccc,0x8080808088888888,0x2020202022222222,0xffff3333ffff3030,0x22222222aaaaaa22],[0xfcfcfcf0cccccc00,0xec00ec00ee00ee,4294967244,0xff00ffffff00ff00,0xcfcfcfcfc0c0c0c0,0xfc000000fc,0xf3f3f3f30c0c0c0c,0xff3fff3f00000000,0xfff0fffcfff0fffc,0xff00ff0cff00ff0c,0xffffffff00000c0c,0xffffffffff00ffcc,0xc0c0f0f0f0f0,0xfffcfffcfff0fff0,0xf0fcf0fcf0f0f0f0,0xffccffccffc0ffc0],[0xc0c0c0c0c0ccc0cc,0xccccccc0ccccccc0,0xf000f000fc00fc,4294967280,0xcccccccccccccc00,0xf0f0f0f0c0c0c0c,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee00,0xecececececececec,0xeeee0000eeee0000,0xb0b0b0b0b0b0b0b0,0xa8a8a8a8a8a8a8a8,0xf000f000f000f00,0xff30ff30ff30ff30,0x8f8f88888f8f8888,0x8888ff888888ff88],[0x7722772277227722,0xdddd8888dddd8888,0x33cc33cc33cc33cc,0x7777770077777700,0xbb33aa00bb33aa00,0xff55cc44ff55cc44,0xf000ff00f000ff00,0x5500ff005500ff00,0xbbaa3300bbaa3300,0xffccaa88ffccaa88,0xffcc5544ffcc5544,0xaaeeaaeeaaeeaaee,0xaa22aa22aa22aa22,0xeeeecccceeeecccc,0xffff00ccffff00cc,0xaaaaeeeeaaaaeeee],[0xccffccccccffcccc,0x55aa55aa55aa55aa,0x3333cccc3333cccc,0xffff3300ffff3300,0xa0a0a0ecaaaaaaee,0xffffff33ffffff30,0xc0c0c0cc000000cc,0xff33ffff000000cc,0xf0f0f0fc000000cc,0x33003300ff00ffcc,0xf000f0cff00ffcc,0xf0f0f0f0f000f0c0,0xf0f0f0f0f000f0c,0x22222222a0a0a0a0,0xff33ff33f0f0f0f0,0xaaaa2222aaaa2a2a],[0xcc4ccc4ccc44cc44,0xffd0ffd0ff50ff50,0xff00ff0cff00ffcc,0xff33ff33ff30ff30,0xcff0cff0c0c0c0c,0xf0c0f0c0f0c0f0c0,4291624908,0xfffcfffcf0f0f0f0,0xffffff33ffff0000,0xccfcccfc00000000,0xff00ff00ff00ffcc,0xf030f030f0f0f0f0,0x33303330fff0fff0,0xcccc0000c0c0,0xccccccccccc0ccc0,0xf2f2f2f2fafafafa],[0xffffff00cccccc00,0xff00f000ff00f0,0xc0c0c0c0f0f0f0f0,0xff003300ff0000,879609302220,0xcccccc00cccccccc,0xffffffffcc0ccc0c,0xc000c0cccccccc,0xccccccccffffffcc,0xffccffccff0cff0c,0xffff3333ffff3300,0x303030303000300,0xfff3fff3ff00ff00,0xccfcccfcccfcccfc,0xfff0fff000000000,0xfffffffffff0fff0],[0xf8f8f8f8f8f8f8f8,0xe0e0e0e0e0e0e0e0,0x5f005f005f005f00,0xc0c8f0fac0c8f0fa,0xf351f050f351f050,0x55ff00aa55ff00aa,0x3333002233330022,0xbb00aa00bb00aa,0x3333aaaa3333aaaa,0x5f5f00005f5f0000,0xafaf0000afaf0000,0xeeccaa00eeccaa00,0xa0aaaaa0a0aaaaa,0xaaaa0a0aaaaa0a0a,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0],[0xf4f4f4f4f4f4f4f4,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0x44cc44cc44cc44cc,0xfefcaa00fefcaa00,0x45cf44cc45cf44cc,0xfcfca8a8fcfca8a8,0xff54ff54ff54ff54,0xfeaafeaafeaafeaa,0xffff00fcffff00fc,0xff030000ff030000,0xfcfc00fcfcfc00fc,0x2222ff222222ff22,0x4f4f44444f4f4444,0xffaa00aaffaa00aa,0xffccddccffccddcc],[0xdd550000dd550000,0xccffcc00ccffcc,0xfcf00cc0fcf00cc,0x8c8c88888c8c8888,0x2323222223232222,0xffa0ffaaffa0ffaa,0x5505550055055500,0xfaaaffaafaaaffaa,0xdd00dd00dd00dd00,0xfc00fc00fc00fc00,0xbbbb0000bbbb0000,0x4444ff444444ff44,0xffaacc88ffaacc88,0xff003300ff003300,0xffaa3322ffaa3322,0x33bb00aa33bb00aa],[0xddcc5500ddcc5500,0x7733550077335500,0x5544ffcc5544ffcc,0xff00aa00ff00aa00,0xff33aa22ff33aa22,0xdd55cc00dd55cc00,0x7755330077553300,0xfefeaaaafefeaaaa,0xfffcff00fffcff00,0x300ff000300ff00,0xafafaaaaafafaaaa,0xa0a0aaaaa0a0aaaa,0x8a8a88888a8a8888,0x4545444445454444,0xcf00cc00cf00cc,0xc0c0ccccc0c0cccc],[0xffeeffeeffeeffee,0xfafa0000fafa,0xffff00f0ffff00f0,0xf0305010f0305010,0x30507000305070,0x70707000707070,0xccaaee00ccaaee,0x3030f0303030f030,0x50f0505050f05050,0x44ee44ee44ee44ee,0xeeeeee00eeeeee,0xeeeeee00eeeeee00,0xcccc00cccccc00cc,0x7030703070307030,0x3030707030307070,0x5070507050705070],[0x7070505070705050,0x7700550077005500,0xa0a0a000a0a0a0,0x50505000505050,0xc0c0c000c0c0c0,0x30303000303030,0xffff4444ffff4444,0xcc44cc44cc44cc44,0xffff5500ffff5500,0x888888aa888888aa,0x30f0f00030f0f0,0xff88ffaaff88ffaa,0xff0fff0ff000f00c,0xf0c0f0ccf000f0cc,0xa0a0a020aaaaaaaa,0xa000a8aaaaaaaa],[0xa00020aaaaaaaa,0x22202220aaa0aaa,0xffcfffcffcccfccc,0xffffff20ffffff22,0xff002000ff0022,0xf0f0f0f0f0faf0fa,0xfffffffff0f00030,0xff3fff3ff030f030,0xffffff3300cc0000,0xcccccc0000000000,0xf0f0fcf00000000,0x80008000880088,0xa020a020aa22aa22,0xffffffff00f000fc,0xff0fff0300000000,0xccccccccc0c00000],[0xf0fcfcf0000c0c0,0xffff3f3ff0f03030,0xfff0f3f00000000,0xff0fffcf00000000,0xfff0fffcff00ffcc,0xffff33ff000000cc,0xf0f0f0f0000cccc,0xff0fff0f0000cc0c,0xffff3333f0f0f0f0,0xffff33f300f000f0,0xececececa0a0a0a0,0xcececece0a0a0a0a,0xcceeccee00aa00aa,0xffc0ffccff00ffcc,0x3333333300f000f0,0x808000008888],[0xa0a02020aaaa2222,9007336704180384,0xff02ff02ff0aff0a,0xf0d0f0d0f050f050,0x22022202aa0aaa0a,0xfcfcfcccf0f0f000,0xff20ff20ff22ff22,0xffff2020ffff2222,0xfc00fc00cc00cc,0xfcfc0000fccc,0xcfcf0000cfcc,0xf3f3f333f0f0f000,0xff003300ff0030,0xffffffccf0f0f0c0,0xffffff00f0f0f0f0,0x30303030f0f0f030],[0xfaf0faf00aa00aa,0xec000000ee,0xecececec00000000,0xffffffff22222222,0xff4cff4cff44ff44,0xa800a8aaaaaaaa,0xff00ff00ff0cff0c,0xf030f030f000f00,0xaa20aa20aaaaaaaa,168430090,0xf0f0fffcf0f0fffc,0xf0f00030f0f00030,0xffffffff0000ffcc,0x300030f0f0f0f0,0xffffffff00c000c0,0xff33ff3300cc00cc],[0xf0fcf0fc00cc00cc,0xc000c00cc00cc,0xf000fc00f000fc00,0xfcfcfcfcf0f03030,0xcccccccc00cc0000,0xf0f0fcfcf0f0f0f0,0xff00ffccff00ff00,0xf0f0f0f0f0f0fcfc,0xccccc0c0c0c0c0c0,0xffccffccff00ffcc,0xfff03330fff03330,0xf0ccfc00f0ccfc,0xccccf0f0fcfc,0xffff3333ff003300,0xffccff0000cccc,0xcccccccc000c000c],[0xcccccccccc0ccc0c,0xdfdfdfdf00000000,0xd0d0d0d050505050,0xff22ff22ffaaffaa,0xcfcfcfcfcfcccfcc,0xfffffff0ffffff00,0xf0f0f0f0cccccccc,0xff0fff0fff0cff0c,0xf300f300f000f0,0xc0c0ccc0c0c0ccc,0xc0c0c0ccc0c0c0cc,3439119612,0xf0f0f0c0f0f0f0c,0xffffffff33333300,0xccccccff00000000,0xffffffff0f0f0f00],[0xff0fff0fff0fff00,0xf0f0f0fff0f0f0f0,0xcccccc00fcfcfcf0,0xececececeeeeeeee,0x4c4c4c4c44444444,0xfcfcfcf000000000,0xf0f0f0f0fffffff0,0xf3f3f3f3f3f0f3f0,3233857728,0xff3fff3fff00ff00,0x3f3f3f3f30303030,0xc0c0c0cfcfcfcfc,0xfcfcfcfc0c0c0c0c,0xfc00fc00000000,0xff03ff0300000000,0xff00fffcff00fffc],[0xfffcfffcff00ff00,0xf300f300000000,0xff00ff000c000c,0xcf00cf00000000,0xff00ff00300030,0xffccffccf0c0f0c0,0xffff000000cc,0xcc00cc00c000c0,4293984240,15728880,0xccccccccfcfcfcfc,2290649224,0xaaa0aaa0aaaaaaaa,0xccc0ccc0cccccccc,0xfcfcfcfccccccccc,0xccffccffcccccccc],[0x33003300000000,0xccc0ccc0c0c0c0c,0xfa00fa00fa00fa00,0xf300f300f300f300,0xcf00cf00cf00cf00,0xa0a00000a0a00000,0xf0f0a0a0f0f0a0a0,0xa0a0f0f0a0a0f0f0,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xdcdcdcdcdcdcdcdc,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a],[0xf0a0f0a0f0a0f0a,0xf5f0f5f0f5f0f5f0,0xab03aa00ab03aa00,0x54fc00fc54fc00fc,0x2288228822882288,0x1144114411441144,0xaf8faa88af8faa88,0xff300000ff300000,0xfcfcccc0fcfcccc,0xbbbb8888bbbb8888,0x54fc54fc54fc54fc,0x55cc55cc55cc55cc,0xaf0faa00af0faa00,0x33aa33aa33aa33aa,0x3322ffaa3322ffaa,0xcc88ffaacc88ffaa],[0xf0f0fffaf0f0fffa,0x303020203030202,0xff33ff22ff33ff22,0xcfcfcececfcfcece,0xfcfc5454fcfc5454,0xcc44cc00cc44cc00,0x3311330033113300,0xeeccffcceeccffcc,0x44cc00cc44cc00cc,0xfaf0fff0faf0fff0,0xaa88ffccaa88ffcc,0x55dd00cc55dd00cc,0xffa8ffa8ffa8ffa8,0x5700570057005700,0xab00ab00ab00ab00,0xaafeaafeaafeaafe],[0x202aaaa0202aaaa,0xcf0fcc00cf0fcc00,0xfaf8faf8faf8faf8,0xffffaa88ffffaa88,0x5577000055770000,0xffff5544ffff5544,0xaabb0000aabb0000,0xffbbaaaaffbbaaaa,0xf0300000f030000,0x3333ff003333ff00,0xaf00aa00af00aa,0xcf00cc00cf00cc00,0xaa0aaa00aa0aaa00,0xaaa00aa0aaa00aa,0xcfcfcfcccfcfcfcc,0x1111000011110000],[0xbb00bb00bb00bb00,0xfaf0faf0faf0faf0,0xaa000000aa000000,0xaaff0000aaff0000,0x33ff000033ff0000,0x3300000033000000,0xccff0000ccff0000,0xc800c800c800c8,0xfa000000fa,0xa000a000a000a0,0xf0a0f0a0f0a0f0a0,0xaaa0aaa0aaa0aaa0,0xfffff0f0fffff0f0,0x103050f0103050f0,0x303070f0303070f0,0x55aa000055aa0000],[94188632823210,0x2030f0f02030f0f0,0x507050f0507050f0,0x3300cc003300cc00,0x3300cc003300cc,0x40f050f040f050f0,0x7000700070007000,0x70007000700070,0x7070000070700000,0x707000007070,0xbb88bb88bb88bb88,0x7777444477774444,0x4444eeee4444eeee,0xeeee4444eeee4444,0x22ee22ee22ee22ee,0xee22ee22ee22ee22],[0x2222eeee2222eeee,0xffee0000ffee,0xff00ee00ff00ee,0x40c040c040c040c0,0x1030103010301030,0x50f0000050f00000,0xcccc8800cccc8800,0x3333220033332200,0xaaccee00aaccee,0xddcc0000ddcc0000,0x7733000077330000,0xeeaacc00eeaacc00,0xaaaaff00aaaaff00,0xc0c04040c0c04040,0x3030101030301010,0xf0005000f00050],[0xccffcc00ccffcc00,0xa020a020a020a020,0x5010501050105010,0xf0300000f030,0x2020a0a02020a0a0,0x1010505010105050,0x3000f0003000f000,0xaa88aa00aa88aa00,0x5544550055445500,0xbb00aa00bb00aa00,0xffffeeeeffffeeee,0xffff2222ffff2222,0xffffffaaffffffaa,0x4444cccc4444cccc,0xcccc4444cccc4444,0xcc00cccccc00cccc],[0xf030f010f030f010,0xccecececccececec,0xcc4c4c4ccc4c4c4c,0xeeee00eeeeee00ee,0xee00cc00ee00cc,0xcc00ee00cc00ee,0x7755000077550000,0xffaaff88ffaaff88,0xbbbbbbaabbbbbbaa,0xffcf0000fccc,0xa2a0a2a0aaa0a2a,0xf3f3f3ff000000cc,0xfffffff3cccccc00,0x202020aaaaaaaaaa,0x33333333f0f0fcfc,0xcccccccc00c000cc],[0x3f003f0cff00ffcc,0x33333333ff00ffcc,0xccccccccc000c0c0,0xcccccccc00c00000,0xff0033ff00ffcc,0xfc00fc00f000fc,0x3000fc00f000fc,0xf0c0fcccf000fccc,0xd2d2d2d25a5a5a5a,0xccccccc0cccccc00,0xfffffff0cccccc00,0xccccccc0ffffff00,0xfcfcfcf0ffffff00,0xffffffff00,0x30003000f00030,0xfaf000000aa],[0xff00a000ff00aa,0xf0c0f0c0f000f0c0,0x3f3f3f3f000c000c,0x3f3f3f3f00000c0c,0xfffff3f3c0c0c0c0,0xffffffc0c0c0c0c0,0xc0c0c0c0ffffffc0,0xffff000000fc,0xffffff03ffff0000,0xfcfcfcfcfcfcfc00,0xff00ff00ff0000,0xfcfcfc00fcfcfcfc,0xa200a2aaaaaaaa,0xfff3fff30c000c00,0xf3f3f3f3ff00ff00,0xf3f3ffff0000cccc],[0xff00f300ff0000,0xfffffff3ffffff00,0xc0c0c00ffffff00,0xff3fff3f0c0c0c0c,0xf3f3f3f30000c0c0,0xffff3f3f0c0c0c0c,0xfffff3f3fffff300,0xfcfcfcfcfc0cfc0c,0xffffff0030303000,0xcfcfcf0000000000,0x30303000ffffff00,0xffffff3030303030,0x30303030ffffff30,0xf0f0fffc0000ffcc,9007339388575904,562958711785994],[0xf03cf03cf03cf03c,0xff3fff3f000c000c,0x33f333f300c000c0,0x333f333f000c000c,0xf030f0fcf030f0fc,0xa020a020a0a0a0a,0xffffff33fffff030,0x30303030f0f0fcfc,0xcc0ccc00cc0ccc00,0xff00ff00f000fc,0xff0fff03ff00ff00,0xcccccccc00000c0c,0xccccc0c0ccccc0c0,0xfffff3f30000c0c0,0x33333f3f00000c0c,0xcccc0000cccccccc],[0xccc0c0c0ccc0c0c,0xcc0000cccccccc,0xffffff330000cc00,0xcccc0c0c0c0c0c0c,0xcccccc00cc00cc00,0xfcfcfcfcf0f0fcfc,0x3030fcfcf0f0fcfc,0x30303030f0f03030,0xccccccccff00ff00,0xfff0fffc0000cccc,0xf0ccfc0000cccc,0xff20ff20ffa0ffa0,0xf200f200fa00fa,0xf020f020f0a0f0a0,0xf020f020f0a0f0a,0xf0f2f0f2f0faf0fa],[0x22202220aaa0aaa0,0x222222220a0a0a0a,0x22222222aa00aa00,0x22a222a2aaaaaaaa,0xccccccccffffff00,0xf0f0fff0c0c0ccc,0xfffffff0ccccccc0,0xffffff00cccccccc,0xf000ff00f000fc,0xf0f0f00cfcfcf00,0xf0f0f000fcfcfccc,0xff0fff03ff0fff00,0xccccccc0fffffff0,0xf333f333f0f0f0f0,0xccfccc00ccfccc00,0xff0fff0ff0f0f0f0],[0xff0fff0cff0fff0c,0xf000ff00f000f0,0xf0f0f0f0ffffff00,0xecec0000eeee,0xffffffa0ffffffaa,687194767530,0xf0f0f0c0ffffffcc,0xfc00f000fc00f0,4244438256,0xf3f3f3f000000000,0xf3f3f33300000000,0xff0fffffff00ff00,0x3333333f00000000,0x3f3f3f3300000000,0xff03ff03ff00ff00,0xffff0303ffff0300],[0xcc33cc33cccccccc,0xf00ff00ff0f0f0f0,0x3f003f00000000,0xff00ff00c000c0,0x3c3c3c3c3c3c3c3c,0x3f3f3f3f3f003f00,0xc0ffc0ffc0c0c0c0,0xffffffff00fc00fc,16515324,0xffffffff0000fcfc,0xffff030300000000,0xff00ff00fffcfffc,0xfc00fc00fcfcfcfc,0xffffffffff0cff0c,0xff0cff0c00000000,0xc000c000c0c0c0c],[0xcfcfcf00cfcfcf00,0xcfcfcfcfcf00cf00,0x30ff30ff30303030,0x33003300ffccffcc,0xf3f0f3f00000000,0xf0f3f0f300000000,0xf0c0f0cffccffcc,0xffccffcc0f0c0f0c,0xf0c0f0c0ffccffcc,0xffff003300000000,0xf0f0f0f0fffcfffc,0xf0fcf0fc00000000,0xc000c0f0f0f0f0,0xcc00ccf0fcf0fc,0xcc00cc000c000c,0xf0f0fcfc00000000],[4042325244,0xf0f0303000000000,4042272816,0xcc0ccc0c00000000,0xf000f000c000c,0xff0fff0fcc0ccc0c,0xf0fff0fff0fcf0fc,0xf0f0fffff0f0fcfc,0xf0f00000f0f03030,0xfff0fff0fffcfffc,0xfff0fff0ff30ff30,0xf000f000f0c0f0c,0xf000f0ccfcccfc,0xfff3fff3fff0fff0,0xf0f03030f0f00000,0xf0f03030f0f0000],[0x33f333f300f000f0,0x333f333f00000000,0xfffc0000fffc,0xfffcfffc00000000,4294770684,0xc000ccccccccc,0xccfc0000ccfc,0xcc0ccc0ccccccccc,0xfcfc0000cccc,0xff0cff0cffccffcc,0xcc00cc00cc0ccc0c,0xcccc0000fcfc,0xffa0ffa0ffaaffaa,0xa0a0a0a000000000,0xffc0ffc0ffccffcc,0xcc0ccc0ccc00cc00],[0x303030f0303030f0,0xf3f3f3f0f3f3f3f0,0xf0f0f0ff00000000,0x3030303030f030f0,0xc0f0c0f0c0c0c0c,0xccff0000cccc,0xffff0033ffff0000,0xfcf0fcf0fcfcfcfc,0xc0ccc0ccc0c0c0c0,0xf0f0f0f0c0c0c0c0,0xfffcfffcfffcfffc]]
def WP:=[[16,19,18,17,0,21,22,20,6,23,5,7,25,24,4,27],[28,30,26,3,31,2,32,29,33,34,35,37,36,38,39,40],[41,42,45,8,47,43,44,48,49,51,52,54,50,53,56,58],[57,55,60,62,61,59,46,63,67,64,68,69,65,72,71,74],[66,76,73,78,79,77,75,80,84,81,86,83,89,90,88,95],[96,85,87,98,93,101,102,97,91,70,92,105,106,82,94,108],[109,104,111,112,113,114,116,107,117,118,110,120,125,103,122,124],[128,130,131,132,123,134,136,119,137,138,140,141,135,142,121,143],[127,144,145,139,148,115,149,100,147,129,126,152,153,155,157,158],[160,162,146,151,165,99,156,166,167,168,150,171,174,175,163,178],[180,181,182,161,185,179,169,170,187,188,189,159,190,172,192,197],[177,198,154,199,201,202,133,203,207,208,209,210,211,183,213,184],[193,216,217,176,196,218,186,219,220,205,206,222,223,224,225,226],[212,228,214,229,215,191,231,173,232,233,234,195,236,237,238,239],[221,243,204,244,245,247,248,249,227,251,252,194,235,253,164,254],[257,258,259,200,260,261,263,240,241,264,265,268,246,269,270,272],[274,275,230,278,250,279,280,281,282,255,284]]
def s0T:=0xe8e8e8e8e8e8e8e8
def s0E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s0C1:=t16 s0t.cuts
def s0P:F (F Nat):=[]
def s0d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 4:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s0C1
 have l3:=lSF2 s0d3 0 [] (dH s0P 0 0 []) c (LN0 true s0T 2)
 exact lSr2 s0B l3
def s1T:=0xe8aae8aae8aae8aa
def s1E:=[(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
theorem s1B:bOK s1T R4 s1E=true:=by decide +kernel
def s1Z:=[(65280,4,[0,1,2],false)]
def s1C:=uC [0]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[1,3,5,7,11,13,14,15],[0,2,4,6,8,9,10,12])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s1d3:=mD WD WP 69 1 [0x1fd1e034f1001b3fd153012401fd1e134fd19601b301fd197240fd198234fd1540b8fd1e201240fd12b234fd12c0b8012fd2c240d9c134012fd2c3401fd2c42,4]
def s1x3:=t16 s1d3
def s1d4:=mD WD WP 45 69 [0xbf0123401d6b3c401b3d2baf28ba012f5baf6e012af4bba0d9b8012c1ac7012af29ba]
def s1x4:=t16 s1d4
def s1d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R4 s1T 6:=by
 have z:∀ s∈s1Z,SP true R4 s1T s:=zS 8 s1B s0B s0L (zN)
 have tp:TP true R4 s1T s1t:=mTP2 z
 have c:=mDC2 s1B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,128,2048,8192,16384,32768] [1,4,16,64,256,512,1024,4096] s1C1
 have l3:=lSF2 s1d3 0 [] (dH s1P 0 0 []) c (LN0 true s1T 2)
 have l4:=lSF2 s1d4 15 s1x3 (dH s1P 22 28 [0x120345607809ab0b10b2b20b30b4]) c l3
 have l5:=lSF2 s1d5 12 s1x4 (dH s1P 16 20 [0x123456780e19ab0b10e9]) c l4
 exact lSr2 s1B l5
def s2T:=0xacacacacacacacac
def s2E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s2C1:=t16 s2t.cuts
def s2P:F (F Nat):=[]
def s2d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 3:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s2C1
 have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
 exact lSr2 s2B l2
def s3T:=0x2e2e2e2e2e2e2e2e
def s3E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s3B:bOK s3T R3 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s3C1:=t16 s3t.cuts
def s3P:F (F Nat):=[]
def s3d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R3 s3T 3:=by
 have tp:TP true R3 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s3T s)
 have c:=mDC2 s3B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s3C1
 have l2:=lSF2 s3d2 0 [] (dH s3P 0 0 []) c (LN0 true s3T 1)
 exact lSr2 s3B l2
def s4T:=0x24e024e024e024e
def s4E:=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s4B:bOK s4T R4 s4E=true:=by decide +kernel
def s4Z:=[(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
def s4C:=uC [0,1]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
def s4C1:=t16 s4t.cuts
def s4P:=[[0,2,1,3]]
def s4d3:=mD WD WP 10 13 [0xf6e0134b60124]
def s4x3:=t16 s4d3
def s4d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R4 s4T 5:=by
 have z:∀ s∈s4Z,SP true R4 s4T s:=zS 0 s4B s3B s3L (zS 0 s4B s3B s3L (zN))
 have tp:TP true R4 s4T s4t:=mTP2 z
 have c:=mDC2 s4B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,64,512] [1,16,32,128,256,1024,2048,4096,8192,16384,32768] s4C1
 have l3:=lSF2 s4d3 0 [] (dH s4P 0 0 []) c (LN0 true s4T 2)
 have l4:=lSF2 s4d4 2 s4x3 (dH s4P 4 4 [291]) c l3
 exact lSr2 s4B l4
def s5T:=0xeac8eac8eac8eac8
def s5E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5B:bOK s5T R4 s5E=true:=by decide +kernel
def s5t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s5C1:=t16 s5t.cuts
def s5P:F (F Nat):=[]
def s5d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R4 s5T 4:=by
 have tp:TP true R4 s5T s5t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s5T s)
 have c:=mDC2 s5B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s5C1
 have l3:=lSF2 s5d3 0 [] (dH s5P 0 0 []) c (LN0 true s5T 2)
 exact lSr2 s5B l3
def s6T:=0x88b088b088b088b0
def s6E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s6B:bOK s6T R4 s6E=true:=by decide +kernel
def s6Z:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
def s6C:=uC [0,1]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
def s6C1:=t16 s6t.cuts
def s6P:=[[2,0,1,3]]
def s6d3:=mD WD WP 9 12 [0xbf1234b101b3]
def s6x3:=t16 s6d3
def s6d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R4 s6T 5:=by
 have z:∀ s∈s6Z,SP true R4 s6T s:=zS 1 s6B s2B s2L (zS 4 s6B s3B s3L (zN))
 have tp:TP true R4 s6T s6t:=mTP2 z
 have c:=mDC2 s6B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,2048,32768] [1,2,4,8,64,256,512,1024,4096,8192,16384] s6C1
 have l3:=lSF2 s6d3 0 [] (dH s6P 0 0 []) c (LN0 true s6T 2)
 have l4:=lSF2 s6d4 2 s6x3 (dH s6P 4 4 [291]) c l3
 exact lSr2 s6B l4
def s7T:=0xeac8f050eac8f050
def s7E:=[(0,4,5),(1,17,19),(2,0,4),(3,5,13),(4,3,19)]
theorem s7B:bOK s7T R5 s7E=true:=by decide +kernel
def s7Z:=[(4027576335,6,[2,0,1,4],false),(3284386755,6,[1,3,4,0],false),(855651072,3,[0,2,4],false),(13369548,3,[4,2,0],false),(4042322160,5,[0,4,3,1],true),(4294901760,4,[0,1,2,3],false),(16711935,5,[1,4,2,0],false),(2863311530,4,[3,4,1,2],false),(858993459,5,[3,0,2,4],false)]
def s7C:=uC [106530944,73440385,2,3,4,5,100416,32838,104000,7,65604,2120,101952,40516,66628,73286,6,40001,38980,71745,8,72769,103496,1,0]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[4,6,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,5,7,8,9,10,11,16,17,18,20,21,24,26,28])
def s7C1:=t16 s7t.cuts
def s7P:=[[2,3,5,9,4,16,20,25,32,7,13,14,31,29,26,34],[35,38,30,33,75,23,27,39,10,11,24,28,37,40,18,36],[41,42,43,44,45,55,61,63,65,66,0,1,46,47,48,50],[52,53,54,56,57,58,59,60,62,67,68,69,70,76,77,78],[79,81,85,8,49,51,64,17,71,72,73,74,80,82,83,6],[15,19,84,22,88,89,90,93,94,97,98,106,107,12,21,86],[87,91,92,95,96,99,100,101,102,103,104,105,108,109,110,111],[112]]
def s7d2:=mD WD WP 8 20 [0xc3d0fd1e34c6d0fd1e44]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 73 30 [0xc3c6d024c3c6d0fd10b4fd1e51fd10b54c30fd1e3b3d01f2cf6f4c3c6d0f2c4c3fd1e6d024c3c6d0fd1554c3c6f66d04c3c6d0fc04c3c6d0f914c60fd1e454fd,0x1e7c6d024f39d0f9134fd1e80fc0b3]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 311 49 [0xf6601354fd1e90f11234c6f28d0b3c60fd1eab3c6f4bd0b3fa9f4bd01ac3d01254c3c60b3f66d301ac6d3d0024dfc6d3b30fd1eb254fd1ecd31b8c6d023db4c6,0x23f3a4c3c6d0234c3d01fd10b54c3f06b8c3c60b301f2cf6fac3d01f2cac3f06b8c3c60b3c3d012fc14c3fd1e60254c3d012f6f4c3f660154c3c6d0024c3d01,0xfd15554c3f66d01ac3d0f112ac3d012f194c3c6d0124c3c6d0254c3c6d024c3d01f92b3fa9c3d01ac30fd12d254dfc3c6024c3fd1e51254c3f06f11b3c3c6f06,0xb3c3f7d1b3c3c60fc0ac3c60f91ac3fd1ed12ac6d00fd15534c6f66d00af660f11354c6f660b3c6d00234c6d0f45b3c6f39d0b3c6d00fc0ac6d00f91ac6fd1e8,0x2adfc60fc0adfc60f91ac602f4c54fd1e7c602af390f913a]
def s7x4:=t16 s7d4
def s7d5_0:=mD WD WP 314 8 [0xf530125401fd19923a01fd156b3c3c40128fd2c501238fd1e9baf28d30128c3f28b8f28d01238f06f28b8f280f11b3c6f280b30fd1ea1b3f4bd0b8f4b0f11b3c,0x6f4b0b3fa9f4b01ac30128d3d0badfd3b8d30f11ac6d30b3d301f92b3fa9d301ad0123db8c60b80123f3a80123f6f8c3d01238c3f06b8c3c60b3c301fd10b8c3,0x1f2c2ac301f2c8c30125fc14c3012f6f54c3d00128c3d0b3dfc30b8c3f06b3c30f11b3c30125f194c3c601254c3c60ac301f92b3fa9c301ad001fd15538f66d,0x1af66012af6601ad00f112b3d00123f194c6d001234c6d002354c6d00234d001f92b3fa9d001af540235401fd2c6b8fd12e0128d00123a0fd12db301f5fb8d,4234154548]
def s7d5_1:=mD WD WP 103 56 [0xdfc60234df01f92b3fd2c7012354012f4c8f060f1123ac6f060b3f1a01b30123f938c602380f11f92b8f7d01b3f39bac60f45b3c6f390b3c60fc0ac60f912b3c,0x60f91ac60f922b3ddc60b3fd1ec01b3fd1edbaf7ebaf460b3fc201b8]
def s7d5:=(s7d5_0++s7d5_1)
def s7x5:=t16 s7d5
def s7d6:=mD WD WP 109 17 [0x1d62354c401b3f28baf4bbad301280123dbac301238c30128d00123a01235f0b4df012354f06ba0123cb80f1123801235f194c6012354c60b301f92b8fa901b,0x301235b24dd012354]
def s7x6:=t16 s7d6
def s7d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7L:Lw true R5 s7T 8:=by
 have z:∀ s∈s7Z,SP true R5 s7T s:=zE 2 3 s7B s1B s1L (zE 1 2 s7B s1B s1L (zS 8 s7B s2B s2L (zS 2 s7B s2B s2L (zS 4 s7B s4B s4L (zS 16 s7B s5B s5L (zS 0 s7B s6B s6L (zS 1 s7B s5B s5L (zS 0 s7B s6B s6L (zN)))))))))
 have tp:TP true R5 s7T s7t:=mTP2 z
 have c:=mDC2 s7B tp 25 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,64,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,8,32,128,256,512,1024,2048,65536,131072,262144,1048576,2097152,16777216,67108864,268435456] s7C1
 have l2:=lSF2 s7d2 0 [] (dH s7P 0 0 []) c (LN0 true s7T 1)
 have l3:=lSF2 s7d3 2 s7x2 (dH s7P 6 10 [514587669427]) c l2
 have l4:=lSF2 s7d4 15 s7x3 (dH s7P 49 87 [0xcf7e1cfb3bbc0b3b20b2b7b7b1b1b2cf8b877d0b3b7b4b58b8d07bb7c4b4b5d08b87c1b6b4b6b5bcbcc11b6]) c l3
 have n4:61=s7d4.length:=by decide +kernel
 have l5_0:=lSF2 s7d5_0 61 s7x4 (dH s7P 254 38 [0x1010101017b34bb2b3bb7c0f144b2b709f0812c0b27b70100b1308b1bdb8b41beb5009bec4991e6918b4b53c11beb6b1b68bc2bc001f141c2f221af081c20bd,0xb0c5c60b00c7b00f150e0b00c8c9d10d2d35300f09c813d40b0f0a3d551c5c9d3d4d6d733cad8d9dadbdccbb1dd0ccf0b3c6d13b1cdce090e3cacd08d8de38b,0xf0cd9011c7d2dff0000d5dadbcccedc3f01f0c0cb7d6f0d4d7f0eb8f0af0ff10c3f0fcab9d8b90f160d9af10da260f02f03f04f0522f0df0ebbb2b4b6d5c2db,0x4dcf164b7cb10133201220247b1b91dd010f23]) c l4 n4
 have l5_1:=lSF2 s7d5_1 61 s7x4 (dH s7P 81 128 [0x2f112b9f06f12b5cc100f1309cdf131b9ce110010110018b92de1e0f021f1762f07021f031a1c31dff04f061aa1f071a1e0f181f00f05f12c17f011010101010]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have l6:=lSF2 s7d6 88 s7x5 (dH s7P 645 32 [0x3010e0131e161ba141e0501071b3121001e041ba1001121bb01301c06161440110341001b222b74e03b18b8b4b5c444011034130bf0315322c134e033b63bcc2,0xf1544c555c61151151bd151515be113b13bd3c73c83be1bd1bec91be1d1d2bdd3bd30e010f0930e2d4bf00400c6f0a020010e34400bfbf0e020d5505030d6d70,0xe2ca500b050505e00e2b0d80d9da0db0dc03c0083b03cbdd3cc3f0b0b00f0c0cdce0dedff00b0f01b0220110b2f0d4e0f0ef0ff10100133b8b6c7f09cbd6dd32,0x23b9f02f03f04f05f11f063e02e032e00261012f12f134241250102f172e0f07021f241206244f25100122c8cc2232e0f192f1af1b2e00110344f26130f27031,0x53f07b43e1d7f0b3232f1cf1d1010f28003010e4110ba0040e01f290200660b5c3c3bc9c900cd9b922f1c0c306006006e0f1e9009f1f22c390201cef022f2a11,0x30201e0f1eba1141010e0131f2b1e14411baba10010061161def03f1961a1e20661021f2c1f2d1af2e1f2ff301e16e0c4aac21d1d4cadf1f04f0522f1af1d1af,0x81f2022a121f21b23f313d2f00f11f1b0101f1ff202410014e124232f32021ba12062410014e0c5d3f01f062f1842e04e050f330030e020060e1f34bf004020,0xe110030f350e240bf0e01500f2150e12]) c l5
 have l7:=lSF2 s7d7 21 s7x6 (dH s7P 44 65 [0x67b36bb44c05b2b7b185b8b4b5c4644ba5c1656b6bc6c2c554bf4c64c745c85c9]) c l6
 exact lSr2 s7B l7
def s8T:=0xaefcaefcaefcaefc
def s8E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s8B:bOK s8T R4 s8E=true:=by decide +kernel
def s8Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s8C:=uC [0,1]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s8C1:=t16 s8t.cuts
def s8P:=[[0,2,3,1]]
def s8d3:=mD WD WP 9 12 [0xdc123402c1b3]
def s8x3:=t16 s8d3
def s8d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R4 s8T 5:=by
 have z:∀ s∈s8Z,SP true R4 s8T s:=zS 0 s8B s3B s3L (zS 0 s8B s2B s2L (zN))
 have tp:TP true R4 s8T s8t:=mTP2 z
 have c:=mDC2 s8B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s8C1
 have l3:=lSF2 s8d3 0 [] (dH s8P 0 0 []) c (LN0 true s8T 2)
 have l4:=lSF2 s8d4 2 s8x3 (dH s8P 4 4 [291]) c l3
 exact lSr2 s8B l4
def s9T:=0x1818181818181818
def s9E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s9B:bOK s9T R3 s9E=true:=by decide +kernel
def s9t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s9C1:=t16 s9t.cuts
def s9P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s9d2:=mD WD WP 52 113 [0xbfd62401fd1ee401fd1ef401fd1f040fd19a140fd19824fd1540b80fd12bb8fd12c0b8f6ef4b141fd1f124fd1f21b8fd19bbaf7fbac7f2904]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 44 68 [0xbf012401d6b3c401b3d2baf28ba012f5b4f6e0124f4bba0d9b8012c14c70124f29ba]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R3 s9T 5:=by
 have tp:TP true R3 s9T s9t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s9T s)
 have c:=mDC2 s9B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s9C1
 have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
 have l3:=lSF2 s9d3 15 s9x2 (dH s9P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s9d4 12 s9x3 (dH s9P 12 13 [38780996754096]) c l3
 exact lSr2 s9B l4
def s10T:=0x7e7e7e7e7e7e7e7e
def s10E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s10B:bOK s10T R3 s10E=true:=by decide +kernel
def s10t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,6],[0,7])
def s10C1:=t16 s10t.cuts
def s10P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s10d2:=mD WD WP 51 113 [0xbfd62401fd1ee401fd1ef401fd1f040fd19a14f281f5b40fd2c8240fd2c9b80fd2cab8fd2cb0b80d9c14fd2cc124fd2cdbafd2cebafd2cfba]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 44 68 [0xbf012401d6b3c401b3d2baf28ba012f5b4f6e0124f4bba0d9b8012c14c70124f29ba]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R3 s10T 5:=by
 have tp:TP true R3 s10T s10t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s10T s)
 have c:=mDC2 s10B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s10C1
 have l2:=lSF2 s10d2 0 [] (dH s10P 0 0 []) c (LN0 true s10T 1)
 have l3:=lSF2 s10d3 15 s10x2 (dH s10P 18 22 [0x345611789a22b0b1b2b3]) c l2
 have l4:=lSF2 s10d4 12 s10x3 (dH s10P 12 13 [57544366727856]) c l3
 exact lSr2 s10B l4
def s11T:=0x1bd81bd81bd81bd8
def s11E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s11B:bOK s11T R4 s11E=true:=by decide +kernel
def s11Z:=[(42405,5,[0,1,3],false),(52275,5,[0,1,2],false),(21845,3,[2,3,1],false),(13107,3,[3,2,0],false),(3855,3,[0,3,1],false),(255,3,[1,2,0],false),(43690,3,[1,3,2],false),(52428,3,[0,2,3],false),(61680,3,[3,0,1],true),(65280,3,[2,1,0],true),(39321,5,[0,2,3],false),(61455,5,[0,1,2],false)]
def s11C:=uC [67136,66624,69185,68673,2,3,0,4,1,5,32832,32833,6,33344,7,33345,8,9,32842,33354,11,65610,66122,10]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,4,6,7,8,9,11,12],[0,1,2,5,10,13,14,15])
def s11C1:=t16 s11t.cuts
def s11P:=[[4,5,7,9,0,2,12,6,8,14,16,17,20,24,25,30],[31,26,27,28,29,23,1,3,10,11,13,15,18,19,21,22],[32,33,34,35,36,37,38,39]]
def s11d4:=mD WD WP 35 63 [0xf28013be401faaf5b34fd1f302af60bafd1f21b8f7fba0f3412be401faa2cb4]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 74 101 [0xbf0123401d6b3f2801b3012f5bad3012a0123db4c301234dcba0d9b8012c1ac7012af29ba0f34b80123cb401faa2340123be4]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R4 s11T 7:=by
 have z:∀ s∈s11Z,SP true R4 s11T s:=zE 0 2 s11B s9B s9L (zE 1 3 s11B s9B s9L (zS 0 s11B s3B s3L (zS 0 s11B s3B s3L (zS 0 s11B s2B s2L (zS 0 s11B s2B s2L (zS 1 s11B s3B s3L (zS 2 s11B s3B s3L (zS 4 s11B s2B s2L (zS 8 s11B s2B s2L (zE 0 1 s11B s10B s10L (zE 2 3 s11B s9B s9L (zN))))))))))))
 have tp:TP true R4 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 24 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,64,128,256,512,2048,4096] [1,2,4,32,1024,8192,16384,32768] s11C1
 have l4:=lSF2 s11d4 0 [] (dH s11P 4 6 [4961724]) c (LN0 true s11T 3)
 have l5:=lSF2 s11d5 8 s11x4 (dH s11P 299 91 [0xe0107420853010e0bd1be0101e06bf009c076a486b05440901440b0030c10744b226c2074e1161944b3a36b030e188501b6074203030e0303e01686596b7764,0xa0e159010077402b1060e0336185143ab133770e0303071701b841e02185312110976469b91212e01189b0546101e091188513b11e020740291152b0b1228812,0x1206011c3551a12551855b439c40606185e1b5b0292a550704b321815b532e032322b2a0646b4b019592323e022]) c l4
 have l6:=lSF2 s11d6 16 s11x5 (dH s11P 24 44 [0xb2b3babab6b777b8b9b4b5c5c6c7c8c9ca88cbccb1b1]) c l5
 exact lSr2 s11B l6
def s12T:=0x1bfa1bfa1bfa1bfa
def s12E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s12B:bOK s12T R4 s12E=true:=by decide +kernel
def s12Z:=[(13107,5,[0,2,3],false)]
def s12C:=uC [0]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
def s12C1:=t16 s12t.cuts
def s12P:=[[0]]
def s12d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R4 s12T 6:=by
 have z:∀ s∈s12Z,SP true R4 s12T s:=zS 0 s12B s10B s10L (zN)
 have tp:TP true R4 s12T s12t:=mTP2 z
 have c:=mDC2 s12B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,256,512,2048,4096] [1,4,1024,8192,16384,32768] s12C1
 have l5:=lSF2 s12d5 0 [] (dH s12P 2 5 [61344]) c (LN0 true s12T 4)
 exact lSr2 s12B l5
def s13T:=0x188018801880188
def s13E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13Z:=[(3855,5,[0,1,3],false)]
def s13C:=uC [0]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
def s13C1:=t16 s13t.cuts
def s13P:=[[0]]
def s13d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 6:=by
 have z:∀ s∈s13Z,SP true R4 s13T s:=zS 0 s13B s9B s9L (zN)
 have tp:TP true R4 s13T s13t:=mTP2 z
 have c:=mDC2 s13B tp 1 8191 3 13 8192 67117057 549755813887 [8,128,256] [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768] s13C1
 have l5:=lSF2 s13d5 0 [] (dH s13P 2 5 [61376]) c (LN0 true s13T 4)
 exact lSr2 s13B l5
def s14T:=0x8b808b808b808b8
def s14E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s14B:bOK s14T R4 s14E=true:=by decide +kernel
def s14Z:=[(43605,5,[0,1,2],false)]
def s14C:=uC [0]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
def s14C1:=t16 s14t.cuts
def s14P:=[[0]]
def s14d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R4 s14T 5:=by
 have z:∀ s∈s14Z,SP true R4 s14T s:=zE 0 3 s14B s9B s9L (zN)
 have tp:TP true R4 s14T s14t:=mTP2 z
 have c:=mDC2 s14B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,16,32,128,2048] [1,2,4,64,256,512,1024,4096,8192,16384,32768] s14C1
 have l4:=lSF2 s14d4 0 [] (dH s14P 2 3 [225]) c (LN0 true s14T 3)
 exact lSr2 s14B l4
def s15T:=0x1a1a1a1a1a1a1a1a
def s15E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s15B:bOK s15T R3 s15E=true:=by decide +kernel
def s15t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s15C1:=t16 s15t.cuts
def s15P:=[[0,1,2,3]]
def s15d1:=mD WD WP 6 14 [0xfd19a4fd1f124]
def s15x1:=t16 s15d1
def s15d2:=mD WD WP 13 21 [0xd624d20b80d9b8f290b8]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R3 s15T 4:=by
 have tp:TP true R3 s15T s15t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s15T s)
 have c:=mDC2 s15B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s15C1
 have l1:=lSF2 s15d1 0 [] (dH s15P 0 0 []) c (LN0 true s15T 0)
 have l2:=lSF2 s15d2 2 s15x1 (dH s15P 2 2 [1]) c l1
 have l3:=lSF2 s15d3 4 s15x2 (dH s15P 4 4 [291]) c l2
 exact lSr2 s15B l3
def s16T:=0xbd80bd80bd80bd8
def s16E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s16B:bOK s16T R4 s16E=true:=by decide +kernel
def s16Z:=[(21845,4,[2,1,3],false),(43690,3,[1,3,2],false),(52428,3,[0,2,3],false),(52275,5,[0,1,2],false),(42405,5,[0,1,3],false),(13107,4,[3,0,2],false),(255,3,[1,2,0],false),(3855,3,[0,3,1],false)]
def s16C:=uC [0,1,69184,2,102304387,68675,33347,4,3,5,6,7,37955,67140]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[3,4,6,7,8,9,11],[0,1,2,5,10,12,13,14,15])
def s16C1:=t16 s16t.cuts
def s16P:=[[0,1,3,10,9,11,8,5,7,14,15,16,17,2,18,19],[20,21,22,23,24,25,26,28,4,6,27,12,13]]
def s16d3:=mD WD WP 8 20 [0xfd157fd19c014b1fc3b8]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 69 118 [0xfd19601234f53ba01faaf5bafd19c01b3fd157012af600b3fd2d001b8012fd2d1af7f12af120ba0123fd19d401faa2cb4b101b3fc3012340123be4]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 59 77 [0x1d6234012f5ba0123db4dc01234012c1af29012a0123cb401faa2340123be4b101234fd19cba]
def s16x5:=t16 s16d5
def s16d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R4 s16T 7:=by
 have z:∀ s∈s16Z,SP true R4 s16T s:=zS 0 s16B s15B s15L (zS 1 s16B s3B s3L (zS 2 s16B s3B s3L (zE 1 3 s16B s9B s9L (zE 0 2 s16B s9B s9L (zS 0 s16B s15B s15L (zS 0 s16B s2B s2L (zS 0 s16B s2B s2L (zN))))))))
 have tp:TP true R4 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,64,128,256,512,2048] [1,2,4,32,1024,4096,8192,16384,32768] s16C1
 have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
 have l4:=lSF2 s16d4 2 s16x3 (dH s16P 18 21 [0x9091b21b2112bd77a7a]) c l3
 have l5:=lSF2 s16d5 15 s16x4 (dH s16P 208 112 [0xe010110e02be819161a110e110110411200b0b131b310110e11016161121b4811b5001012141b6180e0100420201012b7242e244262b8201102e042b9262e04,0x24010124262e1babb522bf7201380301b0542364342ba3353353e0010162725353e05501107226335bcbbc03553011042243bc33b1c13353]) c l4
 have l6:=lSF2 s16d6 11 s16x5 (dH s16P 24 33 [0x9040a080b00b14b34b44b566b6b7b8b9]) c l5
 exact lSr2 s16B l6
def s17T:=0x9898989898989898
def s17E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s17B:bOK s17T R3 s17E=true:=by decide +kernel
def s17t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4,7],[0,1,2,5,6])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,1,2,3]]
def s17d1:=mD WD WP 6 12 [0xfd12c04f7f14]
def s17x1:=t16 s17d1
def s17d2:=mD WD WP 16 23 [0x1f5b4f4b01401c14f29014]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R3 s17T 4:=by
 have tp:TP true R3 s17T s17t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s17T s)
 have c:=mDC2 s17B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s17C1
 have l1:=lSF2 s17d1 0 [] (dH s17P 0 0 []) c (LN0 true s17T 0)
 have l2:=lSF2 s17d2 2 s17x1 (dH s17P 2 2 [1]) c l1
 have l3:=lSF2 s17d3 4 s17x2 (dH s17P 4 4 [291]) c l2
 exact lSr2 s17B l3
def s18T:=0xbcbcbcbcbcbcbcbc
def s18E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s18B:bOK s18T R3 s18E=true:=by decide +kernel
def s18t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,4,5,7],[0,1,6])
def s18C1:=t16 s18t.cuts
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 12 [0xf1014fd15424]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 10 19 [0xbf124d2baf28baf4bba]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R3 s18T 4:=by
 have tp:TP true R3 s18T s18t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s18T s)
 have c:=mDC2 s18B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s18C1
 have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
 have l2:=lSF2 s18d2 2 s18x1 (dH s18P 2 2 [1]) c l1
 have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2
 exact lSr2 s18B l3
def s19T:=0x19b819b819b819b8
def s19E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s19B:bOK s19T R4 s19E=true:=by decide +kernel
def s19Z:=[(39321,5,[0,2,3],false),(3855,4,[0,1,3],false),(50115,5,[0,1,3],false),(13107,3,[2,3,0],false),(65280,4,[2,0,1],true),(255,3,[0,2,1],false),(43605,5,[0,1,2],false),(43690,3,[1,2,3],false),(61680,3,[3,1,0],true),(61455,5,[0,1,2],false)]
def s19C:=uC [0,1,2,3,4,5,32838,33346,7,8,9,65600,33344,6]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,4,5,7,8,11,12],[0,1,2,6,9,10,13,14,15])
def s19C1:=t16 s19t.cuts
def s19P:=[[1,0,4,5,3,2,8,9,14,15,10,16,17,6,7,11],[12,18,13,19,20,21]]
def s19d4:=mD WD WP 18 29 [0xbfd312340d62c1afd12c012af67ba]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 35 50 [0xbf0123401d6b3012f5baf6e012ad3ba012c1a0f3412af140b8]
def s19x5:=t16 s19d5
def s19d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R4 s19T 7:=by
 have z:∀ s∈s19Z,SP true R4 s19T s:=zE 0 1 s19B s10B s10L (zS 0 s19B s17B s17L (zE 1 2 s19B s9B s9L (zS 0 s19B s3B s3L (zS 8 s19B s18B s18L (zS 0 s19B s2B s2L (zE 0 3 s19B s9B s9L (zS 1 s19B s3B s3L (zS 4 s19B s2B s2L (zE 2 3 s19B s9B s9L (zN))))))))))
 have tp:TP true R4 s19T s19t:=mTP2 z
 have c:=mDC2 s19B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,32,128,256,2048,4096] [1,2,4,64,512,1024,8192,16384,32768] s19C1
 have l4:=lSF2 s19d4 0 [] (dH s19P 2 3 [481]) c (LN0 true s19T 3)
 have l5:=lSF2 s19d5 4 s19x4 (dH s19P 145 30 [0x1e1055042431e18b21e59b3067032230060e0161b006322300511560372e073a060070702241140730328b42e0323239b50716160050e1507322341b11440550,0x424244163122037a33004432424232]) c l4
 have l6:=lSF2 s19d6 8 s19x5 (dH s19P 24 31 [0x89110b0b10b622b70b850b922ba020a]) c l5
 exact lSr2 s19B l6
def s20T:=0xbf00bf00bf00bf0
def s20E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s20B:bOK s20T R4 s20E=true:=by decide +kernel
def s20Z:=[(21845,4,[2,1,3],false)]
def s20C:=uC [0]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[4,5,6,7,8,9,11],[0,1,2,3,10,12,13,14,15])
def s20C1:=t16 s20t.cuts
def s20P:=[[0]]
def s20d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R4 s20T 5:=by
 have z:∀ s∈s20Z,SP true R4 s20T s:=zS 0 s20B s15B s15L (zN)
 have tp:TP true R4 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,64,128,256,512,2048] [1,2,4,8,1024,4096,8192,16384,32768] s20C1
 have l4:=lSF2 s20d4 0 [] (dH s20P 2 3 [234]) c (LN0 true s20T 3)
 exact lSr2 s20B l4
def s21T:=0x18bdd88018bdd88
def s21E:=[(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,0,16)]
theorem s21B:bOK s21T R5 s21E=true:=by decide +kernel
def s21Z:=[(3855,3,[1,3,0],false),(4294901760,5,[3,2,1,0],true),(286331153,3,[3,4,2],false),(3233857728,3,[0,3,4],false),(16711680,3,[2,1,0],true),(252645135,7,[0,1,3,4],false),(3284386755,7,[0,1,3,4],false),(2576980377,6,[0,2,3,4],false),(858993459,5,[3,4,0,2],false),(2857740885,6,[0,1,2,4],false),(50529027,3,[4,3,0],false),(4042322160,5,[1,0,3,4],false),(252641280,3,[3,1,0],true),(61680,3,[1,3,0],false),(168430090,3,[1,4,3],false),(983055,3,[0,4,1],false),(4278190335,6,[0,1,2,3],false),(84215045,3,[3,4,1],false),(251662080,3,[4,0,1],true),(4027576335,7,[0,1,2,4],false),(2779096485,7,[1,0,3,4],false),(2863289685,5,[1,2,3,0],false)]
def s21C:=uC [0,7233,2,3,37441,4,148817608901,137986693,106008198,101959,67143301,68714629,67667077,5704,148781957317,69763209,68716165,10,2123,76121734,77170310,102794373,40520,12,149855175365,135858821,34144903,67667078,104009,13,105447557,182104686789,104923781,149891908293,101815945,105448581,68169,134285957,34377,98889,14,15,103499,104958597,68176,17,18,148819250885,8,11,66118,67142,32841,98886,33861,34373,104366213,102982,32851,103494,68190853,16,9,66119,33351,33862,104367237,1,34387,42532997,7,66131,68180,137953925,42534021,66117,66643,99401,105972869,42534533,106497669,42565765,21,136413829,76121221,77169797,42567301,76121733,77170309,100421,100933,134809733,135334021,109644933,110693509,68691,110694021,102981,102469,136941701,6,32837,33349,19,65605,66629,67141,99909,98373,98885,20,99397,67653,69189,68165,68677,101957,101445,103493,104005,5]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[3,7,8,10,11,12,14,15,16,17,19,23,24],[0,1,2,4,5,6,9,13,18,20,21,22,25,26,27,28,29,30,31])
def s21C1:=t16 s21t.cuts
def s21P:=[[0,2,3,5,1,48,40,67,17,46,23,29,4,49,7,22],[12,61,13,62,25,11,28,41,54,18,9,45,10,37,124,125],[32,127,129,50,128,44,126,35,130,139,142,149,70,122,123,134],[121,131,138,141,144,145,151,152,132,133,135,136,137,140,143,146],[147,157,42,148,158,8,218,150,153,155,159,172,194,195,224,154],[19,20,173,175,176,181,183,206,209,237,36,241,38,39,246,156],[160,161,165,174,177,193,197,204,205,219,221,223,225,236,242,243],[244,43,262,75,98,100,164,166,168,171,178,180,182,184,186,187],[191,196,199,201,202,203,207,208,216,222,226,227,233,234,238,240],[245,261,263,264,104,21,162,163,167,169,170,179,185,188,189,190],[192,198,200,213,214,220,228,229,230,232,235,239,250,253,255,260],[266,268,272,275,276,55,64,279,312,380,120,15,210,211,215,217],[231,247,248,249,252,254,265,267,269,271,273,51,59,280,292,296],[302,317,324,332,336,343,101,105,116,212,251,257,258,259,270,53],[57,256,274,277,278,281,282,283,284,285,288,293,298,299,300,301],[303,313,314,315,318,319,325,326,327,328,329,330,334,337,338,339],[345,359,361,369,370,90,438,439,455,97,102]]
def s21d2:=mD WD WP 37 83 [0xfabbff044f80bfd34c9f81b8ddf41f044f0ff41c54dcf81b8f31f07d64c9f07fac4f31f0fc44c3f80b8]
def s21x2:=t16 s21d2
def s21d3:=mD WD WP 182 98 [0xbffd1f4354bfd3f04b24f81d3354c9f0fbfd34fabbfc154f41f043b3f0ff41b8f41c1c5b3ddf41c1b3c6f412c54c21f41b3dddcbff044dcf81354f0fdcbfc54f,0x80bf034f810c5b3c9f810b3f07d6c5db4f31c21d64f07fac354c9c21fac4c9c3f07d64ddc4f04db4f0fc4c5b3f31c4c154f31c4c624f31c2c414c3c4f04b24c9,0xc3f0fc44f80c4034f0f03fd10f4c9d2d3f074d2dcf07c54fab01f044f80d3014c9fd1f5b8f31f0fb8f3101f074c3f80014]
def s21x3:=t16 s21d3
def s21d4_0:=mD WD WP 325 68 [0xc201c5f824fd19e0d6354bfd3f04b3f0fbfd3b3bfd3c15b24c9bfd3c154c9c6bfd324c9c2bfd314fabbf1254fd19fd3b8fd1a00c13a0f41b8bac6f412b8c21f4,0x1b31f412c5add1f412adcbff043af0fdcbfb3dcbfc1c5adddcbfc1ac6dcbf2c54c2dcbf1afd12f0c13540fd1a1b8bf0c1f4cabff2d0c1abf0f043b24ddbf0f04,0x34f810354f0fbf0c534c9f0fbf0a0c13fd15854f94bfc13abffc4b8c6f810b3fd19e01c534f07d63db54c21d6c5db4f311d6254c21fac3a1fac25b24c91fac25,0x4c3f07d63ac9c3c21d64c9f53c20140f07d6c534c90f07d6ac201c5fd1114f41c13db54c4f04b8f0fc4b8c4c1c5b3ddc4c1b3c4c62c5db4c2c41b3f31c41254c,0x3c4f043ac3f0fc4b3c3c4c15b24c9c3c4c154c9c3c4c624c9c3c2c414c31fd159254]
def s21d4_1:=mD WD WP 359 120 [0xc40fd1f6354c40c1f4cac4f2d0c1ac4c13fd1f7ac4c1fd1f83ac40c13fd1f94c40c13fd1fa4c40f043b24ddc40f0434f0fc40c5ac9f0fc40a0c13fd10f54c4c1,0x3f95ac40fd15a3ac4fd130c1b3c40fd1fbb3c6023fd10f4c201b3c2fd1fc0134c9c201fad4d2d3f07354c9c2d2d314d2fab1254d2dcf073ac2d2dc1c54dc12fd,0x15b54fd1fd01c534f810f07354d20f07c534c9d20f07a01fd1f4354d301f04b240fd2d21354c9f0fd3014fab01c154fd1f5013ac9d301f074f600f04354dd01f,0x4db4f0f01c5af3101c154fd13101c5db4f31c6012401f07c5db401f073f3a4f31c20134f31c201c54f31c201db4f31c2014c2013fd1fe401f073f6f4c301f04,0xb24c9c3f0f014c9c301f0740f70f04354dddc01f044f0fdc01c54dc01f07af54023f964f1b12f83540c1f83fd1ffaf6712f4ca01f07b3fd2d3f2d01a]
def s21d4_2:=mD WD WP 147 31 [0xf2d01f0754f1a1f043af1bbaf2e01f043401f043f974f8001f0434f8001a01f07c5b3c2f671fd200afd2d4fd1a22354fd2d5baf1afd2d61b3c2f1a1c534c9c2f,0x1a1ac2f1b1c5ac9c2f1b1afd201c20b3c2013f984fd20201c5340f07fd15c3540f45f07b3f80c60134c2fd2030c5ac2fd204b8c201c5fd205401f073fd2d74c2,0xfd20601c54c201fd207afd2d801c534]
def s21d4:=(s21d4_0++(s21d4_1++s21d4_2))
def s21x4:=t16 s21d4
def s21d5_0:=mD WD WP 349 46 [0xc2013f8254012c5ac9fd15d01234c2bf0d6354bfd3c1ac6bfd32b3c2bfd31abfd3125b24c9bfd31254fd1a001238bf0c13db801f41238dcbf0c1a1f412adcbfc,0x1b3c6dcbf2b3c2dcbf1adcbf12c58dddcbf128fd12f01238bf0c135f0b4f54bf02354fd15ebf01a01fd1a12abf012f4c8bff2d0128f06bf0c138bf0f04af0fbf,0xb3bf0c1c5b3bf0c135b24c9bf0c1354ddbac60fd2d92af0fc6bf0ac2bac6bf02c534c9c6bf028fd19e01354c2bf01c534c9c2bf0180123fd15854fd1a301238,0xf94bfb8f46bf0b3f0cbf01afd19f012abf0fc5b3bffc41b31d6c13db8c21d6b31d62c5add1d62a1fac238c3c21d6b3c31d625b24c9c31d625401d6f0438f1b12,0xaf53c201b3c9f5301280f07d638c201d6c534c9c201d68]
def s21d5_1:=mD WD WP 343 48 [0x1c13fd11154c201b3012c5a01fd208c138c201fd1563401fd15623b24c40c13db541f412b3c41c1b3c4b8c4f112b8c4c6b8c2c41b3c412c5addc412ac3c4c13,0x8c3c4c62b3c3c2c41ac3c4125b24c9c3c41254c4dc0c138c40c135f0b4c4012f4c54c4f2d0128c4f060c138c401f04ac4f7f0c1ac4f7fb3c40fd209b8f12c40b,0x3c40f04b3c40f04af3bc40c1b3f0fc40ac40c1c5b3c40c135b24c9c40c1354ddbac2c40f11ac4c602c534c9c4c6028c2c401c58c9c2c40180123fd10f54c4123,0xf95801fd159238fd1fc01b3c4fd130b8c2013fad8c9012ac90fd20a1234c2d2d31354d2d3125b24c9d2d31254c2d2dc138d2dc12c58ddd2dc128fd1fd0138c2d,0x20f07b3bac2d201c534c9c2d20180123fd15b54d2023f998]
def s21d5_2:=mD WD WP 368 79 [0xfd15f12354f0cd201afd20b012a1fd16023db8fd132012ac2d301ad31c13ad3012f4c8fd2da0138f7fd31c1b3d301f04af0fd301ad301c15b24c9d301c154fd,0x2db01238f1bd3b80fd1a4b8d3f45b8d3012f978c9c6d301240fd2dc1354d301f07b3c2d301fd1338c9c2d3014fab01254012f83dba0fc6c13af600b8f600c138,0x1f043dbaf0f01b301c1c5add01c1af67123afd2dd01238f600f11b3fd161123db8fd2de01238fd131013db8012c5dbf194012f71db540123f3af1940123fd20,0xc54fd162123db8012fd20da0123fd20e80fd2df1238c6012c5db401f073db54c201c53db4c201c5db54c201c5db4c9c2013addc201db54c2013f3adb4c2013f3,0xa4f55c2013db4f31012354f31012c58f31012db8f3101280123fd1fea01fd2e03db80123f6ff194]
def s21d5_3:=mD WD WP 359 97 [0xc2013f6f4c3f5402354c3fd15e01ac301f04ac3f0f01ac301c15b24c9c301c1540123fd1a58c3fd1310138fd20f012ac30fd134128c9c3c60124c301f07354c3,0xc201fd1338c3c201fd1a68c3c201c534c9c3c2018c9c3c20140f70c13540f11f702b3dcfd19b1c1af7fdcb8dc01f04af0fdc01adc01c1c58dddc01c18dc0123f,0x96401fd2102354fd21101b3dcf39b8c6dc012c54dc01f07354c2dc01c5401c13f9a54c201b3fd1a701c138fd212012af1bd0b80fd1a8b8d001f07af540c1a01f,0xd1f6b301c1fd213b3fd12e01c1af1a1235f0b40123fd1a9540123f96f0b40123fd21454b6f540238b6fd15e01afd2e1f540af54023fd2e2a01fd2e33801c13fc,0x7a01c1a01c1f833a012f83cb801c1f838012f83fd1ffa01fd2e4380123fd1aaadff1b123801fd1142f4c8f2d01fd11428]
def s21d5_4:=mD WD WP 333 79 [0xfd114c1354fd163012f4cafd163f2d0128f2d012f4c801c13a0f3412af140b8c2013a01c1a0fd2e512b3fd2e60b8c201af2d01c13af2d012cb8b6f2d0128f2d,0x1fd2e7afd2e8f2d01af2d01fd2e98f2d01c1ac2f2d01a01fd21523af67f061b3fd2ea0b8f06f1ab8fd2eb0b8fd216baf0601f07a01c13fd2ec8fd2ed01c1380,0x1c13fd1f780fd2ee1c138f1ab8f1b0baf1bb801f043cba0fd1151c138f1401f04afc801c1a01f043f19401c1c5b301c1f71354f2e01c1a0f45b801c13f9780fd,0x1341c138c601f0434c9c601c1a01c1fd1f83540fd2ef1c1a01c13fd1f9401c13fd1fa401c1fd21735401c13fd2188fd21901c13801f04c13b2401f04fd217354,0xfd2f001f04a01f043fd2188fd21901f043801f043b24dd01f0434f0f01c5ac9f0f01a01c13f9554]
def s21d5_5:=mD WD WP 344 96 [0xc13f995401c1c53b24f9401c135401fd15aa0fd1301c1b301fd1fba0fc41c1b3c201fd135ac2b8c2f6701b3f671fd2002ac2f671afd1a202b301fd2f1b3f1bf,0x1a12b3c2f1a01af1a123f938f0df1a1238f1a1fd2f2af1a1235fd2f34fd2f4f1a12354c2f1a1af1a12c5b3c9f1a12ac2f1b01af1b123f938f0df1b1238f1b123,0x5fd2f54f1bfd2f612354c2f1b1af1b12c5b3c9f1b12ac201c53cb4c9c201ac2013f934fd2010123540123f988c20fd1ab138c2fd1ac0b3c2013f9640123f96fd,0x2f74fd2f8013f964fd20201354b6c201c534c9b6c2018c20fd1151354c2fc90b3c201fd15cac2fd16101ac2013f6880f11f0738fd13101c534f0f0f451354c2b,0xaf0ff390b3c2bac60f07af0f013f97af0f0fd134138c9f0fc60134c2013f9754c6fd2f901234c2fd2030354c2fd204b8]
def s21d5_6:=mD WD WP 191 84 [0xfd2fac201354c20fd21a1c534c2013fd20554c2fd21b01c534c2fd21c01354c2fd21db8fd21ec2b8c201f07c534fd21c01f07354fd21dba01fd2fbb3fd21e01b,0x301f07c5a01f07c534c901f07add01f07354c20fd21f1c534c2fd2fc01354c2fd206b8c201c53fd1334c201c58c201fd207354fd2fdc201ac201fd1a6c54c201,0x3f9554f9bc20138c201c53f954f9bc201c534c201c53f994fd164c201c534f46012af0c01a01fd2fe354]
def s21d5:=((s21d5_0++(s21d5_1++s21d5_2))++((s21d5_3++s21d5_4)++(s21d5_5++s21d5_6)))
def s21x5:=t16 s21d5
def s21d6_0:=mD WD WP 340 10 [0x123f8254fd15301238fd15dbabf0d6b3bfd31b3bf0123db8dcbf0123b0dcbfb3bf01235f0b4f06bf012354bf0c18c6bf02b3c2bf01abf012c5abf01235b24c9,0xbf012354ddba1d623dbb0c31d623801d6c1a01fd1972a0123fd2208f530123801fd199b3fd2ff01b3c201d6a01d62c5a01d6235b24c901d62354ddba0123fd11,0x1b001fd20823801fd156b3c40123db8c4b8c3c41238c4dc0b8c401235f0b4c4f06012354c401c18c40b3c40f112b3c4c60b3c2c401ac4012c5ac401235b24c9c,0x4012354ddba0123fadb00fd30012380fd20ab8d2d3b8d2dcb8c2d201ad2012c5ad201235b24c9d2012354ddba01fd160ad301fd301afd302012afd132bad3012,265093841192]
def s21d6_1:=mD WD WP 369 19 [0xd3123db54f06d301238d301c18d30123cb8c6d30123b0c2d3018d30125b24c9d301254d00123db8dfba01c1a0f3412b3f140b80fc6b8f600b8f600123b00f111,0x23db80123db5f19490123db54c6bac201a012c5b3012c58c90123add01280123f3aa0123f3ab0f550123db801fd13623b00123f6f8c301235f0b4c3f06012354,0xc301c18c3f14012ac301235f194c3c6012354c3c2018c3012c5ac30125b24c9c3012354c9c3012b001f702380fd3031b3dcd00b8dc01c18dc0123cb8b6dc0123,0xb0dc0f11b3c6dc0b3c2dc018dc012c58dddc012801fd1ad238d00123f9a8bafd1a7d001238fd1a7b8f06d001234d00123f0b4d001c1354d00123cb8f14d00123,0xb0c2d001801c135f0b4]
def s21d6_2:=mD WD WP 330 10 [0x123cb5f0b4b6012380fd1652354f5401b8f540b3fd15e01b3012fd213b3fd12e012a01fd12db30123fc78012a012f833a012f838df01c13adf0123cb8f0601f,0xd11423b0baf06fd16301b3f060123f4cb0f0601280123a012af06f2d0123af06f2d012b0f2d01238f2d0128f0601c13af060f3412af060123cbb0b6f060123b0,0xf14bac2f06018fd19b01c1af7fba01c13cb8f1401c13801c135f194c601c135401fd209b3f1201b301f04b301f04af3b01c1b3f0f01a01c1c5b301c135b24c90,0x1c1354ddba01fd1352abaf6701b8f67b8fd3040ba0f3423cb8c20f34138f1a0123cb8f1a0123b0f1a123cb8f1a1238f1b0123cbaf1b0123b0f1b123cb8f1b123,614516014266]
def s21d6_3:=mD WD WP 314 121 [0xc2013cb54012c5b3c9012a0123f9380123f93b0f0d0123cb80fd1ab123b0fd1ac0b80123fd1ae40123f96540123f964b6f1402354b6c201ab6012c5ac9b60128,0xf140fd115b3baf14fc90b8bafd305ba01fd306b3c2f1401a01fd15c2afd16101b30123f688fd13701238c20f111af7d012afc8bafd13101a012c53f194012f71,0x354f2e012a0fd1afb8fd1620b80123bc8012fd20d38c60f4512abac6f390b8baf0fc601ac60123f978bac60fd1341238bac2c601ac6012c534c9c60128c20fd2,0x1a1354c2fd21b0b3c201f07abac20fd21f1b3c2013fd1338c201fd1a638c201c5ac201c534c9c201addc201354012c53f958012af9b012c538f9b0128]
def s21d6_4:=mD WD WP 64 108 [0x12c53f9954012afd164012c538012c53b24f7e012354f94baf46baf0c01a0fd13012b3fd1660b801fc5b30fc41b3fc20b801fd1b0b3]
def s21d6:=((s21d6_0++s21d6_1)++(s21d6_2++(s21d6_3++s21d6_4)))
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 118 34 [0xbf01235401d6b3c401b3d2bad3ba0123db8c301238dcbad0ba01235f0b4df012354f06ba01c1a0f3412b30123cb8b601238f14ba0f11b801235f1949012354c6,0xbac201a012c5b301235b24c9012354ddba]
def s21x7:=t16 s21d7
def s21d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21L:Lw true R5 s21T 9:=by
 have z:∀ s∈s21Z,SP true R5 s21T s:=zS 0 s21B s2B s2L (zS 16 s21B s8B s8L (zS 0 s21B s3B s3L (zS 6 s21B s3B s3L (zS 16 s21B s3B s3L (zS 0 s21B s11B s11L (zE 1 2 s21B s11B s11L (zE 0 1 s21B s12B s12L (zS 0 s21B s4B s4L (zE 0 3 s21B s13B s13L (zS 0 s21B s3B s3L (zS 4 s21B s14B s14L (zS 16 s21B s2B s2L (zS 4 s21B s2B s2L (zS 1 s21B s3B s3L (zS 0 s21B s2B s2L (zE 3 4 s21B s13B s13L (zS 0 s21B s3B s3L (zS 8 s21B s2B s2L (zE 2 3 s21B s16B s16L (zE 0 2 s21B s19B s19L (zE 0 4 s21B s20B s20L (zN))))))))))))))))))))))
 have tp:TP true R5 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 121 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,128,256,1024,2048,4096,16384,32768,65536,131072,524288,8388608,16777216] [1,2,4,16,32,64,512,8192,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s21C1
 have l2:=lSF2 s21d2 0 [] (dH s21P 0 0 []) c (LN0 true s21T 1)
 have l3:=lSF2 s21d3 10 s21x2 (dH s21P 42 84 [0xd5d2d3d2d3d5c3c4c4c3c4c4d5c3cbcbc4d2cbd3c6c6c9c9c6c9c3c4c7e1cdc7cdcdc9d3cbd5d2c7c6cd]) c l2
 have n3:39=s21d3.length:=by decide +kernel
 have l4_0:=lSF2 s21d4_0 39 s21x3 (dH s21P 88 64 [0xd5d2d3c3c4d2c3e0c4cbc6c9c7c6cdc6d6c9cdd6c7cbdddec6d4c9d4c4c7ddd4cdd4d6d2dfddd3def00f01f00d4dff01c3d7d7cecef02d8d8f02cfced8cfd7cf,0xcbf03c6d9c9d9dac7f03cdd9f04d9d6f05daf04f05f08d0f08dad0f04d0f05d0]) c l3 n3
 have l4_1:=lSF2 s21d4_1 39 s21x3 (dH s21P 60 20 [0xf08f0cf03dbd9f0cd0dbe0f02d3dcdcd8def0df0df00f0df01dcd5f14d2f0ef0ec3c4f14f24f24dcf03d9f06daf064f06f04d7f09f09f06cef05f08f0ff06f0,0xfd0f09cff14ddd4f0d10]) c l3 n3
 have l4_2:=lSF2 s21d4_2 39 s21x3 (dH s21P 12 25 [0x2b1dff0cf0ef0f32fd006b34]) c l3 n3
 have l4:=(LNa l4_0 (LNa l4_1 l4_2))
 have n4:157=s21d4.length:=by decide +kernel
 have l5_0:=lSF2 s21d5_0 157 s21x4 (dH s21P 223 75 [0x2d504d5f0ad2bf1e0c11e2bad3c3c4cbc3c6c32c9c7c4cdcbc6c9d6b5d6badddd1b7fd00edeb7e0d4fd00edff00f01f80b7de11b7fd010d7cef02d8ced4cfced,0xff03f00f02cff03c7f01d8402d9d98bebe2b3b32be4daf150f04f160f05daf04f058f5a8e3d3d78bef08d0beb4f0c8822c3cedbdcf0d1f02dbc41f14f088bebe,0x8cbdcf0e1d8d0fd006f248beadbcfdcc6b42be0e0d2b4b4af06af060dbd53f03af0adcc9f0d02f14bea2be20cdbef0eb511f093f0ff0ff251e2fd018f26f5bf5,0xcf26f3bf27f5bf25f5cf27f5a22b9240f3cf3c22b42f09f3b20e0f5df3df5df0ff3df273f3c]) c l4 n4
 have l5_1:=lSF2 s21d5_1 157 s21x4 (dH s21P 209 82 [0x2f5e04f5eb71220e132dd1f5fb71fd01af5fde88f3ef1011f17f28b7fd01bd4f10f18f10dff19f00f17f18f19f29f01f281e081b511f3ff60f40f1af60f413f6,0xf1bf42f40f29f1af41f1bd6bab5daf612f43f44d9f43f44822be12811f628f63118f64f45808288f3ef3f22f65f2af5a2e2f5a2be22f10f60f11f12f461f2b1,0xf17f11f40f65f662f4712f67f1af12f28f2a24f48f11f18f12f41f11f490f5e3f19f4a4f12f1bf46f48f49f2bf42f4af472f2c04f2cf0af2df26f1cf5bf4bf5c,0xf1cf4c2f1df81f1df4b20e0f82a0be22b4f9ef0c00f2df4cf68f69f820f68f1daf0af69f2c3f1cf812]) c l4 n4
 have l5_2:=lSF2 s21d5_2 157 s21x4 (dH s21P 169 71 [0x2a2201133bb3f801b0010e01e02f830b10d3f4df840c3f0bf2ec4f4df16cbf0b22b902e0f0bc62200332b42f6af2df2f033fd01e303e1f2ff0b34c9f1c33c7f,0x4bf2efd01f33b5b72b51e002f4e2f3e8f4ef30f10b42f130b1f17f13f311f28f3012f4fb04f4f4b020f13f18f50f09f6bf6ca3f6d44f6bf13aaf0ff1933f85f6,0xef51c5f5244c54c54f6c0e14c504f6df85f6ef25f29f31fd0214f5044fd0214f51f52b0]) c l4 n4
 have l5_3:=lSF2 s21d5_3 157 s21x4 (dH s21P 194 85 [0xf6f0e2bbbb0040f3ff32b10f60f1ef15f40f32f31f1af1e4b0402f50f1ef412b4af6ff3bf5300404f52c54f6d34fd022f514cc33f53f1ef27f1b1212e0f1ff80,0x20f702e0ba2ba2f708b10d7f542b4cef201f02f20f2ed8f5402f20cff4cf33a3f33f203c534f03f1d3300422b4112022b128f61b12080012c22141f340b04020,0x2b34f34a24b02e0b12beb32f34422001e0ab1b1211f351e0af551b1b11f35f551e00e0242b9f21f35b0b0]) c l4 n4
 have l5_4:=lSF2 s21d5_4 157 s21x4 (dH s21P 246 24 [0x1120e0f150b0f160b0b00f22f23f150404f04f430e16f23f150f860e1428bbf21f16030bbf21b00f16030e0b0bc00b0f87f05f440e130f880e13030310f23312,0xf22bb040e0f86f880fd01a11221f6221e321221f71221b72b722f9f2f71f9f220212b102100822f891021f8912ba282f721280200f72082008b1f63128128f,0x6488b1b18f45b0800b088b000812b1e02f07f0728b1f5a80b10b10f070f08f65f4df3222f8ab1f730020e1b1d0f2af30f540e0f360e1dbf11f13f200e0b1b1f0,0x7f7300aadcf12f0bf1ef2b12]) c l4 n4
 have l5_5:=lSF2 s21d5_5 157 s21x4 (dH s21P 223 116 [0x1120e0b0ca21f15f148f6620e0f4712f168f6720b180b180b1caf0e12b4b483e040f233fa0b4b4833fa033fa1fa23320e0332b9a022c221211c0212c22c22f22,0xbbf742e1c2f56f37f562c2f3722b92b92f3592e0b9f57f58f572b9f58f56f57f8bf75f37f5820e14200f8bf754b40e341f340b0b40e1f0a200b480f8caf8c0f7,0x5f8baf0af764004f7600a00f360f4f344c0f8dbe20af8d46be2b30f8d0020e020abcf720b19b10fa3a0a04fd02fb4be88f8ea2e0aa22b322f77a]) c l4 n4
 have l5_6:=lSF2 s21d5_6 157 s21x4 (dH s21P 108 41 [0x40ab3f8ef77a3f8f04f8f3b4be0bfb440a0aa2b42beb402ab4f36a00af5df68f6bf3300ae4f36f3df69f2ff53b1ae0f36f3630f783f0703af780a004f7940a00,0x300f7930e04043c54c53340f3600b09b04422009a]) c l4 n4
 have l5:=(LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa (LNa l5_3 l5_4) (LNa l5_5 l5_6)))
 have n5:417=s21d5.length:=by decide +kernel
 have l6_0:=lSF2 s21d6_0 417 s21x5 (dH s21P 1236 12 [0x55191bb19c2b513bb591e021202029d511d2904401b53112210220110440115bc113e10401040100b30e0b2009030e01b00010e0d31e1bf1e1be1166c311c21e,0x491e6ba1c0c41e0cbc0c6c9c7b5c8b5cdbad6ddf90bab71defd034b7d42211b7e0babbb7b7badfbabab7f00baf01d7cefa4b3f02d81cfbaf03d916daf04b00f0,0x515bd85f7a151515151be181c4d61dedf1d81f058be8be8f08be8bed0f0cdbdcf0df14566fd038bef0ebed011225544cbf00fd038f24f06f090ab4f0f0b4b2b4,0xbeb4beb4d0baba22bfbf3d5b430440c322bfc6f01b4f24f25f26b000f5b10d2330d7f0cf06f25fa5a144f5cc91f3bdb1f27baf3c4f5d41f3d1fd03abaf91a4d3,0xc7dcf09f260301f5e1b0093cef0db56f5f616161313165136f3e11f10f171e1f28161e23fd03cf18f19f291e42f5f1e0bd12121212121212f3f21e251e131e70,0x12b2110b31204403e1b92b92e10202621104401e502101204401e39f409f1a1101401001401010e39030e26020e39b6003b8006220e022f4122020226c32e0bf,0x2f3ef182232f4020440f1bf4261f10210210f1bf193914426261424126f293f1af420201f171e0b513f619221212e002029f4311f4490440b7bf1b5313531313,0x1212f62bc220220110440223e10410010240b0020e39030e3f63f640dd61f456633fd03ff65d4f2ab5f11b5b511f12f46b5f2b11f66f471151e4b51e231c0f67,0x1e0f48c0f49f4af2ccdbab5f2dd9f1c12b52f0212f4bf4cf1d1e22121f611f621b11b01151e12f2a11212121212f8121551b3212c81f7b1f7b1f7b1f7b1f7b21,0xf82f9e1f45f111f67f2d1f1c1f1df682f692f83f4d2f842f0bf2ef6af2ff4e1e14411f12112fd0411e02f5af3022b342252442262e3f0b11f46f48fd0422f13f,0x310202e2f0b2b52b42e0f43230247420f6322bf2f2bf49f302f4ff500f6b10f443f6c1f66f2ef13f4f4f64144f6df4af6a12b524f8541f6e1212b5f2cf2ff31f,0x5003019330f47f4e5bf96691921b99b9591e021202029f51119f520440161263122102201104405bc113e106405bf60040100b30e0b20090300b00010e0f6f11,0xf281e191e3b711c1f32f1ef53b7f21b9b72b7bab7e09b7b7f2122b711b7b7fd010f70f54f200abff330bfb2bff34b4f35b4b4c1c122bfb43f51bf30440bf2bf2,0xf32f70f55f23b000f861030f54f871f55fa5a93144f88f1e16c1f714f9f41fd044c1f91af5234f6ff53f23030161b00f201e3c21e1f891e3221012b2110b3121,0x20440fd04521e4c1b31313131e031e13e101001d100150e0b20e0b303001e00e3401020100b30e0b20e04003b800f72301b00010e130fd047b5bb131e2bbbb1f,0x7213116f8a33]) c l5 n5
 have l6_1:=lSF2 s21d6_1 417 s21x5 (dH s21P 981 71 [0xf893e3bbbbf73bc113311b6fa63b001e52b2118fa01f1f1b11b011c41e0fa11f731e0c1fa2f74f56f372b9f571f580f8b01f751c1f74f8c320cbf760a3f8d03b,0x23fa3f74f8e3c133bb322b4330440c6f32f8a3e4f7734330033f8fc9f1e36f56fd01e3e5b830363e44330330c7f53f37bc3f7633bc3f77113fd048b59fa7b6d6,0xf5ff45f2af111f731f1fe0b5b51f785212f79fa88282fa9f7c11f92faab0b1b1b06fabc8b5fac3316b56b7c8b52f7861b5316f79261621220220291104402622,0xfa82e09fad2fd04926faef12c8b5060fd11e1fadb5fd11ffaffd1219fd1224fd1234466f93c8b59fb0464fd126b5f7c060fd127f4652f9407fd129f7c0a0ab5b,0x5f3ef2bf8a3bb3e0b42bf2bbbbfb1fb2fb3fb4f95fb50fd1304fd1314703fb1fd1329f10f661133f92c5faff94c5e0fb2fb3fd133fd134fd1359944fd047b5c5,0xfd136fb4413311439b89c5f17f4733faa99f959494fb5c519460064060b000210fd1220e6fd130094090e0fd137b59c50fd13149461e721021012120440fd04a,0x2b8bb041001b000210f7d0e6fb6090b640090e2b61fb7ccfb8443f22bb1e42181c81b11b01e1f671e0f801ccfd13cf96fb9fbafac134f7d144fd140ccfd14140,0xfd1421070ccf969fd143f48f970aa033b422b4bbf380bb474bb0fb6fbbf96fbcfbdccccf18f493bbbb3fbe4fbf4fc0fd136c5fbe43304f22004f224b6f19f4a4,0x464fb9cc4e3fd132fd04ccc3fbf44fd04dfd135bb4e23300f29f2cfbafd04e4f9744fd04e4fc022621221b92b9b8bb2e1fd14b2232f982022032110440fd04f2,0x3403002010e240300b00e13b611f1fc81f1f2fd14b2f1f15822811b0b1b1b0deb7dff2db7fd14dfc11f1f1f80babafd14ff99fc2fc31bbf21f57b7b7f90ba3f,0xc40fd15430f981b7f90ba0fd155036fd156baf9925f00f9a0a03fd158f99ba33f38322b4330440f01f7033bb3e0fc53e0c533b6413443d7f541313fc2bc3f9a3,0x3bc3fc53e1f8f113e0944cef20fc3fd050331e1410e0110fd051210e021012120440fd05120031e0b543fd15a9121202029fd15b0e24409004b53112210220e1,0x44011fd15cbc330e1b3010e01104416fd052001e06e01e42181fd15a1fd15c1b01e0b1110e125020fd15d1fd15e0fd15f20e4fd1600e14020b40fd15b030070e,0x17d8f1c1b11b1b0b1b3b31b15212b1fd161b1b18b1fd1622b12b1b2fd163b1b1fd16411]) c l5 n5
 have l6_2:=lSF2 s21d6_2 417 s21x5 (dH s21P 1775 21 [0xfd165652b92fd166442fa4b34fc6144fd1681fc78fd16a1e261816131446185185151314453fd053838744a7344316014420b32e0b2029230440cf2262e0fd16,0x12e0b332fc727442b32262cf2b322fd16b22fd16c232447b322b336fb73744632b32b3b3442734432a2b322fd16d2b222a232b244b3b3f0322636fb83b044b03,0x2fd16a2b04423443161063fd163bc12120202334404404413011221022044044063fd164933441e101441144012b2110b3121204407219131b503fd16e919131,0x21239a302023344344304401e2c01a191314471fd054fd16f1afd0541913144739a3a744a734430b5131fa713fd170bc12121fc81302023bca3e044044034431,0xe2c01a1fa71314471fd055fc91afd0551fd1731314473bca3a744a734431e52b2118fd17411fd16efd16f11fd170fc91b11e2b11ab1b12b99fc8424fd1751fd1,0x76001fd177fd178b02614160022fd179220e022032920440fd0562200fd17afd17bb00b000f7e3040fd1770fd17a0e2f7eb80e160b00e0fa66f22f221416fd17,0xdf15fd17e99fd17f12120b00b002029fd1800e04400440da6f4b60b0b00fa64f22604400b0fd181f150f15fd18299fd18304400b00b00fd0570e0fd184044090,0xf7e0b000f7eb6030fd1780fd17b0e3b00e060b00e016411221032b2230b30e044036bb3fd185f163fd186fd18730b003e00330363bb3fd1883fd1890b0fd18a3,0xfd0580330f046f4c60b0b0003300b0fd18bf160f1603300fd0580e0fd18cb1b11b02fd1792b0158228b0b0fd17dfd181b0b0fd185fd18b11f05f1d1b11b10e2,0xfd18d01fd17e36fd18eb009fd186020fd18ffd19060fd19110b00709fd1870fd1922070fd17f30e3fd1930e14020b400fd180fd184003fd18c0e17007071e151,0xe0b31181fd1941fd1951b11b01e1f7b121e0fd14d1ba8b222182c82815118fd1968fd1978b1b1b082f822f9e1212fa1fc1c1c1b288b25212fd19821fd1992fd1,0x9a221512e152e3fd19b211b02b121fd19c212e3112b12b052e0121522fd19d252121fd19e2e051b112e1b1fd19f2e1c82e1b2fd1a0b1fd1a122fd1a21e0fd1a3,0x212202b3202b222fd1a42fd1a5115200121b120fd1a620b0fd1a78f681fd1a8181212882288228b1b1b02b2828b21fd1a9811221882288b1fd1aab18b0fd1ab8,0xf69b28e022822b28b28f831fd1ac188b0b0812120022b1b18fd1ad8fd1ae228b08b02b1b120b2fd1afb08f08f3ff81f4d80fd1b0fd1b10fa2fa9fd13cfd14f0b,0x1b1008c8b10b38fd19b8fd19d0b1fd19fb10fd1a60fd1b20fd1b30b2b20b1fd1b4b10fd1b51b0b111221b18fd059b1b0b1b0228f848822b122b1b1b00b20b22b,0x2fca0b20b20b2fd059b4d022f0bb4f74f7cf96f990b1b10b42b4202b100fcbb1b1fcc0f0cf2e1fd1b81b0f92fc20012b0fd1b91b052fd1a0b082820b0b00fcbb,0x1b1b0b0fd1bab1b1b0dbf6af56fb91b11fd1bbaa1212fd1afb1fd1b4b1b18b1fd1bc2b12b1b2fd1bab1e0b0b1e01fd1bdb111221b1b12b22b18fd1beb1b0b1b1,0xdcf2ff37fbaf0af0ab1fd1a7b1b1f07b1fccb1b1cab11fd1bfb0112218228b1b1b0b0f0df4efaafc300b00fd1b5b00b0b1cab11e4618161313161e302101b512,0x4406fd1c01e285185151313151618161313163bc838fd05b33fd05bfd1c13e11e302101b51304401e2c0181fab13131fd18e11c0fd1c21e2c0181fab13131fd,0x1c3185185151313153bc838fd05c33fd05cfd1c43e10301040100b30e0b20040300b00010e03e099332239fd1c533110a3fd1c603b23b4b4833fd1c03fd1c1fd,0x1c23fd1c433b42204402332332b9b921fcd1e3012b2110b3191304401e221c2191bb1fd1651fd19011c2fd1c82c2fcd2b9221912e4c2211fd1c92fd1ca21e22f,0xd1cb1c2c2191bb1fd1cc1fd1cd12fd19812c212121212c22c22c2c22c22fd1cefd1cf9fd1d091fcd2e11221022039110440b722b7b922b9f586f21f21fd15e6f,0xd1766fd199b9b9fd1d1fcd2c22e092e5b92b72fd1d22fd1d32b722b7b922b9f219b7f586fd1d46fd1d522fd19a22b9b72b72b72b72b92b92b9b92b92fd1d6fd1,0xd79fd1d892322b3223232]) c l5 n5
 have l6_3:=lSF2 s21d6_3 417 s21x5 (dH s21P 1575 50 [0x2202022b9fd1c82fd1ce22fd1d12fd1d6232e1b42fd1d9fd1da20fd1db42470fd1cffd1d7fd1d9fd1dc302b9fd1ddfd1d0fd1d8fd1da4cafd1c9fd1d22420061,0xb00024020e6fd1db094090e02b90fd1cafd1d32421e161e2021012130440116fd1de1e30210191304401191e0c0fd1df1e2fd05d18191314471851851913144,0x539838744a7344306100fc610b0004100510e0b30e1b200fd05e0e1fd1e0094009ca0e01e10b010191fc40fd1e110085105191505100b00b00fd05e0e0fd1e20,0x9ca093fd1c59bc223911330b4afd1e3b4b40b2b4fd1debffd1df33220b4474b40fd1e0b4b4883223fd1e4fd1e5b00fd1dd30fd1e4fd1dcfd05f8f91a4cafd1e5,0x2212e133122102203b5110440fd19c66fd1e66121e302101b51304401e0311c0fd1e70601020e230020e1310300240b0020e34030e1fd0600e030202e132fd1e,0x62fd1e72e0304402e03e01e1006100115141e10210161304406fd1e80041e002101913044011fae10011c0fd1e91e0616591e024202029fd1ea0e24401631422,0x10220e1440115bc1135330e2c800b200b4fd1eb0e2fd1e8fd1e90b4f3070040fd1ea030020e174411010210191304401e03441e07c0744120102203963044022,0x3344fd19e6672a2a22fca2b222a232b244ab3b422b43fd11ffd1413b044b032b42b44423fd1ec4473faf3fd1a0f36110033b03fd1ec443e11613fd1213fd1a1b,0xc1210220202334404404413611201022044034543093fd1a29223e0434e01161441e0002101613044011674401e002101913044011f931441e07c07931613591,0xe02020202334e104401613fb035bc02121135020233440440440016fd1ed25202006262e0f7560061462b3160b3262b2036930440fd1a366fd1ee600c0fd1ef5,0x4202001141012b2110b31913044011211fd1560011c0fd1f000b302fd1f100fd1a60fd1ed0fd1ef020fd1f20fd1f300f0e200200fd1f49fd1f200302007f8c91,0x616fd1a49221412e009b32029b29fd1f50090ca09054ca409bcfd1f3002007016133fd1431241032b2230b30e0440fd1a5bc2e1330e1b20e1b302fd1f10e2fd1,0xee0fd1f0040fd1f50300f242002007030e1fcb0050e0900f06f13f94f9ab00e010077fd1f611770044f0af07fd1f4f07fcccacaf09f31f76f97fd1a7f0a0b20a,0xe1b2ab2b3b30e1ab4fd1f72a2fd1f8bf3afd1f930440fd1faae00a0b2ab2aa00b422b43fd1fba30440e0fd1fca2a2a0202b22e1a2a2a2f34fd1fd22fd1fe0e13,0x2fd1ff20440fd200ab42f412b4f35fd20122fd202fa3fd129fbbfd158fd160aafd1932b2b2b42b42b4fd1eb2b42fd1f1fd2032fd2042ac82b42b3fd205fd206a,0xafd207fd20822fca020228b422bf2b40032b420440e0fd209aab2ab20303e0aaf8efbcfd20aaafd20bb42b4200fd20c0fd20da0a0bd4a470ab2a30303a33fd20,0xefd20f33fbd32b420030b34347030fd21030fd2050e7fd211fd2120fb23033002b40033004003030700fd1fa0fd1fc0fd200fd2060fcbfd20900bd00b30fd20c,0xfd20d03fd210f25f1bf4ff550fd213fd21403fb1fb3fbe3fc50fd215fd21603fd1d9fd1e43377a7fce4747474737f39f07af07af0aafd207f07fcca3af073f26,0xf42f50f233f77fb4fbffc033fd1dafd1e530e230302030400f39fd2080e2f9530030e03fd2131c546f6cb0b0330e1fd1b86121202026fd2113b54104406c5300,0x3fd2144001e1021041b5113b6044011b01e130011c0fd21244]) c l5 n5
 have l6_4:=lSF2 s21d6_4 417 s21x5 (dH s21P 375 103 [0xb00e0fd2151302f87121622fd1b922320e2202fd063232410440b00230b00e0fd216fd1babc3fd21733b03fd2184433ca00441e102101903044011914411c074,0x412210220369b60610440f3b6e1944fd1bb667e016214420b32e0b2029010440f272e194472fd21772a2a22fd2192b222a232b244ab3f3c22f713993b044b032,0x92b04423fd2184473446f6e63bb3441221022063b8b5bb100440fd1bd667b6ca441e102100b51304401e034411c07f3d2121644223244022b2220b3321004407,0x200f5e633001221022014330440fd1bf633001e1012b2110b3113b841304401e031100113e11216002e030e0220143204403233]) c l5 n5
 have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4)))
 have l7:=lSF2 s21d7 270 s21x6 (dH s21P 2034 49 [0x15bd1551b385b2f3a15ba5b3bd155d5155d21557155d31c3515151c01ba1c4cb1c6c91c71cd185f9bd615ba5151515515ddbaf9bbafd03abaf9bf9bbaf9bded4,0xdff00f011c351d115155121616d71ce616161bdd112f0212fcf121212121b32b21b22b31d82cf1f032b81d927172da62626fcf262f04f05f08d0f0c1551d1fcf,0x1b32b21b22b31d1d1db1b8d1dc1d1d1717d1f0d151d11bfbf121b51f14f0e1f24f061f091f0f12f25bdf261bd2bd12121f5b212f5cb52b52b5bd2b52f3bf27f3,0xcf5df3d15fcf1551b385b2f3a15c15b3bd155f5e155f5f1557155f3e15151bfbf161c11f10616f1716161851c1515151515c1f7ac1f7ac1f7af7ac1f7af28f18,0xf19f29f3f1b8b8151f601d1151b3bcf40b2fd0671b2c1f59b3bd3b8b81f1a371b63f411c41e0f101c01c1f1bf42f611b83b8131f431f59f441c1f591f6213131,0xf633bcc13c1f5933f59f6433f453f653cb6d7f14f0e6b566b5f1bf42f619b86b86b8b8f2a6f116b5f38f12c8b5c8f4699f2bf6656cf65f47f67f48f49f4af2cb,0x59b59b5b36b2b5b36b2b5f38f38b5f38f2d9b8b8f1cf4b9f4c9f1df81f8267f9e76b61b8f59151f681b8151b3c0b21b2ccb39b8f381b6b871b8b8f6911ce1f24,0x11c01cc1b89b8bbe01f831f4d1f9cf841ccf9c191f0b1f2e1f6acc9cc9ccf9cf9cccf9cf2ff4e9f30f13f3196b8f3835b8f4f3b8b853b36b23b2bab33b8f593b,0x8373b63f50c6c96f066f17ba66ba3b86b8bbe0f6b336bafd06af6cf90baf903f6df853f6e33f513bcba3bafd06a33fd06af523f6f3e0f32177051f1e0d1150b3,0xb20b20b30f1af53f700b6f54f200f33fd06b1e10b0101f2a1f6b7f347170f330b0f3510fd06c1f551f2307100b00b00fd06c0e0f860770c76f096b366b336f8,0x337f34747676fd06b7b3fd06df87fa4b3fa43f88f7137447757f9f47457f897f723fd06db33b3744a7b3b37bd4b24b3ab27f8a34433f73474b63fa647717fd06,0xc451fa047154b3a7b2fd06e4b2a7b3bd4b637fa1fa24b837f74f564771e2c01a1f111317477fd05271fd06ff371afd06f1f571314473fd06fa3a744a73443677,0x5f58f8b0daf7550b30b20b20b30b8f8cf76f8dfa30b6f8ef77f8ffa70f33fd06ccd6f0f60b0b00f436f4d60f33677fd05270b0f78b00fd06bf79fa8fa9f7c07,0x700b00b00fd06b0e0f9207705d6f02f25f265faab2b2fabf44f12f84f6cf35f87f37f78c8e05fac5fad5fae5fd11efd11fb2fafb2fd121fd122b2fd123b2f93f,0xb0fd126fd127f94151fd1295fb11fb25fb3151e2fd070181f4613131f791551b385b2f3a1585b3bd35fd0711537153fb4185185e0f95153513153bc838fd0703,0x3fd070fb53e15225b922b9f6299f6dfd130fd131fd132fd1332cf2b8fd134fd135fd136fd137f55f88f57fa822fac22fd07255f95952f7d2fd071f7d5252b92b,0x922b32b22b32b2b9fd0722b92fb6955fb79fb89fd13cf9627fb972b6151fba151fd1401551b385b2f3a1585b3bd95fd07215e07fd14115e0fd142fd1431e2fd0,0x7318191f851f711fa91851851595e0f97151589898fd073fd0738fd073fbbfbc9fbd92d1fbefbf2b8fc0fd14b2f7dfd0722b32b22b22b33552f98372b63fd14d,0x5225bc22bc3f2bf0b3f2333f7c22fad22fd071352f7d55f97523232bc2bcfd071232fc13e1051fd14f1f99051511f5b10b0101f481f6e07101550b305b2f3a05,0x5b3bd055fc2055fc305f9d0851051515e0715050b00b00fd0590e0fc407705225a22a3f49f2e374477fd15447477fd15522fae22fca325255745272f9d732a2,0xa744272b37bd4b24b32b27fd1563f9a44733fd158474b63fc5455451fd15a451fd15b1554b385b2f3a4585b3bd453fd15c453fd15d4571e2fd075181f4a13144,0x718518515131545e073fd075838744a734430d1fd15efd15f0dafd160fd1612770f9db3c80b20fd162b2f930b30f98fd163fd1640b6fd165fd16605e0dd22f5c,0x50220f63f2cf6af51077002fd11e20f9d5252052755702020f9d0e0fc60fd16877fc70b2fd16ab2fd16bb2fd16cfd16db2f93fd16eb2fd16fb2fd170bde0def0,0x4f3bf28f64f2df2ff52f8677f92fb5fb6fbbfc1fc477fc6fc8fc977fd173fd174d4f05f27f180b0b000f1afd175fd176fd177fd1780b83f1cf4bf4e3f6f03300,0xb0fb0b00f3905fd179fd17afd17b50f983fb7fbc303f9a30fd1680b30b20b30b20b0030f390f3900f39fc8fc93b6b60b6b63f7e73b60b6dff08f3cf19afcefce,0xa3f4599f30374477fd17d474b87fd17eafcefd126fa5afa5399374477547457fd17f39a3a744a7ab37bd4b24b3ab27fd1803f7e74b63b63b6b64b6b64b6b6fd1,0x814b6b6fd18245b6fd1834b6b654b3ab6b2fd0674b2ab6b3bd3b6f394b67f00d0f5df29afd076fd076a3f65f4cf13f3137447afd076fd127f91af913fb8fbd37,0x4747fc73bca3a7474afd0767fd1733b64b63caca0b63fd1840b63fd185053fd1860b6350b30b20b20b33b670b6f39f01f0cf3df3f0b0b0039f1d93f3203300b0,0xf94b00fd077399303300b0030fd0770e0fd1740b63b63caca]) c l6
 have l8:=lSF2 s21d8 26 s21x7 (dH s21P 44 107 [0xd5d2d3c3bdf7ffd06ebdc4cbc6c9c7cdd6ddbdf7fdef3abdf3ad4dff00f01d7cef02d8bdf7fbdfd067bdf7ff7fbdf7fcff03d9daf04]) c l7
 exact lSr2 s21B l8
def s22T:=0xaae8aae8aae8aae8
def s22E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s22B:bOK s22T R4 s22E=true:=by decide +kernel
def s22Z:=[(255,4,[0,1,2],false)]
def s22C:=uC [0]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
def s22C1:=t16 s22t.cuts
def s22P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s22d3:=mD WD WP 69 123 [0x1fd1e034f1001b3012f82401fd1e134fd19601b3f5301240fd198234fd1540b8012fd13840fd12b234fd12c0b8fd15701240d9c134012f3c4012fd19d4]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 45 69 [0xbf0123401d6b3c401b3d2baf28ba012f5baf6e012af4bba0d9b8012c1ac7012af29ba]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R4 s22T 6:=by
 have z:∀ s∈s22Z,SP true R4 s22T s:=zS 0 s22B s0B s0L (zN)
 have tp:TP true R4 s22T s22t:=mTP2 z
 have c:=mDC2 s22B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,64,128,512,2048,8192,32768] [1,2,4,16,256,1024,4096,16384] s22C1
 have l3:=lSF2 s22d3 0 [] (dH s22P 0 0 []) c (LN0 true s22T 2)
 have l4:=lSF2 s22d4 15 s22x3 (dH s22P 22 28 [0x123045067890ab00b1b2b2b30b40]) c l3
 have l5:=lSF2 s22d5 12 s22x4 (dH s22P 16 20 [0x123456780e19ab0b10e9]) c l4
 exact lSr2 s22B l5
def s23T:=0x8888f8b08888f8b0
def s23E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
theorem s23B:bOK s23T R5 s23E=true:=by decide +kernel
def s23Z:=[(3435973836,6,[0,2,3,4],false),(65535,6,[2,0,3,1],false),(16711935,5,[0,1,2,4],false),(11141290,3,[1,2,4],false),(15728880,3,[4,1,0],true)]
def s23C:=uC [76579456,76548737,2,76054656,76023937,33344,3,4,140511873,2625,110133888,32832,2113,33856,3137,34368,3649,66112,68161,66624,68673,68160,66113,68672,66625,0,1]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[4,5,7,11,12,13,14,15,19,23,27,31],[0,1,2,3,6,8,9,10,16,17,18,20,21,22,24,25,26,28,29,30])
def s23C1:=t16 s23t.cuts
def s23P:=[[6,2,7,0,1,5,9,25,3,26,11,12,4,30,13,16],[18,20,21,23,27,28,14,15,17,19,22,24,8,10,29,31],[32,33,34,35,37,36,38]]
def s23d4:=mD WD WP 12 28 [0xfd3070fd12b254fd308fd2210124]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 69 109 [0xf28012fd138540123a012afd3090123afd1e2f2801280fd12b238fd157012afd22101234012dbbe5401fd30a238c3b10128fd30b01238]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 43 56 [0xf28012354012f5baf6e012af4bba0123db8c3012380123be8b101238]
def s23x6:=t16 s23d6
def s23d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s23L:Lw true R5 s23T 8:=by
 have z:∀ s∈s23Z,SP true R5 s23T s:=zS 2 s23B s22B s22L (zS 0 s23B s1B s1L (zS 0 s23B s6B s6L (zS 1 s23B s2B s2L (zS 4 s23B s3B s3L (zN)))))
 have tp:TP true R5 s23T s23t:=mTP2 z
 have c:=mDC2 s23B tp 27 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [16,32,128,2048,4096,8192,16384,32768,524288,8388608,134217728,2147483648] [1,2,4,8,64,256,512,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s23C1
 have l4:=lSF2 s23d4 0 [] (dH s23P 2 2 [52]) c (LN0 true s23T 3)
 have l5:=lSF2 s23d5 2 s23x4 (dH s23P 37 47 [0x18e1b1e18850200b92c1c1033443344620bac20e1c28838]) c l4
 have l6:=lSF2 s23d6 12 s23x5 (dH s23P 233 44 [0x22a33a001b9bac3b2c4114b0b04aa0220aab0e155020e150c53535e120260110e0c61046006c74602a233b30512214bb24b3b320022b32bbbb205033bc0a1001,0x4b404bc0e120bcb4e00bd01101e1bdbd303c81ca002b5b510b5140b5411be330b20200140b64be0101e0be1c9b6e01b7b7c81cb0201b7b73231121e02bf12bf1,0x42bf4b2002b8332112142c04b8b81c91b812112c0c01]) c l5
 have l7:=lSF2 s23d7 8 s23x6 (dH s23P 46 55 [0x775577b9bac3b21c4c516996757517577165751c6c7169e16199196]) c l6
 exact lSr2 s23B l7
def s24T:=0xaeecaeecaeecaeec
def s24E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s24B:bOK s24T R4 s24E=true:=by decide +kernel
def s24t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,6,7,9,10,11,13,15],[0,1,4,8,12,14])
def s24C1:=t16 s24t.cuts
def s24P:F (F Nat):=[]
def s24d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s24L:Lw true R4 s24T 5:=by
 have tp:TP true R4 s24T s24t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s24T s)
 have c:=mDC2 s24B tp 0 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,1024,2048,8192,32768] [1,2,16,256,4096,16384] s24C1
 have l4:=lSF2 s24d4 0 [] (dH s24P 0 0 []) c (LN0 true s24T 3)
 exact lSr2 s24B l4
def s25T:=0xaee0aee0aee0aee0
def s25E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s25B:bOK s25T R4 s25E=true:=by decide +kernel
def s25Z:=[(52428,4,[0,2,3],false)]
def s25C:=uC [0]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[5,6,7,9,10,11,13,15],[0,1,2,3,4,8,12,14])
def s25C1:=t16 s25t.cuts
def s25P:=[[0]]
def s25d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s25L:Lw true R4 s25T 5:=by
 have z:∀ s∈s25Z,SP true R4 s25T s:=zS 2 s25B s18B s18L (zN)
 have tp:TP true R4 s25T s25t:=mTP2 z
 have c:=mDC2 s25B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [32,64,128,512,1024,2048,8192,32768] [1,2,4,8,16,256,4096,16384] s25C1
 have l4:=lSF2 s25d4 0 [] (dH s25P 2 2 [0]) c (LN0 true s25T 3)
 exact lSr2 s25B l4
def s26T:=0xaaeaeee0aaeaeee0
def s26E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s26B:bOK s26T R5 s26E=true:=by decide +kernel
def s26Z:=[(3435973836,5,[0,2,3,4],false),(3284386755,5,[0,1,3,4],false),(202116108,3,[0,3,4],false),(16711935,4,[0,2,1,4],false),(1145324612,3,[2,3,4],false),(4042264335,5,[0,1,2,3],false)]
def s26C:=uC [0,99904,1,2,68160,3,4,5]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,27,29,31],[0,1,2,3,4,8,12,16,18,20,24,26,28,30])
def s26C1:=t16 s26t.cuts
def s26P:=[[0,3,5,8,4,6,9,10,14,15,11,12,13,1,2,16],[7,17,18]]
def s26d3:=mD WD WP 5 8 [32746468]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 44 63 [0xd203be54b1d203a01dbbea0123f3a4f55012340fd1673be54dd01b3b1015b24]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 66 84 [0xd202354012f5bb30123db801235f0b4f060123540123be801b3b1013a01235fd30c401235b24dd012354]
def s26x5:=t16 s26d5
def s26d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s26L:Lw true R5 s26T 7:=by
 have z:∀ s∈s26Z,SP true R5 s26T s:=zS 2 s26B s8B s8L (zE 1 2 s26B s24B s24L (zS 2 s26B s2B s2L (zS 0 s26B s5B s5L (zS 2 s26B s3B s3L (zE 2 4 s26B s25B s25L (zN))))))
 have tp:TP true R5 s26T s26t:=mTP2 z
 have c:=mDC2 s26B tp 8 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,16,256,4096,65536,262144,1048576,16777216,67108864,268435456,1073741824] s26C1
 have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
 have l4:=lSF2 s26d4 1 s26x3 (dH s26P 2 2 [51]) c l3
 have l5:=lSF2 s26d5 8 s26x4 (dH s26P 32 37 [0x367ab0b2b301437244b141128141e069298]) c l4
 have l6:=lSF2 s26d6 11 s26x5 (dH s26P 31 39 [0xe23165127525a5b00e91b181921b41b52b62b7]) c l5
 exact lSr2 s26B l6
def s27T:=0x88b8f8b088b8f8b0
def s27E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
theorem s27B:bOK s27T R5 s27E=true:=by decide +kernel
def s27Z:=[(65535,6,[2,0,3,1],false),(3435973836,6,[0,2,3,4],false),(4042322160,5,[4,3,1,0],true),(2863311530,5,[1,2,3,4],false),(1347440720,3,[4,1,3],true),(16711680,3,[0,2,1],false)]
def s27C:=uC [0,109644929,2,32833,3,4,5,65601,66625,67649,68673,66624,1]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[4,5,7,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,6,8,9,10,16,17,18,22,24,25,26,28,29,30])
def s27C1:=t16 s27t.cuts
def s27P:=[[2,5,0,4,6,1,3,10,12,9,11,13,14,15,7,8],[16,17]]
def s27d5:=mD WD WP 15 25 [0x123fd13854b10123fd2224ba]
def s27x5:=t16 s27d5
def s27d6:=mD WD WP 19 30 [0xf28012354d3bac3ba01faab3b101b3]
def s27x6:=t16 s27d6
def s27d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s27L:Lw true R5 s27T 8:=by
 have z:∀ s∈s27Z,SP true R5 s27T s:=zS 0 s27B s1B s1L (zS 2 s27B s22B s22L (zS 4 s27B s14B s14L (zS 1 s27B s24B s24L (zS 4 s27B s2B s2L (zS 16 s27B s2B s2L (zN))))))
 have tp:TP true R5 s27T s27t:=mTP2 z
 have c:=mDC2 s27B tp 13 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,128,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,4,8,64,256,512,1024,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s27C1
 have l5:=lSF2 s27d5 0 [] (dH s27P 3 3 [597]) c (LN0 true s27T 4)
 have l6:=lSF2 s27d6 3 s27x5 (dH s27P 124 8 [0x6556301b0142412660e0313155b3100133241213e0131e03155b410013324121313e0119913131145954940e024420040441331755740e02b14b24a2277117,1947079850]) c l5
 have l7:=lSF2 s27d7 5 s27x6 (dH s27P 32 40 [0x886638b0003b13b232e1800686862e1b50b602e5]) c l6
 exact lSr2 s27B l7
def s28T:=0xaaeeeee4aaeeeee4
def s28E:=[(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
theorem s28B:bOK s28T R5 s28E=true:=by decide +kernel
def s28Z:=[(3435973836,6,[3,4,2,0],true)]
def s28C:=uC [0]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[2,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,27,29,31],[0,1,3,4,8,12,16,20,24,26,28,30])
def s28C1:=t16 s28t.cuts
def s28P:=[[0]]
def s28d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s28L:Lw true R5 s28T 7:=by
 have z:∀ s∈s28Z,SP true R5 s28T s:=zS 2 s28B s13B s13L (zN)
 have tp:TP true R5 s28T s28t:=mTP2 z
 have c:=mDC2 s28B tp 1 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [4,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,8,16,256,4096,65536,1048576,16777216,67108864,268435456,1073741824] s28C1
 have l6:=lSF2 s28d6 0 [] (dH s28P 2 5 [61409]) c (LN0 true s28T 5)
 exact lSr2 s28B l6
def s29T:=0x8180818081808180
def s29E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s29B:bOK s29T R4 s29E=true:=by decide +kernel
def s29Z:=[(65280,5,[0,1,2],true)]
def s29C:=uC [0]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[7,8,15],[0,1,2,3,4,5,6,9,10,11,12,13,14])
def s29C1:=t16 s29t.cuts
def s29P:=[[0]]
def s29d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s29L:Lw true R4 s29T 6:=by
 have z:∀ s∈s29Z,SP true R4 s29T s:=zS 8 s29B s10B s10L (zN)
 have tp:TP true R4 s29T s29t:=mTP2 z
 have c:=mDC2 s29B tp 1 8191 3 13 8192 67117057 549755813887 [128,256,32768] [1,2,4,8,16,32,64,512,1024,2048,4096,8192,16384] s29C1
 have l5:=lSF2 s29d5 0 [] (dH s29P 2 5 [61376]) c (LN0 true s29T 4)
 exact lSr2 s29B l5
def s30T:=0xace4ace4ace4ace4
def s30E:=[(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
theorem s30B:bOK s30T R4 s30E=true:=by decide +kernel
def s30Z:=[(52428,5,[2,3,0],true)]
def s30C:=uC [0]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[2,5,6,7,10,11,13,15],[0,1,3,4,8,9,12,14])
def s30C1:=t16 s30t.cuts
def s30P:=[[0]]
def s30d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s30L:Lw true R4 s30T 6:=by
 have z:∀ s∈s30Z,SP true R4 s30T s:=zS 2 s30B s9B s9L (zN)
 have tp:TP true R4 s30T s30t:=mTP2 z
 have c:=mDC2 s30B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,32,64,128,1024,2048,8192,32768] [1,2,8,16,256,512,4096,16384] s30C1
 have l5:=lSF2 s30d5 0 [] (dH s30P 2 5 [61312]) c (LN0 true s30T 4)
 exact lSr2 s30B l5
def s31T:=0xaee4aee4aee4aee4
def s31E:=[(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
theorem s31B:bOK s31T R4 s31E=true:=by decide +kernel
def s31Z:=[(52428,5,[2,3,0],true)]
def s31C:=uC [0]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[2,5,6,7,9,10,11,13,15],[0,1,3,4,8,12,14])
def s31C1:=t16 s31t.cuts
def s31P:=[[0]]
def s31d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s31L:Lw true R4 s31T 6:=by
 have z:∀ s∈s31Z,SP true R4 s31T s:=zS 2 s31B s9B s9L (zN)
 have tp:TP true R4 s31T s31t:=mTP2 z
 have c:=mDC2 s31B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,32,64,128,512,1024,2048,8192,32768] [1,2,8,16,256,4096,16384] s31C1
 have l5:=lSF2 s31d5 0 [] (dH s31P 2 5 [61312]) c (LN0 true s31T 4)
 exact lSr2 s31B l5
def s32T:=0x88b8d81088b8d810
def s32E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
theorem s32B:bOK s32T R5 s32E=true:=by decide +kernel
def s32Z:=[(808464432,3,[3,0,4],true),(1347440720,3,[4,1,3],true),(4042322160,7,[3,4,1,0],true),(61680,3,[0,1,3],true),(16711935,5,[4,0,2,1],false),(65280,3,[1,2,0],false),(16711680,3,[0,2,1],false),(4278190335,6,[0,1,3,2],false),(2863289685,6,[1,2,0,3],false),(3425946675,6,[0,2,1,4],false),(2576980377,6,[0,2,3,4],false),(65535,5,[3,1,2,0],false),(2694881440,3,[1,4,3],false),(3233857728,3,[0,3,4],false)]
def s32C:=uC [0,1,4790402,40441986,41949826,42998402,76029570,182039681218,40967810,182004029634,5315714,134255234,135828098,109614722,3,4,5,6,7,8,9,34378,98890,66122,2116,73284,73291,2123,8984706,10033282,42539138,72258,12,13,10,33346,33858,66634,9509506,99402,43063938,8985730,42540162,66633,8986242,42540674,66632,42473602,43522178,11,77078146,42475138,8951938,34118274,35166850,33594498,34643074,8953474,34119298,42471554,34083458,34607746,33559682,35132546,42473090,34084482,8949890,9998466,110663298,8951426,71746,72770,73282,99906,6210,6722,7746,38978,39490,40002,40514,4162,4674,5186,5698,36930,69186,37442,38466,32834,34370,2]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[4,11,12,14,15,19,20,21,23,27,31],[0,1,2,3,5,6,7,8,9,10,13,16,17,18,22,24,25,26,28,29,30])
def s32C1:=t16 s32t.cuts
def s32P:=[[0,1,15,16,17,14,32,33,49,2,19,31,4,11,6,13],[34,20,18,3,5,12,21,22,23,24,27,35,70,8,10,36],[92,93,94,95,105,108,132,73,86,96,101,102,103,104,107,109],[110,111,113,114,91,99,100,106,112,117,118,120,122,128,134,135],[136,47,66,71,72,75,78,82,87,97,98,119,121,123,126,127],[129,131,133,181,280,79,83,90,115,25,26,139,140,142,143,148],[179,180,201,202,255,262,74,77,81,85,89,116,124,125,130,137],[138,141,144,145,146,147,150,151,152,154,157,158,159,160,161,162],[163,164,165,166,167,168,169,177,178,182,183,184,187,191,197,198],[200,203,209,210,215,216,217,218,226,241,246,247,254,257,261,268],[273,275,276,283,76,80,84,88,149,153,155,156,170,37,39,173],[174,175,185,186,188,189,190,192,193,194,195,196,199,46,204,206],[207,211,214,219,220,221,223,224,225,227,228,229,230,231,232,233],[235,237,238,239,240,244,245,249,250,251,52,252,253,256,259,263],[265,267,269,272,277,278,282,284,59,285,286,287,290,294,296,297],[303,304,305,306,307,28,30,38,171,40,172,176,41,42,43,44],[45,205,208,212,213,48,222,236,50,242,243]]
def s32d3:=mD WD WP 25 50 [0xb6bf2fd1394bffd223354dfbf2f984dfb6f1dbf4fd22401b24]
def s32x3:=t16 s32d3
def s32d4:=mD WD WP 253 94 [0xf10013f3a4f55f100134f100f70354f1001f71af2ef1001af10f4513afd2250b8bf2cbf0bb24bff0a35f0b4b6ddbf2abf12fd13934bff5f3cb54b6bff5f3adfc,0x9bf2cb4fd226bf2354dfbff0ab3dfb6bf2c54dff1dbf134bf02f9854b6f1dbf0a0fd1592cbac402f98ab6f1dc40ac4fd22703afd15f123f0b4d212fd13934dff,0x1dd21ad2fd2281354fd30d0b8f8401f68af84f4513af72013f9c4fd30ebafd30ffd1b10124fd310baf720f70354fd311ba012fd1a9b24fd22401354f540f0ab3,0xb6012fd1394f1b1f5f35401fd223b3df012f984dfb6f1d014fd31201f6854fd313fd1b20124fd314bafd315f451354]
def s32x4:=t16 s32d4
def s32d5_0:=mD WD WP 364 96 [0xf10013f8254f10fd1530138f100135fd1684f10fd15d01354f10bf135f0b4f10bf03cb54fd316f100138fd317bafd318bafd319baf1001d6af10013db8dcf100,0x138f100135f0b4f06f1001354f10013cb8f14f100138f100135f194c6f1001354f1001c5af100135b24c9f1001354ddbabf023cb8bf1235f0b4f53bf02354fd1,0x69bf1b3fd1a00b8bf0123f3a4f55bf01234bf0f702354fd12f01b3fd12fbfb8fd12f1235f0b4bf23cbab6bf23abf123f0bb24ddbf123f0b4bf1f5f354dfbf23c,0xbadfb6bf238dfbf12c534dfc9bf12801fd1a12354fd16a01b3fd16abf0b3fd16a023cb8bf02cb5b24c9bf02cb54bf0f0a38b6bf02c5ab6ddbf0280fd31a1238f,0xd31b0b8bf012f718f2ebf0128bff4512380123fd1588bf123f958bf023f998f1dbf0138fd1a3012abf0fc5b3bffc41b3]
def s32d5_1:=mD WD WP 341 67 [0xfd229012354f8401d6a01d623f9c4fd13201d6234fd31c01235401fd31db301d6f5fafd31e012a01fd31fb301d6f0aafd320012af7201d6a01d62f688fd13701,0xd628fd32101234fd32201254fd22a0123af1d01d6af7e1d62a0ceb801fd22bb3c40123f3a4f55c401234c402cb5b24c9c402cb54c401f0a38c40b3b6c402c5ab,0x6ddc4028c4f720138c4012f688c4fd13701280123fd10f8fd164c40238f1dc401a01fd1592ac4f941b3c40fd22cb3d2f8401ad20123f9c4d2fd13201234d2123,0xf0bb24ddd2123f0b4d201f5f354d2b8dfd212c534dfc9d2128d2012f7154f2ed201280123fd15b8f9bd21238f1dd201a0fd15f12af46d20b3d2fc21b3fd323f8,0x401afd324bafd325baf84f06b8f840f11b3c6f840b30f11123f9c4c60b80fd326b8]
def s32d5_2:=mD WD WP 372 120 [0xfd3270123f9c4fd1b10125401fd1eb23af72d301ad3012f6880fd1a41238d3f45b801f5f3db80fc6123f3a4f550fc61234f600123f3a4f55f60012340123fd20,0xc540123fd20e8f55012340123fd1a554fd328012380f11f70b3d00b80fd329b8fd22d01ac6fae02b3fd22dfae0afd32afae02b3faed0b801fd210b3f72dc01ad,0xc012f688fd21101238dcf39b80123f9af0b4f14012f9a5401fd32b2380fd1a81b30fd32c1234f1a1235f0b40fd16523cb54012cbf0bb240123fd1a95401f0a35,0xf0b40123fd21454b6f540238b6dd012f0b4fd22e01358fd22e01354012fd139340fd32d1f5f354fd32e0b801f5f3cb8b601f5f38fd32fba0123fd1aa8dff1b12,0x38dfc9012cb4fd226012354df01f0aadfb6012c54dff1d0134f14012f4c5401fd215238f060123fd16b4fd216012354f060123fd1b34f14f06012b24]
def s32d5_3:=mD WD WP 154 58 [0x12cb5fd16b4f45f3412354f39ba01fd33028fd22f013cbafd22f0138012f98af2e012afd33101f0a3afd332ba01f0a35f194fd33301f0a354b6f1d018f72f14,0x13afd334f72b8fd335bafd336bafd337012f688fd338bafd1b201234f7d012f7154f2ef7d0128fc8012f718f2efc80128fd339f451238fd23001afd230f39b8,0xfd231f3912b3fd232f1d01afd233bafd234bafd235bafd227b8fd228ba]
def s32d5:=((s32d5_0++s32d5_1)++(s32d5_2++s32d5_3))
def s32x5:=t16 s32d5
def s32d6_0:=mD WD WP 344 11 [0xf10bf01354f10b8bf0123f82abafd153bf01238bf01235fd1684bafd15dbf012354bf01d6abf0b3bf1b8bf0123db8dcbf0123b0bf01235f0b4bfb8dfbf12354f,0x6bf0b8bf0123cbb0bf0b3b6bf0238f14bf01b3bf01235f194c6bf012354bf012c58bf01235b24c9bf012354ddbad301d6ac3bad0badfba0f34b8b60b80f11b8,0x90b801fd197b30123fd220b0f5301d6238f5301a01fd199d6b301235fd33a4fd16901d62354fd16901a01d62c5a01d6235b24c901d62354ddba0123fd111b001,0x235fd33b4c40123db54c4dc0123b0c401235f0b4c4f06012354c40f34b3c4023cbb0b6c401238b6c40ac40f111b39c40b3c4012c58c401235b24c9c4012354dd,0xba0123fadb0]
def s32d6_1:=mD WD WP 372 36 [0x1235fd2364d2d3012354c3d2b8d2d0b8d21235f0b4dfd2012354dfd2b3d20123cb8f14d20123b0d201235f194c6d2012354d2012c58d201235b24c9d2012354,0xddba01fd160afd1f301b3f8401a01235f9c401238fd13201234d3012db54f06d301238d30f11b3c6d30b3c3012dbb0df0123a0fc6b80fc6123b0f600123db8f6,0x123b00123db5f19490123db540123f3adb40123f3a401235fd33c4f550123db4f55012354f5501234c301fd1362354bac30fd2371b3ba01235fc14c3dc0125,0x4c301235f0b4c301235f1949c301235401f70a0b8fae01b8fae0b301235fd2384dcd0012354dc0f11b3c6dc0b301fd1adafd33d01b30123f9a8d00123f0b4d00,0xf3412354f14d00b3c9d0012340123cb5f0b4]
def s32d6_2:=mD WD WP 393 77 [0xb601235f0b40fd165b80fd16512354f5401235f0b4f540123540123f0bb24dd0123f0b4fd12e01235401fd12db30fd33e1b301f5fa0123fc7adf0123cb8dfb60,0x123b0df012c534dfc9012801fd1142354fd16301b30123f4c8f060f341238f14f060b3f060123b2401fd1352354f6701b301235fd16b40f3412cb54c60f34123,0x8dd0f3412b0f1a0123cb8f1a0123b0f1b0123cb8f1b0123b090123cb8012cb5b24c9012cb5401235f474f0d0123540fd1abb8fd1ac0b801f0aa01235fd1ae4b6,0x1235f194b6012c554b6dd01280fd1151238fc90b801235fd1b34f140f1112354f140125b2401fd15c2354fd16101b3f7201a0123f68a012afd137012a0f1112,0x3f194f7d012358f7d012354fc801235f194fc801235490123f194012f7158012f7154f2e0123a]
def s32d6_3:=mD WD WP 174 12 [0xf2e0125f194f2e0125490fd1af123aba9fd1620b8ba0123bc89c6012340f4512354baf390baf39b80123f97a0123f958f9b012380123f998fd16401238f1d01a,0xf7e01235b24f7e012354f9401235b24f940123540ce1235b240ce12354f4601235b24f460123540fd130b8fd1660b801fc5b30fd22c1b30fc4b8fc20b801fd1b,0xb30fd33f1b3]
def s32d6:=((s32d6_0++s32d6_1)++(s32d6_2++s32d6_3))
def s32x6:=t16 s32d6
def s32d7:=mD WD WP 108 21 [0xbf01235401d6b3c401b3d2bad3ba0123db8c301238dcbad0ba01235f0b4df012354f06ba0f34b80123cb8b601238f14ba0f11b801235f1949012354c6ba012c5,0xa01235b24c9012354ddba]
def s32x7:=t16 s32d7
def s32d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32L:Lw true R5 s32T 9:=by
 have z:∀ s∈s32Z,SP true R5 s32T s:=zS 4 s32B s2B s2L (zS 4 s32B s2B s2L (zS 4 s32B s11B s11L (zS 4 s32B s3B s3L (zS 0 s32B s6B s6L (zS 8 s32B s2B s2L (zS 16 s32B s2B s2L (zE 3 4 s32B s29B s29L (zE 0 4 s32B s30B s30L (zE 1 3 s32B s30B s30L (zE 0 1 s32B s31B s31L (zS 0 s32B s6B s6L (zS 5 s32B s2B s2L (zS 6 s32B s2B s2L (zN))))))))))))))
 have tp:TP true R5 s32T s32t:=mTP2 z
 have c:=mDC2 s32B tp 92 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [16,2048,4096,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,4,8,32,64,128,256,512,1024,8192,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s32C1
 have l3:=lSF2 s32d3 0 [] (dH s32P 0 0 []) c (LN0 true s32T 2)
 have l4:=lSF2 s32d4 5 s32x3 (dH s32P 18 36 [0xc5c5c6c7c6c6c5c7c8c8c7c8cecec5c6c7c8]) c l3
 have n4:49=s32d4.length:=by decide +kernel
 have l5_0:=lSF2 s32d5_0 49 s32x4 (dH s32P 73 13 [0x190b81c5c6c70c8cef0e10f0f0b1c5b9c6b3c7fd007dadbcfdad0cf1c21e1d1d2d1c9dcd2d3cad0cad4c9fd009dad5c90c30e1dbd3d5cad6cf1b2c8baceb4f0,0xe0f0f5f0fd4d6]) c l4 n4
 have l5_1:=lSF2 s32d5_1 49 s32x4 (dH s32P 44 78 [0xc2c32354ddd70e0d7d832d8ddf1df30de1e0dedf45dff30f101f00f112f0111f12b72a11f31b72]) c l4 n4
 have l5_2:=lSF2 s32d5_2 49 s32x4 (dH s32P 121 94 [0xa1f32f130f00010f00f1250f11b75b41b4f01a5a4b2b1b1b2b3f14b62b3f02b620e0bbbcbb0e0bbbcbbb30f140b6010bdbbb7b7be3bebe3daf150f33f15db0f1,0x6f1e3f16cbcfd0de4cb441c211d11f17f1f41f03d24f1ff17f04c90f03dc0f03d3cbf04caf05445533d4df4f05bfbe]) c l4 n4
 have l5_3:=lSF2 s32d5_3 49 s32x4 (dH s32P 58 95 [0xb7b74bfbf4d5d73f04330c300b633f1e332233d6d83f050f34b75b60f35f20b4f21a51e0bb1e0bbbdbb45320f1d1f10]) c l4 n4
 have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
 have n5:226=s32d5.length:=by decide +kernel
 have l6_0:=lSF2 s32d6_0 226 s32x5 (dH s32P 673 47 [0x90e210e0c50c60c70c810e0ce1f0e01010e2f0f0da0db0cf00d0101d11d21c91dc0d30ca0d40d5d6ddd7d8fbac50020901e0b11b30e0902fba030e03353353,0x90fd01dc60e0fbbc70051b81e1b8150e0b20b4fbb040442323004b815c8001bbb0d0101e0bbbb11001e16de0e0bbbb0e010e17dfb1d1f1060f00f11b6f010b3d,0x2b8c9f12bc1bcbcb8ce55f31f32b8b8f13f1477b8b8f02f151e1b51e071e3f331b81c21e2511f16cb11f17f03f04b85dc9d3f05bd0bdbd9f0e22f34f359966f1,0x3f169900f20f210020e060e3f36090c30e2200f14cb00f22f23f3797cab2d4f3871f39f3aaf241b4d55d60f6d05f3b1f17f3c0f220f3dc0dd3243030f6ef02f2,0x320f3e0c4d732f03f210450f6f15d845f15f23f70b0f3ff40f41b6f42f43b0f44c2f45f46b0f47c3f48b0f49f4af4ba3626bd637360303e05b73e0f7152f72,0x361b6010710300fbc335335def723637fbc3e04657bc647460402423234fbd445f734616010a10400fbe233244dff734647fbe4e056fbf52354b0f74f756f767,0xfc03362323345454231e0b10b3370307fc13fc103011335335b5bb1e0b805470407fc24fc204044232311b6bdbbf4cf4df10bdbbb8f04f12f46c3bd92bdbd22b,0xdbd2b3bdbd67e0c37f25f26f451f1807fc3f72bbbbc3c3fc3c3f4e7bd0022c3c3f4ff50a1f77f78f51f481f7915327f7af4f1f7b43131f521f7cf2513217f7df,0x2614513245f50b5bb3613160e0902fc43fc4030e0335335]) c l5 n5
 have l6_1:=lSF2 s32d6_1 226 s32x5 (dH s32P 939 71 [0x4614160e0b20b4fc54fc504044232300b60f7ef7ff80f70f43c2bcb85bcbc55bcbcab4bcbc76e0f53f54c26f420f8116f82f73bbbbc2c2f82c2f556bc1155c2c,0x2f27f289f37f05abcbbf56f83f38bcbb0fc605456f84f270f8532030fc7f530f5703203243f2804506f58f541e0b01011227007290254450b0010e4902040501,0x2001e1f861fc812121fc91411f3f1f7e1212141f872e1f5944f5a2e1141a1b815f5b44f5c04072f06f06141f060402e451e0f401f7f1e2212141af0611f062e,0x1f8844f892212f061f061412e114515454511552521f411f801e2212fca11fca2e2121e36f8a1e021166b75f87a50fcb100f59f5b51f8bf8c21f8d51f5d1b4f5,0xaf5c51e0b19121133b1f8eb7a4730f8ff90021060e530204050030033f91f921220337007231054456677332384f93343030f948463e0be3f8f33f91b1e13e0b,0x9b9f006f4c6b1e1beb13be5aa5b1e1be33be5885b1e55335630307603033b93b93b1b163e043f9033f92b9e13312210340b900b923153e04433443b9e13e1434,0x34343b9e13e1f116f4d6b9e14b934b9e14334b9e11101e0b0101e13e17007033254457010b010010e43020405003003001e0b81504034330403353231e02f8a1,0x121221e1b7141f95230fcc01f016bdbd031622b3e12e1f96447b300b329015445f016bd6b3e12e0b3f97446b3e12e1f98447b3e52e10b6010e290e0f99090204,0x506bb0e3202040f5e060bb00fcd00fce0202040fcf60062e1f9a4462020fcd0402e14613160407fd0334fd0330402e11522b7f97f9a5be0f9b20f960b3f5ff6,0x25fd0f8526f9c7f5e1e0b0101155700723325b2050b0010e43020b205018f8205001e0b11b3f9d33f9e0307f9f3f9f0303f9f1135353b1b1232511f9d11aa15,0x11bebe0fa010be1fa121f9e2be33f613bebe355343e0bebe3f13f296fa27f62fd102343]) c l5 n5
 have l6_2:=lSF2 s32d6_2 226 s32x5 (dH s32P 1293 47 [0xb8fa3040fd104f140f63f2a23b85bcb8fa47400a1060e390e0fd1080302040b400fa2040ab8064417b4b45704470072332b44107667e1f6344f02f53331414f6,0x244fd035fd03542424e12212114e1fa5f15f54554f2afd036422145104303004335315344343e0171bb17b5b010bb114e170072332044b40b010010e4302040b,0x40440e01f33f441f81f551e2f8e14141afd10a11fa64f64fa74f1f44f1f41fd10e1f1f1414e11e0b11b343430304403034113e2533b9b959f64131fd10ff161f,0xa8f65840fd112100fa7321f6648cbf67554e1fa533f17f27a44f6744fd0374fa94e03b934334e033436434fd03844f03f28f6544fd0386bc0416557733557007,0x23325b20106010e43020b20560aa0030053613163faa0307fd0393fd0390305e22210fd11750f195bf5fd11925fab5faa2f68343fd03a2233f61113f68fd03a3,0x550e1220b00160062b11254450e0b01010011b11214150012e0114f191416fac20e0b20b42fadfad4fad0402e04b22b222540e2b6b6fac00200bfbffaefafb72,0xbf42fb04bfbf4224bf2342bf4929fd1206bd31e002101109011fd121130b3141571e031f29129173e106b3b32606006b330154456e0766336fa800b7f20f25f6,0x23220303fd03c33fd03c353533b705220023fb123f21f263f6522fd03d3551316737030ba3ba3313410220400323053e044334330060bb03e1602b0bb1060061,0x33b354450e0b0101001131b31415003113110f36f47f18f4e0fd12400fd125f1e33f1e3fa3f6630e230b60fb203f1e03030fd12703e241413340e0b20b443304,0x3e15332ba3ba00b2fb2b723223e02fb133f22f4f3f67b62e0fd03e2fb323e0ba33223e473e0fd03f22f23f50f2a33fd03f226bd662244037060062b11054451,0x1071010010b112141571e1241224fab1416470307fd0404fd0400402e10522b77fb4b62232fd0415524fb04f6800fd0414220e1550b001600623325b8150e0b0,0x10100113121b815001511fd12a0fd12b0e2fd12c03050500f49f770f8b33f5f5885030fb408055335f8c33f601316030b60902f07030f070303f070053355225,0xf4af780f0700f07fd12d33fd12e58850e230b60805f070305805f07053352e10220200252250f4bf510fd04300fd04354450e24055050e57fb5050077641fb6,0xfb711071010011312140571e041144fb8fb9440a506006233254016766440e0b29040044fb644fb874e0bf4b2e14baba44f3977f56b2e12e1bf44bfb2e12e1bf,0xb24bfb2e52e114310450ba00ba33530543344334bae13e1]) c l5 n5
 have l6_3:=lSF2 s32d6_3 226 s32x5 (dH s32P 771 90 [0x4b2b2fb744fb97343e0bae14434343434bae13e1f3a77f83bae13443bae13ba43bae10010e34e10b01060062332144560e2b0101001131214150e11441e13140,0xe09024030340033533507fb5007740e055f246bcbcb4e1f5d3365aa50470b400b423325b810f2467bcb4e1fd1343365aa5b4e1fae337578b4e65335110a10110,0x9011fd13513120b815171bb1e231f9c1815171bb11fd04411fd136131fd13718157117faf3375785fd044131515153351316370307fd0453fd0450305e2220f3,0xb62255a5a5060760602b12122ab1b1b8a1511071010011b1121b8151f841215f3c7161622b625e17070b22b2920b6825b20506010e49020b2050f7a0205fd138,0x5fd1395fd13a5fd13b52525e2f3df74f7bf852e15844fa952e1fb32544552282252236431be1107101001131b31122115f751e031141e3bebe32143e10760600,0x6b335152216f7c663344327330bf0610f760e63b7002020b40e030040e2bfbf2503e016613370072350b42207f577733442e13363037060032b1153133b9b952,0x211071010011b11213151231e0f3e713162e13370032905033b406100f7d0e290e0fd13c0090022030b40e0230e02355f6f6335504706004133b35b815110710,0x1109011fd13d131b311b811521f5831e15114414165543735570044034baba25b205440610e53020b205300500]) c l5 n5
 have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3))
 have l7:=lSF2 s32d7 226 s32x6 (dH s32P 1726 85 [0x1b5b50b5b50c10c19b0090c5c1c602c7c80b6ce208f0ef0f0ada8dbcfd01b50b51c1001c11d11d21c9dc1d3ca0c10e0c10d4d50d6dd0d70d8c10c10c10c10f1d,0xf30dedfdbcfd07b56b56b5b5b0e1f106f006f116f0167b5b5b0e1f127f317f327f137b0e09b09b0b0f1426f02f15f3362f1686cbf17f036ab0e5f04f05f34f35,0x1b5c17b5b01b519191f0812b5f201b5b521b5b5f211ab581b57b5bbe01e2f361f221f231f377f08117f08f387f39f3af247f6d7f3b7f081f081f081f081f3cf3,0xdf6ef3e6b5b00b5c10b509090f0902b5f6f0b6b520ab5f700b5b580b56b5bbe06f09006f09f3f6f406f416f42f43f4460e2f450f460f470f48f090f090f090f0,0x90f49f4af4bf7112cc122fbd122fbf12129b01912f2bf742e012e0f75f7612e08fc01f101f3f1e12f4c212e0141f4df2b11f2b2e1f2544f262212f2b1f2b1412,0xe1d16f3666b1b162f4c23f182e236f4e3f0ab1b1f0a2332f4ff503f023b6f77f783f51f7932b13b16f0ab193f0ab193b1f0ab13ccf1823233f7a8f7b3f523f7c,0xf7df7e3b71221b6f7ff801b5f53f541cc19191cc3f18f0a1b73f811a381f001f401e223f182f5521f2713cc11cc23323f28f5632cc13cc131cc1232322f0a2e1,0xf83fc62e1f84f8522b39b392f692e3fc72e08d26f2266b3b362e2f552f57446f69b3b3f692e1f5844f862b32b3f69b34b32e11aa188fc81b58fc91819191f2c1,0x23f871b7325aa1f111f411e231f578f5981a5af2c11f2cf5a33f5b5885f2c1315815f2c15833f5c5c9dc6f236f426b8b8646f2748f5984ae3f0bb8b8f0b4f88f,0x8948448f8afcb4cb4b5f8bf8c4b8f0bb88b84b86f0bb894f0bb8944f8d44f5d424f52424f8e4aa1a81aaf8f1aaf901a1a9b0191af1af91124f921a424af0b1d3,0xf011f43f441e2f4e141a4ae1f1a11f1a4f93f944844841f1a18f1a14f1a14fd0ea44f954aaf0b5aafcc5aaf965a59595f6a523f975b7325a8ca6f3766556f4d3,0x365ae3f6a55f6af9833f995885f6a535e33f5e358022fce2fcf020f12f380f2d00f2d2e1f5a44f9802b60209090f2d2e0022f9a02280e12f9b202e0040f5f220,0x2f2d0f2d0402e2f60d4d577f39f45f0c99f0c2332fd0f8f9c3f023b5f9df9e3f88f93379972f9b23b62e237fa0329397f0c993f0c9939f0c93b6b623fa12f613,0x383f293fa23b70b6b6f620b6b6fd1020220b60b69b0090b6f1bfa33b6f0c0b73fd1040b6380d6f31f3af240f1b00f1b23323f89f9430e223b62b620f63032f1b,0x3f1b030f1b02f2a323fa42e0fd1082e0fa522f0c2e09292f6b2e3fd10a2e08dd77f46f6b77f6b2e1f5b44f997e12e2b62fa64472e1f6b44722f642e0088fa78,0xfd10e0a0f32f6d0f2e00f2ef2533f58588508cd08089b00908f2efd10f0238fa8f650b7382fd1125880e230fa68f6680858f2e0305805f2e05335d777f47f0db,0x2b2f0d4f51f2848448f67fa94cb4afaafd1177b2b2747f6348f6684f19787884b2f0db28b24b27f0db294f0db294e22fd119fab4f29424f68facfae4cdf190af,0xaffb00b5fd120fd1210880cd09090cd024fb10b6424f19f0d0f13f3b0cd00cd4f79f56484480e2fa004084f198fd123840cd08cd04cd04e15b588fd124fd1255,0xa88fb2fd12778f0d58b49b495f6c523fb35b732588d877f48f6cb4b4f6cf2633f8658857b4b47f5f33758788fd1238f6cb43b45b45b45335f1df04f3cf49f2f5,0x5f2f522fb42fd12a52e25844fd0ea5f2f55f2f522fd12b2fd12c52e2f2a2544552592b05f2f2fd12d592525e22e052b72282252f30f05f3df4ac0e1233234f8d,0x43f5efd12efb53f523afb6fb7c0e123fa132f643443fb8fb93f293b6fd134fd1352c033c023c044c03c0c0393c0c09228223b73b7b72e3fd1362e0fd1372e0fd,0x1382e0fd1392e09292c42e2c0def34f6ef4bc4e12e13f5c44f953c4e122f612e034432e1c4234432e3b75b74fd13a5b74fd13b5b74fd13c5b74fd13d5b759595,0xf1c3b7c0522dff35f3ef71f1c55f1c233254f5d458f1c55f1c2f6033fa42544525355855f1c5523b722b7]) c l6
 have l8:=lSF2 s32d8 24 s32x7 (dH s32P 40 83 [0xc5c6c7c8d9b0b0d9cef0ef0fdadbcfd0d1d9b0b0d9d2c9dcd3cad4d5d6d9b0d9b0d9b0d9b0ddd7d8f1d]) c l7
 exact lSr2 s32B l8
def s33T:=0xa88ca88ca88ca88c
def s33E:=[(0,6,7),(1,0,2),(2,2,6),(3,2,10)]
theorem s33B:bOK s33T R4 s33E=true:=by decide +kernel
def s33t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,7,11,13,15],[0,1,4,5,6,8,9,10,12,14])
def s33C1:=t16 s33t.cuts
def s33P:F (F Nat):=[]
def s33d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s33L:Lw true R4 s33T 5:=by
 have tp:TP true R4 s33T s33t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s33T s)
 have c:=mDC2 s33B tp 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,128,2048,8192,32768] [1,2,16,32,64,256,512,1024,4096,16384] s33C1
 have l4:=lSF2 s33d4 0 [] (dH s33P 0 0 []) c (LN0 true s33T 3)
 exact lSr2 s33B l4
def s34T:=0x2828282828282828
def s34E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s34B:bOK s34T R3 s34E=true:=by decide +kernel
def s34t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5],[0,1,2,4,6,7])
def s34C1:=t16 s34t.cuts
def s34P:=[[0,1,2,3]]
def s34d1:=mD WD WP 6 12 [0xbff284f6ec44]
def s34x1:=t16 s34d1
def s34d2:=mD WD WP 12 20 [0xbf024c4baf28014f6eba]
def s34x2:=t16 s34d2
def s34d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s34L:Lw true R3 s34T 4:=by
 have tp:TP true R3 s34T s34t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s34T s)
 have c:=mDC2 s34B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s34C1
 have l1:=lSF2 s34d1 0 [] (dH s34P 0 0 []) c (LN0 true s34T 0)
 have l2:=lSF2 s34d2 2 s34x1 (dH s34P 4 4 [257]) c l1
 have l3:=lSF2 s34d3 4 s34x2 (dH s34P 4 4 [291]) c l2
 exact lSr2 s34B l3
def s35T:=0x88b8f81088b8f810
def s35E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,3,19)]
theorem s35B:bOK s35T R5 s35E=true:=by decide +kernel
def s35Z:=[(2576980377,6,[0,2,3,4],false),(808464432,4,[3,4,0],true),(2863311530,5,[1,2,3,4],false),(15728880,3,[1,0,4],true),(65535,5,[3,2,0,1],false),(16711680,3,[0,2,1],false),(2863289685,6,[1,2,0,3],false),(1347440720,3,[4,1,3],true),(3425946675,6,[0,2,1,4],false),(16711935,5,[4,0,2,1],false),(572662306,4,[2,3,4],false),(4042322160,7,[4,3,1,0],true),(3233857728,3,[0,3,4],false)]
def s35C:=uC [43582592,1,66112,2,3,4,5,5702,65606,7,66624,104008,73289,10,0,2635,3659,43063947,9509515,12,40967819,7413387,8951947,9,8428171,9476747,8952971,76062347,8953483,42473611,2121,3152011,137894539,42474635,2104459,3153035,42475147,2658955,3183243,9474699,109614731,110663307,8951435,2659979,137892491,109581963,110630539,42473099,72267,72779,101963,38987,39499,6,40523,6219,6731,7243,7755,37451,38475,4683,5707,2123,3147,11]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[4,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,5,6,7,8,9,10,16,17,18,22,24,25,26,28,29,30])
def s35C1:=t16 s35t.cuts
def s35P:=[[1,3,5,6,4,13,9,2,23,19,15,14,16,30,11,50],[8,67,70,73,37,59,65,66,68,69,72,75,24,25,53,7],[71,74,79,80,36,61,64,12,76,77,82,83,86,94,29,136],[48,49,55,57,63,0,78,81,84,85,17,87,88,89,90,91],[95,97,98,20,102,103,108,110,111,112,119,120,122,127,131,132],[47,51,52,62,92,93,96,99,100,21,101,105,106,109,22,114],[116,118,123,124,32,125,126,128,129,130,133,134,135,141,142,147],[58,60,18,104,107,113,26,115,117,28,121,31,33,35,38,39],[137,42,43,138,44,45,139,140,46,143,144,145,146,54,56,10],[27,34,40,41,148,149,150,151,152,153,154,155,156,157,158,159],[160,161,162,163,164,165,166,167,168,169,170,171,172]]
def s35d4:=mD WD WP 57 105 [0xfd22501354dfc9bf2cb4dff1dbf134f53f1d0154dff1dd213401fd340354fd2392cb5b24fd23a01cbaf1d0fd341354f1d0fd342b3]
def s35x4:=t16 s35d4
def s35d5_0:=mD WD WP 374 87 [0xf1001c5354f100135b24c9f1001354ddba012f825b24c9012f8254bf1235fc14c3bf23cb54bf123fc78dfbf23cb8dfbf12c534dfc9bf128fd16a023cb54bf02c,0xb5b24c9bf02cb540123fd1588bf023f998f1dbf0138fd1a3012afd19fbabf0fc5b3f53012c58f53dd0128fd22a01238f1d01d6af7e1d62a01fd22bb301fd343b,0x3c402cb5b24c9c402cb54f1dc40138012fad5b24c9012fad54c3fd2291238d21235fc14d2123fc754dfd212c534dfc9d21280123fd15b54f9bd21238f1dd201a,0xfd15f12af46d20b3fd20b01b3d2fd166b8d2fc2b8c60123f9c40fd1a412354f7e123db80123fd1a58c3f2e0128fd20f01238fd344ba012f9acb8f14012f9a8f,0xd21201238c9d0012cb4f0dd0012340fd1a812354fd3450b80123fd1aa8dfc9012cb4dff1d01340ce2cb5b24]
def s35d5_1:=mD WD WP 89 37 [0xf4602cb5b24012f93cb8f0d012a012f98cb54fd23a013a01f0a35b24dd01f0a354fd346fc912a0123fd34780123fd23b8f39bafd231f391238fd232f1d01afd2,0x33bafd234bafd235bafd3481235b24fd239ba]
def s35d5:=(s35d5_0++s35d5_1)
def s35x5:=t16 s35d5
def s35d6_0:=mD WD WP 389 37 [0xf10013540123f82a01235fd1684c3bf12354dfbabf023cb8bf012c538bf01235b24c9bf012354ddbaf53b8fd169ba01d62c5a01d6235b24c901d62354ddbac40,0x23cbb0c4012c538c401235b24c9c4012354ddba0123fadb001235fd2364c3d212354dfbad2012c5ad201235b24c9d2012354ddba01fd160a01235f9c4c6d3012,0x3540123db5b24dd0123db540123f3a4f55012354f5501234c301fd1362354bac301235fc14bac30123f6f54c30123cbb0c301235f194c3c6012354c301235b24,0xc3dd0123540f70afae0b801235fd238401fd1ad23540123f9a8d00123cb8f14d00123b0c9d001234fd12e01235401fd12db30123fc78df0123cb8df012c534df,0xc901280123f4c5401235fd16b4f1a0123cb54]
def s35d6_1:=mD WD WP 234 88 [0xf1a0123540123cb5b24012ac9012cb54dd0123a0123f93801235f474f0d0123cb54f0d0123b001f0aa01235fd1ae4b601235b24b6dd012354fd115b3fc90bafc,0x9b801235fd1b34f140125b24f72013540123f68a012afd137012af7d01235f194f7d012354f2eba0123bc8f451238f390baf39b80123f97af9b012380123f998,0xf1d0138f7e01235b24f7e012354f9401235b240ceb8f460b8f46012354fd166ba01fc5b3fc201b301fd1b0b3]
def s35d6:=(s35d6_0++s35d6_1)
def s35x6:=t16 s35d6
def s35d7:=mD WD WP 108 21 [0xbf01235401d6b3c401b3d2bad3ba0123db8c301238dcbad0ba01235f0b4df012354f06ba0f34b80123cb8b601238f14ba0f11b801235f1949012354c6ba012c5,0xa01235b24c9012354ddba]
def s35x7:=t16 s35d7
def s35d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35L:Lw true R5 s35T 9:=by
 have z:∀ s∈s35Z,SP true R5 s35T s:=zE 0 1 s35B s31B s31L (zS 4 s35B s17B s17L (zS 1 s35B s25B s25L (zS 4 s35B s3B s3L (zS 0 s35B s33B s33L (zS 16 s35B s2B s2L (zE 0 4 s35B s30B s30L (zS 4 s35B s2B s2L (zE 1 3 s35B s30B s30L (zS 0 s35B s6B s6L (zS 1 s35B s34B s34L (zS 4 s35B s19B s19L (zS 6 s35B s2B s2L (zN)))))))))))))
 have tp:TP true R5 s35T s35t:=mTP2 z
 have c:=mDC2 s35B tp 66 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [16,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,4,8,32,64,128,256,512,1024,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s35C1
 have l4:=lSF2 s35d4 0 [] (dH s35P 1 2 [218]) c (LN0 true s35T 3)
 have n4:10=s35d4.length:=by decide +kernel
 have l5_0:=lSF2 s35d5_0 10 s35x4 (dH s35P 57 78 [0xbc07717b6bd1b67b60bc4bcbd74be14be23c4201b7132b71dab51311026770c5f54b62233bdb7]) c l4 n4
 have l5_1:=lSF2 s35d5_1 10 s35x4 (dH s35P 19 27 [0xbfb82b80b3cc1712577c6c032bf]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have n5:82=s35d5.length:=by decide +kernel
 have l6_0:=lSF2 s35d6_0 82 s35x5 (dH s35P 956 120 [0xef20656565650e5bcb6bdbe6e01710e9b7c523326361710e73343430066b0746576e011bfb51166466466b856626272b55b07b5b56c6b51e1662b56266c0566,0xcdce070e040db005b815715c00e1c7c84bc0dc0416cdcf00d0ab6b7332030dd1b5c70de4016d104bdc54cec8032016b1be3210010570df00df112332151e155d,0xfdff00f0110010570300f3743341151e035f373e041f0214f00230f03f04109f19131411f1a2321133f01007e047e05177159900d2f057574900f1b737561d27,0x54790f057327071e30ebf06f0723321e30e933434300f1c17daf08f0817f1dc41614f08f08c417dac4f1ef1fc41e0b512f1ef1ef09f0a0f3804321f20f090f21,0xf063030f391c40f0b0f22401f0cf07432f0a03201f0d67607077449009100123326361313f0e03093f23f233f23030441212447f3a2416f0e2f2418232131132,0x113231ed5e52e1c1e12e51e10530300c243341151e25335c233c23e11e135353c23c23e1151e95e135533c2c2367066165776b0b00707e066955990090110233,0x2632bff1d63614103093f3bf3b0303341413e026900170b861637f3c618f257f3d62901632213161213132131171ea544545b3753354e1f5543443430ef401e1,0x81e20e543431e30305f3e3f3e0304e0242116760707722900949f26410016e0131f0ff100909d3e00d302d32e2b222112b241f0f8297f3ff112f277f284216f1,0x4b2b2211b2f402e03b22f11b2b2f401e10350f2900311233451e0353f293365b0772b020707e0663e1900949f2a40110c6f1f362121090330f410f413e54131,0x12397f2bc061f1223223233cdf091122f562f2c2313131223e21133f4222cef0af1233f421e3550505c9e00c90112e1423561310ed4e02420e071757]) c l5 n5
 have l6_1:=lSF2 s35d6_1 82 s35x5 (dH s35P 797 115 [0x770570600610012332576656563098230302c7d2330f2d0f2eb9e1f1322f1420200288008f2f8b9c8f05f11f1244f43f432230b90320230f3008f13392617193,0x90303e1802f143931160940300f44400433f27339f443e00e150e2cc55cc5e10ef20ccf31ccd45361310eb33434300af31b93203020b380302b1d432301e071e,0x471e1544545b3453354e1f57434434377057060060110233265776446456463358b36b07764464564633f455449498b3b3453394e1f5843443436131390309f4,0x63f46030440202443e0b93f47223300f473440ef205e12e10e52e15e161610ef202e3420e55e12e10ef402e145450e542420e52e10e9137e0027060064f48641,0x15766563361130220f49003e020043f25933f493e01610eb3343321ed5e52e1f4a9f4a92e577057060064f4b64011065776e25652e16b0776e2f4c6f322e15,0x66959592e1f4d6f4d62e56161990309f15e00f1502e10240440b0706006411421126f204422cf961714e122909040402e0002f334f4e4f4f4f504e22424d0f03,0xf1bf2148842e1f2c248842e1428242e0133b2330b070600612211341f046e0f246336e1b2b2613239f2d30f51f34320f2e33791e096b0339009022003409f0b9,0xe0b333440b0706006411413316f0c4e13366d1961714e333900940040330220b0703006133141126f0d332e0323617122332290030330200422]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s35d7 107 s35x6 (dH s35P 1362 116 [0x50e5a0e2bc0e0b60e080e0bd0e02010e86156be16156b710e5c50ecbfb8c6c0010110e21001e7510e250505051d50e11e081e0cd1e021e0ce11d50d50d50d5,0xdbc7c8dc0e01e07b00e1657b0557b05572557b0520011070600161616161050e0d605cf0550505d60d60d60d60d0ddded10010ebf000e080e0f010e020e270e,0x41e1f021e2f0310ef20f04f19f1ad268b4408f054b0504840404f161e0423f1b483261616141e0868116131544f164854533f064844f164f164344343151e781,0xe85e5101e0015e28c1f1781f17101e00f17c1f17c11b418f078f1c112f1d1e1f1ff091168860f0af386b0506b460606b41e062f20f216c3f3926be161f026161,0x681e186161566b45f0b585f225f0c8b46b4b46b46b468f0d8f0e1e10115f3a1e10f241e00101f521181e0f3c1e021eb81e15445455453354e1f52434434322c3,0x202f252e002e00202d72e0f3d2e081e0616161616161e02e011566d75f265f0f2e1d76d762e1d72e2f102151eb21e45e135532332101e00153f29f53323321f5,0x3101e002332181e2f3f1c312e030c3f113b0503c360306d8383f273c3381e06b7161f0361613161221e12566d83f2853233236d832d833d822f2a33f2b21e101,0x51e001e00101f351e0f121e081121ef0025e52e1f35c9f35c92e50e01050e7455453350ea80e0f2c0e020e380ef0043430c555cf0ba00585f0b5f2df2e519b05,0x1f265f2850e380098988090980ba09ba009ba00ba0ba0e18f13f148f2ff30f3129d4f45f48920e010e050e5a0e2f4b00ba0e0f4c0e020e150e25e50e7b30eb8f,0x328f334b0581f4e4188f4ff5098ba480e14f360e0423f5148320550f360054584f0f3350e39800b303094040f3603043f344830e01050e75e12e10e5a0e2f590,0xe1f5af5b0e18f5c0020e720eb2e10550ca00535f2232332f5df5e313b0510e2903002002e230ca020309ca003ca002332383d4383f5f0e310e050ebf600e0800,0xca0e5355323320eb20e72332e21f612122f62f6322ca220e12f182e0f642e080e1550f18005f065f0c52e10e29090022002f180f18020202e1bfdbd0f04d944d,0x942212f654148842e1f2a2d944d9402f66204248842e142402a4d92f67404e124244282e18242e0b8c7ddf19ae13f07f0d32332f68f69313c3f6a1ae13f13f14,0xf323f342332f6b03d430f6cf6d3ae132a33a2aa303aa0282382e23884881418f6e408f6f48804840404cb42238ac6c8def1acb44cb48842f1033f2b2cb44cb48,0xf2f84823324844cb424344238282e11212f70202f712e002e00202b122a2e0c0dcd1d2b1e13f1cf0e32e1b1e13f30f3332e13b1b132e1b12e382]) c l6
 have l8:=lSF2 s35d8 24 s35x7 (dH s35P 40 75 [0xbcb6bdbebbaabbb7c5bfb8c6c0cdcebbaabbdbc7c8dccfd0dddebbabbabbabbad1f00f01f02]) c l7
 exact lSr2 s35B l8
def s36T:=0xaacceec4aacceec4
def s36E:=[(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,3,19)]
theorem s36B:bOK s36T R5 s36E=true:=by decide +kernel
def s36Z:=[(3435973836,6,[3,4,2,0],true)]
def s36C:=uC [0]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[2,6,7,9,10,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,3,4,5,8,12,16,17,20,21,24,26,28,30])
def s36C1:=t16 s36t.cuts
def s36P:=[[0]]
def s36d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s36L:Lw true R5 s36T 7:=by
 have z:∀ s∈s36Z,SP true R5 s36T s:=zS 2 s36B s13B s13L (zN)
 have tp:TP true R5 s36T s36t:=mTP2 z
 have c:=mDC2 s36B tp 1 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,64,128,512,1024,2048,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,8,16,32,256,4096,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824] s36C1
 have l6:=lSF2 s36d6 0 [] (dH s36P 2 5 [61186]) c (LN0 true s36T 5)
 exact lSr2 s36B l6
def s37T:=0xaaaaeac8aaaaeac8
def s37E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s37B:bOK s37T R5 s37E=true:=by decide +kernel
def s37Z:=[(15728880,3,[0,1,4],false),(4027576335,6,[0,1,2,4],false)]
def s37C:=uC [0,1]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[3,6,7,9,11,13,14,15,17,19,21,23,25,27,29,31],[0,1,2,4,5,8,10,12,16,18,20,22,24,26,28,30])
def s37C1:=t16 s37t.cuts
def s37P:=[[1,0]]
def s37d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s37L:Lw true R5 s37T 6:=by
 have z:∀ s∈s37Z,SP true R5 s37T s:=zS 4 s37B s2B s2L (zE 2 3 s37B s22B s22L (zN))
 have tp:TP true R5 s37T s37t:=mTP2 z
 have c:=mDC2 s37B tp 2 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [8,64,128,512,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,256,1024,4096,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824] s37C1
 have l5:=lSF2 s37d5 0 [] (dH s37P 14 14 [4521196125163521]) c (LN0 true s37T 4)
 exact lSr2 s37B l5
def s38T:=0x9898b8989898b898
def s38E:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,13,29)]
theorem s38B:bOK s38T R5 s38E=true:=by decide +kernel
def s38Z:=[(4042322160,5,[4,3,1,0],true)]
def s38C:=uC [0]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[3,4,7,11,12,13,15,19,20,23,27,28,31],[0,1,2,5,6,8,9,10,14,16,17,18,21,22,24,25,26,29,30])
def s38C1:=t16 s38t.cuts
def s38P:=[[0]]
def s38d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s38L:Lw true R5 s38T 6:=by
 have z:∀ s∈s38Z,SP true R5 s38T s:=zS 4 s38B s20B s20L (zN)
 have tp:TP true R5 s38T s38t:=mTP2 z
 have c:=mDC2 s38B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,128,2048,4096,8192,32768,524288,1048576,8388608,134217728,268435456,2147483648] [1,2,4,32,64,256,512,1024,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,536870912,1073741824] s38C1
 have l5:=lSF2 s38d5 0 [] (dH s38P 2 5 [61200]) c (LN0 true s38T 4)
 exact lSr2 s38B l5
def s39T:=0x88b8d89888b8d898
def s39E:=[(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,5,21)]
theorem s39B:bOK s39T R5 s39E=true:=by decide +kernel
def s39Z:=[(4042322160,7,[3,4,1,0],true)]
def s39C:=uC [0]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[3,4,7,11,12,14,15,19,20,21,23,27,31],[0,1,2,5,6,8,9,10,13,16,17,18,22,24,25,26,28,29,30])
def s39C1:=t16 s39t.cuts
def s39P:=[[0]]
def s39d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s39L:Lw true R5 s39T 8:=by
 have z:∀ s∈s39Z,SP true R5 s39T s:=zS 4 s39B s16B s16L (zN)
 have tp:TP true R5 s39T s39t:=mTP2 z
 have c:=mDC2 s39B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,128,2048,4096,16384,32768,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,4,32,64,256,512,1024,8192,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s39C1
 have l7:=lSF2 s39d7 0 [] (dH s39P 2 5 [61345]) c (LN0 true s39T 6)
 exact lSr2 s39B l7
def rT:=0xcceccce00aaa0a22
def rE:=[(0,0,1),(1,1,3),(2,9,13),(3,3,11),(4,3,19),(5,1,33)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0xff00ff00ff00ff,8,[1,2,0,4,5],false),(0xaaaaaaaaaaaaaaaa,9,[2,3,4,5,1],true),(0xf000f000f000f,5,[4,1,0,5],false),(0xa000a000a000a,3,[5,1,4],true),(2290649224,3,[4,3,2],false),(0x2222000022220000,3,[3,5,2],true),(0xcc00cc00cc00cc,4,[4,5,2,0],false),(0xf0000000f000000,3,[1,0,5],false),(0xaaaa0000aaaa0000,5,[3,2,5,1],true),(0xf0000000f0,3,[5,0,1],false),(0xa5a5a5a5a5a5a5a5,8,[5,1,0,4,3],false),(0xcccccccccccccccc,7,[5,0,4,3,2],false),(0x8888888888888888,5,[5,4,3,2],false),(0xaaaa5555aaaa5555,8,[1,5,0,2,3],false),(0xcccccccc33333333,7,[1,0,4,2,3],false),(0xffff0000ffff,9,[1,5,0,2,3],false),(0x888800008888,3,[5,3,2],false),(0xf0f00f0ff0f00f0f,9,[1,5,0,2,3],false),(0xf0f0f0f00f0f0f0f,7,[1,0,4,2,3],false),(0xff00ff00000000,4,[1,2,0,4],false),(0xff000000ff,5,[2,5,0,1],false),(0xffffffff00000000,6,[1,2,0,4,3],false),(0xf0000000f0000,3,[1,0,5],false),(0xf0000000f00,3,[1,0,5],false),(0xf0f00000f0f,5,[3,1,0,5],false),(0xaaaa00000000,3,[1,2,3],false),(43690,3,[2,1,3],true),(0xc3c3c3c3c3c3c3c3,6,[1,5,0,4,3],false),(0xff0000ffff0000ff,9,[1,5,0,2,3],false),(0xffff00000000ffff,8,[1,4,0,2,3],false),(0xaa00aa00aa00aa,5,[1,5,4,2],true),(0xa0a00000a0a0,3,[3,1,5],true)]
def rC:=uC [141331367104,0x83a004b98500,0xc3a008a98500,0x83b148018500,0x12f982211a04b0a581,83352978624,83353010368,0x12f982209a02a92581,87552505775360,0xd93683a0100,13559791808,0x6f03283a0100,73282,3,4,5,0xec9a64b0a501,6,137987200,51139717989632,7,73288,0x8022e4b98500,141276316864,2114,9,2259815626,210061853888,73927819,140257625280,0x3c2211a04b0a541,0x182211a04b0a541,0x43e609a04b0a541,37452,141332415680,0x84ec9a64b0a541,141332939968,138018944,141370196160,0x43660884680a541,83256443085,151509337294,0x8b314201830f,16,149290582737,42446456017,3249291,0x182209a02a92541,139720754368,0x43e609a02a92541,139722327232,2198666,103725212865,99916,0x436608826812541,0x436608846812541,100730002,103650795713,71505125569,73221174042881,14633533632,75131382444171585,103217234112,103754105024,83350290639,87453620897039,87453620896527,42446488271,138019968,83353011392,103217235136,138020480,141308856000,36049650895,0xce9ae8220700,19,101322368,150425177792,73300,145326223,51205718417665,109679755,0xe50808a9810f,0x6e8808a9810f,206198932175,66638,176167563,20,2,42566287,74032267,145329290,34370,174105231,173017226,211572852431,169446017,73165417490177,74023563,74318,0xe18b26b82701,177740427,211560825551,9291,82567097262849,8779,113917862593,72267,44696719,36364426454273,87460142515471,99413,0x6aa364b0a501,22,45745295,78775438,34404435151,44112523,8,149866251456,137518220480,139128833216,3144,214818129089,112331914,0xe00b24b0a501,137584280768,137585329344,211661456576,36395631551745,0x609a04b0a501,0x619a04b0a501,47916876992,217568609472,36397242164481,136938624,0x608844b0a501,0x610844b0a501,78775442,206295368896,0xe39824b0a501,51232059204865,83259163855,117619950799,42476186502415,3147,0xce884680a501,0x60884680a501,136970368,0xed982680a501,67669,12,83256444111,79208077,111740046,145851023,33653391,149283766991,211560792783,49589703484673,0x8d0806a98511,0xc19a06a92501,0xc09a06b92501,0x8d0866a98511,145851025,23,12098703,24,218540639439,41372714193,83256508623,0x6c9a00b92501,40469137,41518225,145294478,111713789121,34941248705,103499,35845841691905,34505065681,0x609a02a92501,0x619a02a92501,35847452304641,36115678417,0xc00822a92501,0x608822a92501,0x610822a92501,136414336,51230414546177,0xcf9802a92501,145294482,211571311311,218540672207,217467978959,41512108239,218546864335,3212430,65614,83256443087,178811602639,206261789889,207872402625,13530899649,14604641473,47890638017,102302866,0x608826812501,0xce8846812501,0x6e8846812501,0x608846812501,0xed9826812501,0xce9846812501,87453620864273,98389,0xed98a6812501,0xe018a6812501,0xe198a6812501,41452175,83256443599,25,14574722767,66642,0xeb3006292501,0x8e9a8a50810f,76024974,5205,101294209,103650271425,0x8e9b6a50810f,71448502465,139759583424,171016338,103252361408,0xe60a2a50810f,0xe78a2a50810f,87453599301903,0x6aa326a0810f,0xed9aa6a0810f,73152967844097,73165852745985,76153486,76160142,0xeb982209a101,73302778421505,0xe50b6870810f,0xeb982211a101,175626617537,73336131002625,41372746959,41372746447,98386,71448495809,0xc936278810f,0xd936278810f,0xe136278810f,0xf136278810f,42446488783,33686159,72274,0xae10a211a301,109609617,184793203409,73221174043905,73335058310401,217570739392,73152967845633,26,0xeb90a211a701,109610641,32852,35259023,73336130929921,100798080,0xe810a6088501,142216832,0xe810a6108501,0x6eb004288501,0x6eb064288501,0xe09b04288501,167813775,0x8e9b44288501,0x8f9b44288501,167846546,0xaeb204298101,185321261248,73165407093505,0xa3b204298301,2136,12427333312,185299766976,102343809,71506175169,109712522,151476805327,83256542415,83256541903,43565752015,117049003712,0xe810a2a98701,0xe010a2a98701,41550479,175678097,18,107083,78427726017,34505064655,35578806479,105808142529,107595,47892668609,78494834881,167811727,34404401359,71515513025,146376321,47894241473,35479191759,71516561601,218515382465,27,47858065601,211560792271,116534640847,116535689423,69194,67658,185322709185,218609754305,207872336065,33856,71438443201,214849561281,46272094913,80631833281,113917829825,186395927233,46272619201,80632357569,79302272,112231040,71448928961,105808667329,6731,145851036,14003741377,82723218113,116546085569,33344,117082956481,47860163265,105842221761,47892669121,71514989249,144736896,71516037825,216965587649,43614863,206261723841,21,207872336577,216999142081,146310272,78427727041,71448405185,111682689,101450,107082,8778,78494835905,34404402383,71515514049,44663953,112731265,35479192783,111707793,39517,47894242497,71516562625,101745792,47858066625,45712529,211560793295,71438443713,99410,102245505,218609755329,218549028047,206261724353,207872337089,185324807361,185264080079,71515514561,47894243009,103728817857,71516563137,105876301505,79208081,218576201409,218609755841,207872337601,175678095,173146240,103725179585,33686671,80639730369,134317184,214849594049,167905920,80631866049,216997077697,152036221633,186395960001,80632390337,12193408,206806491841,11,11052161,103090267329,111805585,5706,104700880065,111805583,80542737601,35445580993,78395253953,104701928641,152013153473,47860196545,99392,114432189633,115505931457,113358447809,98368,35512165569,79266944,145327232,146375808,111747835073,135365760,135890048,103157900481,103694771393,104231642305,104768513217,132174,78494868673,207880758465,116546208975,44696704,206808065217,35510068417,144988832975,35542574273,136446080,103725180097,104798921921,131648,144990405839,35544147137,35259537,136447616,133696,134720,41480750287,103650731201,104187602113,132178,218607690945,210017756353,217534997697,47883789505,168335503,111680234689,34471511249,33653905,36082123985,48329467073,175669903,117048943809,111707791,34178191,135755,35226769,40469649,111681283265,33654415,116513121473,206203069633,207813682369,117082498241,112787530945,113324401857,145327249,103123854529,103660725441,104197596353,104734467265,116008756417,12100751,34210959,35259535,134356111,173047951,33373,111706255,145260687,34111631,40403087,111780897985,111781946561,137807,206270178497,207880791233,177767055,210028274881,33588879,206808097985,112756367,207344968897,145262223,208955581633,109126785,33686684,35005736129,35542607041,41451663,104262083777,104798954689,105872696513,103726261441,141066895,35007308993,141591183,35544179905,39879311,103726785729,104263656641,105874269377,43549327,35467633857,103650239681,104187110593,117072012481,116535665857,117072536769,103650763969,104187634881,217533457601,47882249409,214849627329,216460240065,210017789121,150962513089,152036254913,83256509649,47883822273,214851724481,216462337217,14599922881,11116673,12165249,44671105,12521078991,173047953,114526552271,111157377,115600294095,148886290639,30,3150,13057949903,116137165007,117210906831,151570645199,144591323343,145128194255,42048979151,69836929,43659591887,111706257,40403089,99922,98894,34907726017,35444596929,47792627905,48329498817,71414948033,47892669633,99918,131662,34941280449,207813714113,131136,13532964033,137806,138318,71513514177,210026209473,212173693121,41480126671,185255174337,116535697601,47923101903,41480650959,71438540993,132160,218607755457,185322283201,185261392079,102342785,71506174145,100794496,101318784,218609852609,206261821633,212643381455,207872434369,214253994191,11112065,177738457793,186328916673,71438541505,175591498433,177738982081,186334085839,175669905,186335658703,71573283521,171573888,184753431233,175768192,47955157697,71414949057,103650272449,41480127695,103650796737,41480651983,71438542017,33871,71505126593,217474172111,186394976961,100795520,34907727553,35444598465,71414949569,35478152897,111806080,34974836417,35511707329,45712015,103694313153,104231184065,209994753729,105841796801,185255175873,71438542529,218576299713,141592207,42501775,99406,206261823169,212643382991,98382,207872435905,214253995727,103650722497,210017747649,31,14541265615,71549093057,71550141633,71515538625,71516587201,211572890831,71505052865,218607682753,71505577153,71506101441,145327247,216428741825,206228194497,100928,207838807233,116033881281,145268367,117107623105,177773199,103660748993,41484327119,71505117377,74322,214818193601,100796544,218576289985,4170,207872426177,47957770945,82319082177,152036278977,47883846337,71506166465,214818194113,40502415,40501903,82823447745,47927887041,214818194625,11353497295,12427239119,44664449,69830273,12964110031,68682,14037851855,136266,135242,67146,11144832,214818195137,41550991,206228260545,207838873281,42507919,13598001857,116677216961,117750958785,167879313,14671743681,144802432,134749,116668828353,117742570177,167873152,144804480,116670401217,117744143041,206806518465,167910016,171580032,150972992193,152046734017,13534038721,12197504,171974953665,178408956623,173585566401,180019569359,82319084225,169386641,171976526529,178410529487,173587139265,173577177793,82309122753,215453108929,215989979841,100949,151030172353,152103914177,146284673,44572801,45097089,177307777,17,112730241,111681665,44662927,112205953,45711503,8921217,76554369,33652879,34701455,101195905,102244481,69738625,103293057,104341633,34611841,98897,101720705,11117697,45097601,98895,78652033,111157889,44139151,112206465,45187727,69739137,103293569,44573825,45098113,145851535,111158401,10,44139663,44663951,112206977,45188239,45712527,29,9970817,99409,76555393,33653903,34702479,34612353,100672641,101721217,69739649,103294081,42566799,104342657,43615375,44574337,107089,111683201,44664463,112731777,45713039,101197441,39505,40529,69740161,103294593,41553,42577,109093505,167813761,169386625,131665,101229185,101753473,78684801,111190657,44171919,112239233,45220495,12100737,132177,78685313,44172431,111191169,111715457,45221007,112239745,112764033,132672,76588161,109094017,110666881,34645121,141689999,100705409,133184,101229697,101753985,102278273,11084929,98383,12133505,44639361,131151,34383,32847,111748225,33359,4683,112796801,110175361,110699649,34153601,34677889,100738177,101967,101455,101262465,101786753,102311041,103359617,104408193,106561,12091535,146382977,32849,112754831,109682817,14,34185345,141066383,34709633,141590671,101818497,40927375,103391361,42500239,34185857,34710145,33361,167879297,169452161,69837441,171549313,173646465,111707279,33873,112755855,12166273,44672129,145261711,34186369,141067407,34710657,141591695,39879823,101295233,40404111,41452687,69837953,11118209,12166785,44672641,78227073,34186881,141067919,34711169,34385,101295745,40404623,101820033,40928911,69838465,103392897,176194177,167910031,34636417,101220993,40508047,101745281,41032335,111182465,44178063,111706753,44702351,112231041,45226639,112755329,45750927,145261697,146310273,12197007,111182977,111707265,44702863,112231553,112755841,45751439,101221505,40508559,101745793,102270081,69764225,138319,168859791,12157057,44662913,145266831,78217345,112820353,101286017,40409231,69828737,103383169,176259713,177832577,169384591,101810817,102335105,41458319,69829249,104432257,43555471,171541121,145327233,146375809,44663937,145267855,69829761,104432769,79208079,99905,11050639,12099215,103384705,176228993,98880,132175,131663,177801857,167840385,169413249,111217281,137792,42575,112265857,41551,138816,176261761,177834625,169386639,167873153,104434305,43557519,146378369,12101263,111715983,12160641,8257,99407,8769,0,9281,9793,99919,41537,42049,74817,107073,107585,108097,33345,33857,98369,38991,98881,39503,99393,68161,100929,101953,1,15]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[1,5,9,11,17,19,21,23,25,27,37,38,39,42,43,46,47,50,51,53,54,55,58,59,62,63],[0,2,3,4,6,7,8,10,12,13,14,15,16,18,20,22,24,26,28,29,30,31,32,33,34,35,36,40,41,44,45,48,49,52,56,57,60,61])
def rC1:=t16 rt.cuts
def rP:=[[14,15,20,25,12,17,88,0,75,13,18,43,118,103,358,87],[415,52,111,105,107,329,64,24,37,21,165,167,302,5,29,151],[79,113,96,219,266,308,593,68,342,92,85,38,461,226,462,148],[86,428,90,16,405,6,303,58,93,108,152,89,175,135,33,606],[217,401,510,1023,290,177,221,95,156,145,257,850,101,155,311,8],[338,123,102,251,166,225,347,114,439,42,122,150,200,521,669,51],[194,34,48,57,67,361,364,456,884,400,639,28,577,202,356,59],[69,84,279,560,71,73,504,191,324,372,1046,176,204,270,407,619],[1055,198,867,1057,23,78,81,416,507,764,1051,1054,502,559,1050,1098],[99,128,269,480,561,874,1045,1065,1088,50,65,403,413,432,525,581],[1097,36,1106,56,1193,94,246,765,1047,1074,1082,1099,1107,53,1166,1180],[117,1210,144,195,1013,1056,1072,1073,1081,1084,1091,1117,1125,1149,1178,1188],[1195,1200,1049,109,1146,129,314,505,766,805,878,993,999,1059,1075,1112],[1120,1129,1133,1134,1140,1141,1150,1156,1179,1186,1048,1171,1190,139,1238,162],[203,205,227,565,711,712,797,843,864,866,992,1006,1008,1021,1035,1053],[1063,1066,1083,1095,1113,1127,1132,1136,1142,1189,1199,1176,1187,1192,1196,1205],[1220,1241,1262,1269,1270,1305,1383,201,433,436,500]]
def rd3:=mD WD WP 85 25 [0xb406ca4b1cc6f614b1cc6f624b4cc6ca4b406fd23c4b4f3db564b4b96f244b4bb6ca4b506fd23d4b4f73b564b4b96f354b4f566ca4b4b96f2c4b4f56624f56fd,0x16c6b24fd13a06ca4cc6cab24]
def rx3:=t16 rd3
def rd4_0:=mD WD WP 363 87 [0xb506f17bc4b4b106f9d4b4fd13b6234b401ca74b606ca54b6b962bc4b4b106f574b4b606ca4b5cc6f3234f03cc6274fd16dcc6234f03bdcc274b1cc62f264cc6,0x23f614b1cc1f6174b4b1cc6b74cc623f624b4fca6234b1cc1f6274b4cc1caab506f32bc4b4b106fd16e4b401fd23c74b4b106fd16f4b4fd23e6234b1f580f857,0x4b4f3d62ab4b506f244b4b962bc4b4f3dbd274b4f3db51ab4b91f24ab4b106f614b4061ca4b4b1bb6b74b4b10b306fd23d274b4f736b3b4b506f354b4b962de4,0xb4f3eb1624b4062ca4b406ca74b4b1f000ab4b106f624b4b106ca4b406cab74b406ca4b4b1f00064b4b1f000b74b4b10f4874b4faf0624b4b1b9b3b406f01b74,0xb4b962f014b4fd1b46234b4f1cb8b4f42b9624c0b401ca4b4b96234b4bd0ca74b40d4b3b4f150b3b4f561b3]
def rd4_1:=mD WD WP 351 69 [0xb4b91f2c749b606ca4b6bb6ca54b6f73b56ab6b96f35af56b66caafd170b96234b6b96f2c54fcbcc6234f03062f6349f03b9624f03062fd17149fd23ff036249,0xf0306f614f9e623bc4b4f9e623406bcbef2349f3db56349b96f24a9f3fb96abb6bcbeb740baf3d6bcbe7406bcbefd1724f000bcbe74f0006bcbe4f000bcbeb74,0xf48bcbe7406bcf86ab962bcbe4f3db563bc4b96f24b3fd24062b3f3fb96b3f1c62b3b9baf3dbdbcbe74bd0bcf86acc623f234cc623f5c49fca6234b4b106f23,0x4b4906ca49bb63a90b89f73b56349b96f35a9f87b96a9f5663ca49b96f2c34fcc06d574fccbd0b3bb61cab24b1bb1b2fb04bb1cab274061cab24fd24112b274f,0x73b561b24b961f35af56612af56fd16c6354f5661cab24fd13c06ca5406cafd242b24]
def rd4_2:=mD WD WP 160 17 [0xfd349063ca4fd16c06cab240ce61ca406cab2f474b406cab24b1cc6b2b74b4b106f9f4fd13ab96234b9623fd1734b9623fd2434fd244b96234b961f2cb24f2eb,0x962afca623ab962bcaf0cb5cc634f0cb506bc4c0f5612b24c0f561caac00ce1ca4c0b91f2cb2401cafb17401cafd1b5a01cab2fb24cc1cab274b1cc1f69ab9ce,0x1f2cafd34af2f2b2a]
def rd4:=(rd4_0++(rd4_1++rd4_2))
def rx4:=t16 rd4
def rd5_0:=mD WD WP 410 34 [0x62bcf88740623bcfb340d423bc74f270623bc49b9d96234012fd34b374062f083bc40123fd34c740fd1b62f08389c7b96234d7f1c13574f1c12fa0b28d7f1c1,0xf0e354f1c1fd2453574fd174f1c12b2801f0e3b2f694f1c1f0efd245354fd174f1c1f0e2b24f1c1f0e2fa08fd34d1f0e238f0dbb623b74f0df000b3f0db96234,0xf0df0306274f0d0623fd2464f891235fb04f74f5802374062f17bc8b501b3b4b506f17349baf30bd02bc74b4bd02f3c8b40623f9d4b4fd13d06234b4b106f0a7,0x4b4b506f0a34b4b1017f9d4b4fd13b12374b6b1065f9d4b6fd13b623549b506f0a34b913fd247574ccce23f138b6f5dcc238cc12bcf138b6bdcc2bc8cc123fd2,0x488cc123fd1b78b6f58cc238b6f5d02bc8b6f58b8b6062bcb74b6b5062bc4b6b912bc74fd13eb6b8b4bdf4d238b4bd02de8f2af580238b4b1062f134b40623f5,0x74b4b101f5774b4b6b106b74b4b6b96234]
def rd5_1:=mD WD WP 398 124 [0xb6b1f580274b4b601ca8cc12f8a38f5dcc12ab1ccce128cc62f3238bdccb8b5cc1b3f03cc128fd16dcc123accfd24923f268bdccb8cc6b8cc623f264b1cc12f2,0x674cc123f618b4b1cc628b4cc623b74b4b5cc6234b4b1bdcc274b4b1cc17b74cc123f6274b4fca1238012f8abc8b4b1f5d028062f32bc8bd0b8b501b3f030127,0xf434b4b106f3274b4b506f3234b4f0306274b40623fd16e4b4fd16d06234b4b1bd0f3274b4f03bd028b4b1017fd16e4b4fa106274b40623fd16f4b4fd24a0623,0x4b4b106f8574b4b506f8534f580f852374b4b1bd0f858b4b1017fd16f4b4fd23e12374b406f2428b4062bcb74b4b5062bc4b4bd0f24274b4f3d1ab4b501f24ab,0x4b912bc80623f26f4340f2f23f2674b4b1062f434b4fd17506234b4b10f2f274f58023f268b4b1062f264b40623f614b4b101f6174b4b1bb128b4b101d18]
def rd5_2:=mD WD WP 413 105 [0xb401f75274b4b1061b74b4b961234b4b1bb6274b4bb623b74b4b5bb6234b4b106d174b4b506d134b4f7606274b40623b74b4fb406274b4b1d8068b4b5d80634b,0x406f35274b4062deb74b4b5062de4b406f75274b4b1062f4e4b4b1062f4f4b4b1062b74b4b10678b4b1068cfb4b10674b4b1b50624062fd1b8374b4b506234b4,0xf0002374b4b5063b74b4f0906274b40623f624b4f0006234b4f00023b74b4f090628b40f482374b4b96b3b4062f018b4fcd06234b4b5b9b3b4b8b4b5062f014b,0x4b106274c0b4b101b74c0b4b91234b4b1f580274b4b1bd07b74cfb4b1bd074bd02fd1b838b4f09bd028b4bdb9238b4bd02f018b4b10fce28b4f3eb11ab4b1017,0xb74b4012ca74b4b10d428b4b101f628b4b101ca8b401ca7b74b401ca74b4b10d47b74b4b1f150ab4faf01274b4b1b9b3b4f090d4a]
def rd5_3:=mD WD WP 394 115 [0xb4f09f150274b401f017b74b4b912f0174b4fd1b41238b4f42b9128b6b106f575490623f5749b6b106b749b6b962349b601ca74b6061ca54b6b1bb65b74b6b10,0xb3b6f7362574b6b506f3554b6b962de8f3eb6b1628b6062ca8b606ca574b6b1f000ab6b106ca54b606ca5b74b606ca54b6b1f0006ab6b1f0005b74b6b10f4857,0x4b6faf06254b6b1b9b3b606f015b74fd11bb962354fd170b506234fcfb962354b6b962f018fd24bb96238fd24cbaf42b6b9628c0b601ca8b6b96238b6bd0ca57,0x4b60d4b3b6f150b301f01fd13fafd170b91238b6b91f2c58f03062bc8cc62f1638bdccb8fcbcc12ab4fcb06234f030627f1e4f030fd1761274f50f0306a9f03b,0xb1a062f163f634f0306f1f2749f03bb6a9bb623fd17749f03062b749b962f16349f03b506249f0306274fa1ba9f03062fd24d49f03062fd24e4]
def rd5_4:=mD WD WP 400 110 [0x9fd34e062349f51b890623f2349f030d42749f03b91af030127f634f030127fd17149f030fd34f2749fd23ff031a9f0301f6180623bcfd1404f360623f5c4f36,0xf8b06234f369b9b3062bcfd141740623bcf634fa20623bc40fd24f23bc74f9e1b8b40623f634b4fa206234f580f1f2374b4f9e1b39bb623f6349f9e6f1f2349f,0x9e6a9fd2500b89b96f1fa90623fd2514bdfd14223bc74f8c062a062bcfd1008bb623bcf054fd1b906238062bcbe80623bcf23401bcbef2374906bcbeb749f3d6,0x23749b506f24349f3fb50689b9623bc49f3dbd23749f3db51a9b91f24a9f3fb91abb12bcbe801d1b3061bcbeb74b96123bc4bb62bcbe74bb623bcb74b5bb623b,0xc4fa3623bc74062bcf778fd3500623806d1bcbe8b506d13bc40623bcb74f8d623bc74062bcfd1788d806bcbe8b5d8063bc406f24bcbe74]
def rd5_5:=mD WD WP 381 104 [0xf3f06bcbe74062bcbeb7406bcbe7806bcbe8cf06bcbe74b5062bcbe4f3d623bc740623bcfd1724fd2520623bc4b506f24a0623bcfd17140623bcfd2534f3fb50,0x63bc4062bcf37740623fd2548fd1ba06238b50623bc4f00023bc74b5063bcb74f000623bc4f00023bcb740f4823bc74062f78ab9623ab5b9623bc4bafd13e623,0xbc74fd3510b806fd1bbb3fd1bc06b3fb5fd14306234bb623bc74062bcbe8c001bcbeb74c0b9123bc4bd0f24bcbe74f3fbd0b3bd0bcbe7b74cfbd0bcbe74f3dbd,0x23bc8bd02bcf378fd1babd0238bd02f78bc8bdb923afd13ebdb8f3d1bcbe801bcbe7fd17240d42bcbe740d4bcbe7b74f150b801bcf867401bcbe7b74b912bcbe,0x74f3db513bc80fd3522b3b91f24b30fd3532b3fd2401b8f3fb91b301bcf377b74fd354012374cc623f058cc623f054cc123f2374]
def rd5_6:=mD WD WP 418 101 [0x9cc623b749b5cc6234cc123f5c749fca12389b506f32349fd175062890623f6140623f05fd2554b4b1062f054b40623f234b4b101f2374b49b106b7490623f62,0x4b40623f5c49fcd06234b49b9b39b1f580274b4901ca8f8c0623f0549fd256062349b9623f1e49f51bb62349f5106d189f51d806890623fd2574f500623f234f,0x509b9623490623fd2584906d53f0549d706a9bb623f234906d1a9d806a9063be890623fd25949b1063f2349bb123fb049bb1d53749d7bb1a90613ca49f000d42,0x349bbfd25a23749bb623fb049bbfd25b23749bbfd25cb39bb623b749bb63be89bb623f4e49b1bb63b749bbf0023749bb623f5c49fd1bdbb62349bbf00b39bbf0,0x23b749bbf4823749f8bbb62349bbfd14423749bb6d5a9d7bb6a9fa3623b740623fd25d74062f77a9062f77b749fd14502374]
def rd5_7:=mD WD WP 399 75 [0xfb60623b749fd146062349fd355062749b5d80d1349063beb749b106389f0002d1349b96b39f8d623b749f38f0002349fd356062749f1cd862349d8b9b39d8fd,0x146068906debeb7406fd35723749f736b39b506f35349f87b50689b9623de49f4d623b7490623fd1be49b106beb749f0003be749f00063be49f0003beb749f09,0x6a90f483be749063f8689b9623be49fd25e062349f3eb1b39f3eb390623ca49063ca749b1f000389b1063ca49063cab749063ca49b1f0006349b1f0003b749b,0x10f483749faf062349b1b9b3fcc0623749b5f0002349b9623b749063f0189fd1bf62389b9623da49f8bb96234fd1799b89b9623f014fd25f9b962349fd260b89,0xf42b8062fd11d37406d5b3fd17a06d5ac09013ca49b962349bd03f86749bd03ca8fccbd0238]
def rd5_8:=mD WD WP 379 110 [0x9fb7b92374bd0d5fd11dafd17abd0d5a90d43ca89f150b39f561b30d42fb8389f15fd1bf2a9b9d4b39b9fd1c0b39b91f2ca9b9f182af5e01fd11dafcc01d58bb,0xfd14612354b1bb1d1b274f76bb12afb4bab1bbd81abb1f352abb623fd11e8bb1f752b28bb613ca54b1bb61b2b74f1c6123b24fd261bb12b274bb13be5fb04b1b,0xb13abb123b281fd35823574b1f64bb1b28bb12fd262af5912fd1c158f79f591beaf79f5912b28b1f59bb1abb1fd2632abb13f8658fd264bb12b28bb13ca58b1b,0xb1b27b74cfb1bb1b274b1bbce128b1bb1f25b28b1f0cbb1afd11fbb1238f09bb12b28bb12f01abb1d53fa48c0b9623b240623fd1c27401f35d1b280613ca54b1,0x61b2b74fd241123574f73b561354f73612b274b961f35354b5061f35b24f87b961354b9612deb24b912deb274fb9b10628f3eb1612b24]
def rd5_9:=mD WD WP 402 122 [0x612cab24061cab274b1f0001ab1061cab24061cab2b74f56613ca54063cafd2428fd16c063ca8061cab24b1f00061ab1f0001b2b74b10ce618b106b2f478b4b,0x106b28b101f48b274faf0612b24b1b9b8b1cc62b274b4b106f258b101fd265b28b1061b2f9f4061f01b2b74f2e062acc623a062bcafd13cb962354fd17bb9623,0x4b96f7a23b24b9f206b3b9612f018fd17cb96238b9623fd26654b9623fd2674fd17db9623b24b961f2c354f42b9612b24c0b91238b9ce61234b9623b2f474b4b,0x9623b24fd13ab506234b50623fd1734f2eb5062b24fcd06238b5ccb8b5062bc8b4b506f2534b4f0cb5068f0ccc62374cc623f218f0c062bc8b40623f9f4b4fd1,0x2006234fd26806d5574fd26906d538fd26ad706a0fd359237f2240123fd35a74fb9b91238b9123fd11e8c0f3eb112b24c0012ca8c0b101ac0f5613ca54]
def rd5_10:=mD WD WP 395 53 [0xc001cab24c0b10ce1b74c0b1b912b24c0b912f018c0b9fd1c02354c0b91f2cac0f42b912b24b961238c0b9ce123401cafa5574b101fb17b74b9123fb174013ca,0xf7b8bd01cab28cfb10fd14718b1bdcc2b28b4b1bd0f258b101fd26bb28bd023fd1c280fd35b1238012fd35cabd0fd1b62af0cbdccb3bdcc23f218f0cbd02bc8f,0xd26c01be7b740d41cab27401cafd1c358013cafd17e8f1501cab28b101fd1b57b740ce1ca7401cab2f47ab101b2fb2b74b101b2fd26d74b1cc1b27b74b101b2f,0x6274b401cab28b101fd26eaf5201caab1cc12f218b4b1017f9f4b4b101f6974b101f697f494fd35db101274b1fd17f12b28fd35e0f2fb3b1fd17fb8b1fd26f0f,0x2faf52b10f2f2801fd18037b74fd13ab912374b9123fd1738fd35fb91238fd270b912b28b5b91f2cafd271b91238fd181b912b28fd271fd181b9128b91fd2722,0x3b24b9123fd24374fd244b91238b9123b2fd2734b912fd274b274]
def rd5_11:=mD WD WP 95 39 [0xf42b91f2cb274baf42b9ce12afd360b912b28b4b91238f2eb912b28b9123b2fb24fd182b9123b24fd1b4123b274fcabab912bcab912fd183af0cb5cc138f0cb5,0x1bc8cc123f6980f2f23fd12180f2ffd3612b28]
def rd5:=(((rd5_0++(rd5_1++rd5_2))++(rd5_3++(rd5_4++rd5_5)))++((rd5_6++(rd5_7++rd5_8))++(rd5_9++(rd5_10++rd5_11))))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 413 3 [0xf2701235f5a490d92f083749c7f27028012f8857f4a4012bcf887490623abb123f885b001d1b39fa3123b09012f778b401237fb340123bc890623b090d423740,0xce1237fb3490f332374d7f2701358f2701f17ab4f270123b0f270123bcb09f2706234f270ce12374fd36201235b00d9623bcb09fd3630123b090123fd364b090,0xd92d13b090d9623b749b50d962349b9d912374b9d9612354c0b9d9b3b9d91357b74b91fd184235740123b2fd365b00fd366123b2b0fd185b1012b0b1012f6ab2,0x8fbab10128b1012fd15ab0f120d4258f3b0d4238f12b91258f3bb91238fbab912354fd275123574f1201d5af1201257fd1224fd367f1201274f1201fd10658fd,0x275f1212af1201f57af12012fd3688f3b01d538f3bd701af8701f6a358d7ba012fd3693b2b0fd36a012c18012fd36b38012c1fd183801d5fd14835b0d701b3fb,3002]
def rd6_1:=mD WD WP 433 37 [0x12f3cb27f5a4012f08f3cb274012fbc35b0b4012f3cb090623abb123f3c5b00ce12f3cb0fd36c1235801f17f08b30123fd36d801f173fbd8f30012bcb0f8d12,0x357f5a4012fd1863574012fd18635f5a4012fd186354012fd149b274012f083af380123bcb0012fd36e35b00123fd1237f5a4b4012380123bc89b50123b0b101,0x2b27b00ce1238012f08fd186354012fd276b274fbe0123bc8c7012fd36f3b0fd370c7012801f0af0835b0b4012f083b0012f083bcb09062f08349012f083b740,0x12f6b3fd12374b1012f08b2b0012f083fd123b74fd27701f083574012f083fd371b00ce12f083b0fd3720b8d701f0835b0b4b1c7012b00123fd3735b09f03c70,0x12b0c70623bcb0c7012bcbeb09012fd3743b090123fd375b09c70623b749c7b506234c7012fb83749c7b91289012fbc89c701d589c7d70189fd1c40128c7b961,0x2354c0c7b9b3fbb01d5357401d5fbcad701b3]
def rd6_2:=mD WD WP 423 74 [0x12fbc3fd37674c701fd37735b0fd27812a0123f21b2fd0f240123fd3788f1c12357b74f1c123fa0574f1c1f0e235b74f1c1f0e23b274f1c1f0e235da4fd279f,0x1c123574fd174baf1c123b2b0f1c12357da4d701f0e357401f0e2fa0b2b001b3b91f0e235401f0e23f21b24f4401f0e23b0d701f0e354fd279f1c1f0e2afd174,0xbaf1c1f0e23fa0b0f1c1f0e23b2401f0e2fa08fd2781f0e235401fd379f0e23b24fd37a01b30123b2fd37b74f29013b2f69b0fd37c0123b2b0f290f2fb3bb623,0xcb5b74f0dbb62374f0d062d1af0dd80628f0d06237b74f00023cb5b0f0d0623b0cff0d062374b9623cb54f0db506234f0d062fd27a374f0d06fd27b28f0d0623,0x7fd27c4b91fd1c53574fc3b91b3012fd37d38f0d0d4237b74f0d0d42374f8912357b74f89123f7c5b0f0d0f332374cff8912358f0db9123b0b9123f7c54fd1c6,0xb91238f0df0301274f0d01237fd2464f89123fd1c7574f89fd27d1238fd37ef89b8fd37fba]
def rd6_3:=mD WD WP 449 72 [0xb401237fd27e401f173fd187574b40123fd187b001fd38035b0b4f74bd02380123fd3815b0b6fd3820238012f17bcb0b4062f1738b4b501ab6b106f175b0b6b5,0x6f173549062f173749b501abb12f1735b0b5061f17354c0b50b3fd14ab101274fd14af12b8b401237fd122401f0a3fbd574b40123fbdb0b4f30bd023b0b6fd3,0x830235b001fd38423b0b406f0ab3b401237f9d4b4fd13d012374b4b101f0ab0b4b501f0a38b606235f9d4b6fd13d062354b6b106f0a574b6b506f0a354b6b101,0x57f9d4b6fd13b123574906f0a23b09b501f0a8bb1f0a235b0b5061f0a35401f0af6c3574c0b501f0a354fd13b123574b5b91f0ab3b5013fd2478b6ccce23b0b6,0xcc12bc8b6cc123f268b4cc1237f4a4b4cc123f1374b4b6bdcc23b0b60ce2bcb0b60ce237f434b60ce23f2674b40ce237f4a4b40ce23f1374b4b6f5d023b0b601,0x2bc7f434b6012bcf2674b4012bc7f4a4b4012bcf1374b4b6bd02bcb0b606ab6012bc7b74]
def rd6_4:=mD WD WP 413 128 [0xb6b5012bc74b6012fd1248fb5b60128b4f4d123b0b4012de8b4f2abd0238b40123fd248b0b406237f4a4b4b10128b4fd125012374b40f18ab401fd106ab401fd,0x14bab40123fd1b78bab40623f138b40623f134b4b1012f1374b40123f57b0b4b6b1062b0b4b60623b74b4b6b506234b4b6f5802374bab4b6b1bd028b4b6b1017,0xb74b4b6b912374ccceb3cc12f32acc123f268b4cc6238b4bdccb3b4b1cc128b4cc1237b74b4b5cc123740ce12bcb00ce1237f4340ce123f2674b4012f8a3b0b4,0x1237fa64b4f5d012374b4b10ce12b0b4f5d023b0b4b10ce28012f32bc8012f3237f434b4062f32374b4bd0b3b4b101f32b0b4b501f3238b4f03012b0b401237,0xfd16e4b4fd16d012374b406f85ab4bd0b3b4fa1012b0b401237fd16f4b4fd24a012374b4b101f85b0b4b501f8538b4062bcb0b4bd0b3b401f2428b4012bc7b74]
def rd6_5:=mD WD WP 426 102 [0xb4b5012bc740123f267f434b406238b40623b0b4bd02378b40f2fb3b40f2f2374b4b10127f434b4fd175012374b40fd24923f26b0b4bd0b3b406b3b40623f264,0xb4b1012f2674b40123f61b0b4bb123b0b4012d1ab4b10612b0b406123b74b4b5061234b4bb62374b4062d1ab4d80628b4062deb0b4b10628b406cd238b406237,0xb74b40623b0cfb4062374b4b5b8b4b506234b4062374b4012f6cac0b4b1012b0c0b40123b74c0b4b501234b4f5802374b4b1bd028b4bd0cd238b4bd0237b74cf,0xb4bd02374b4b5b8b4b10fa712b0b4b10127f4e4b4b1012f4f74b4b10127b74b4b1018cfb4b10174b4b1b50128012fd1b83b0b4b5012ab401cd37b74b40123f62,0x74b40d4237b74b40d42374b4f150237b74b4b501ab4f090128b4f0901274b40f33238b401237b74b4fcd012374b4b5b9b3b4b8]
def rd6_6:=mD WD WP 471 43 [0xb4b5012f0174b4b8f4d12357f4a4b6bdf4d235740123fd27f80123fd27f54fd385f4d1235749f4d123b0f4d12357b740123fd1be574b6b10625f4a4b6fd12506,0x23549fd125012374fd125061235401fd1063f1357401fd14bb3901fd1063b0901fd14ba90f182ab6b1062f1354b60623f57b0b6b101f5757490623f13490123f,0x577406123f5754c00b80123f57fd1c8749b6b1062b09b60623b749b6b5062349b6b1017b749b6b912374b6b1bb125b0b6b101d18b601f7528b6b10615b74b6b9,0x612354b6b1bb62574b6bb6235b74b6b5bb62354b6b106d1574b6b506d1354b6f76062574b606235b74fb4b6062574b6b1d8068b6b5d806354b606f352574b606,0x2de5b74b6b5062de54b606f752574b6b10625f4e4b6b1062f4f54b6b10625b74b6b10657b0b6b1065b0cfb6b106574b6b1b506254062fd2803574b6b5062354b,0x6f00023574b6b50635b74b6f09062574b6f00062354]
def rd6_7:=mD WD WP 394 125 [0xb6f000235b74b6f090628b60f4823574fd11b06b3b6b9b8b6062f018b5fd11b062354fcfb5b8b6b5b9b3b6b8b6b5062f018c0b6b1015b74c0b6b912354b6b1bd,0x57b74cfb6b1bd0574fd281bd0238b6f09bd028fcfbd0238b6bdb9b3b6bd02f018b6b10fd1c928b6b1fd14c0ab6b10fceaf3eb6b11ab6b10d4ab601ca57b74b6,0xb10d4ab6b1f150ab6b1b91257401cd3fd13f8b501b30123fd3867b74b6f090d42574b6f09f150ab601f0157b74fd11bb9123574fd170b50123b0fcfb91235b0b,0x6b912f018fd24bb91238fd24cbaf42b6b9128062f163bcb0f030128cc12f1638012f1637f434b4062f16374b4bd0b3b401237fd1774b4fcb012374062f1637f1,0xe4f03012af030128012fb83740fd17612f16af5006b3f50f03012b09bb12f16389f030612b006f1f2f163b09bb6b39fd38706289062f163b749b5062f1634]
def rd6_8:=mD WD WP 431 35 [0x906fd2822f167490623fd188b09f03062f16b09f030623b09f03062b090623fd17749fcb062349062f16374c09f03012b09f03bd023b09f03bd02b090d42f163,0x89f030127b749b912f163749f03b5012b09f03b3f0301f1fafa1f0301a9f030fd388b39f030127fd24d49f03012fd24e749f510123b09fd389012b090123f238,0x9012fd38ab00123fd1897f1e490623fd189749bd0b30123bc7fd18a490623b090fd38b23749b50123fd18a40123bcfd1407490623fd140490123fd140b74f360,0x623bc74f36bd0b30fd38c1237f1e40123fd38d8f3606238f36bd0b3f3690623b74f369b5062349fd38e02374f360123f5c8f36f8b0123b0f369b9b306f1f23bc,0xb0012bcfd141b00123bc7f634fa20123bc74b406f1f23b0b4bd0b3b401237f634b4fa20123749bb1f1fa9012fd2838906123f6349bb6f1f23749062fd2838906,0x23fd141b09fa10623b0906f1f23f634906a]
def rd6_9:=mD WD WP 383 75 [0x9fa206f1f2349fa2068906f1f23b749b506f1f234906f1f23749bd023fd141b0012f1637f63490fd24ff1f23749f9e1b39f9e1a90d4f1fb39fd25001a9b91f1f,0xa90123fd251b0fd142123bcb00fd38fbafd126bd0b30623bc7f1e4012bcbe8f3f01238f510123bc74f8c01280fd176123a0fd176b3f5006b80623bcf05b00623,0xbcf054012bcbef05740123bcf23b0012bcfd100b09bb123bc89bb6b39fd1b90623b09062bcbeb0906f2423b09f3f06a90623bcb749b50623bc490623bc749bd0,0x2bcbeb09bd0f2423b09f3fbd0a901bcbe7b749f3d123749b501f24a9f3fb501890d423bcb09b91b39fd13e123b0901fd1bba9fd1bc01abb6123bc8bbb8c006b8,0x12d1a0612bcbeb006123bcb74b506123bc4bb623bc740f65ba062d1af38062ad8bafd1b9ba]
def rd6_10:=mD WD WP 377 73 [0x62bcbe7406f2423bc80623bcfd188b0fa10623bcb0f3fba06cdb30623bc7b740623bcb0cf0623bc74b5bab50623bc40623fd124bc740623bc7fd18b4fb50623,0xbc74fd143baba012f6cb3c0012bcbeb0c00123bcb74c0b50123bc4bd02bcbe74bd0f2423bc8f3fbd0b3bd0cdb3bd023bc7b74cfbd023bc74b5babd023fd1248f,0xb5bd02380fd16712801f24bcbe8f3f01b3012bcbe7b7401b3cf01bcbe74b5012b3f3d123bcb0fd3900ba0123bc7fd1724fd2520123bc74b501f24a0123bc7fd1,0x7140123bcfd25374f3fb5013bcb0f2b012a012bcf37b00123fd2548fd1ba01238b50123bc801cd3bc7b740d4123bc740d423bc7b740d423bc74f15023bc7b74b,0x501b30f33123bc740f33b3012f78a0123bc7b74b5b9123bc74ba0f20bafd13eb8fd3910ba]
def rd6_11:=mD WD WP 424 126 [0x123fd1247fd18b401fd1bb3bc74fd1bc01b30fd28412b30fd284b3fb5fd14301238cc123f05b09cc62389bdccb39cc1237b749b5cc12374012f3237f1e49062,0xf323749bd0b39b501a90623f43490f2f23749fd17501b390623f26490123f61740ce1237f1e40123fd3928b406238b4bd0b3b4b10128b4f510123740ce123f05,0xb00123f05fd255b0b40623f05b0b40623f054b4b1012f0574b40123f23b0b49b1062b0b490623b74b49b5062349f5802374b49b1bd0289b10ce189b10ce8b49b,0x1017b7490123f6274b40123f5cb09fcd0123b0b4f8bb8b49b9b39bdfd142a9fd1421237b749bd02fd2853749bd023fd286b0fd126fb7023b090123fd25880623,0xf05f1e40123f23780123fd1008f8c0123f05749bb1237f1e49f510612349bb6237f1e4906cd23b09b506a906fd14d23749f5106a9f020623f1e49f8c062374]
def rd6_12:=mD WD WP 420 114 [0x90623f0549bb623f1e49062d1a9d8062890623deb090623beb09b10623b0906fd14da9f5106a9f51062349f8c0623f1e49b8c09f51012349bd0fd14d23749f51,0xbd0a9f8cb890123fd257b09fd2560123b09b91237f1e49062fd2873740123fd1caf05b090623fd1cab0f500123f23b0f509b506234f509b912374906123f2349,0x623f2374fd18c90623b090623f05b74cf90623f05490623fd1007490623f05da49bb623f0549062d1a9d8062890623deb090623beb09b10623b090623f05f23,0x490623b0fd18c90623f05490623f05fd1004c090123f2349013bef237490123fd259b09b1013f23b090fd28823f05b090fd28823f23b09f150b390fd39323f05,0xb090d4b390f33b390fd394b390f18b3901d5a9d701a9bb12d13b09bbd81289bb123deb09bb6123b749f64bb123749f59b89f79b89bb123beb0]
def rd6_13:=mD WD WP 441 88 [0x9b1bb123749bb1237b74cf9bb123749bb1237da490d42d1374901d13beb09b101d13b090613beb74901f752374906123f4e49b10613b749f000128906d4a9b96,0x12349061d53749d706189f64bb6289f59b89f79b89bb62d189bbd86289bb623deb09bb623beb09b1bb623b09bb6237b749bb623b0cf9bb623749b5bb62349bb6,0x237da49fa3623749d80b890623f77b09062890f652d13890f65623b749062fd3953749d802d18906d13beb09b106d13b09062d13b749b5062d1349b506890623,0xfd18d749f760623b090623b749f8d623749062d1a90623fd149b09f38d8023b09f380623b749fd3960623749fd397b890623fd178b09fb40623b09d80623b749,0xd806f0e2349d8063be749b1d8063b09b5d8062349b5d806b090623fd289749062debeb0906f3523b09f8706a]
def rd6_14:=mD WD WP 409 54 [0x90623deb749b50623de49f4d623749062fd18ea906fd1cb289f2a0623b7490623fd28a749fd1cc0623b09b1062beb090623beb749063be7b09063beb0cf9063b,0xe749b50623be49fd28b062374906f75a9b10623f4e49b89b10623f4f49b89b10623b749b10637b09b1063b0cf9b1063749b1b5062349062fb8374ba90623f378,0x9b506234906cd23b7490623f5c749f000623b09f000a9b50623b749b50689f02062a9f09062374fd1cd90623b7490623f5cb090623f5c49f000623b749f00062,0x349f00023b749f0906b39fd28c062374906f48a90b390623f7889f8b0623b09b9b390623f0189b50623da49b5f8b062349b8fd1799b5b89b5b9a9b89b50623f0,0x1490623fd28d749fd1440623b09fd1440a906d5b3906d589d7062a]
def rd6_15:=mD WD WP 415 78 [0x9d7063749fd28e062a9062f8e8906f8f2890623beb0c09013beb749b1062374c09b1013b74c09b912349fb7023be749b1bd0289bd03be7b74cf9bd03be749b1f,0xb7023b09b1bd037b74cf9b1bd03749fb70cd28bd02fb889bd023f3789bd0cd23b749f09bd023749bd023f78b09b5fb7023b09bdb9a9bd023f01890fd39823b09,0xbd0d5b39bd0d589d7bd02a9d7bd089f02fb702a9bd02f8e89bd0f8f289b101be7b7490d423be7490d43be7b749f150b39f0901a9013f86749013be7b749b9123,0xbe740123fd399b090fd1ce2389d701a90fd28f2afd39a01b39b10fceb39b890fd290b3901d5a9f3eb112a9b10137b749f3e1237490123ca89b10d423b09b1013,0xcab09013ca7b749013ca749b10d437b749b1f150a9faf0123749b1b9b3012fb837b74fcc012374]
def rd6_16:=mD WD WP 393 105 [0x9f2b0123b749013f377b0fb60123890d4cd237490d4cd23b749f150b39fd1bf1237b0fd1cd9f150237490d423f5cb09b50d423b09f09b890d423fd18fb09f020,0xd423b09f09f150a90f33123b7490f33a9b9123789013f0189f8bb912374fd1799b89b9123f01b0fd25f9b9123b09fd260b89f42b89b91237da49b50f18237490,0xf181d589d70f18189012fd127890f18d589d70f18a90f182fd127a9f6d0d589d7f6d0a012fd11da01d5b3fd17a01d5a9f5eba9fbbd7018bb1fd25a235b0bb612,0x35fb04bb1fd25b23574bb1fd25cb3bbd81b3bb123f778bb12abbf651235b74bb6b8f64bb123574bb1d13be8b1bb1d138bb123fd18d8f76bb1238bb12d13b2b0b,0xb12d135b0bb123fd1498bb123fd1788fb4bb1238bbd81235b74bbd81f0e2354bbd813be574b1bbd8138b5bbd812354bbd8123b274]
def rd6_17:=mD WD WP 421 43 [0xbb12debe574bb1f35238f87bb1b3bb12deb2b0bb12fd18e358bb1fd1cb2abb623b27f224f90bb623574f40bb623b0bbfd1cc12358bb613be5b74bb1f7523574b,0xb61235f4e4b1bb6135b74b1bb612b274bbf001235b0fd1bdbb612354bbf00b8bbf001235b74bb6123b2b0bb1f4823574b5bb6123b24bbfd144123574bb61d5ad,0x7bb61abb123fd39b8fd261bb1238f64bb1235fb04baf64bb1fd2912354f6412fd1cf3574f64bb13be8b1f64bb138f64bb123b2b0f7912fd1cf35b0fd39cbb12a,0xbb123fd2628f591fd292238f59123fd2938f79f591238f59bb13be8b1f59bb138f59bb123b2b0bb123fd1c15b0bb12abb1fd39d23afd39ebb1b3bb12fd39fabb,0x1fd2632af79bb12be8f79bb12b2b0fd3a0bb12358b1bb12be8bb13be57b74cfbb13be574fd264bb1238b1bb1357b74cfb1bb13574b1bb12b2b0bb123f3758bb1,0xcd235b74bb1cd23b274fd1bdbb1235b0bb123b27b74]
def rd6_18:=mD WD WP 421 114 [0xf09bb123574fd3a1babb123f788cfbb123b2b0bb123f015b0b5bb123b2b0bbce123b0bb1f2523b28f0cbb1b3bb123f218f44bb1238fd3a2bb1235b0bb1d5b3bb,0x1d5ad7bb12b3d7bb1abb12f8eb3bb1f8f2ac0b1062b2b0c0b962354c0b50623b24fa312d13574fa361235b74fb6062374f2b06235b7401d13f77574012d1a01b,0x30612f775b74fd1450123574fd14501d1afd14501afd146061235401d1debe57401f35d138012d1deb2b0f4d12d135b0f40062d13b00613be5b74b106138b106,0x1d1b274f00012d1354b96b8b5061d13b24f760612b27406123b2b74b101d1b27401d13f375801cdd13b2b0f760128d8f8d12358f8d123de8f8d61235b740f206,0xb3d8fd145013574fb40612b2b0f1cd8612354f40d8062374b1d8061b2b0d8b9612354d8fd1460618b5d80613b24062deb27f224f90062de574]
def rd6_19:=mD WD WP 456 6 [0xf400623de74061debe5b74f736123574b5061f35354061f352b274f87b50613540612deb2b74b96123de54b50612deb2401debe57b74012deb28b9123de574b5,0x12deb2b00ce12deb0012def21b28f44012de8f4d61235b7406123fd1be54f400623be74b1062b27f224b1f90062574f40b10623b0fb9b80623fd11e8b1061be,0x5b74f00013be574f000613be54f00013be5b74f09061a01f483be5740613f868b96123be54061f752b2740b8fd3a312358b10612b2f4e4fd25e0612354f3eb1b,0x8b10612f4fb24f3e61235406123ca8b10612b2b740613ca574b1f000138b1061b27b74b10613ca540613ca5b740613ca54b1f0006138b1f000135b74b1061b2b,0xb101f483574cfb1061b2b0faf0612354b1b9b8b1b50612b24b10ce61274b1062b2f47b0b4b1062b2b0b1061f258b1f0c0618b506123b24fd11f0612374f0001,2339504]
def rd6_20:=mD WD WP 441 36 [0xb961235b740613f018b50613b2b0f090612b274f0006123b24f000d412354f000123b2b740ce6123b00623b2f47b0b40623b2b0f090612801f4823b274b961b3,0xb961235da40612f01b274b96f7a2354b9f206b3b96123f018b5b96123b24fd17cb962354fd17dbaf42b961b3b96123b24fd13cb5062354fd17bb506234b506f7,0xa23b24b50f206ab50612f01b0c0b50123b0b50ce61234b50623b2f474b4b50623b24b5061f258f0cb50618f2e062b274cc623a062bcab406f25238b4f0c06ab4,0x623f21b0f44b40623b0012fd2653b2b006123b2f9f4fd12006123b2401fd3a423b27406d5fd14e35b0f5e06d5a061d53fa4b0d706fd29435b0d70fd1906ab10,0x1f25b27f224b1f0c01ab1012fd1d074fb9b101280123fd2957f224fd1280123b274fd11f01237f22401cd23fd1d074b9123b27f224f90b9123574f40b9123b00,0x12f01b27f22401fd29623b274fb9b50123b0]
def rd6_21:=mD WD WP 441 58 [0xb50123fd11e74012fd297b2b0fd3a50123a0fd19123b27f224fd1d1012a0123b2fd121b00123b2fd3a6740123fd3a7b2b0f40fd3a8012b0c0fd192012b28bac0,0xfd3a901238c0b101be5b74c0b9123be54c0b1012b2f4e4c0f3eb112354c0b1012f4fb24c0f3e12354c00123ca8c0b1012b2b74c0b1013ca54c0b8c0b101b2b74,0xc0b1b912354c0b1b5012b24c0b10ce1274c0b101f25b2b0c0b1f0c018c0fd11f0123b0c00ce123b74c0b9123b274c0012f018c0fd1280123b24b5bac0b9123f0,0x154c0b5b9123b24c0f42b912354c0b9123b24c0b5012f018c0b50ce1234c0b501f253b24c0f0cb501801fd3aa23b274c0fd1200123b24b101f6bb27401f6b3f3,0x75801cdf6b3b2b0fd2980128b9fd1d21358b101fa557b74b1012fb1740123fb17b74b9123fa5574b50123fb1b0013bef7b7b74b1013a012fd3abf7b74fd1d301,0x237b74b9123f7b7401d5b3d701b3bd013f8658bd013ca8b1bd01b27b74]
def rd6_22:=mD WD WP 386 36 [0xcfb1bd01b274b10fd14712b0b4b1bd02b28b1bd01f258b1f0cbd018fb6bd023b0f2bbd023b28bd0123fd295b00fd1471cd23b0fd11fbd01af09bd012b2b0cf0f,0xd147123b0bdb9123b2b0bd0f20b3bd012f018bdcc238bd02bcab4bd0f25238b4f0cbd0ab4bd023f21b0f44b4bd023b0012fd26b3b2b0fd299bd02a0fd3ac1b3f,0xd1d1bd0128bd0123b2fd1214fd193bd0123b24bd0fd29a23b274fd1d4bd0b3fd129bd01abd0fd1d52abd012fd1838f5ebd0d535b0bd01d53fa4b0d7bd0fd1903,0x5b0012fd3ada013befd17e7b74b101fd1c92b274fd29bb101ab101fd3ae2b0b1012b27fd1d64b1fd14c012b274013fd3af5b0b10fce12b28f3eb1b3fd1d7b10b,0x8b10d4b30d413ca5b0f150b801cab27b74b10d41b3b101fd1c358b1013fd17e8b1f1501b28b10ce18b101b2f47ab4b101b28f52bacfb10ce1b274cfb10ce1b0c,0xfb1f4601b28cfb101f218b1b9128b10f20b8]
def rd6_23:=mD WD WP 420 75 [0xb10fd19112b274b1012b2fd121b0fd193b1012b2b0b1012b27fa64b1f5d012b274b10ce127f494f52b10ce1274b10ce127fa64b1f5d0ce1274012fd3b0b2b0b1,0xfd29c01ab1012b2fb28fd182b1012b2b0f03b8b1ccb8b101f32ab1012b27f434b1012b2f2674b4b101f25b0b4b1012f218f44b4b1012b0b1012b27fd29d4b101,0xfd29e2b274b101b27f9f4b101b27fd29f4fd1d4b1012b274b101b2f69b0b1012f217f494012fd2a0b274b10fd19412ab1fd129018b10fd1d82ab10f2f1b3b10f,0x2faf44f52b10128fd3b1012b2b0b10fd1d5b8b101fd2a18f2b0123fd1c28fb6f2b0123b74f2b0d4235b0f2bf150b3f2bd7013574b9123fd14fb00ce1cd37b740,0x12fd1803b2740ce12fd1803b00b80fd1b612a01cd3b2f6980fd1d8cd23b2b00f2fb8012fd3b2ab9d41235b0f090d412b2b00123fd1b57b74fd26c01238f09f15,0x12b27401f01b27b74f090ce1274f2e012b27b740123b2fb2b00123b2fd26d74cc123b27b74]
def rd6_24:=mD WD WP 424 85 [0x12bcb27b740123b2f62740123fd26eb2b0012fd1d980fd2a2123acf01f8aa0cefd2a2123b0cf0ce1f8a8fd13cb91235b0fd17bb9123b0b91f7a23b28b9f201b,0x3b912f018fd270b912358b5b91f2caf42b5b912b2b0fd17cb91238fd181b91235b0fd181b9128fd3b3b91238b91fd2722354b91fd2a323b274b9123fd2665b0b,0x9123fd267b0b91235fd2734b91fd2912354fd17db9123b274b9123fd2745b0fd2a4b9123b2b0b9fd1c01235b0f42b91f2caf42b912b2b0b9123b2fd3b48fd3b5,0xb9123b2b0b9ce123b0b9123b2f478b4b9123b2b0b9123b27f494f52b9123b274b9f181235b001f7a2f01b2b0fd13ab50123b0b50123fd173b00f2012f01b2b00,0xf20ce23b00ce12f01801f25f01b28f0c01b301fd3b623af2eb50128b50123b2fb24fd182b50123b24fcd0123b274b5ccb8b5012bc8b4b501f253b0b4f0cb5018,0xf0cb50137f494b5012fd183b274012fd2a538012f8a37f4940123fa87fa64f5d01237f494fd1d10ce1274]
def rd6_25:=mD WD WP 342 109 [0xce123fd12174fd1930ce123b0fd1290ce18012f8a37fa64fd3b70ce12740ce12fd2a538fd3b80ce128f5d01237fa64f0ccc12374cc123f218f0c01237f434b4,0x1237f9f4b4fd120012374f0c012bcb0b40123f698b4012fd2a63b0012fd3b93b2b0012fd3baafd120012fd3bb8fd3bc01238f440fd191123b00f2f23fa8b0fd,0x3bd0123b28f0c0fd194123b00123f697f4940fd194123f2174fd12901fd2a0b2b0fd17f123afd17ff2fb8fd26f0ba0f2f2fd2898f520f2f23801d5fd1273580f,0x18d5fd14eaf5e0f18d5a0f181d53fa4b0f760f18125b001d5fd2a73801d53fd1dab0d701b3f5ef6d02358f5ef6d0d5af6d01d53fa4b0f5ed70135b0d701fd14e,0xad7013fa4b0fd26801d558fd26901d538fd17af5ebafd1db01d535b0fd26ad7013b0d701fd3be58d7013fd3bf80fd3c0235801fd3c1b3]
def rd6:=((((rd6_0++(rd6_1++rd6_2))++(rd6_3++(rd6_4++rd6_5)))++((rd6_6++(rd6_7++rd6_8))++((rd6_9++rd6_10)++(rd6_11++rd6_12))))++(((rd6_13++(rd6_14++rd6_15))++(rd6_16++(rd6_17++rd6_18)))++((rd6_19++(rd6_20++rd6_21))++((rd6_22++rd6_23)++(rd6_24++rd6_25)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 460 7 [0xd912357f5a40d912f083574c7012357fb34c7f2701235749c70d923c8c70d92357f5a4c70d92f083574b6012f88b090123f88b006123f885b0c00b8012f8857,0xda4fd3c201235740123fd18789f740123b0fa31235b0f2b0ba012f778f270123a90f65123b0f27012357fb3490d9123b0b601235b090123b0061235b00d41235,0x740123b27fb34fd3c301235740f33b8fd2a890123b09f270d9b30f201235c8f27012357b74f270123fd2a9574bab6f27012389f270123c8f270612354c0f270b,0x3f270123b274f27012357da4fd3c40235740d91f17b3b40d9123b00d912357f4a40d9123f1357490d91f163c890d91f1f80d9123bcb090d91237f1e490d9123f,0x57490d9623c890d91237b749b50d912374bbd91235c80d912d1a0d91a0d961235b74b50d96123540d912f6c35740d91ac00d91235b74c0b50d912354fd2aa01,37059444]
def rd7_1:=mD WD WP 416 18 [0xfd2aa0123574b50d91357b74b5b9d9123574bab501fd184b3ba0d9ce123b00d9123f21b2b0f440d9123b0fd3c501235c8d70d91a0fd3c612af12012be8f3b012,0x3beb0012f6a3be5b0fba012ab1f12012b0f3bb10123b0b1012f6a35b0fbab10128b1012c1b2c8fd2ab01235b0f1201cd28f3b01cd23b00d42c135b0f1201257b,0x74f3b01238012f6a358012f6a35c8012d13574012fd2acacff120128cff3b0123b0b912c135b00f20b8012f6caf12b50128f3bb50123b0fbab5012354fd185f1,0x2012374fd185b8fd2ad0123580123fd2ae8f12012b2b0f1201257da4f12f02012574f12012f178f30f120128fd185f12012b0fd2adf1201258f1201257fd3c74,0xfd3c8f12012574f12012fd2ae8f3b0123fd2afb0baf3b01237fd3c94f3b0123fd3ca74f3b01237da4f3bf02012374012f6ad135b0012f6a3fd2b0b0012a012f6,0xa3b2b0012f6a357da4]
def rd7_2:=mD WD WP 462 40 [0x123fd3cb574fba0123b2b0012fd15a3b0012c13b27f494f52012c13b27401d5c1357da401d5c13574d701c1357da4d701c13574012fd148357da4012fd14835,0x74012fd3ccaf30012f3c80123f3c57f5a4012f083f3c5749c70123f3cc8c7012f3cb2c8c7012357fd3cd4fd2b1c70123574b6012f3cb090123f3cb006123f3c5,0xb0c00b8012f3cbeb0012f3cb2b00123fd3ce58fd2b101238c701f17ac7012357fd1224c70123fbd574f30012357f5a4f30012f083574f3001f178f30012357fd,0x1224f300123fbd574ba9f300123b0f30b10125b0c7f8d1238c70f20b3c701d1ac7012f08af38012357f5a4f3801235c80123fd149574012f08389f380123b0f3,0x80123b2b0f38012357da4012f08357f5a49c70123b0c70123b2b0fd2b2c70123574b6012357f5a490123b0061235b00123be57b0b101238b501235c80123b27b,0xfd2b20123574c70d4b3c701f6cac7012357f5a4]
def rd7_3:=mD WD WP 480 48 [0xfbe012f083574fbe012f083540123fd276574fbe90123b0fbe0123b2b09c7012f083b0c70123fd1dc5c8c7012f083fd123c8c70128c7012f083b2b0b6012f083,0x5c89012f083c80612f08354c00b8012f08f6b3574012f083beb0b1012f083b0012f08357b74012f0835c8012f083fd1dc574012a012f083fd123b0012f083b2b,0x12f08357da4c701f0a3574b4c70123b0c7012357f4a4c70123f13574b6b1c7012b09c7012f163c89c70189c70123bcb0ba9c701237f1e49c70123f05749c70,0x623c89c70123beb09b1c70123c89c701cd89c701237b74cf9c70123749c7b5b39c701237da49f02c7012374c7bb1235c8c7d801ac70123de8c7061235b74c7b5,0x612354c701fd1503574c70123fd12a8c0c701235b74c0c7b5012354b1c7012b274c7012fd2ac35b0c701cd357b74c7fd2ab0123574c7b9b3c70ce123b0fbb01,0x2357da4fbb0123574c7012fbca012fbc357da4012fbc3574]
def rd7_4:=mD WD WP 434 14 [0xc701d5357da4c701d53574c7d701357da4c7d7013574f02c701257da4c7fd1c40123574bafd3cfbafd2b3ba0123b27fd0f24f0201235b0fd2b401235740123b2,0xfd0f24fd2b4012358f1c1f0e23574f1c1b301f0e2357b7401f0e23fa057401b301f0e235b74b501f0e235401f0e23b27401f0e2357da401f0e235c8f0201f0e2,0x354f1cb801f0e23fa08fd2b301f0e23b001f0e23b2401fd1842357b74f29b912357401fd3d023b0f290123f21b28f44f290123b001fd3d1235c8d7f2901afd3d,0x2012abb623cb8062d1b3d8062afd3d30623b00623cb57b740623cb5c8cf0623cb574b50623cb54f0d062374fd3d4012358b501fd1c5a012fd3d5afc301cdafc3,0xb501a012cbf378fd3d601238f0d01cd23b00d423cb57b740d423cb574f0d01237b740123f7c580123f7c5c80123fd2b557b00123fd2b55740f3323cb80123fd3,0xd78cff0d0123b0]
def rd7_5:=mD WD WP 443 60 [0xcf0123f7c574b9123cbb001fd3d8238f0db50123b0b50123f7c54fd1c6b50123b0f0d012fd27a374f0d01fd27b28f0d01237fd27c4f0d0123fd3d974f89123f7,0xc5b0f8912380123f7cfd1c7a01238fd27d0123f7c8012fd3da3b0b6012357fd27e4b60123fd187574f7401f173b0b4f740123b0f74012357f4a4f740123f1357,0x4f74b6bd023b0b4012f173c8b6062f1735b0b6b101f17b0b6b501f1738fd14ab60123c89012f1780612f1735b0c00b8b1012f17b001cdf1738b501b3fd14a012,0xf173b0fd14a0128012fd3db358b6012357fd1224b60123fbd574f3001f0a3b0b4f300123b0f30012357f4a4f300123f13574f30b6bd023b0b401f0a23c8b606f,0xa235b0b6012357f9d4b6fd13d0123574b6b101f0ab0b6b501f0a38901f0a23c8061f0a235b0c00b8fd13d01ab501f0aab4b6cc123b0b4b60ceab4b6012bcb0b,0xab4b601237f434b4b60123f2674b4f2a0123c8b401237f4a4fbfb4012374]
def rd7_6:=mD WD WP 419 111 [0xb40123f1374b4b60623b0b4b6bd0ab4b6b1012b0b4b601237b74b4b6b5012374b4ccab40ceb8b40ceab4012f32ab401f8528b4012bcb0b401237f434b40123f2,0x674b406123b0b406ac0b401b3b4bd0ab4b10128b401cd238b401237b74cfb4012374b4b5b8b6f4d1235b0b6012de8f2a012357f4a4f2a01235c8f2a0123f1354,0xf2ab6bd023574f2af4d1abaf2a0fd10ab8012fd18eaf2a012de89f2a0123b0f2a012357b74b6062357f4a4b606235c8b6b101257b0b6fd1250123574fd2b6b60,0x123c8901237f4a4061235b0fd1250123574fd2b60123b0b601fd106358b601fd14bab6012fd12a8fbf0123f138fbf0123f1354012fd106357401b301fd14bb3f,0xbf901238b60623f135b0b60623f1354b6b1012f13574b60123f57b0b60123fd1c8c890123f13b006123f1354c00b80123f13f5757401238]
def rd7_7:=mD WD WP 454 19 [0xfd3dc0123f135740123f1357b74cf0123f135740123f13fd1c8c89b6012bcb09b601237f1e49b60123f05749b60623c89b6b1012b09b601237b749b6b5012374,0xb6bb1235c8b6012d1ab6b10612b0b6061235b74b6b50612354b6bb623574b6062d1ab6d80628b6062deb0b6b10628b606cd238b6062357b74b606235c8cfb606,0x23574b6b5b8b6b5062354b6012f6c3574c0b6b1012b0c0b601235b74c0b6b5012354b6b1bd02574b6bd0cd238b6bd02357b74cfb6bd023574b6b5b8b6b10fd1d,0xd2b0b6b10fa71ab6b10fa78b6b101257f4e4b6b1012f4f574b6b101257b74b6b1018cfb6b101574b6b1b50128012fd2803b0fd281012ab601cd357b74fd2b701,0x2afd2b701235740123fd13f57b740123fd13f574b60d42357b74b60d423574b6f1502357b74b6b501ab6f090128b6f09012574fd3dd01238fd3debab60f33b3b,0x5fd11b01b3bafcfb5ba]
def rd7_8:=mD WD WP 420 104 [0xfcf0123574b6b5b9b8b6b8b6b5012f018b6b8012f163bcb0b4012f163b0012f1637f1e4f50012f16374906b8906ac0901b39bd0a9012f1637b749b5012f16374,0x901fd2822f16c890123fd188b09f03012f16b09f030123b09f03012b09012fd3df38901237fd1774fd3e090123749fcbb890123fd189b0901237fd18a490123f,0xd14074f360123bcb0f3601237f1e4f369062374f369bd0af36901237b74f369b501237401f1f23bcc8b401f1f23b0906b8906ac0901b39bd0a90123fd141b09f,0xa10123b0901fd3e1a901f1f237f634901afd3e290123749fa201f1fa9fa2018901f1f237b749b501f1f2374fd1260123bcc80123bc7f1e4f500123bc740123bc,0xf05b0906123bcb0906ac0901b39bd0a9012bcbeb0901f2423b09f3f01a90123bc7b749b50123bc7490123fd124c8901237fd18b4]
def rd7_9:=mD WD WP 414 80 [0xfb590123749fd143b806123bcb006b3c001b8bd0b3012bcbe801f2423bc80123bcfd188b0fa10123bcb0f3fba01cdb30123bc7b74cf0123bc74b5ba0123fd124,0x80123bc7fd18b4fb50123bc74fd143ba9cc123b09012f32a901237f43490123f2674b401237f1e4b40123f0574b490623b0b49bd0ab49b1012b0b4901237b74b,0x49b50123749fd142a9012fd285a90123fd286b0fd1269bd023b0fd126901237b740123f057f1e49061238906123c8906237b090623b0c0901b39bd0237b09012,0x3be89b10123b0901cda9b501a901fd14da901fd14d23749f5101237f1e49f510123749f0201237f1e49f8cb89f8c0123749012fd287890123fd1cab0f500123f,0x5b0f5090623b0f509b501a906123f05490623f057490623f054c0901b390123bef05749b10123b0]
def rd7_10:=mD WD WP 438 66 [0x90123f05f237490123b0fd18c90123f05b0fd18c90123c890123f057b74cf90123f057490123f05fd100c890123b090123f057da49bb6123749bbb3c0906b390,0x612d1890b39d8061289d80a906123deb090b3906123beb09b106123c89061237b74906123c8cf906123749b50612349061237da49bb6237490f65b89062d189f,0x3806289d8b890623deb09f2a0623b090623beb09b10623b0906cda906237b7490623b0cf90623749b5b89b506234906237da49f020623749012f6c8901fd1502,0x890123fd12ab0c090123beb0c09b10123c8c090123b74c09b5012349bd023be749b1bd023b09bd0cda9bd0237b74cf9bd023749b5b89bd0237da49f02bd02374,0x90123fd28ab090fd167123b09b1012beb090123be7b74901acf9013be749b5012a]
def rd7_11:=mD WD WP 391 48 [0x90123fd1de74901237fd1df4fd2b890123749fd151b89fd28bb89b10fa7b39b89fd1520b39b101237f4e49b8fd2b990123749b10123f4fb09b89b101237b749b,0x1018cf9b1013749b1b501289012fb8b001cdb301b3fb601cd2a9f2b01acf901cd890123f37b09b501cd234901cd237b74901cd23c8901cd37b0fd1cd9012a901,0x23f5cb090123f5c7490d41237b7490d41237490d4237b7490d423749f150237b74cf90123b09b501237b09b50189f02012a9f09b89f090123749fd28cb8cf90f,0xd2baacf90f331acf90f33890f331a90f33a90123f7889b5f8b0123b09b8fd1799b5b89b5b9a9b890f20b89b50123f01b09b89b501237da490123fd28d7490f18,0x1237da490f181237490f18237da490f1823749f6d0237da4]
def rd7_12:=mD WD WP 390 53 [0x901d52374901d537da4901d53749d7012a9d70137da49d7013749f020127da49fd28e01237490fd10ab39012f8e8901f8f28fd2bbbb6235b0f64bb61b3f59baf,0x79bac0bb6ac0bb1b3bbf65b8bb612d1abbb8f38bb12abbd86b8bbd8b3bb6123de8bbb8f2abb1238bb62357f224bb6123be574b1bb6123b0bb612357b74bb6123,0x5c8cfbb6123574b5bb612354bb6123b274bb612357da4fd2bbbb123574f64babb12fd1cfaf59bb12abb1fd292b3bb123fd2938f79bb1238bb123be8b1bb1238b,0xb1cdb3bb12357b74cfbb123574b5babb123b2b0bb12357da4f02bb123574c0012d1ac0d80128c00123deb00623fd12ab0c0062d138c0d80628c00623deb0c006,0x23beb0c0b10623b0c0b5062354c00623b274fa361235b0f2b06b3]
def rd7_13:=mD WD WP 468 120 [0xd80612357406123f77b0061280f6512d1380f651a0f6561235b74d8012d13574012d13deb0f2a012d13b0062d1357f224061d13be574b1061d13b00612d135b7,0x4b50612d1354b5061806123fd18d574f7606123b0061235b740612d13b2740d412d135c801d13beb0b101d13801cd2b301cda0123fd18d8f7601238012d13b2b,0x12d1357da4f02012d13574f8d61280f206b30612d1a06123fd149b0f38d80123b0f38d8018f380123de8f38061235b7406123fd178574fb406123b0d806123,0x5b74d8061f0e2354d8062357f224d80613be574b1d80613b0b5d80612354b5d8061b0d806123b274b5d80135c8fbf0623de80623de57f2240612debe574061f3,0x523b0f87061a06123de5b74b506123de540612deb274012debe5b0f87012380123de57b74b50123de574012deb2c8f02012de58f4d612380fd10a6b3]
def rd7_14:=mD WD WP 455 96 [0x612fd18e3574061fd1cb28f2a061235b740623be57f224b1062380623b2b0f900623574f400623b0fd1cc0612358b10612beb006123be5b740613be57c80613,0xbe5c8cf0613be574b506123be54061f75235740b80fd3e31b3b1061235f4e4bab106123f4f54bab1061235b74b1061357c8b106135c8cfb10613574b1b506123,0x54b10612b27406123f375b0b50612354061cd235b74061cd23b274f00061235c8f000b3b5061235b74b5061806123b27b0f02061235c8f0906123574f0006123,0x5b74f000612354f0001235b7406d4b806123b2c8f09061235b0061f48235740b806123f788cf06123b2c8b961235c806123f018b506123b2c8b5061235da4b5b,0x9612354bab506f7ab3b50f206ab506123f01b0c0b50123c8b506123b240ce6123740623b2f47b0b40623b2b0061f25b3]
def rd7_15:=mD WD WP 450 50 [0xf0c06123b27406123f21b0f4406123b0fd144061235c8061d5a061d58d70612ad706180612f8ea061f8f28b1012be57f224fd3e40123574f400123beb00123fd,0x3e55b0b1012b27f224b1f90012574f40b10123b00123f3757f224fd1280123574fd19501cdb301cd23b27f224f4001cd2374b912357f2240123f01a01fd29623,0x574b50123b27f224f90b50123574f40b50123c80123fd2975b0fd1950123b2b0f02fd19501235b001f2523b27f2240123b2fa8b0f0c0123b2b00123f218f5201,0x2380123fd1d074fb901238f40f02ba012fd3e635b0fb9f900123b0f40012fd3e78f4001fd3e828f400123fd11eb0bac0fd192012358c0012f6c3b2c80123fd3e,0x95c8fd19201238012f6c3b2b0c00123fd3ea5b0c001fd15023b2c8fd3eb01235c8c0b1012be8c00123be5b74c001ac0b50123be54fd3ec0123574c0b101235f4,0xe4c0b10123f4f54c0b8c0b101235b74c0b1018c0b1b5012354]
def rd7_16:=mD WD WP 433 7 [0xc0b1012b274c00123f375b0c001cd23b2c8c00123b2b74c0b9123574c00123f018c0b50123b2c8c0fd128012354b5bac0b5b9b3c0b8c0b50123f018c0b50123b,0x24c00ce12374c001f2523b2b0c0f0c01ac00123f21b001f6b3be5c8b101f6b3801cd2b301cda0123fd3ed8fd29801238012f6b3b2b0012f6b357da4f02012f6b,0x3574b50fd1d218b1012fa58fd277012380123fa557b74b50123fa5574f0201280123fa5fb1b0012380123bef7b8b10123801fd3eeb3fd3ef01b301cdb30123f7,0xb7b74cf0123f7b74b5bafd1d3bafd1d30123b00123f7b7da4f020123f7b74b1bd012be5b0bd013be57b74cfbd013be574fd3f00123b0b1bd01357b74cfb1bd01,0x3574b1bd012b2c8f2bbd0235b0bd0123f378bd01cd235b74bd01cd23b274bd0123b27b74f09bd0123574bd0123f78b0cfbd0123b2c8bdb91235c8bd0f20b3bd0,19132440]
def rd7_17:=mD WD WP 408 31 [0xb5bd0123b2740fd147123c8b4bd023b28bd01f25b3bd0123b2fa8c8f0cbd0123b2c8bd0123f21b0bd0123b27f494f44bd0123b274f52babd01d5235c8bd01d58,0xd7bd012ad7bd018bd0fd10a2abd012f8eabd01f8f28fd3f101afd3f20123beb00123befd3f35b0fd3f40123beb00123be57fd12240123befbd574b101be57b74,0xd4123be574f0901280d413be57b74f150b8f0901a013fd1deab9123be5740f20ba012f018fd3f5012380fd1ce123be80fd1ce123b00fd28fb8fd2bc123be80f,0xd2bdba0fd2bd123b0fd3f6b10123b0b101fd1c9235b0fd29bb101ab101fd1dd2b2c8b1012357fd1d64b1fd14c0123574b10fa712b2c80fa712357fd1d64fd14c,0xfa7123574fd14c0b30fd3f7b8fd15201357b74b10fce123574b1012b27f4e40fce1235740fd290b8f3eb1b8fd1d7b10b8b1012f4fb2c8f3e123f4f5b0f3e123,0x8fd1d70ba013f4f57b74cf013f4f574]
def rd7_18:=mD WD WP 439 29 [0xb10d4123574b1012b27b74013ca58b10d413ab1f150b3b101b2b0cfb101b274b1b912358b10f20b8b1b5012b2c8b1012b2fa8b0b10ce12b2b0b10ce12b0b1012,0xb2f478b4b1012b2b0b1f46b8b101f258b1f0c012ab1f0c018b1012f21ab1012b27f494f44b1012b274f52ba012fd2be3fd14fb0fd3f801cd23b0f2b0123fd14f,0xb0f2bb50123540123fd3f9574fb6f2b0123b0f2b012357b74f2b01235c8f2b0123b274f2b012357da4013f3757b74f02012f3757401cd3fd14f7b74b91cd2357,0x40d4ba0d41cd235b74f150b801cd3b27c80ce1cd23b2740ce1cd23c8f4601cd23b2b0fd11f0123c8f0c01cd3b2801cd23f218f4401cd23b00f181cd235c8d701,0xcd801cdf8ea0123fd18f57b74b50d41235740d4123b27b74f090d41235740d4123fd18fb00b80d4123b2b0f020d41235b00123fd1c357b740123fd17eb0f1501,0x23b28f09f1501235740f331235b74]
def rd7_19:=mD WD WP 433 39 [0xb912357b740f20ba013f018b5013b280ce12380123b2f478b40123b2b0f090128f09012b274f520123b27b740fd3fa123574cffd3fb0123b00f33123fd1d95b0,0xb80f33123b2b0f020f331235b0cf0ce123b2c8cf0ce123c8cff460123b2b0cf0123f21b0b91f7a235c8b9f201b3b9123f018f42b5b91238b5b9123b2c8b5b91,0x2357da4fd17cb9123574b91fd2a3b3fd17db91b3fd2a4bab9123fd3fc8f42b91238fd3fdbab9123b2b0b912357da4f02b912357401f7a23f018fd13cb50123b0,0xfd17bb50123c8b501f7a23b2b00f20123f015c8b50f20123b2c80123fd3fe5c80f20123b2b00f2012357da4b5012f01b2740fd3ff1235b0012f01b2b0f02012f,0x158b50ce123b0b50123b2f47b0b4b50123b2c8b501f258f0cb501ab50123b27f494f52b50123b274b50f181235c8b501f8f8012f8a3b2b00123b27fa64f5d01,0x23b2740ce123fa8b00ce1237f494f520ce12374]
def rd7_20:=mD WD WP 407 28 [0xce12f8a374fd4000ce1280ce1237fa64f5d0ce12374fd29c0123b2b00123b2fb2b0fd1820123b2b0ccb8012f32b30123b27f4340123b2f2674b401f2523b0b4,0xf0c01ab40123f21b0f44b40123b0012fd4013b2b00123b27fd29d401fd29e23b274fd29901b30123b27f9f4fd1200123b2740fd191b8f440123fa8b00123b2fd,0x121b0fd1930123b2b00fd29ab80123b27fd29f4012fd4023b274f0c01237f494fd1d40123b2740123b2f69b00123f217f4940fd194123b274fd1290b8fd12901,0xa0fd1d82b30f2f1b80f2fb3012fd2a6b30fd1d512a012fd2a1a012fd127357da40f181d5235740f181d58d70f1812ad70f18180f1812fd127a0b8fd4030f1812,0xa012fd2a7357da40123fd1dab0f6d01d523574f6d01d58d7f6d012ad7f6d018f5e012357da4d701d53574f5e012a01d5fd14e357da4f5e01d5a01d53fa4b001d,0x5fd14e3574f5e01d5a01d53fa4b0]
def rd7_21:=mD WD WP 106 85 [0xfd190123574fbbd701357da4fd1dbbafbbd7013574d701fd294afd1dbd701ad70fd190b3f02f4d12af2a0fd2bfb3f02fd40401b3fd405f020123c8f020123fd,0x406b0fd2c00fd10a235b0012fd407afd15201f8ea0fd40812af02fd2bcb8fd15101f8faf02fd2c1012aba]
def rd7:=((((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))++((rd7_5++(rd7_6++rd7_7))++(rd7_8++(rd7_9++rd7_10))))++(((rd7_11++rd7_12)++(rd7_13++(rd7_14++rd7_15)))++((rd7_16++(rd7_17++rd7_18))++(rd7_19++(rd7_20++rd7_21)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 390 39 [0xc70d9123574c70d9a0123f888f74012380f65b80d912357fb340b8fd2a80123574f270d9b8f270b30d92c1ab60d912a90d9123c80d961235b0c00d9b30d91235,0x7b74b50d91235740d9123b2c80d912357da4f020d9123574012c13beb0b1012c13b001cdb3012c1357b74cf012c13574b5baf120128f120128f3b01238012f6a,0x358fba012a012c13b2b0012c1357da4f02012c13574c70123f3cb0baf30c701238f30b8f38c7baf38b8c7012357f5a4bafbec70123574fbeb8c7012f08abac7f,0x2902ab6c701b39c70123c8c7061235b0c0c70b3c70123beb0b1c70123b0c701cdac7012357b74cfc70123574c7b5b8c70123b2c8c7012357da4f02c701235740,0x123fd19db0012357fd0f2401235b001f0e23574]
def rd8_1:=mD WD WP 376 8 [0x1f0e2354f29012357b74b5f290123574f290123b2c8f29012357da4f02f2901235740623cbb001fd1c5238fc301b301cd23cb80123cb57b74cf0123cb574b5b,0xaf0d0123c80123f7c58fd1c601238f74b6bab6012f178baf30b6012ab601f0aabab4b60123b0b4b8f2ab6012358f2ab8b6012357f4a4bafbfb60123574fbfb8b,0x60123f138ba9b60123b0b6061235b0b606ac0b601b3b6bd0ab6b10128b601cd238b6012357b74cfb60123574b6b5b89012f163c8f3690128901f1fa90123bcb0,0xbab4901238fd126ba901237f1e4f50901237490123f05b0906123b0906ac0901b39bd0a90123be89b10123b0901cda901237b74cf90123749b5b8901237da49f,33629044]
def rd8_2:=mD WD WP 393 22 [0xbb6123574bbb8c006bac006a0f6561b30612d180b8f380612ad8bad80b306123de80b8f2a061238062357f22406123be574b106123b0061cda0612357b740612,0x35c8cf06123574b5bab5061235406123b2740612357da4f02061235740123be57f224b10123801cdb3b501b301fd40923574fd19501b30123b27f224f0201235,0x8f900123574f400123b0c0012f6c358bac001fd1502abac00123fd12a8bac00123be8c0b10123b0c001cdac001235b74c0b50123574c0b5012354c00123b274c,0xf0201235b0012f6b80fd1d212a0123fa580123f7bb0bd0123be58b1bd0123b0bd01cdabd012357b74cfbd0123574b5babd0123b2c8bd012357da4f02bd01235,0x740fd167b30123befd40a8]
def rd8_3:=mD WD WP 384 39 [0xf300123be574b101280123be57b7401b3cf013be574b5012b30123fd1deb00123be57fd1df401238fd2b80123574fd1510123be8fd1510123b0b101fd1ddb3b1,0xfa71abafd1520b8b1012357f4e4bafd2b90123574b10123f4f8bab1012357b74b101acfb1013574b1b5012ab1012b2c801cd2fd2be358f2b01cd28f2b01acf0,0x1cda0123f37801cd23fd14fb0b501cd235b0b501cd235401cd2357b7401cd235c801cd357b001cd23b27401cd2357da4f0201cd235740d412357b740d4123574,0xf15012357b74cf01235c8b5012357b0b501a0123b28f02012358f09baf090123574cf01fd2bab3cf0f331aba0123f788cf0123b2b0cff0201235b0b5b9b3bab5,0x1f7ab8b50f201abab50123f018bab50123b2b0]
def rd8_4:=mD WD WP 229 84 [0xb5012357da4f02b501235740ce123b2c80ce123b00123b2f478b40123b2b0f46ba01f25b30123b2fa8b0f0c0123b2b00123f2180123b27f494f440123b274f52,0xba0f1812357da40f18123574f6d012357da401d5b301d52357401d5357da401d53574d7012357da4d70123574d701357da4d7013574f0201257da4f2af020123,0x574f0201fd2bfafd2c0f0201af020fd10ab3bafd152f020b8f02012f8e8bafd151f02012af0201f8faba]
def rd8:=((rd8_0++rd8_1)++(rd8_2++(rd8_3++rd8_4)))
def rx8:=t16 rd8
def rd9:=mD WD WP 119 18 [0xd9123574012c1ac7012af29ba0123cb8b60123890123b00612358012357f224c00123574bdba0123be8b10123801cdb3012357b74cf0123574b5ba0123b2b00,0x12357da4f020123574]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1193332]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 0 rB s7B s7L (zS 1 rB s21B s21L (zS 0 rB s6B s6L (zS 1 rB s3B s3L (zS 3 rB s3B s3L (zS 17 rB s2B s2L (zS 2 rB s5B s5L (zS 24 rB s2B s2L (zS 17 rB s14B s14L (zS 4 rB s2B s2L (zE 0 2 rB s23B s23L (zS 2 rB s26B s26L (zS 3 rB s8B s8L (zE 0 4 rB s27B s27L (zE 1 5 rB s28B s28L (zS 0 rB s32B s32L (zS 3 rB s2B s2L (zE 2 4 rB s35B s35L (zE 2 5 rB s36B s36L (zS 32 rB s5B s5L (zS 0 rB s6B s6L (zS 32 rB s37B s37L (zS 16 rB s2B s2L (zS 8 rB s2B s2L (zS 0 rB s6B s6L (zS 33 rB s2B s2L (zS 1 rB s2B s2L (zE 1 2 rB s38B s38L (zE 3 4 rB s32B s32L (zE 4 5 rB s39B s39L (zS 1 rB s4B s4L (zS 5 rB s3B s3L (zN))))))))))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 1045 274877906943 26 38 274877906944 (oL [274877906945,0x40000000010000,4294967296,281474976711680,67108864,4398046511120,0x400000000100000,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,0x4000000001000]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) [2,32,512,2048,131072,524288,2097152,8388608,33554432,134217728,137438953472,274877906944,549755813888,4398046511104,8796093022208,70368744177664,0x800000000000,0x4000000000000,0x8000000000000,9007199254740992,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000] [1,4,8,16,64,128,256,1024,4096,8192,16384,32768,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,4503599627370496,72057594037927936,0x200000000000000,0x1000000000000000,0x2000000000000000] rC1
 have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
 have n3:17=rd3.length:=by decide +kernel
 have l4_0:=lSF2 rd4_0 17 rx3 (dH rP 39 106 [0x7e1f3fe0f6dfd001f6df6dfd0017fd002fd0027f537f4ff53f4ff53f4ff3ffd0037fb4f50fb4f45f50f457f6d7e4fd0047f487e1c2]) c l3 n3
 have l4_1:=lSF2 rd4_1 17 rx3 (dH rP 28 88 [0xf487fd003f50f45daf48f53f4ffd007f53f4ffd0037f50f45f14f48fd0037f50f45dafd009dadafd00afd00a]) c l3 n3
 have l4_2:=lSF2 rd4_2 17 rx3 (dH rP 9 28 [0xfd00bfd0097e0fd0017f487fd001]) c l3 n3
 have l4:=(LNa l4_0 (LNa l4_1 l4_2))
 have n4:156=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 156 rx4 (dH rP 37 75 [0x44944f14f1400f5b7f5b7f5b7f5bf3ff6df3f77f3ff6df3f7f6d11f5bf53f53d8f4fe057f53]) c l4 n4
 have l5_1:=lSF2 rd5_1 156 rx4 (dH rP 107 68 [0x5a71fd0131fb4f50f45f7afb4f50f7a12f45be1e4fd016f48fd422f45f48f9221fd422f921f50f48fd424fd425fd424f45fb4fd426fd001f7afb5f49fd424fd4,0x25fb5fd426bcf5c75f5c73fb6fb4f5c7f503fb6f45fd01af7afd01bfb6fd42cfd42dfd42c7fd42efd42e7fd42cfd42d7fd42ff7bf5cf7cf7b5f6e2e0bc22fd42,0xff6e2f937fd434f93f7bf7cfd434fb6fd01afd0023f48fd435fd422fd435f92fd435]) c l4 n4
 have l5_2:=lSF2 rd5_2 156 rx4 (dH rP 110 67 [0x7fd437fd437f30fd003c37c3c37f7df6ffb7f7efb7fd01ec37fd43dc377f5dfd01ffd424fb6fd4417f7f7fd01ffd437fd01ffd01ffd445fd446fb8c3c37f65c3,0x77f5df547fd425fd441fd020fd445fd446c3fb8f54fd426f70f14f14fd44cfd426f7cf14f03f30f14fd44ef7ef14f14f65f70f547c3c3f26f14fd023fd42ef66,0xc3fb8f5df14fd43d7c3c27fb5fd441c27f7ff67f71ae2c27e0aaf67c3f71c3c3f65]) c l4 n4
 have l5_3:=lSF2 rd5_3 156 rx4 (dH rP 89 6 [0xf547f70fd44cfd455fd44ef4fc37f14f537e0bd7fd437d0c37f6ff94fb7fb9f94f7efb9fd43d7da7f5d7daf7fbdbd7e0bde0dafd445fd027fd446fb8c3f65f54,0x7fd45bfd45bf70fd028fd45cfd44e7f26daf667f677f717fd45bfd455fd45cf50f80f7a12f80f80fd01afd0293fd45efd45ef1eb0f14fd45ffd45f3f95b0fd46,2085986]) c l4 n4
 have l5_4:=lSF2 rd5_4 156 rx4 (dH rP 43 35 [0xb0fd45ffd02cf95fd461fd462fd463fd463fd464fd464fd463fd46400fd02df81e0fd42ffd466f7bfbafd466fd468f7cfbafd468f6ef93fd466fd434fbafd468,0xf53f14f96f96fd02efd003c3e07fd46bfbb]) c l4 n4
 have l5_5:=lSF2 rd5_5 156 rx4 (dH rP 71 106 [0xf97fd02ff96fd02ffd02ff98fd46ffbcf27c3fd472c37fd46bfd473fd42ffbbf99fd4737f7bf9a7fbd77f97fd031f98fd46ffbcf14b0fd02efd472f14f99fbdf,0x14f7cc3c3f14fd479c3fbcf97f5efd479f6ef14fd46bfd479fbbc3c3f27f5ec3fd472fd473f93f99fd434f9afbd11fd47bf80fd47b]) c l4 n4
 have l5_6:=lSF2 rd5_6 156 rx4 (dH rP 32 95 [0xfd47cf80f82fd47cf82f5cf24f9bfd47bf9bf9b7fd47cf820f82f7ca7f81f9b7e00e01f96fd437fd003b6fd031fd031]) c l4 n4
 have l5_7:=lSF2 rd5_7 156 rx4 (dH rP 62 59 [0xc3c37fd0313f72f72f6ffd482fb7fd483fd482f9cf7efd483f9cf97f98fd036fd46ffbcf27fd472fd43df14f14007e0f5d77f7f7e6fd445fd037fd446fb8c3f6,0x5fd031f547f68f14f70f14fd44ef24fd486fd4877f26f14f1400f5ef667]) c l4 n4
 have l5_8:=lSF2 rd5_8 156 rx4 (dH rP 50 19 [0xfd488f677f717c2c2f14fd455fd486f1422fd487fd488d0d0fd003d0d0fd437f30f28dcf34d0e17e1c3d0f94fd482f739d0f6ff73fb9fd483fd48ffd48f4f73f,0xb7f9cf7efd48f4fd43d]) c l4 n4
 have l5_9:=lSF2 rd5_9 156 rx4 (dH rP 94 27 [0xda7bdbd7bdf5dda7f7fdae1fd00ae0fd009fd03cbde2dabdf26fd00abde07e0fd03dfd445fd446fd03ec3fd03fc3f837fb8c3f65bbf83f9d7f9df547f83f74fd,0x49df7400f74fd009f70fd49e00fd49efd49ffd49efd45cfd486fd4a0fd4a0fd44ef14f5ff14f9efd042f74fd00bfd49dfd00bf5ff9ef9efd001f84fd042f297f,0x84fbe7bbf847fbef9dbeccccf35]) c l4 n4
 have l5_10:=lSF2 rd5_10 156 rx4 (dH rP 65 40 [0xcc7cce0f26fd046f69f69daf39fd048fd048f3937f66f3afd04af3a57f678f85e0387f71f853e0733fd03efd046fd03f7fd04c8fd04df49f83f4aae07fd4ae7f,0x9dfd4aef4a3f4a83bcf74fd49d4c2fd49efd49f4]) c l4 n4
 have l5_11:=lSF2 rd5_11 156 rx4 (dH rP 22 55 [0x44fbffd455fd4a0f6944fbf4c2f5ff9efd04244f847fbe1fd4aef86]) c l4 n4
 have l5:=(LNa (LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa l5_3 (LNa l5_4 l5_5))) (LNa (LNa l5_6 (LNa l5_7 l5_8)) (LNa l5_9 (LNa l5_10 l5_11))))
 have n5:721=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 721 rx5 (dH rP 198 24 [0xe14c52fd0501e1f5bf4ba721f5bfd052fd05310210010210e111d8f3ff365f3f1e5cfc3711f3617011217022d815f9f10f9f10070c370e31f36f5b7f3ff9f01,0x10100f87cff87f874522abc2e0355233234343bc355bc3bc3bc3bcabc33bc3e01330e1c20330e0da00330e15522d52e05e12232550e35530e455002bc2e17322,0x472528b417256f002b414474]) c l5 n5
 have l6_1:=lSF2 rd6_1 721 rx5 (dH rP 134 57 [0x134131ead77a1e55bc00331131e15121e0f4b1e031e3741e03b0fd05b4131d825721234131e17411f3611f531d815f4f272ce10e0f4f10e570cf01342323fd41,0xc1fb41235b02b021f4f711001102cf02f5021f50b0102b00f502dd423]) c l5 n5
 have l6_2:=lSF2 rd6_2 721 rx5 (dH rP 252 87 [0x234004e0f45f7a49f7a44f489f6a494f924f9294f30e14e0f0c4f45c7f45fd061f7a76fd0612fd06224242e142294da0e04424fd4245f552fd064f48f112e099,0xfd4254fd4264f48fb5994fd426f30e1fb54e1f0cfd061fb5fd0612fd0622442242642e09400449fd428fd42442425f55422443fd42417244138f55f5cf1710e3,0xf5c00c30c300b20fb6c3c3fd068f5cfd068fd068b2fb6c3c370b8c30e5da0dada0e0fd042fd42b770e1fd42b0e0c30e37e0fd42cfd42d0be40e2440e1330e122,0xc30f36170217022c20c2c200fd42b0e1da0e0dada0e0da00f35f352e0b02322b02fd42cb0fd42d100fd06a0]) c l5 n5
 have l6_3:=lSF2 rd6_3 721 rx5 (dH rP 248 97 [0x11d8d81e15fd42f1e07f7b5112e0f7c5aa57f7bf6e7b95fd02df7c12f6e75f6e77f7bf9300f7c1f930f1e1f93abc235e325251d81de1d81f4bd75271e0552155,0x25e025237fd436fd437fd438f7dfd43675f6f171fb727fd4372e052552a75f88fd4385f6f532f7d74fd436f7e4fd437fd43dfd438f7ef7d7f6faf7efd06efb7f,0xd43d7b70fd43efd43e1f1efd43e0e144fd43ffd43f1e22121f5d1e2fd441221e121121fd442121f7f1e3fd4441bef5dfd442fd445be1f3afd446f7f1e071e021,0x1711a1fb8221d81fd0701d8f5dd8d8fd441fb8d81e0511511befd442be1fd448b0f7fd817f7b1171e4c615f65f54f6515]) c l5 n5
 have l6_4:=lSF2 rd6_4 721 rx5 (dH rP 511 112 [0xf7c1f70f541fd44c1751e321e0fd44d221e871fd06222fd44fd8fd44dfd062f1cf1c1d8fd073ad752751e271171177d8721e221e0fd073221e121121e4fd0732,0x2deded817de151de15e2fd074d81e05151e5715fd450fd4515d7fd450f6725fd451f6772b9afd438fd450f71f655f71f545f6ef7dfd4547d8fd446fd448d8e2f,0xd42f5e0fd44f5d8d85fd455fd4555535af7133f70fd4541e5fd4571211f9412211f75f4afb91e1c621e1fd45afd45b112e2fd45c2e1f802fd45eb1b11e2fd45f,0x1f951fd461fd4621f95fd077fd463fd464fd45e2e31e5fd45a11fd0781e0fd461fd4621e6befd078f81fd466fbabef75d8d8fd45bbebefd079bef9511bebefd0,0x79fd46822f802e0f882fb92e2fd4632f1f2e0f1ff81fd468f9621fd46afd4661f75f96f4921fd45efd45c1fd46b2f49fbaf491e1fbb17a13bcbcd8151fd4575f,0xbb1b47251d8d8f94d8113bcf16fb93bcd8d8bee0b4bebe11bebeb4f972e1abc2e032e033f9732c621e1f98fd46f112e2fbc2aa2732fd4712fd45a3f98fd472fd,0x4737f99f9afbdfd45bfd46ffd4775fd4782e032e2f1ffd472fd477fd4792fd45cfbc12fd47372e2f1ff802322fd47122f1fa7f99fd478f9a15fd47972fd45e1f,0xd07c27fbd7f89fd47bfd47cf82f9bfd47f5b0fd4802e2bc2e0b022f89b0fd47b15fd4811721fd48227fd47c2e2bc22a72f1ff82fd480fd48122f9b71e1f98177,0x1e8befd483f89f9cfd485beb0bebefd46fbed8511bebefd486b02e0bca2a272e3fd07d2fd4872fd07db02fd483fd4862e0fd488f9c1b0c62]) c l5 n5
 have l6_5:=lSF2 rd6_5 721 rx5 (dH rP 499 11 [0xfbc1fd4892c6fd485fd488fd48afd48b7fd48abe1e0fd07e1fd48a1e6befd07efd48cf9afd48d11fd48b1d81e1311b41fd48b1e37d8b4f73fd471fd48cf73d72,0xfd47921fd07c271fd48dfd01bfd45ffd48bd8befd48ff9511fd461fd48bfd48a11d81e1fd4621e0fd07f1fd48a1e571fd07ffd490fd491fbdfd4633d7fd490fd,0x49222fd46415fd491fd492721e3fd02e1e2f30f56fa01fd49472fd4952f88fa0fd4942d7fd4965fd496fd4975571e2f171e8f30f56fc0fd499f83f9df747fd49,0xdc357fd49fc3b9fd4a0fd4a11eb771fd062f9efd49ffc1f84f99f89f8af81f733fd472f82fd48cfd490f8af8afbefd49f77fa1fd4a7f8afc0f8ae1f9dfd4a0d7,0xd7fc2f69fd4aaf85fc3fd4ad17f27fbff69f867fd4b1fd082fd466f9cc3f9afd4b2fd082fd499c3fd082fd082fd01afc1c3fd4b3fd4b4c3c3fc2c3fd4aa7f86c,0x3fc4fd4b6c3f851fd4b7fd4b877f86fd4b9fbdfd083fbafd473f9bfd4857fd01afd083f76fd083fd4bbb95f86c3fd4bc7fd083f83fd083fd0837fd083f74fd4a,0x1f847e1fc371e271e171e171d87f8ac37fd08472f8afd4bec35fd4be7fd4bff26d8e3bebefd47fbefd085befd48fbe1d8d8fd085fd4c0fd478b0fd4c0d7fd086,0xfd468fd477fd480fd086fd08655d7e0f8afd086fd086fd4c1fd4c2fd4c3bef5ec3fd4b6fd4c15fc5fbffd4c2d8fd4c5fd4c657f66fa1fd4c7d72f0277f88fd4c,0x8fd4a7f02a2afc2fd4cbd72fd088f9633fd479fd4ccafd4ceafd088fd088fd496f69fd4aafd4befd4c1fd4d0fd4d12e1a72fd0892e0f022e0bc2e1f85fd4c2f0,0x27f88fd4d3f02fc3ce211fd4adfd4c32e11c2a7e0fd08af27fd46a15fd4b2fd4cc72c35fd4d0fa2fd4d41e2f36117d8fa2fd4cbc31fd4d15fd4d5fa37f867f02,0x7fc4fd4d4fd4d52e232fd08ca7fd4b1fc51e221e37d82e1c315f027231fd46b27fd4b91fd4d7c2f76c2fd4d8fd46b33fd489c2c2fc6fd497fd4b7fd4bbfd4bff,0xd4c5c2fd4d3]) c l5 n5
 have l6_6:=lSF2 rd6_6 721 rx5 (dH rP 191 19 [0xfd08dfd4d7fa37fd4bc72e032e2fd08dfd08d2fd4b8fd4c677aafa321fd08e1fd44d1e0510210055131fd08f11211cf1121211cf117e00fd450fd4dafd451fd4,0xda0f67fd4da5110e870fd4db00fd4dbfd4dbf8a0fd4dcc3f655fd4dc7f540f93fd43efd4dd7f02afd4dcc23f70fd4dd0fa0fd494fd495fd496bdf77fd4dcf5ff,0xd4970f5ffd4ddfc0fd4e0fd499fd4e0f83f0ed0f9df77f7473fd49dc3f77fd49ffd4a0f77fd4a17f9efd4e2fd4e3fc1f84fd4e4fd4e3fbefd092fa1f77fd4a77,0xfd4e5f77fc2bdf69bdfd4e8f77f77f71f77fd4aa55bdfd4eabdfd093fd4e0fd093fd093fd4ecfd4edfc7f77f85fc3d47fd4f0f7717da7fbffd4e8f86fd4f173f,0xd4b1fd4b3fd095fd4ec]) c l5 n5
 have l6_7:=lSF2 rd6_7 721 rx5 (dH rP 232 39 [0xfd4b4fd4edfc4f77fd4b6fc71c2fd4b7f20fd4b8fd4f1fd4f2fd4f3fd4f4fd4f2fd4f4f76fc8dadafc9fd4f7daf200daf5ff5ffd454f5ffd4bbc4f0edafd4f8f,0xd4e4dadafd4f0dadafd4bcfc8fd4f17f77fd4beccdadffd4bffd4c1f39f77fc7fd4e8fd4c2befc5fd4c5dafd4c633fd4c70fd4c8fd4e53fd4cbfd4cefd4eafd4,0xfcfd4fdfd4d0fd4fcf77fd4d1fd4fdf770fd4d3fd4f0fd4fe33fd4d40fd4d5fa3fd4fefd4f1a3fd4fffd4f21fd4fffd4f33fd4f40fd4d7fc834fc9fd0993fd4f,0x70fd500fc6fd4f8fd5017b011212127b02b02fd501b02e2c61e3fd502fd503112e1f802fd5043fd4712fd50237f99fd505fd5035fd4781572fd5041fd07c27fd,0x505fd09afd5060232e1b0e0fd506b0e1f123b02e10e1221f0d3fd50802e0f1f2fd09d2e0b0fd508fd029f56fd509b02b0b0fd509b07fd50afd50bfd09ef56fd5,0xcfd50d0b00b0c3fd50eb00b0fd50fb007fd510]) c l5 n5
 have l6_8:=lSF2 rd6_8 721 rx5 (dH rP 312 8 [0x3fd09db0b03fd09d3fd50b7b0b073fd501f99b70f99fd512fd09ffd09fb0fd09df12fd5083fd0a0fd50bb0fd506fd508b0fd513fd514fd09ffd50cfd09ffd09f,0xb0b0fd50efd510b0e0fd50db0b0fd515b0fd0a1b0e10e2b0fd5050e1f240e0fa40e137f0db0023fd09db0d8b0fd478fd478b0e2fd0a3b0b0fd029b0e0fd09dfa,0x2fd5182b0fd50efd518b0fd50fc2fcab02b0fcafd5102e0b02322b02f12b02e0b02b02b0fd0a4b022fd02c2e1b02b022fd51b22bc22fd512b0bcb022b0fd513f,0xd51cb0b02b0fd51dfd514fd51e2fd0a12e03b7b010fa40020220e132317be5bf52101e2beb0fd0a110bf170b7f191c05fd51f2ce0e1fd51f110e870fa40bf1bf,0x1fd51fbe1fd0a80be1b7bfb0fa4fd0a9fd520fd0a10c00fd521fd522be0bebe00bebefd520fd521fd0aafd522fd52377fd524fd52511fd523b022a771fd524f2,0x95b0fd527fd525f89fd528fd529fd52ab0fd5281521fd52b27fd52910fd52c0b70fd5237f89b70fd50a0b0b0fd50afd0a9fd524fd528b0b0fd0abfd52cfd0abb,2064321591]) c l5 n5
 have l6_9:=lSF2 rd6_9 721 rx5 (dH rP 283 106 [0xfd52db7b00b00fd525fd5290e1fd52e00c3700fd0a9fd02dfd530fd0a9b70b0d8fd0acfd02cfd52df0c0fd527fd52b00fd52e0010fd0adfd02dfd53010fd0a91,0xe1f17fd532221e1b0fd532fd0aefd5337bff4b2322fd01b112217fd533b0221e0752211b05fd5347b0b7b0fd535b0e2fd53675fd537fd07ffd538b011b0e1f4b,0xfd537fd539225fd538fd5392b021212fd534b02271221f171fd53571fd536bf1fd537fd53a17fd4830fd53b1b70fd53c73fd53df9cb0fd53ab0fd485fd53e7fd,0x53cfd53db01b0bebe5fd4860fd53fbe5fd53ac62bc2e3fd487ce2fd53bfd53f2e2fd540fd488fd541fd540fd53cb02fd542fd53db01fd489fd53efd541fd542c,0x60c6c6002bc2e1b7b02322b7b0b011fd02efd02ef011e1f17fd02efd543f56117f36fd544f40fd543fd54421f4bfd545f65c35fd545fd54655f5477f01f01fd0,0x2ef01fd02efd02efd547f56fd548fd54911f01fd54afd54b7f29fd54cf9ffd54dfd54ec35f01fd550f4ffd5517c3f0afd552fd5531]) c l5 n5
 have l6_10:=lSF2 rd6_10 721 rx5 (dH rP 372 3 [0xfd0b2fd547fd0b2e1fd54dfd552f4bf4bfd554fd55577fd556fd557fd558fd559fd55afd0b31f01fd55bfd0b37fd55cfd55dfd554fd55efd483fd501fd523fd5,0x5ffd560f8971fd555fd561fd5627fd563fd5647f27fd566fd557fcbfd0b4fd548fd0b4fd0b4fd568fd569fd556c3fd558c3c37fcbc3f9cfd56afd56b7c3fd559,0xf01fd56c7fcbfd0b5fd0b5fd56dfd0b5fd56ef0a5fcbc3fd0b5fd549fd0b5fd0b5fd54efd5537fd55a7e0fd55efd5617fd485f01fd56ffd570fd571fd572fd53,0x3b0fd573fd534fd573f01f17f01f0155f017c3771fd084fd0b2fd576c35fd5767fd577f26f4be2fd0b2fd0b6fd0b6fd578fd57955fd57afd57bfd0b7beb0fd57,0xcfd0b75fd578fd4865befd579fd57d5b0fd57ef5ec3fd56afd57afd566fd57f5fd57bb0fd5807f66b0fd581fd5701e1a71c6f4b122fd0b82fd582fd554fd5782,0xe1fd5832c62e07a2c6c62fd555fd57922fd556fd584f4b2fd0b9fd0b9fd545fd557fd558fd576fd57afd585fd586c6c6cecea72e0fd0ba2e3fd0bb2f02fd559f,0xd57bf40fd589f02fd55a7ce2ce2fd55bfd57c22fd5822e2fd58a22fd487271e0fd55cf365fd5832fd55dfd58cfd58afd55e7fd488fd55ff295b0fd58efd56027,0xfd58f2fd56171e02fd0bc11fd562fd57d2e0a72fd590221e0fd563b02e111212fd0bdfd564fd57eac277fd590fd0be11c35fd58575fd584fa211c3f36fd5867f,0xcb71e3752e11e1fd56bfd57fa721c3f365f02b0fd56dc2c2f70c23fd546fd56cfd56efd577fd580fd589c2fd58cfd58fc2fd489c6fd44cc6f3cfd56ffd581c6e,273]) c l5 n5
 have l6_11:=lSF2 rd6_11 721 rx5 (dH rP 317 128 [0xf3cfd591b02b02fd571b02e5fd01b2fd01b2fd572b0221e075c6c611fd591fd5731e0f3a1f3a1fd592fd5931f3afd594fd504221e5fd5021fd0781e1fd592fd5,0x931e2befd595fd596bef75d8befd503befd079bebef3a1e0fd597fd5951f75f4921fd5041fd598fd5963b0237f98fd599fd09db705fd46fb0fbc1fd599fd07e1,0xe00b71e2beb7fd59a110131b411b711700f241fd59a0e1fd07f110e870fd59b010fd59b0d81fd0c070be1b0bfd727fd01b51f3afd59c7fd592b7b71d81e1fd59,0x31e0b01fd59c1e571fd07ffd59dfd59efd505d7fd59dfd59f2fd5945fd59efd59f72fd09df89bffd59dfd5a0b6fd595b7fd5a1f9cfd5a2fd5a0fd5a300fd596f,0xd599fd02dfd505fd485fd5a47d8be0d8e0befd52abefd085d8bebefd0c100bebefd085fd5a5b0fd5a5b0bca22bc2232e03323afd5a0710fd5a1fd5975fd5a227,0xfd598fd5a3320fd5983fd489fd5a4be0fd532be00f2510be50cf0e110f780e2b0b0fd5a7013bf277fd5a72110e0fd0c41fd5a81fd5a901771b77fd533fd5a71]) c l5 n5
 have l6_12:=lSF2 rd6_12 721 rx5 (dH rP 199 6 [0xe1b0110e270fa40e01e2fd0c4fd50dfd5aafd5abb0cfb0cffd5acb0fd5adfd0a1b0b00b0b0f24f24cfcfb0b0fd0a1fd5aafd0a1fd0a1fd5abfd5acfd002fd00,0x2fd5a7001e2beb0fd0a1fd0a10fd0a1d8b0fd5ad0fd5a8fd5a9df0b7b07fd0c52217fd0c5fd5aefd5a80fd5aff46fd5af003fd5ae0b200c3b80c30f78bffd534,0x7050b01fd5b1fd5b20e1fd535110e4fd5b30fd5b4c30f780fd5b51b01fd537fd5b6fd59dfd5b70fd5b80fa4fa4fd0c7fd5aeb0b0fd538fd59eb0b0fa4fd5b3fa,0x4fa4f24f24fd5b4fd5b5c3b2fd5b6fd5b800fa4b0b01fa4fd539fd5b6710fd5b7fd59ffd5b80e01fa40e5b000b00e0ddf5efd5b13f66fd5b211011001b600110,2086211]) c l5 n5
 have l6_13:=lSF2 rd6_13 721 rx5 (dH rP 261 25 [0xfa0b6100110fd5bafd5bbfd5447fd494fd545fd49510fd4967c3fd4dc2fd5bdfd5bd0f5f0fd546fd4970e5f870f500f140fd4ddf14f21fd5bad5fccfd5bbf11f,0x32b60fa50fa50b601fd5c1f410b60b6001fd547fd5c3fc0fd5c40fd5c5fd5c60fd548fd499fd50dfd5c7b6b6fd5c8b6fd5c9fd5cafd5c3fd5c500fd5cbb6fd5c,0xc0fd549f830e1f0e0e0b60e3fd003fd003fd5cdfd5cefd5cf10fd54a110e4fd5d00c300fd54b1f29110fd5d2110e8fd5d303fd5d40f25fd0a9b6fd5d0fd5d3c3,0xfd5d67f0db007b8fa6fd54d7c3f9d0c3fd5db00fd5dcb8c300fa6fd54ef740e270e2fa677fd49dc30c3c3b0b0b6b6f24f24b6b6c3c37010fd550110e4fd5dd00,0xc301fd5d40b6fd5ddcffa63007f0db00b70fd551fd49fc30e0b8c3fd5e00fd552c3fd4a070c3fd5d6fd5e1fa6fd553fd4a10fd5e20e1fa6077001b0fd5e30fd5,0xe41f9e0fd5e5070fd5e6fd5e7]) c l5 n5
 have l6_14:=lSF2 rd6_14 721 rx5 (dH rP 436 75 [0xfc1fd5e3f84fd5e87fd5e6fd5e710f56110e4fd5e900c30c300b6fd5e9fd5ea7fd5ebfd556fd5ebfd557fd5ec07fd53ac3fd558c3c3fd0cefd5c3c3fd0cee0fd,0x5e3c3fd5edfd5eec3fd5ebc3fd5efc30fd5f0f27c3fd559fd55afd5f2c373fd09db00fbefd0cfc30fa17c3e0b0b0fd0d0fd5c4fd0d0b7fd5f3b7c37fd4a77c3f,0xd5f4c377b00e6fd5f50e177c3077fc27fd5ebf6907fd5f8c3c3fd5a0c3fd4aafd5ebc37fd5fa7fd0d1fd5c5fd0d1fd0d1fd5fcfd5fd7fd5fec3f850fc3c37fd6,0xc3b0010e4fd563fd601fd562fd5631f27b00770e1f240e0c30e377fd0a9f68b0b0b70b00b70c3fd0d2fd5c603b0fd566fbf0b7b27fd031fd031fd5ecfd5f80,0xb7fa60b6fd603fa6fcbf8600fd60407c30e2b7770fd4b1c3b6fd605b0b0b7b0e0b7b0fd520b0fd5a2b0e0fd5c7b0b0b7b0fa40fd0d2fd5ca0b0b0fd568fd4b3f,0xd0d2fd0d2b7c3cf0fd031fd0d2fd0d2fd5c9fd031fd5dbfa6fd5edfd5fcfd569fd4b4b2c3fd031fd031fd5eefd5fdfa6b7fc4c30fd5efb0e00b00fd0d3fd5cbc,0x30b0b0fd56afd4b670fd5f0fd5fe00fd56b001df0fd56cfd4b70fd5a9fd5af0e7fd603f680f14fd606f140fd4b87fd6047fd606f6870b0fd60700b0fd521b0e0,0xcfb0fd0a1b0fd5ccb00fd6080fd607fd6080fd56df760e4fd603f14fd6090f140e3f14f14fd60a00fd60b0f46fd5af0fd0d4fd50ffd522fd530f14fd53efd56e,0xfd5a4fd4bbf1400c40f0e0f240f240f140fd60cf140fd5dc0fd5e1f14fd5e80f14f14fd5f2fd600f14fd4bcfd609fd6047e0b0b0050fd0d570fd0d6fd5cdb05e,0x20700fd60d177f68ddddfd60efd60ff27f27b7fd5b1fd0d7fd5cefd0d7b7d5f5ef27f687b77]) c l5 n5
 have l6_15:=lSF2 rd6_15 721 rx5 (dH rP 242 56 [0xb7377b7fd5b277fd0d8fd5cffd0d8b7f11f6677010c3c370fd0b2c3c3fd576f8ac37c3c3fd4bef2600f24df0fd577fd4bfbeb00fd57ac3fd5f00fd5ecf5efd57,0xbfd4c1f66c3fd5fe0fd5f8fd4c20e3b0fd614fd57db0bef5efa6fc5fd57fbef05fd0da0fd580fd4c50e1f24fd4c6f66b037e0070b0bec8d5fd616fd617f5ef5e,0xd5f27c8f11f66f66f117fd5ebfd584fd585c3fa2fa2fd586c30fd5ef2bc22fd0bb2e1f272f27f5ef02c37fd589fd5f20e122112170aa7e0a11ce1e070cece002,0x200fd4c711fa21701121702bc2e1f27f5efd4c8fd5f4f027c330c2c20e1fd5f500a0c27fd4cbac27fd4cefd5fafd618fd619aa77a7aac27a7e0aafd4d0fd618c,0x3fd4d1fd619c3f02c3fd4d3fd600fd61b01122ce2fd601fd6142e0ce]) c l5 n5
 have l6_16:=lSF2 rd6_16 721 rx5 (dH rP 166 45 [0xfd590f27f27fd0a910fd61b1f68fa6fd6051fd61c30fd61c3b010b01fd61d7fd4d4fd4d522c3b72e0f68fd603fd61d0fa3fd60477fd6073fd608fd4d7fd609c2,0xfd0dcfd60afd60bfc60fd61ef24fd61ffd60cfd606fd6200f0bc21fd6207172e3f27f5ef272e07e0f667e022d52e1f5ef272f1122f6672b011fd60db02e4fd62,0x12bcfd60efd6162e3fd6222bc2e2fd0defd60ffd6172bcfd6219f32f320b60b69fa50e09911fd5c10f1e1101fd0df1f1e0e11fd0dffd623b6b600fd624fd625f,0xd624d0fd62510fd62600fd627fd623d0fd626f30fd627]) c l5 n5
 have l6_17:=lSF2 rd6_17 721 rx5 (dH rP 160 116 [0xd001f1efd6281e1fd628fd62611fd0e011fd62910e3fd5c3fd62afd5c4d0fd4e0fd5c5fd62cfd62afd6269fd624fd627fc0fd62cfd5c6b6f72fd5c8f72fd5c,0x9fd5cafd499fd62cfd5cbf30f30f83d011f1efd5cd9fd5cec7fd5cff1a0fd62e0d2b6d2f28b60dcd2b6fd632fa70f28fd633d0fd62edcf30fd63311fd634fd63,0x2fd635d0fd636fd6370fd636fd638fd634d0fd637fd6381fd0e41f1e0e0fd63594001fd0e40d001f1efd6390fd636d01fd62efd6391e0fd6371e0fd0e51100fd,0xe6fd63bd0fd63d0fd63efd62efd63bd0d0f1ef17fd633fd638fd63ffa0fd640fd641fd63dfd63ef1a1f1efd0e71fd642fd0e6b6fd63dd0fd643]) c l5 n5
 have l6_18:=lSF2 rd6_18 721 rx5 (dH rP 156 29 [0xfd643fd63ed0fd64494fd644d0d01e1f301f301fd0e8fd63fd0f1efd640f17d0fd641f301011f1e1f1efd0e9fd5bafd645fd0e9fd0e6fd0e6fd0eafd5bbd0d04,0x80e0da0f200f2000fd646fd0ebfd6468fd5d010fd0b3110e8fd0a90fd0a91fd0ec10e11fd0ec4fd5d3fd5d4001fd0ed9fd623fd5d60e01fd648fd648bd4c37f2,0x8c3f28fd0eefd6244f9df34fd5dbfd5dcf74734fd0effd625fd49dc3dc33fd0ee33fd4943e0441142347223201fd5dd039fd626fd49ff72fd5e03f349fd627fd,0x4a0f72fd5e1fd5e27fd4a1fd0f011]) c l5 n5
 have l6_19:=lSF2 rd6_19 721 rx5 (dH rP 258 115 [0x1fd5e39d0fd4e2fd5e5fd64cfd64dfd64e4fd64cfd4e3fd5e6fd64f9fd628fd64dbd7fd6484f9efd64ffd6502fd5e7fc1fd4e4daf20fd5e8fd64efd650fd651f,0xd6512f84fd64f0bd243fd652da1fd6522461e1bcbcfd06213fd5e9fd5eafd0f1fd653e0181e658fd653c8fd629c885511fd5ebfd5ecfd0f2fd5edfd5eefd5eff,0xd5f09fd0e624f27fd5f2fd0f3fd62a4fbefd0f333fd4954733001344fa1f34fd5f3fd4e5fd5f4fd6547fd65444fd4a7f340e3dada0e0fd0f4fd5f5dae0bd7bdb,0xd4fc2bde07bdbdfd4e8fd5f8fd657bdf34fd63dfd657f698dabd7bdfd4eafd5fafd659bde2dabdf2677bd7bdfd00abde07e1bdbd77fd0f5fd4ecfd5fcfd65efd,0x4edfd5fdfd65fbdfd659bdf34fd62cf34e188fd65efd65ffd660fd661fd496fd662fd4aafc7fd5fefd663fd663f349fd63ef85d4c3d4fd4f0fd600fd665d47fd,0x6654f34fc33bcf16fd63ff8a3bcfd660fd661f8afd6663bb3fd667fd6629fd640fd6684fd667fd66923f1ffd641da47719fd6422472fbffd657]) c l5 n5
 have l6_20:=lSF2 rd6_20 721 rx5 (dH rP 299 32 [0xfd603fd4f1fd604fd66a7fd66af86732f6bfd643fd4b1fd0f7fd4b3fd65efd5bdfd4b4fd65fc3fd660fd661fd0f8c3fd66cfd0f9fd662f34fc4fd4b6fd663f03,0x4fd652c2fd4b7fd646fd606f20fd0fadaf18fd6443225fd4b8fd66a0e4fd66e0e0fd0fcfd66ffd670fd0fc0e3da00fd4f40fd0fd00fd009fd009fd671fd0fdfc,0x80fd4f4fd609dafd6724fd670fd671fd672daf76da0e2fc90fd02800fd673fd0fe0e1fd67400fd0fffd6750e1fd676fd0fffc90f24fd677fd4f8fd60cfd678f0,0x3f30fd673fd676dafd678fd646f35fd651dae0fd67afd67bfd497fd67cfd4bbdafd665daf5ffd67dfd66efd00afd67efd67d0e1fd66f0e0b80e3fd00bfd00bfd,0x670fd67dfd00afd671fd03cfd6722fd66afd4bc7ccf26fd67a557fd03efd67bfd03ffd1007fd680fd681f29fd67c7fd683fd684fd68377fd6841e85fd0f8fd10,0x1eabefd078fd6661fd685fd66cfd681bb1fd6861e9be1f0ffd0f9f29717fd688fd689fd667fd683fd6853fd687bb7fd684fd68631befd66872fd688fd6694fd,0x6895be5fd68afd68b4fd60f9fd645fd1024fd60ffd68c8732fd103355fd1033bca3822abc2e0f1f552f1ffd653d782fd104fd104131832fd105383fd68ff353f,0xd68fc20fd690fd68f0e13281fd68f258]) c l5 n5
 have l6_21:=lSF2 rd6_21 721 rx5 (dH rP 226 105 [0xb0fd6902332327542e032e1711311552e0b02322b02c8b082342272e0332e03248fd691f26fd69180da0e1f35f35cccc44cce17ccccf26ccccf26f26ccccf26f,0x268f3448cc8ccfd1068fd696fd4be88fd6978f26fd6978fd69685fd696fd64688fd107fd108f35fd698fd698f35f350fd699f20fd69afd69bfd646daf35fd69b,0xfd69dfd4bff35fd697f35dffd6988f26fd69d5fd046f26f2672fd109355fd10933d7e03e04e123472e03320044f39fd69f2f1f552e0f1fbca22fd69f2fd69f52,0xfd6a031fd6a025fd0480fd048fd69fb0232e330c200fd6a0c9bc2e2372e0bff5ef397f3937f39f66f39f39fd69f3f34fd663fd4c1]) c l5 n5
 have l6_22:=lSF2 rd6_22 721 rx5 (dH rP 281 18 [0xfd6572fd6a3fd4c2fd10b355fd10b3bc33a3e0fd6a3fd6a4f3a3fd6a5fd6a6423fd6a52323be0fd0b7be0e1be1fd10cbefd6a93f5713fd6aa23fc5fd6a334fd6,0xa03dafd4c533223fd4c6bef7511bee0d8fd079fd6a4befd6abf3abefd6acbee0b0be11bee0f425be5fd6a5fd6abfd6adf3a5fd6ac11fd6a6721b0d835be13be1,0xbe13d8d8313be1fd6172bffd617fd6ae033433bc355bc3bca3bc34230088334fd4c74343c2c243343fd4c8fd654fd691433433fd4cb7fd4fcfd6188fd6affd6b,0x7fd6b1387fd4fdfd619fd6b233fd10f33fd10f3fd4cefd6598fd6af33fd6b2a3e283fd6aff344fd4d08fd6b0fd6b3fd6b1fd6b3fd6b2fd6b338f34fd4d1833f,0xd110fd11133f02fd660fd696bcbcfd04cfd661f02fd6b68fd6b73f34fd6b83fd6b9a3fd662b4fd6bbfd112bc2bc5bcfd113bc3bcbc22bcfd6bb43c2c243433fd,0x4d3fd665fd69743343]) c l5 n5
 have l6_23:=lSF2 rd6_23 721 rx5 (dH rP 381 48 [0xbc2bc3434433b43343f973bc33bc3bcf972332327424552332242334fd6b63438234724223232e132f1f2e3bb2f1f2f88fb92fd666fd6a42e1fd6b82fd6bd2e1,0x332242232de32342342e4bc22a72f1ffd667fd6a5fd6be2fd6bd3fd6bf2d7f7323e043436b483a8afd1148b4fd6befd66983e1442e1fd1152e1432a3fd1163e3,0xfd116fd11633fd6bf33fd6c0334fd6c0fd6c12332327242e03224f37bc2e1322322423fd11835533fd1183d733d73e0834b49fd6c234a3f73fd11933fd6c33e3,0xb4fd119fd6c4fd11933fd6c53f733e283fd6c6fd6c1fd6c63234742323223bc2e133242341e1bc3240e24404e0fd6c7fd11abcf57bcf5754f57bcfd11bbcfd11,0xb11bcbcfd11cbcbcfd6c7bc221e4211211fd6aa2234be38138f5748f57724dafd61df20fd4d4fd6b352fd6ae232fd4d5fd11d33fa3fd66a8a3a73e022fd11e3b,0xc52e05fd0f815fd6b62fd6b772fd66c1f75fd6b8f492f4a1]) c l5 n5
 have l6_24:=lSF2 rd6_24 721 rx5 (dH rP 306 118 [0xfd0f91b0c62fd6b9721fd6bb721e1441152e0fd11f3fd6c8fd66ec20fd6c9fd6c800fd66f003fd6703fd6c84f35f353fd671fd120f183c2f183fd4d7fd672fd6,0x98c2c243e1fd11a339403fd6cafd121fd6cbc2fd6ccfd6cbfd6ccf183fd6733fd6cdfd6cec9c9fd6cf0e3c20c9fd6cd0e3da0e0fd6d0c943c2fd6ce3fd6cdfd6,0xd0f18fd674fd6d130c200fd67500fd6d1fd6d200da0e0f09f0994da0e044fd6d13fd1234fd67643fd6d4fd6d4c2fd61efd6993fd6d5c2c24fd124fd6d54fd6d6,0x3e3f18f18fd6d7fc6fd678fd69bfd12534c93fd6d73c23e1fd67afd69d33fd67b43fd126c2fd6dbfd6dcfd6ddfd6defd1273fd67c43c9fd128dafd620f203322,0x1fd6c825fd67dfd129b0fd6c9fd67efd12931e32133fd12a33fd12a2a2253bc33fd11a2fd12b327a228232e5332725261fd126fd100fd6db24fd04dfd6dc289f,0xd6de2713fd6801fd6de2f49f4a1fd681f49fd6e11fd1272c6f296fd12c2fd6837fd6e1fd6e2172fd684f571fd1282461f574b4bcfd105511bc51e1]) c l5 n5
 have l6_25:=lSF2 rd6_25 721 rx5 (dH rP 244 85 [0xfd10521331e12121b4bcfd11f3bc335fd11f3223fd11fbc1f571e422bb22f4a2f4a2fd685fd6ab2e2fd6e1f4ab11e1fd686fd6acf4afd6bdfd6e3f4a2e111de2,0x32fd68815fd6be177fd6891e1722aac62fd687fd6ad442fd6e2fd6e31fd6bf72b47243137615be1ea3e0131fd6e41e0f37fd6c01132e333232e01e6fd0e0f4af,0xd6c21f4af4a1f4a1e9fd0e0f4afd6c41f4af4a1f4a13fd6c3138f55fd6c51e331e2b0fd6e5fd6c31b4b41b411b41e03118131e38fd6c642242e0bc2e2372e2bf,0x22322732fd12d2e0bf2e2d52fd68ad52e0bc2e1fd68bd5bcbcfd621242d57322fd68cf1132e0372e10022]) c l5 n5
 have l6:=(LNa (LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa l6_3 (LNa l6_4 l6_5))) (LNa (LNa l6_6 (LNa l6_7 l6_8)) (LNa (LNa l6_9 l6_10) (LNa l6_11 l6_12)))) (LNa (LNa (LNa l6_13 (LNa l6_14 l6_15)) (LNa l6_16 (LNa l6_17 l6_18))) (LNa (LNa l6_19 (LNa l6_20 l6_21)) (LNa (LNa l6_22 l6_23) (LNa l6_24 l6_25)))))
 have n6:1655=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 1655 rx6 (dH rP 1169 93 [0x8f5b404b244b240c104f3f1c58c1001b210b210f5b01f6d1e321e0a121f3f1e021f6d8013114e01144014a11c511f9f1e240041e0db202bc22f872212122fd13,0xce2ce0201e0017f53db2e0a07112ce02ce09f4ffd41c424420410f53fd131414014fd1322fd133fd1332bf211424240404264022440990e24204020102440e3,0x220e29090e5434044727066200103441e3211001e15120b7101e0ca09094994499419190909401440141c001fb40e24e21424640416426424001bf009904e001,0x4701701bb001b10e4440e1601609094699fd1354499419190909401440141c001f500e24e21424640416426424001bf00990e2430472070103440e34466010c5,0x10b1010210e0b600fb40e32702f50007a0e0100204e011011b2c0f451515115c0b8f7af451b01b0fd1360b701b7f481cf1b7f13010cfcf2e0b60072721e7441c,0xfb81e2f4800b601fd13819191e1430472171e1084031f361e2f13811f368fd139fd139989f92f451e0515864e034a8c072723131442998100142042e01120847,0x82bf2e181919114e001472171e108104421e2f198166161e2001e0f190072171b811211cf22b81b2f6d01109090e140147017101040e110e11f8b044040076fd,0x4252fd13bfd13b9291010bf24224a2a00220021120a740510fd4266c0fb5510b010c00fd428fb50e6cf00b60272070e2f6d00f5c0e020e1a040e1b60e6400401,0xe01f5c1c90e1440e180e21fd13cfd13d99fd13d155143a472273113446fd13d6fd13dfb6fb51166446c00046fd425fd13e99fd13e433442243223fd13fe1499,0x449943929fd13e9fd13e94e22424343426426424232321e4551e1fd42604115e01151e821e8572171f451fb5121e0b922f9f5457fd42b4c517c1401c51e6221b,0x1e3202101b0221e4221e32a1002101b02b0fd14022fd1402f0a55722f87227a2e2f7a2fd42852251e1fd42cf0a2211b0b1b01b01fd42d11b20fd42e101b21e6,0xfd42c1e10101e3011f13110e07f531701b7f48110f5c1fd42f1e0b2f7bf7c220f7b1b21f6eb81b202f7c10101e1001f4f1d01e10f1a100f0e101e0fd141014fd,0x42f1e100fd41c1e00e041e0fd1424404b8f7bf93b84e1f7cb8140e11010130e04001fd1434e104e0fd434cf0084e0]) c l6 n6
 have l7_1:=lSF2 rd7_1 1655 rx6 (dH rP 1643 80 [0x990e24304720701030e064e00e030e14466fd43540f689fd436fd4354e00f3d44fd1454344c244c24fd0aa434f204004e0fd0aaf6ef93fd43444fd4354e0fd1,0x46fd43644004fd1459f3d9101033b8e0cf43047227311360684e2661ee51bc151f921fb61e1211bc1121b91bcbc4fd437434fd43834b91b13fd1479921001242,0x2aa4720721120a742fd147f112bf2e0fd1452e0002c7fd14822372272e282fd425bf2e19898210014204722721120847bf2e18234554240254a2e03602064602,0x4325532e20260abc2212122332ce02010102525e032e002ce03434204e001432e00032003552e103202452252e1f7d2332321212abc2e1f7d20031001552203,0x202332522532434030343f6f40344303fb7635533ba3363fd14a9396434e03d73e2633f7e232f7d3f6f3fb730990e04e0014702703bb001b10e4440030660520,0x2e10ea2002fd0a4002f120020e320f0010b10220e820205002e00e0fd14b344fd13f3113e1fd43d3131fd43e383e32525fd14c030b833b8e13fd43d0303b2332,0x20e03232e0b63e01313fd14d030b8b813fd43e0103b2332020e05252e000b2fd14e3b683b800443300b23e0f329391e00143b80033110072273113034033fd1,0x4f9fd14f9441044b2b2404133722731130810662552200fd150200b2002e232e2b2b22e002201221200fd1511001005225232bc2e10220e3404e00e1300c2f15,0x3fd43fc203df003f5d0e0c10e0fd441033440010e4330e09090e24001033007027301040e03305203e10e0c40e0fd43f0e2302030e7200310e0330e0b10e0f,0x5d0e2302050e3330020e2440e1fd4410e030e13e125bb5525f0a211515512515e025255225e322552521e2a1e0b412122b1f0a13131e121315b112b11b11b111,0x515151515155fd15322f7d5232352520990e04042040201020e3220e290b600fd442970e473040a0750b27005e00e21b1003bb002fd154525fd1545e126525a2,0xf12bb52b95c52525f0355f0323323223fd154f03fd154f0325353b952b95b95b952e23233232e00550e1252b2fd155020bf2cd02022f7f2e555050b220e12250,0xe920202020e125525e320505e005055252e0352f12552fd157505202e000fd158266552e10fd44420232552e1332322f12f1223232b9553b92e23232fd159525,0xfd1595e12f7d525fd1532525f0355f032332fd159f03fd159f032535b95b952323020e620202020e12250e25e0050e0fd15a0505e3f1b0505b2255335f125525,0xfd4452500200fd15c200cd2e0fd4462e0f7f2e155220550bf20050550050e1c400fb80e730fd44820f1b0e02f65003f1200232325532e11512b15e02323b0020,0x10102e11102c60b055b023325225b022b0fd15db0fd15db02535e2b0a52bb5f0a5f0a552252e23232b9b15252c62c62b03e21010e0b00301e03f000103b22323,0x5252110e13e00e010e93200250e0ab4221212fd15e020101022f542e1f705050e0550210e0220e6202020e350e1430c1fd44c007fd15f9291014bf2426242200,0x220021120a70fd1609fd1609fd160e11514b9b9554341fd161f6f337227311355f0ac9c1fd44d005]) c l6 n6
 have l7_2:=lSF2 rd7_2 1655 rx6 (dH rP 1153 109 [0xe09090e04004042202200201070e0899fd1621541431472273113558fd162fd1628b9b9558fb7338c8f0355f03bc33bc3f03b435b4f03b4fd1635fd163f03fd,0x163f03bc5353b45b4a5e2b95b95bc3bc35b4bcbcf7e5bc3bc35b43c53b4bb53b43b45b45b46382b41fd44e115f33151fd450f00b42b41382dd2f6722d5fd1659,0xd591144d5d56d566d5462d52f7f4d5dddd2d52f54d5c188d5662d5a2bf2f712231221312323b3fd16733c7223f1137a232733fd12d232f703fd44d383e02f67f,0x71a0e0fd1689fd1689cdcd1014cdcd4f676341fd454cd7a200731130a70fd161fd1610e09090e2400404107a0027301070e088001e0212a1e522fd455323e027,0x23720323fd456031e071e4313a1e2fd4551fd4561e42113311f2a638131e021e0012a1e1f941e20021e0ca52231212f9412122fd16afd16a0201e0017fb9ca2,0x270a21102b70fd16afd45a32024310fb911040123321414324242e03224a141e32fd16b13fd16b13fd16b12fd16b1e2fd16b1fd16b1131212131fd45b11f9411,0xd71d72a2262211223232c5112bb323231310e090b600fd45c90e070073040a07270332001030e099040e0420402001b1002bb0e3221e0015a151e2f801e20051,0x15e01151e087078100113f2af808131e05a151e0fd45f1e35e0115110fd45f801130e29090040e44340307270f2ac920e01b1003bb0e031e42f951e0001e1512,0xb7101e2db2e1b2442e232e0332321001e00013131e10fd461101e00031e0310a040e011011400413110013a31e001101e00031e0380113c8fd461fd46211f2b,0x1e231fd463fd4641e032339291e001732e072420021f81120021120a70e19090040e44340307207001b1003bb00f2ac9011010fba10e0b60e0fd16d0e0b87207,0xe110e0119dc911fd16e1e03712f81117a1e2f2a1e33e01c7fd16ff2af0b3f96c81e2011b2fd455811f2a180728c8fd46a154515c8b2fd46bfd46a1b01b011fd,0x1700b701b71cf1b7f19010cfcfb7fbb002b272721e1f2b1e5311cf110e0b21fd17134404233454334f974231f2b13113e0b33fbb64e0338fd17211fd172989f9,0x8fd46a1e05458f973345438c872723e0131e02998100445242e0112081782bf2e381e1a141331e181e14114130010e010a1310e813110]) c l6 n6
 have l7_3:=lSF2 rd7_3 1655 rx6 (dH rP 902 72 [0xfd462130011001fd46ffd4641e03133239291e001732e070421121fbc1223211272301e2001e0f130072171b211fd47111cf1991e13712fbc117a1e281e13e01,0xfd1731f3fb2011b212f2a721f2a6513f960131001e000121c61e10f96101e00021e0fd4738fd456f2a1e03f80f994510c9f9a511bbc900b00f0510b10fbdf9a0,0xe5f3f0e4cf00fd4770e0b220fd478072070e1f3e0e830e1a0e410e01fd477b20e01c90e210e7cf0e01fd1750e04fd17633034420423434030342423f8900fd17,0x73f0b00463fd478114400fd47b3f0b3e0c1fd47c0072bff82c92fd178f2a2fd178929004010bf2e04262452002200221b1122bb0a70ef00fd17620fd47b0020c,0x60c9bb00f82c9fd179e09fd1799f2afd179114515f9bf9a114345f2af893372273f821b11fd47f3b411c9c933c1fd4802b43441551e1f9911001e05151e8f0a1,0xe45712f94117a1fd46a1f9a1e421b9fd17afd481157c11317fd48210133243fd4815b021b01011212fd17afd4831e6b0b01b01e1012a1e00021b0e02b02b0e01,0xe121cefd05bb0b0fd17b225517a212f957c622cefbafd46bfd471fbdfd17bfd17b25521e1f9cf0afd485fd17a11b1b0b01b01fd17c11b20fd173101b21e6f9c1,0xe1001011f19110e07fb91701b7110fd4771e621b2fd488fd489fd4852a701a1cefd4815a2fd48a1b212b7fd478001b2fd4881b20b210b210fbb01fd48bb21fd4,0x89121fd48c1b2fd48df730fd48f011001e0001fd45a1d01e10f1a101e000f0e1e0fd17d004421e0001100661e061e02141640b26fd488b2b2064fd4906b26fd4,0x89004410440e916100464660cfb2040b20fd491b233f1b63e399fd17e443e02233f973f896343643fd4813e0644080fd17f44031300f3d4400c233c23e10f203,0xfd180340043fd48bfd490fd4913e0fd17f331e85113fd45b115b41f981f9b1e531e1bc3133f2afd49231991e1372071e10a701e43d5260132fa0fd4942b41fd,0x181e09fd1819d5d54010fd182fd48c4fa06340d572073fd4951b11fd1823bb0a70f2af2a]) c l6 n6
 have l7_4:=lSF2 rd7_4 1655 rx6 (dH rP 1653 119 [0xfd49222fa03fd18399fd18344fd49664224dd22ddf0b88c16fd18300c0fd48d6e12322fd4946332b22033c73fd1842272273223383fd4803fd18420023f73331,0xfd18599810044034722731130817fd186fd48f881991e00072171e178101e23009b6900fd4970e14204020102440e122448fd187fd187989fd187989b9e0585,0x1515864846434a8c042427272fc02823131440990e24204020202440e122770990e242040201020e064470e3224040f0395949944699fd1874fd187929fd1879,0x8945644554b9b952b95b95854644644242484626c04242fd4992820990e24204020202440e3224040e0b640ea4f83044f9d040f0c0f0c4e0f7440fd49df0c4fd,0x49e400f0cf0c0e240f6a440fd4a04f0c0f0c040c400f0e40f0e440f0e4f0cf0c0f0cf0e00f0e00f0e04e2f0c4f0c4f83404f0cfd4a14f0cf0c4f9e400f0cf0c0,0xb6f8304004fd188f9d0076fc1f840e0244fd188929621010bf2e04224a2a0022fbe2240402112206a474fd189f74fd1899fd1899b686b8e10cf00404e066c060,0x664242b02b02009c4900fa10e144064204020b00e540046e1fd18a9fd18adcfd18afd49dfd4a196fd18afd18a9fd18a91515b9e05f55543a47f842fbe267a31,0x13446646466f0c4242fd4a72fc22c7f9e46fc104fd18bfd49efd18b929bf2cd020774e0262422f6922002e10990e5a47442040202020e37007220e2c4c440fd4,0xaa440f854f0c0f0c00f0e00f0e040f0e440f0e4f0cf0c0f0cf0e04f74044fc3040f0c0f0c4e2f0c4f0c4f0cfd4ad4f0cf0cfd188fc3fd18892962cd020bf2040,0x4e0224262422f690022fd4ae2e3009c4900fbf0e14e02040202020e3400422f03959fd18a9fd18afd18afd4ad949944699fd18a4fd18a929b95f55545644554b,0x9b952b95466442fd4ae246f8622fd4b1464464424226f0c064e10404044c244c244fd18cfd18c443df440c1440fa144040e144f03959392949944b499fd18d4f,0xd18d9fd18d93b452a545344554b95b95422442c52bb432324b44464434342424fd4b243b13fc0fd4a7fd4b344fd4b4345fc4b138fc2fd18e92910102cdbf2242,0x2aa472072112206a474224422112c72fd18f2372272e0fd12d2e0f2e228b322fc1f69f112e00990e24204720701020e064470e122440e4d00e1fd4b6010f06f1,0x70e01fd4b70e0b80fd4b8b800fd4b90e21010e380e08088b20f768fd192fd4b6fd192b8fd192fd19288b2fd4bbd4d400d4b8d4d4b8e0fd0f9fd4bcb8b8fd4bd0,0xe1fd4be0e0b80e97700bd0bdbd0e0f29fd4bf100101101fd4c01fd4c17f0ff011f6070fd4c210e0fd1940fd4b70fd1940fd194070fd19470fd19400fd19400fd,0x4b80fd4b97d9070b2b27d9d970f76fd4bcfd4bd0fd4bf7d9700990e2430472070103440e344660e1fd4c30e0620440e5774040660e090940e24240207207001b,0x1002bb00220020440e520e22e00b20e17720e4fc50020e4330e14404040e14040220e046040e1220990e0744024701702bb001b10e820220e020fd4c510b1022,0xea27207002e00e0b80fd4c6833fd196b87733003311f43f36f361b81fd4c788b63f02f021b01b0fd1980fd1980b8f76fd4bcb8b81fd4c6fd4c7010b8b2f02f0,0x22020e07272e0b6fd4c802fd06afd4c9fd06afd06ab68b8b800d4d44400d4d42e10b840fd1999fd1999b8b81017b8b8f43f434340e07271f43f4331130840fd1,0x9a27744004422112e0121fd4ca28fd19b9291047b22e04042022072712e011202301221200fd19c120b2021fd4ca0072272b82bc22fd4bdb2220220]) c l6 n6
 have l7_5:=lSF2 rd7_5 1655 rx6 (dH rP 1440 99 [0xb8b89fd4cb0e3c20c2e00e1fd4be0040fd4c30430fc5fd1260f15fd12703df00fd127fd4cc0e0fd4cd0e0fd4ce009090e270e340347017301040e0f61f610b01,0xe0aa0e0b10e0fd4cc0e2b87a070e3fd4bf00770020e2fd4cd0e0b820e06040e5774040bdbd0e44040e1fd4ce0e0820e2f26f26cccc2b0231212e2b0220b0010,0x10fd4c0b01127a2e0fd4cf70b0202bc221212e10b001010fd4c1b01172270fd4d020b0e0b1b0b11010e0b00b00fd4c2b01b0f0f010b0b22b02bf7272110e1b0b,0x1b00e010e9bf207270e2b60e8fd4d1fd4d20fd4c900f06d00f06f3cf0600f3c0f3c0e3fd4d30fd4d40d00f060f3c0f3c0e2f0e0f0e0d00f0e0f0ef0e0f0ef0e0,0xe2d0f06f06d0f3ce10fd4c8fd4cb0d0f3cf06d0f3cf3c0f06d000f3cf3c0fd19efd4d10e04b80f3d939b8310143b83300330072723e011303403b809fd4d240e,0x29090e04003033007027301040e033c0fd4d51e0510115fa360510c0fd4d701151e15fd4d8151e0fa31e15e01151e821e45121fd4d51fd4d71e4fc622f9ffd4d,0xa4bf1c11bffd4dbdbfc62e051125fd0a425fd4dc2151521e0575fd4dd51155252fd4de57a5e0b9725255fd4ddfd4dffd4e0bdb5bb15e025e422525e0fd4df5e1,0x21163fd4de12fd4e0a11a1e1bb1151e55151515151e251552251e05a5725fd0a425fd4dc552050521e0070fd4e151155252fd4e257055b270520f4cfd4e31105,0x72251fd4e1fd4e40bb150321070fd4e50df150235522ba232432e4fd4e62fd1a16211bf2e31fd1a2122324242282e0331e0332b332231122fd1a333fd1a43fd4,0xe2fd4e4fd4e5373733232833551125bb552151521e05151155252355fd1535e0fd157525251e2a1e0b4121212f0a1b9513131e121315b112b11b11b111515151,0x515155fd15322fd4e652323525209090e2400424020720701020022c8fd4e81e0540115fd45ffd4e94510c9fd4ea014511bb4415fd4d8151e0fd4e91e45151e8,0x2f951e4512f941fd4e81fd4ea1e2fd4eb22c1131fd4da13fd4eccafd4eb2e0525fd1a5112551fd1a615275151155fc751157a5e075fd4ef5fd4f05525fd4f12f,0xd4f24fc7bd01bbfd4f3fd4f4fc8fc9c0fd4ef550515fd4f315fd4f71500510c0fd4f0501fd4f825fd4f452445e22fd4f152255fd1a755fc85e0fd4f75113c0fd,0x4f22fc9a25725f0015a5115e00fd1a80701011fd4f951175070b750552fd4fa9fd4fb7c104411fd4f91bbb30fd4fc7014fd4fd41df80fd4fe009b6900fd4ff0e,0x1430472070103440e1446644fd1a9fd50011fd50162211446fd1a9c0fd4fafd4fcfd4fe77668f686611bb1e1fd5022112fd5031fd5041e4212121fd5051fd506,0x1e221fd507221e2fd1aa1e0fd5021e021212fd5081fd5091fd50a1e4a711212121fd50b1fd50c1171171fd50d221e2fd1ab1e0fd50311fd5081212151fd50e1f,0xd50f1e42121211aa1fd5101fd5111e2a1fd512221e2aa15fd4dc1f9551b1515a15151e121fd1ab1b0121fd1ab1fd1ab115151d6515a1fd513515f0a2e2fd5142,0xfd515fd5162fd5172defd509fd50e1e0515115f1cfd504fd50afd50f15151e051e721e2b11e0fd5181e021212fca1511771fd51a22fd1adfd505fd50b5fd5105,0xf1c5f1c5fd1adfd1ad151551fd51c1515a5755b95fd51d255fd51e5575751e9d9112fd520112fd52112151e221e4fd07322]) c l6 n6
 have l7_6:=lSF2 rd7_6 1655 rx6 (dH rP 1986 39 [0xfd1aefd506fd50c5fd5115de5de5fd1ae51fd1ae155755155b91fd524fd525155fd5265fd527257575e01e6d9fd5131e6a1771fd4dd1fc71b911fd51c11fd524,0xfd5251e3711715d9fd528fd529fd52af3a5fd52b5fd52cfd1affd507fd5125f0a55fd1afd8d85fc65fd4eb5e0fd51a5fd073577115fd1af5fd52d2e4f62f622e,0x52b92522f882fcdaa252252fd4f12fd51d2fd5262fcd2552552fcdfd528fd52dfd52e233fd5141515fd52915fd52e5233fd5151515fd4defd4f21fd52f25fd5,0x2aa1b1b11b1fd53012fd5311b122b1fd1b21b1b11b1fd5321e121b11f49b112b11b11b111f7512121f491fd533f751f75fd5342fd1b222fd53522fd5362fd537,0xf492f4921e0f161e0fd530131bc1b4fd5381fd5391fd53a1e8fd53b1272171fd53c1fd53d131212131b91b9b4fd53e11b111b11ab412122b1b41b11b11e12131,0x3b412b11b11b11131212131b4b41b4fd53f2b422fd540223233232e1b1fd531231212e2fd541fd542221b11c621e0515fd543fd544112e1fd5452fd54627a2e0,0xfd54772fd5482fd5492e0bc221212e11b11ce2151511fd54afd54b1127a2e0fd54c72fd54d2fd54e2e1fd54f2fd55011b111b11b1fd53812fd5411b12ae01b11,0xb11e121b11b0b112b11b11b111b012121a1fd551b01b0fd5522fd55322fd54c22fd5542fd555c62c62b1e0fd539fd542b1b1fd1b31b11fd556f1cfd556b1e01b,0x111fd557fd5581fd5591fd55afd55b515fd559b9fd1b3fd55c2e0fd5482fd55d22727211b1e1fd532b1fd53ab1fcedefd5561fd5561b1e11b111fd55eb4515fd,0x55fb91fd560fd5611fd55ffcefd5622fd5632fd549227272e01e8f011e2b111fd5641e9fd56512712fca117a151b91b97b9171b911b9b9d9fd566fcbfd56811f,0xd1b511fd53311fd55b11b41fd5431fd54ad9fd551f011fd557fd5581fd560fd56111fd1b51fd5691fd1b51fd1b517d91d9fd1b57fd1b5fd1b51fd1b5fd1b511f,0xd56a1fd56b7d9fd56c17d9b9e07d9e0fd56d7fd56efd56ffd570fd571fd572fd5737d97d91e7f601fd575127217151e2f0a1e6b9fd1b6fd576fd577fd578b9fd,0x579b9bed8fd1afd8befd534befd544befd54bf1dfd552f0abefd559befd55f5d8d8f035b95b95e1b9b9f60fd1afd8fd1afd85fd1afd8fd1affd1afd8fd1afd8f,0xd1afd85f1de0fd57a5fd57bfd57cfd57dfd57e5f1d5f1d22fd54722fd54c2f88fcd2f1ffd535fd53efd540f1622fd54522fd54f2fd55c2fd5622fcdf882fcdfc,0xd2d72fd57fae02fd5802fd581fcdd7d7f882fcdf88fcdfcd2fcdf88fcdf882d7fd4812fd566fd56dd7fd576d7fd57a2fd582fd5832fd584fd5852e0bc122fd58,0x612b12e51fd1b812fd1b8ce21515fd56efd57b2272272a22fd0bb2e0fd58822fd1b9fd53633fd554f021fd5481fd589f02fd1b9fd1b91fd07c1fcbfd56ffd570,0xfd577fd57c1fd58afd58b515fd58cb9f02f02fd582f02fd5832fd5882fd58dafd58d7f02a272fd58efd58f221221211fd1ba125b9521fd5902272272f022e0bc,0x2e1ce2fd571fd57d2e1fd5842e0fd08a1fd5921fd549fd1bbfd53733fd546fd550fd555afd07cfd1bb1b11fd593fd1bbfd5941551fd58df027fd595afd596aa7,0xa22fd1bbfd1bbafd1bbfd568fd572fd573fd578fd57ea7afd58572fd58d2fd08a1001e12120011fd08e1e0fd51810fd597101e00021e0fd598221211210012a1,0xe1fca01101e00021e0cd22c8fd597fd59951fd08e1e3515fd59a1e0515510e2500a0e115008ac4fd598cd8fd51a500b60e02020201010e3120e120fd59b0d002,0x1010e2101010101fd08e01fd59c0e22e21120fd59d2021f0612fd08e02d0001fd08e0e2a020e1122939321e00143200221100722721120340220e12002a10e5,0x11010210e0b60e0fd59c0e0202020e17700b6fd59dfd59e5fd074fd51c15fd1bcbb1e351e051e655fd59f5fd5a015515fd51dfd59f6ca55bf21540553fd51e25,0xfd5a0511a1e1bb1151e55151515151e251552de5e015a57b05f42fd1bd0501b71515a0705cf255fd5a15570751e7511551e10055fd5a21551399f3d100455722,0x731130814fd1be33fd5a1fd5a2b35538331e2a1e0b4121212f0a1b95181de1e121b115121b1181151515151b3515cf5225282b352521e42121211fd1bf1e0fd5,0x201181fd5a31e221e0fd1bc221219914e02141211fd08f1e0fd5211181fd5a41141141e0fd1bc2212120010e010a1e00ea20fd5a3fd5a4fd599811fd08f1e100,0x15fd59a1e0515213129391312101432112e21122323702721124520221e121313121e2c8181131212131fd1bf11fd5a51181cf2e2112232321fd1c012fd1bf32,0x3231311919499449941919c89894d51442141fd08f11fd5a61181cf4e21642648464164264242fd08f181e3001e0f37112fd5a5112fd5a6001511211cf58fd52,0x451751bb1e100151e1fd5251e75fd5a8fd5a9515150fd5264cafd5a8fd5aa22bf5545153fd52745fd5a9fd5aa521001e15150011bb1e0a105101e000511b41e0,0x55215f1c0557b00f0510a0e45070e2cf00fd5ab0e0fd5ac20757050eb50e1a0e010e41fd5abfd5ad0150e210e7fd5ae0150e14fd5af3fd1c133fd1c1f3d93900,0x40103fd5acfd5adfd5ae330e172723e01130340]) c l6 n6
 have l7_7:=lSF2 rd7_7 1655 rx6 (dH rP 1029 119 [0x3402bffd17732fd59e2bf0ecfd5af2005505e000f1cbb0011b11e8212151b01b01121101aa1e000a1b022b1b0b01515115b1b0f3ab00510151e0f60171e2d9fd,0x5131e2001011a1771fd4e11fd4f90e01b7110fd5ab1e3711715d9fd5b0fd5b1fd5b222d6a2e1bf52b220aa52252fd1c22002552fd1c2fd5b0cafd5b32f023fd5,0x141515fd5b115fd5b352a3fd5150510fd4e2fd4fa1fd5b425fd5b2a1001e1fd4e31fd4fb0011f171e0fd56410f1a101e200d01e0f0ef06fd5b51f061e05143fd,0x5651fd5b6520fd566fd5b720fd1a7fd5b5fd5b62fd1c3fd5b0cafd5b8f25fcb55b8fd0f8fd5b15fd5b850fd4e4fd4fcf29fd568fd5b9550fd100fd5b2bd1e1f0,0x611001e1fd5691f1a1e8d01f0ef06fd5bafd5bbfd5bc1f063fd56afd5bdfd5bebdfd5bfd454fd56bbdfd5c1d4b5fd5c2fd5c31101e2fd56c1e6bd1cdfd5c4fd5,0xc1fd5c5fd5c6b5064fd4dffc8fd1c3fd1c3fd528fd1c3fd56dfd59ffd5a8fd1c4fd1c43fd5c7fd5c13bdbdfd5c8fd5c9fd1c4fd5bafd1c4e1fd5bdfd5c2cacaf,0xd5cafd5cbfd5ccfd5cdfd5ce4fd5cf1fd56e1bbbdfd1c53fd56f8fd5d1fd5cbfd5d2bdfd5d3fd1c6fd1c6d48b8b8fd0f8fd0f8fd529fd0f8fd57055fd1c6fd5b,0xbd4fd1c6e0fd5c5d4fd5d4fd5d5d4d4fd5cad4fd5ccbdfd5d2d4e0fd5d6fd5d7d44fd571fd5cdfd5d81afd572b31fd5d9fd5dabdbdfd5d25fd5dbfd5dc5fd1c7,0xfd1c7bdb3fd4e0fc900fd100fd100fd52afd100fd573fd1c7fd1c7fd5ddfd1c7fd5deb55fd5d2d4fd5dfbdfd1c7fd5bcfd1c7fd1c7bdfd1c7fd5befd5c3fd5c6,0xbdbd7bdfd5ce7bdbd3fd4fd10043fd575fd1c05200fd1c30fd576fd5e0d45c8fd57755fd5e0bd50fd4e5fd4fedffd578fd5e1cc50f2cca55fd1c9fd1c9fd52df,0xd1c9fd57a33fd1cafd1ca55cae2fd1c3fd1cafd1cafd5e2fd5e35fd5e4fd57bfd1cbf3afd1ccfd57cd4fd5d7fd5e25fd5e5fd5d1fd57dfd5e35fd5e6fd57ec4f,0xd5e7fd5e85bdf395044552e03552332fd5e9332324fd57f03232e142e23232e033fd5ea323fd580fd5c8fd5ebca2d150fd581afd1a7fd5ec33fd5c9d12233fd5,0x82d3fd5cafd5edca23e1fd1cffd1cffd52efd1cffd5835533d3fd5eed3fd1d0fd1d0fd1cffd5b3fd5b8fd5cbfd5ccfd5e0fd5e2fd5effd5f02e0552252fd1d12,0xe0d122442e1fd5842e1bf2fd5cdfd5e30fd585d1afd1a7fd5f1d1fd5ce29595210740055fd5cf5454152705752bb151b1505105519914e01511460011bb1e0b1,0x105101e1001e0fd5e42212c0fd5888fd5f2fd1d2651991e04204121e108401e22fd5f3fd5f4315fd1d359fd1d3970105e34340fd5f2fd5f375705e11b1153bb0,0x8403fd58a31d45fd5eff43fd5f51e1a17311f361e1fd58b81e0711715f43fd5ed1f43fd58c53d41fd5f05fd5f63fd58d3fd5f3fd5f71fd5d2a3fd58e32d15fd5,0xd6fd5f5fd5f652b2202fd1d4232e3fd58f822fd1d4200225bf2fd5d3fd5e5299510474514705752bb151b150520525e1252fd1d25519914e0514121e108101e1,0x22121e1a4744121e1fd59081e07117152e1121fd1d5fd5f8363fd5f9fd5dbfd1d599510074534705753bb151b1505145e0fd5d85e2361fd5fafd5dc]) c l6 n6
 have l7_8:=lSF2 rd7_8 1655 rx6 (dH rP 1822 37 [0x1991e0412b3114001e145101e2fd5e6120fd5f8fd5fa03fd5003fd5931fd5fbf15fd5ddf15fd5fc00fd5fdc2c2433400fd1263dffd126fd52ffd126fd59430f2,0xf200f15fd5fec200c2fd126fd5b4fd5b9fd5d9fd5defd5e1fd5e7f15fd5f1f15fd1260030fd595fd1d6fd5fbfd5f75fd5dfae02e10052b22e1fd596002fd1d6,0xfd1d622002bf2fd5dafd5e85a22fd5f722b0b02b022b025b05b02b02fd5ffb02e672e0fd60072aa2e072b02b02e0c62e0b1fd601232e3fd602221b11c621e051,0x5fd603fd604112e07a2e0fd54772fd6052fd606b0e4fd607b0e1f003b0b1b02b02b0e1fd608fd60920202b0fd1d7202e2b12f0d2e4b01e1fd60cfd09a112e1fd,0x60d00b02b0b0fd60e0b0021e0010b0d9fd60fb00fd1d8fd1d8b0f0df00fd60c31fd1d91fd610fd1dafd610fd5fffd603b0fd607fd60cb0fd1d8fd611fd1d80f2,0x40fd1d8fd1d80f0d0fd612b0b011fd613fd614fd6157d9fd616fd617fd618fd61970b0b7fd61ab7b00fd61b23f0d1010b0fd1b6fd61db00b0e1befd1dbbeb0e1,0xfd604b0fd09ab0b00b00b0b0f0db00b00bebeb05f1db0b0fd61efd61f50b0b702b0fd613fd620b0f02fd6212e0b010b02b0fd6220b002fd614afd623022b0232,0xe5b022b0b022b025b05fd615b022f122e0b02b02b0232e3b02b00201010fd616b02e1f1202b702e0b0232e3fd0a4b02e0a2b0b022b02b0b02fd617b02e0b02b0,0x12a272e0fd1dc232e2fd60022fd5472fd6082200fd1dc1001a217220b720c622b0c622b0fd618fd61e2e1c62c622fd5472e0fd6262fd1dcb02b0fd1dcb0f12f1,0x22fd02c2e0fd0a42b0fd6092fd60db02b02fd1dc2b02fd6272e2fd6282fd629b0e12b0fd1dc2fd1dcb0fd1dcb02b0fd4832fd60ffd619b0fd61db0fd61f2fd62,0x12fd6230020020fd1d71002e00eb2202072070033b0fd605b0e00b00b0b7fd61ab0b01b0c5010b0b2fd1ddb07b0a272b0fd62b221220200fd1de120b2021f0d2,0x21072272b02fd0d52e1b7b722b00e030b0fd6060e2b60e0fd16d0e2fd1df702fd62d007a0e1fd61b002b123221212b11a2a127fd62e22b1c60201e0017fd62ff,0xd6302272a21102b70b1fd0d5fd631b11e0b01011b10b701b7fd6321cf1b7f19010cfcfb7fd6340b02fd1ddc6b772721100b10fd635b10b0010b10e010e8c00e1,0xcf00fd6360e0fd1df20fd637072700c6002b02b12bf2217212b172e0fd6312fd6352b1c621e1fd638fd6392e1112c6b1fd63ab0b0fd62eb100b1fd63bb1e11fd,0x63c1fd63d1f58f581fd63d2e11e2001011f19110c01f0d7fd62f1701b7fd632110fd6361e1f581e2fd1dafd63811fd63c1e8befd63efd63fbee0fd1e1fd640be,0xbebeb05fd630be50cfbe0befd1e1bee2fd1e2fd639befd63dbe11bebec0b7fd6370b01fd1dffd1e31fd641fd63e1fd1e10fd1dd10c0fd6340fd64211fd643f,0xd63f2b0b0225b052b0b02b02fd644b022722fd645227a72e1aa2fd6462fd6472e8bc2e41b11ce2151511fd648fd64911272e0fd54c72fd64a2fd64b22b0fd64c,0xfd64d02101011b0fd64e0b0b0f0dfd6101fd6101fd1dafd644fd648b0b0fd1e4fd64ffd1e40fd1e40fd1e4fd1e40fd6500fd1e5b0b0117fd651fd65270fd653,0xb7fd654b7fd6550fd656fd657fd658fd1da1010b70b0e1beb0befd1e2b0fd6490b00b0e1fd1dab00b00bebe5fd65ab050b7b002bc2e1fd6452272212a2ce2ce0,0x201010fd651fd65a2e0a172202ce02e0bc2e3fd54c200b010012e10b720b02fd652b02e0020fd1d7220e82720700fd0acfd653fd1e5b0220c0c0fd0acfd1e3fd,0x646fd64ab0b00b01b0fd1e60b70fd64eb7fd654b7b71b7f0d010b7b22e0b6107272e300b0120b2021c52272272b72bc2e1b7b0b0fd65db7fd655020b010f0c0f,0xd647fd64bb00e1b60e0fd65e0e2b60272070e1fd6560e02fd1e3fd657fd65fb0fd0adb0fd661fd1e3fd65822b0f0122b1fd6632fd6642e172272e0b0c621e1f0,0xffd66522112b7b0e6fd666b0e1f0f5b05b0f0afd667fd1b3b0fd6682b02fd669b1b07b0272b0fd66ab00b00ab0a27202e0b02b12f0ff0f2e172272e0b01e1fd6,0x6dfd0ae2e11100b0e95b05b0f0ab0fd66efd66fb0b0fd670fce2fd6712b0b1b072b0fd6727b0272b0ab0a2b0e0b72e0b02b0f291b0e0fd673020c61e0017b0f0,0x1e1f0fb0f0ff0ffd66db0f29fd0b3fd5fffd638fd644171d9fd5517e0f0fb0fd666fd66db0fd66efd66ff01fd674f010f010f01f010f0f0fd675b0b0fd676d9f,0xd677fd616fd652fd678fd679fd67a110b7b702b0b02f0110101b0e5fd0b7b0fd639b0be5bef1dfd5525e0fd665b0fd0aeb0e00b00b0b0f01b00b00fd67cf1dfd,0x67db0b0fd67ebebe0b0b702f402f402bf2e1aa12212b122fd6672fd6702f40c6211fd676fd67c2e1aafd67f2e0c5122bc1a2a1272e5fd553202b6fd1e72fd680,0x2fd1e71017b02ce2fd677fd67d22722c51270b7202e2fd6811a2a1272fd1e8232e3fd6682f24002107122721702b702fd1e8b02fd678fd67e2e0fd682fd5542,0xb02b0fd679fd683b0fd67fc62b722b02b0fd555b0fd684020c6fd67aafd681fd68200c60c6c60a0a107b00e3b600fd6850e170e0c620727020e02b02e2b022b0,0x20b7b012c50102b222fd6862e1fd68722b72]) c l6 n6
 have l7_9:=lSF2 rd7_9 1655 rx6 (dH rP 2116 44 [0x1b7aa7b70b700fd1e91b70a7b71f0d2c6b72721722c6fd0d5c6e1b7b0b0b7e02e00e020220e8202020e1f01b0f01e0fd688fd689b0f01e3fd68af0a2fd68bfba,0x27227c622c655fd42cf0af9cf0a17f0a1d9fd51371f0ff0df0a1f2975f0afd68a5f0af0afd68cd9fd68dfd68e11f01e1fd68ff01e27f01f017f01e7fd690fd69,0x1fd692fd6937d9d97f0ff0ff29fd694f0ae07d9fd695d97d9fd696fd697fd698fd699fd69afd69bfd69cfd69dfd69efd69fd9f60fd5517d97d9fd6a0fd6a1fd6,0xa2fd6a3fd1eab0b0fd1eafd68af01f012fd6a5fd47127227c622c655fd1eafd1ea1e1fd68a55fd0aefd6a6fd1b6fd6a7fd6a8115b05b05f0a5f0a55f0a55f0a5,0xb0f0a5b0f0ae0f01fd1ebb0fd1ebb05b0f1d5b0e1fd1ebb0fd1ebb05f1dfd6a9f1d5f1dfd6aab0b0fd6abfd6acfd6adfd6aefd6aff1db9fd5525f1d5f1dfd6b0,0xb0fd6b1b0f40f4bf4bf402f40e12c622c6ce22cef40e12f4bfd4852c622acefd6b222f95f4bfd68cfd695f4bfd6a6f4bfd6a92fd6b32e0fd6b4ae02fd6b5fd6b,0x62fd6b7fd6b82fd1ec22b12c62c62ce2ce22b02f01fd1e72fd6b922fd1e725fd6ba7b02ce2ce2fd696fd6aa22722fd1ec227a2e0fd6bb2fd6bc22fd6b32e4fd6,0xbd22fd553b02b022b0b02b02b0525fd697b02e9fd6002e0c6c62c622b02b0255b02e1fd6452e0fd6be2fd6bfb02b02fd698b02e5fd54cfd05b2b02c6572e17a2,0xe0b1722c62c622fd1e8c62b02c62c62fd699fd6ab22fd6b42e4fd6c02e0c62b0fd1ed22fd1ed25fd6c15ce2ce2fd69afd6ac22722fd6c2227a2e0fd6c32e0fd6,0xc42a2e1fd0bb2e0fd6c62e1fd1eeb0fd05bb0f02fd514f023fd68dfd69bfd69cfd6a7fd6adfd6c7fd6c8fd6c95fd4715fd6caf0afd6b5f02fd6b6f02f022fd6c,0x62fd6cbafd6cbf02fd5547272c62c62e1b02fd1ef225f0a52fd6ccfd6cd22722fd6ce227a2e2f02ce2ce2fd69dfd6ae22fd6b72e2fd0be22fd05bfd1f0b0f01b,0xfd6d0fd1f0fd6d1fba55fd6d2fd6cbf027aa7c622c622fd1f0fd1f0afd515a3fd68efd69efd69ffd6a8fd6af7fd6b8a7afd6bdfd6c02fd6cb2fd0beafd555c6,0xb0c6f01fd1f1c6fd6d3b0c6fd1f1c6fd516c65fd6d47c6f3cfd6a0fd6b0c6c62c62c67272c6c622c6c62e0fd6d5c62b022b0b02b02fd6a1b0b02f0f5252f0a2e,0x3fd6d62e1fd6d72e1fd66a2fd6d52e1c62c6b0b0fd1e9c6c65a7c6f0ff0f2c6c627227c6c622c6fd517c6c8fd6a2fd6b1c6e322c622fd6da2b02b0255b02e3fd,0x6722e0c6b02b02b02fd6a3b02e4fd6da11b11b111bbbb12fd6011b1212fd1b21b121b1b11b1fd6db1e121b11f49121b11b111f7512121f491fd6dcf751f75fd6,0xdd2e2fd6de2fd6dff492f4922b123121212a272e1fd54122fd6e0220f240c621e0010fd6e1fd6e2112e2fd6e3272e0f1270b720dedefd602b1fd1b3de1b71b71,0xb7ab070b7b10b701b7fd6e41cf1b7fd1f2010cfcf2e0b72fd6e62272721100f1c0fcef1c7b0010a0e010e6b40e1cf00fd6e70e0fd6e82002727020e0b1e0fd6e,0x9fd6e0b1b0b000b1fd6eab1e01b111fd6eb1fd6ec1fd1f3de515fd6ecb9fd1b3fd6ed2fd6052fd6ee727211b1e1fd6dbb1fd6efb0b0b1fd6f0b7b7b1e01b111f,0x3a515fcfb91fd6f1fd6f21fcffcefd6f32fd6f42fd60672721177110b6011fd6dc011fd1f2110b41fd6e11fd1da1f0101b7fd6e4110fd6e71e4de1e1fd6031fd,0x64871d9fd5511711fd6eb11fd6f1fd6f21e6bed9fd6f5fd6f6fd6f755beb9fd6f8bebe0c40bebefd6ddbefd6e2befd1e2beb00cfbe0beb9bed8d8bebefd604be,0xfd6495bef1dfd552be5befd6ecbefcf11bebef1dfd6f9aa22f122e2fd1f5fd1f52e7fd54c2f882f1f2bf2e2fd6ed2fd6f32f1faa2f1ffd6f5fd6f9fd6fc2b6fd,0x6de31b71fd6fdfd5541fd6051fd6fefd6f61b9fd6fca20fd6ff100fd6df3fd6e3fd0ad1fd7001fd606fd5551fd7012afd6f7a10011f17f17121212fd6631b120,0xb110e220b10c6020e2101010100f510e0fd7022e10fd7032002c602b1231e0212e0fd1f7220f2401e0010f3bfd70400220072270b6202b12bf1212b11a2a127f,0xd1f72c60201e0017f8cfd7052e30e2a700be00c50e0c40e0fd7020fd7040fd1e20fd7050500be0fd1fa00fd665bebe0e2b6fd703c8fd707f4d10e6fd7080e0b0,0xf4200fd7090fd70a0b0fd70b0e0b0a0b000fd0d500b0fd70ccfb01b01010101011b01b01001e8b01b01b01b01b010b010b0cfb0fd70d0b0b00fd607fd63cfd66,0x6fd6eb101b00fd70800fd1fcfd70efd1fc1b71fd1fc0b70b0b0cfe0fd70fb7b7fd710fd711b7b7fd712fd07eb7b7fd7137b77fd7141e8b01b01b01b0b0fd1fdf,0xd70811fd1fc1fd7161fd1fc1fd1fc1fd07e1fd1fc1b0fd1fc1b0fd1fc11fd7171fd7181fd7191fd07ecfe0fd07efd71afd71bfd07efd71cb0fd61ab0fd71dfd7,0x1efd07eb0b0fd71f1001e0fd1fa100b0a11b01b01001e000b0b0fd721b0e0fd63db0fd6ecbe0be0e0b0b7fd1fab0b0c5b00b00fd722b0b0fd7235b05fd724beb,0xefd667b0b1fd71af07dbc6b7ce2b02b0b1fd6ed2b02fd725fd71bc0caa2b0b1fd70fc00fd72600b0fd7272fd710f050b0b1b0fd71cc0fd722fd1ddb022bc122f,0xd1d71202e40fd1ff02fd1ff1010fd711fd7222272270b71022b72b10b02fd71dfd1ddfd723b0b01b01033b0b0fd669fd6eef2400fd16d1001b0b072270b710fd,0x200fd200fd70dfd712fd71efd721fd723fd01bfd01bb7b700c6fd713f330b10b0fd70b7fd71ffd201fd7242b012a27022bf2e1fd66a2e0fd70b200fd20210012,0xe30de17fd1b32fd714fd7242e0b7231e0202e1b120f2401e0010fd728cf1122b7272270b0202bf221212b11a2a0272fd729c62c60201e0017fd72acf2e3112b7,0x72b70e0b70fd729b7b70fd1f7b00e4fd0c500fd72b020e21001e0c51fd7281fd1da7fd72a171b7fd1fa0110fd60c1fd66d10110fd0c51e2beb7fd72cfd726c90,0x1fd72dfd72c0e11010b0110eaa0010101010e4cffd72e0e0b00f4200fd66efd6f1b700b00fd70810fd0c50e9bb0e0cf0e0fd72ffd73000fd731fd73207fd733,0x700fd734fd07f0e01fd1fd001fd1fd01fd2031fd0c501b01b01b0fd66f1fd6f2b0b0fd1fafd70800fd1fd0fd7350fd1fd0fd1fd0fd07f0fd1fd00fd1fd00fd1f,0xd00fd7360fd7370fd7380fd07f00b600cffd07ffd739fd73afd07f0fd73bfd73cfd73d0fd61b0fd73efd07f0010e1fd1fd0e110b0110e4fd73f0fd6703dbfd73,0x9fd740202ce00c6fd6f30fd741203cafd73afd74222a]) c l6 n6
 have l7_10:=lSF2 rd7_10 1655 rx6 (dH rP 1903 22 [0xfd7093fd1dffd7430fd73b002fd204fd20433b0b0fd671fd6f41b01b0fd709fd72bfd204fd204fd16d0f240e01fd744c5010fd745b2fd72efd72ffd73cfd73ff,0xd1dffd740fd7420e172720b6200fd746fd1dfbffd205fd73d001221200fd206120b2021f580072270b6202bc2e2fd20600fd730fd20522003b8fd731fd747020,0xfd748fd707bfb2fd732b0fd70ab0b1bffd207fd7490fd73e0072fd2082bf22fd6722272212a2fd70a2fce2fd208020e012b40102b2fd733fd2072e30e2a70b0b,0x7b4b7fd734fd74a0fd74bfd74cc6011010fd688110e0b60e6fd74d0fd74e0fd74f0f560010101010e3f0efd750010011f17f171fd60e1fd64c1fd673fd6891fd,0x564f560fd70c10e0b600f22fd7510fd7520f560fd7530e2101010100f510e0f0ef56fd754fd755f560fd756fd75700fd758f5601010e4a101070170010fd68a1,0x10e4b70f32fd74d0021e0010b80b60331e0b01b0fd68bfd565f320f2401fd42f1b81fd759f13010b8f32b800fd75afd75b0072270b620b81001b60fa5fd74e00,0x11b2012122bc112e000fa5120021f1900722702b6220b21212fa5b22202201f41fd74f0071e0017cd2bf1212fca1212f41020171712f370177f41cd2e30e2a70,0xfd68cf40fd754fd75a22a020ce1010dbfd75cfd5660fd75d201001fd75e0fd1c2fd755fd75b2d9fd5b0cafd75fb6fd756b2b8b7b810100f25b8fd68dfcbb0b0b,0x6fd750b6e2f24b7b822b2fd760f7bb8fd488b8c3b8fd5b1c3fd7610b8b70b8b2fd75cfd75f00b81001b6fd1effd757b2b00f290fd68efd5680e1fd76200b20e4,0xcf00b60ea2f7c0fd489070fd5b27e0f21fd7585cd1010fd763fd764100101f5110f171fd6111fd64f1fd674fd68f1fd569f560fd70efd71610fd7350b6b6fd76,0x50fd7660f560fd76700f0e00f2200fd7680fd7690fd76a0f560f0ef0ef56fd76bfd76cf560fd76dfd76efd76f0fd7700fd771f560010f0d10fd1da010fd69011,0xe1b600fd7720e7fa570fd774fd775007d900f5c0fd7760e1fd7770f3b31e0f0d1fd1dafd691fd56afd717fd736f32fd768f320f240f32f320fd7760fd779fa5,0xfd779b8b800fd77afd77b0fd77cfd77d0fd77e7fd77ffd78070fd77cb6b6b7b80cf011010fd692110e1b60e0fd7820e0f327fd7840700fd4770e6fd78500fd78,0x601f0d1fd1e5c0bf11fd693fd56bfd718fd737fa500fa5fd779f32007fd789fd78a70fd78bb6b6b7fd78c0b5fa5fd769fa5fa50fd7790fd785b2b2fd78dfd78e,0xfd78bfd78f0fd790f8cbf1d91d9fd56c1f0f1fd20afd719fd738f41fd76af410f410f41f410707e0cdcdfd792d9fd793fd77ffd78afd794fd795fd7960e2b77,0x11010d9110e1b60e0fd797770fd7980fd7990f4100fd5ab0e3700700fd79a0f073fd676d9fd695d9d91fd6161fd79bfd71afd739fd20bfd76bfd20bfd20bd9,0xfd20bfd20b0f240fd20bfd20bfd77afd78dfd792d90fd77f0fd79cdbdbd97fd79d7e0fd79efd79ffd7a0fd7a1fd7a2d9fd79d0b7b701fd7a31fd652c03d9d9fd,0x6f5d9fd56dfd71bfd73afd20c00fd20c0fd7a4fd78a077fd79dd90fd7a5b7fd7a6b7fd7a70fd7a8fd20cfd76cfd20ce1fd77bfd78ecaca7fd79dd97fd7a9fd7a,0xafd7abfd7acfd7adc000fd7ae0fd7af10fd1da0fd69afd56efd70f0ef20b77fd7b00700f63f27f27fd7b20e0b73fd69bfd56ff4db7b7fd7311b71fd7b3b6fd76,0xdb6e20f240b8b8fd7b4b7fd7b5fd79ffd7aafd7b20b7fd7b60fd7b700c3b7c3fd7b87b77fd7b9b7b7b6e1f4df4db7f25fd0a9fd613fd63efd657c3fd679fd69c,0xfd6f6fd570c3fd7bab7fd61ab7fd7bbfd7bcb6e1fd76eb6e2c3b6b6c3b6e1f24b6fd777fd77cfd786fd78bc3fd795fd79ac3fd7bdfd7befd7bfc3fd79efd7a0f,0xd7a9fd7abc3fd7b6f63fd7b7c3b7c3fd7c01fd7c1b71b700fd20eb7fd7c2fd7c3007fd7c4b77b7b6b6b7bffd69dfd571b7fd732fd20efd76ffd20eb7b2b2fd7a,0x1fd7ac0b7f6800fd7c510f050fd69efd5720fd710fd72c0e1b60e0fd7c60e2b67fd7c7070eb770fd7b60fd7b7f6807fd7c8700fd7c9fd7cafd7cb0fd61bfd20f,0xfd20f0f63fd72c0fd02dfd614fd63ffd6587fd67afd69ffd6f7fd57370f240fd20f00fd7ccfd20ffd7cd00b50cf0fd7b6fd7b7b67fd7ce0700fd20f0fd7700,0xfd20ffd20f0fd20ffd20f070fd20f70fd77dfd77e0fd78ffd7907fd79607e0fd7a2fd7ad77f00b4d9d9b7fd7341b71fd7cffd210fd771fd210b7fd2100b70cdb,0x7fd7d0b7f1db7fd7c8fd7d2b7fd7d3b7b7fd7d4b7fd7d57070e0770fd7d610f330d9d9fd7130e570fd7d70fd7d80b7770e7fd7b80707030100b0fd6a5fd5750e,0xb10fd084fd0840070270e120020f0010b10220ec172070e0b20e02e00e0202210020e8700200210e070e0d91010fd6a6fd7da1010d9fd576b70fd7dcb7b6b620,0x2200b8b2c8b8fd6a7fd577b0b0fd211b7b700b8fd7dafd7dc0e3f6320b00df0fd6a8fd5780e1fd7dd0e0b800f26f26fd212dbfd67cf1dfd6a9f1df1dbeb0beb,0xdbdb0db0dbdbd9fd213fd213f1dfd213fd2130fd2130f1d5fd7df5e0fd7e0fd7e1cafd7df0b7b70beb0beb0fd214caf1df1dfd6f9f1dfd57a0caca0fd21500f,0xd21555fd7dfdb0b7b70cae2d9fd215fd2155fd7dff1d5fd7e3fd7e4fd21600b00fd7e6be0fd1e20fd6acfd57b0eeb20fd7e70500f5ef5efd7e80e0c8b8fd6adf,0xd57cbeb0beb0b8b6b6b8b7fd7c3fd2170b70fd7e0fd7e3fd7e80b70e05b75fd7e9b2b7beb0b0beb7b2fd7b5b700fd218005fd7eab75b7b8c8b2fd6aefd57db2b,0x7f72f72fd7e1fd7e40b7fa600b0be0f050fd6affd57e0e4c40e0fd7ec0b80fd7ed050e3f6300f66f6600fa60c8fd0d5f1df1dbeb0beb0cdb7cdb7d9fd2190b70,0xfd7efb7fd7f0b7b7fd7f1b7fd7f25050e0550b0be0fd21a0f1df1d0e6fd7f40fd7f50b70e7502bc2e3b00201010fd79bb02a17727202b001e4cefd6b21e00101,0xe4a7072170b710ce1211dbcece2e0bc2e0fd21bae22fd21bce2fd79dfd7dfaafd7f62fd6b5fd79efd7f7dbfd7f62a2cecea27033fd67ff02fd6b6f02e0fd21ce,0xfd75cfd79ffd7a0fd7dafd7e0fd7f8fd7f9f02fd7f67f027fd7face0ce0af02a702e0fd21d227722fd0bb2f022bc22fd6b722ce2fd7a1fd7e12200fd6b8f40f,0xd7fdf022a720afd7a270ce]) c l6 n6
 have l7_11:=lSF2 rd7_11 1655 rx6 (dH rP 1629 93 [0xc60cece0b00fd7fe10b10c60ecf27f270a0a207ce0e0727020e023221212fd16d020b7b712fd7ff0102b2a2a22ce21b0b01ce00fd21e1ce0b20ce1fd8012a707,0x22722c6bcceceb7c6b7b7cece22021020aa0e0b60e0fd16d0e220a0e577002e0b0232e3b02200b01001a217272e0f1270b020b02fd7a3b022fd57f012a221e3f,0xd17a110101e3701a72170b71012211ca020fd80210b1020220e62020e32200fd580220fd7a5fd803ca2f02733f02f021b01b0fd21f0b70fd75eb7fd7a6b7b71b,0x7fd804010b7b222ab670227272e01221200fd220120b2021fd80522dd2e0b72bc22b7b7fd5817b702fd1c2fd807fd7a7f02a230aa0b010e3b600fd8090e4fd7a,0x8007e0b60a0a0e0207a70a0e0fd582afd7a9fd80bcafd7f6233f02f02fd6fcf02fd583fd7f6f0200afd80dafd221fd221f02fd5b3fd75ffd7aafd7abfd7dcfd7,0xe3fd80ffd810772e0aa702fd2222272272f022bc2e1fd584220220ce2fd7acfd7e4fd585f027fd1c2fd812f02fd7ad200b02b02e1002e10b02020b001010fd7a,0xeb02e0172270b010ed202b10202002e00e0220e120fd223020b00ce020e220fd48a02c50b0bb0ce0200fd7af0e0fd7e62e50fd8132022fd6c32fd81420b02002,0xce02020fd1d7220ea20202002e00e010b10010bb10fd6c110e3101070170e310e0fd8150e1220a2e0020e0220020e02bc22fd6c222122fd6c312b122fd224ce2,0xce020e01010fd7b0fd7e72e3dda272fd81620e2a7020e0220e1a020e22e0fd813fd1e3fd7b2fd7e8fd8180f0b202bc2e2fd815fd819fd81a2e0f0bf0b00c00e0,0xfd6c6fd5880e1b70fd8160e1b7f0bf27f2702b6fd81b3b0b71fd7ba1fd81cb0b73b8fd7bbfd81db01b0e2fd641b0fd6feb0e0b7b00b001b0bb010b0b2b0fd7b3,0xfd7bcb0b02fd1df1072720b720b620fd761b7b81b81e3fd6c7110101e4b80072170b8101b81b81b81b81b81cfb73fd6c8fd58a1b71fd81dfd2251b71fd761b6b,0x6b7b8e0b2fd7f8fd80ffd819b7e0fd81eb7fa2b7b7fd81fb7b71e3c511bb1fd6201fd65f1fd683fd6c91fd58bfa21b71fd7471e1fd2251fd2251fa21fd2251fd,0x2251b711fd7591b81fd8201fa21b6b71cfcffa2fd7f7fd80bfa2fd818b7b7fd81efa2b7b7fd82133fd6cafd58cfd81cb0b7b0b8e0b6b6b8b7f13fd2260b70fd7,0xf9fd810fd81a0b70e05b75fd822b2b72e0fd823fd8242e0b6a2bc22b7b72e0f68b6fd8252fd7b6fd81e00f68230fd6cbfd58d00fd8260e1b6a0e1fd7b700b707,0x70f6800cefd7b8fd8210fd58ef0207fd7c0fd81ffd822fd7fa2b71212232e1fd58f200fd2271001a207220b727f022f022fd7b9fd7e92e0b72e0b02b02e1b022,0xb0120b2021bb221072270b020fd7c1b02e200fd2282b2f190052252b82bc22b7b222022001b22fd8231221211fd2292b2b22e4b7fd8242e1b7b22e2f681e3f,0xd6cc110101e3001272170b2101b212121ce1b21cffd823f0b1e3c511bb121212fd6cd1fd59021b71fd7481e121fd2291ce121fd2291b711b212121ce1b6b71cf,0xcf2e2b7fd8242f0bf0bce2ce22bc22fd6ce221212ce2ce0201010fd7c4fd7ea2e0a072e0ce72ce0e01b0fd827fd7c900b0e0fd642b0fd70000b000b010011b0f,0xd1dd272270b010b0fd7c5fd7cab0e03001fd828fd7cb0fd827fd828030fd6d0fd59300b60e2fd825c2fd8290c20e3fd7cc00c2c200f680fd82a00fd82bdfe0fd,0x22afd622fd643fd661c2fd684fd6d1fd701fd594c20fd727fd72d0e2fd16d0f240c20fd82cc20e1f6e0fd48b0c20fd5b4c20fd762fd7c6fd7cd00fd7dd0fd7ec,0xc2fd7fdfd812c20fd825f0b0c2fd82dc20100110fd6d210e5101070170e2100fd595fd22bfd829fd826007fd7cea7a23aa2afd59612122fd22bfd22b020a2101,0xfd7c7fd7ed72a7e02ae1fd82620e2a70f21fd82dcefd7c8fd82e0f0ba2b02b02e1b02b002012bb0102b2fd7cfb02e172700a70021cdfd82ffd8301e3d911010,0x1e4fd8311272070a701cd1272171b71cf2e11212fd22c121b7b7cd2b222fd8322e1fd8337b772e0771e3c511bb121272d91d971b71fd74a1e121fd22c17127fd,0x22c1b711fd8341272171b6b77cfcf72272b72fd82e72722bf2e3b7b7cd2f37fd22d02022fd8352e1fd8365050e055]) c l6 n6
 have l7_12:=lSF2 rd7_12 1655 rx6 (dH rP 1441 6 [0x2bc122fd83712b12e50f2102f21f21210102d5fd48d2fd7d2fd7ef2272070a702e2b72f0b2dd2e5f2122f21b7b7fd82f2fd83222d52fd8352aa2b72e1f2722f2,0x12f21dde022fd8382fd8392e0fd0bb2fd0bb22b72fd74bf21d5d5f212f21f212f2722f27f21b7b7f212d5fd83a2f2722f27fd763fd7d3d5b7d5fd7f02e2b72f0,0xbf272f2721212232e1aaf240021001227a070a702fccfcc22f11f732fd7d4fd7f17aa72b72a2bfaa2e3ddfcc22fccb7b7fd8302fd83322f112fd8367a72a2772,0xe2fcc2fccf2ef2efd1107ae172b72fd74cfcc2fcc2fd83b2f1127aa7aa72fccf11f11fcc7aa7fccb7b7fcc7aa7fd764fd7d5f11b7f11fd7f27a7a20e1aa0e120,0x220a002b02e100200b010012e172270b017fd7d6b0100110fd1b610e51010701770e1100231212e10f240f0221010fd7d7fd7f400220072270b6272bc1212e10,0xfd22e01010fd7d8fd7f50072277b620220e3d201010e5f1a01c9f52d209f3800fd7650f380f6af3200fd7660fd83f10f41f59001fd76710e1f1701010e5f1a01,0xc90e3101010101010eaf1a01fd23200f3d0e2f3800fd841fd84200d0f06001fd233001f170e1fd84301c9f3200f38fd7680f250e0f380f6a01e0010fd234fd74,0xd00fd846fd8471100d0fd848fd849d0f1e11f1e0f25f1a0fd84afd23400fa80e0f520fd84c0d001010e31c99f52f250e0fd7690f380f6a0e0100100d0fd84dfd,0x84ed0f1e11f1e0fd84ff25f1afd8500f0e11fd236fd74efd851fd852110fd84ffd8530fd854fd236f4100d0101fd76a100d00f0601e0010fd237fd74ffd855f0,0x6fd856fd848fd84efd85700f061fd8581f0600f1e11f1e0f1ad00e0fd2380e0fd8590fd85a0f0601010e31c90e7fd239fd85bc90fd85c0010fd85d009fd846fd,0x851fd855f060fd8480fd85efd76bfd85f0fd860fd84e0fd86109fd847fd852fd5bafd76cfd862fd863b6fd864fd76df1a0b6b6f1ad2fd865f6af1af1afd843fd,0x84ffd866fd867fd4b6fd5bbf25f25fd750f25fd76e00fd85ffd86200fd868f25fd869f259fd76f0e1f0e00f0e0e4f250e8fd8530fd5bc0e0c9fd770d0d0fd86a,0xc911dc1e6fd84a1fd85411f06fd85811d0f061e2f30f061e2fd5691fd85b11f06fd863fd868fd86af171c7fd86bfd77101fd86cfd86d0e1101010101010e0c40,0xe51fd23af6af6a100100d0fd86efd86fd0f1e11f1e0fd870f1ad2f1afd8720f0e0fd873f6a09411fd23bfd751fd874fd8751100fd876fd23b0fd8730e2fd8770,0xe3f6a0d00fd87801010e21c9f6af38100100d0fd879f6ad0f1e11f1e0f1af6a0f6a00fd87afd87bfd87c11fd23cfd752fd87dfd87e1100fd87ffd23c0e2fd87a,0x940e4f3800fd880fd88100d0f06001fd233001f170e11c90fd87b0d00e9fd88200fd883f0601c91010e2d0d01001fd86ffd884f6afd88500f1e11f1e0f1af1a0,0xfd877fd87cd000d0f41f5911fd23dfd753fd886f06f061fd8871f0600fd874fd87df06fd886fd8880f6a01010fd23efd754f06d0fd889d0e0fd88afd88bf06fd,0x889f06f06f1e11f1e0f1af1a0fd86f00fd88c1001d0d0fd889f06f1e11f1e0f1af1a0fd875fd87ef06fd5b5fd23ffd755d0fd889f06d0fd88dfd88ef06fd23ff,0xd88ff06f060eaf1a0fd8900d0001fd23300f1ef1700fd0e6fd0e6fd8910e0fd892c9b6d2fd8930f6a0f25fd756f25f1a1010fd88afd88dfd8910f1a0e0fd894f,0x25d0f1ad0fd895f1e1f1e1f1ae000fd896100100d0fd897f1ad0f1e11f1ef1af25fd240fd757fd88bfd88e0f1afd0e70fd898fd2400e0fa80e0f0c0e2f250fd8,0x990d0010f1e0e7d0d000fd0e70fd89ac91e1fd8761fd87f1d0f061f06fd8871e2f301f3111f301f301f301f301fd89b11fd56411f301f30d0f06e0fd88fd0fd8,0x9c11fd89dfd892fd894fd898fd89af17e0d0f06d0f06fd89e1fd89f1fd8a00f1a0fd242fd7581010fd8a1f1afd8a2f1af1afd8a3f1afd8a4f06f06d00d00e0f1,0xe1f1e1d0d00e6fd8a50fd8a60f1a010f1e0e3f06c900d00e040101080401404180e17010110eb8010880e01003080480020011484808fd8a70e4b30c90e1fd8a,0x80e080e388fd8a9c91e1a81e181e688fd8a78fd8a981090b600f1790e34fd8aa04420401010e010e01fd7720e1fd8ab01c90e1a04010e01fd1da0e7400400fd8,11338185]) c l6 n6
 have l7_13:=lSF2 rd7_13 1655 rx6 (dH rP 933 124 [0x3b609f3840fa509fd841fd8ae4420442070101fd7741c91bb090fd13500fd84290e540fd8affd8b00046420401010e010e01fd7750e1fd8b101c9f32fd8aafd8,0xb2fd8af3fd2433fd776040e4fd8b3fd8b40fd8aefd8b00e01fd2430e31c9b6fd8ab9fd843fd8adfd8b1d4fd244f25fd8b54fd77700b8fd7790f644fd8b6fd8b7,0x3bd2bd247fd8b8f32fd8b9004fd246fd8bafd247fd8464fd8b6300fd77a0d40e0fd248fd8474fd5bdfd77bf28fd8bd4fd8befd77c00fd8bfb8b600f644fd77d0,0xeef640fd5be0e0c9fd77e77fd8c0c9fd249fd8484fd77f0347d40fd24afd84923fd5bffd780fd8c1b6f25b6e0f248844b2f78b8d4b8b8b6e000d4f2800dcd4fd,0x24bfd84a114fd8b83fd56afd8bdfd8c0bdfd8c1dc5104131fd759fd24733fd247113fd75a373734a07343e11100113e11100fd24833fd5b63fd75b773433fd8c,0x333f0bfd2433040e4f0bfd8c4001fd2430e14404fd8c5c9f3d929101432e511202402993104142072e01120340323232e2fd8c62e03fd16e9393fd24b1e05143,0xfd565113e1fd8c311fd8c5337a232fd8c673113b934533c13a2c12450e03040e0b600f170e530fd8c70fd8c80301010e010e01fd7820e1fd8c901c90e7a0e010,0x10e230e1fd8ca01c9f32f3b004f320b60fd24cfd84c320e0247101fd7841fd8b29fd8c70fd785f640fd8cbfd8b40e12010e2f640e01c9f41fd8c80041b6fd8c9,0x4fd8cab2f64f64fd7869fd84d247204fd7893d409fd84efd5c1fd78afd8cc09fd84f4f64fd78b0b8b69fd850fd8cd40fd78c0fd24dfd8ce3d49fd8512440fd78,0xd04003f289fd852fd5c2fd78efd8cffd8b5fd8d049fd8534f64fd78f0fd8d10e040e1f640770e4fd5c30e0c9fd790fd8d2c93bdfd8ccdcb99fd8544124fd56bf,0xd8cffd8d2060e1201044007760e466bd001fd24efd8d3fd8d40cffd8d5fd24ffd855fd8b62400fd792fd8d609fd8560fd8d74bd07fd8b7401fd5c4fd79301bbb,0xd0fd8d8fd8d9027401fd250fd85732fd794fd8dafd5c5b88fd795fd8d6fd8dbfd8dc2fd5c60b3fd796bdfd8d8fd8dafd8dd1e0fd0e511fd8581e7fd8b8121bda,0x1e2fd062cb1e2fd56c1fd8d311fd8d9fd8ccfd8dbfd8dd112fd24ffd24f211bf24242e0fd8de22460411003992107122720721120a70233232e1322fd8defd8d,0xfbd2b8bd272f41fd8e00e0204bd63fd8e101e121fd0e51fd0e5fd0e512fd0e51e2fd0e51fd0e511fd06212121bd1fd8e211fca11fd0621fd06226226221122fd,0x8df2fd8e12c5112bbcb2bd2fd8e31fd8e410e120e12a10e620e1b600f170e5fd8b902020d001010e010e01fd7970e1fd8e501c90e7a0e01010e220e18018]) c l6 n6
 have l7_14:=lSF2 rd7_14 1655 rx6 (dH rP 1247 111 [0xfd252fd8590e037423fd7980b609fd85a730440fd799b600b6fd8e58fd8e6fd79afd253fd8e7fd254fd8e8fd8e9fd8eafd255fd85b8fd255fd2558fd2558fd8d,0x3855f558f558fd8e88c88e0118fd8eb11fd25688cf008181fd8eb81fd256fd85c8fd256fd2568fd8d48558fd8e98e1100101101c81c81c8fd8ec1fd8eb80810e,0xfd2570fd85d0fd2570fd257080fd25700fd25700b300fd8ba0fd8ce0fd8d5080cfcf8fd8e7fd8ea80880088029fd85efd79c3409fd88934fd79dfd8ed4e0fd7,0x9efd8edfa7fd88afd8de3fd8eefd79f800fa7fd85ffa7fa7d4fa7e088fd8d6d444fd8effd8f0d4d4fd258fd258fd75cfd258fd7a0f28fd8edd4e0fd8f1d40fd8,0xf2fd1c5d49fd88b24fd7a1fd8f44d444fd7a27fd259fd8604fd5c7fd7a4d40fd8f5fd259939101433fd5b733fd75d43077227311303403e1fd8f633090b600fd,0x8f790e1703004a720701010e0100134404fd5c8fd7a5f28fd8f8fd25afd861fd25ae0b3884422fd8f9b3d4d4fd25bfd25bfd75efd25bfd7a600b60d4d4447d4f,0xd8fa44fd5c9fd7a7f28fd8fb0e7fd8fc00400420e06400bd0e4c9fd7a877b60e0bde04fd5cafd7a9fd8edfd8fe0bdf28fd88dfd900fd5cbfd7aa8fd901fd8edd,0x4bdfd903bdf28fd862f28e188fd905fd906d4d4fd5b8d4fd5ccfd25cfd25cfd75ffd25cfd7abd4fd25cfd907d4d40fd908f2809fd88efd5cdfd7acfd909d47fd,0x90b4f28fd5cefd7adfd90cfd25dfd25d43fd8f5fd8f64fd8cc63bdbdbbf0dfd8f8fd8fbfd25d9fd25df16fd25dfd863fd88f9fd25de3fd8a7f044fd8bd3fd8c3,0x3fd8cf463223d7d7fd90dfd90efd566fd90ffd56dd7fd8e8fd8a7d7fd910fd911fd8fefd901fd907fd909fd90c9fd890fd8c44244204001fd7b0b31bb0e1f460,0x6040e2b60e540040bd0e0f29f6377bdbd9fd891434fd8adfd7b2fd244f25fd0fa9fd8924b914fd8c5424b91fd56e1fd913bdfd1c530b6fd25ffd8648fd7b4b3,0xfd25f99fd25f40014304722731130f7834b20fd25fb2f72f72b2fd5d1b2e0f78fd7b5b28b28fd8eefd9000f78f640fd914f78b6fd91564b8fd8ca06f64fd7b6,0xe3fd91600b60e6b30fd5d20e0c9fd7b7fd917c977dcfd894fd8df3fd914fd56f8fd901fd917bdfd918380fd7b80327d4f6bfd89523fd5d3fd7b9fd918fd25ff,0xd8678fd7bd0fd25ffd25ff78b600b20f72fd25ffd25ffd866f72fd25fb2b3b2fd8bef64b2fd5d4b2e0f78fd7befd8effd905fd919f784644b2b6fd25ffd25ff7,0x2f72fd4bbfd5d5f78f78fd760f78fd7bffd91ab3fd8f0fd906f64b3fd91bf7848fd91a0fd761dcfd868dce38844fd8dbd4fd919fd91bd4d4fd91cfd91dfcbfd9,0x1efd57055d4d4fd8fed4fd907bdfd917d4f25d4fd91ff280fd5d6fd7c0fd8f1fd91ffd260fd86984fd7c2b60fd260b8fd2609fd26091014b8fd5d7b8e0fd261f,0xd7c3884304722731130340fd8f2fd90800fd920fd2619fd897247204fd7c4fd920dc9fd89824fd571fd909400c400f0c0e64304c2fd8e00c20f46030e0fd5d90,0xe0f46fd7c60e1fd8a800fd915fd0fa0fd921f46dafd922da00f46f5f0f18fd899320e0245fd5da01fd7c7bdfd916fd92301fd9211654b91fd923bdf18fd89a36,0xfd8e1afd572fd8a9bdfd917fd9222fd7c8b3fd0fabd0e2fa1040e1fd9240e0fd9250fd915dafd9260da0f460f5f0e540040fd5dd0e0f46fd7ccdadafd927f460,0xc40f0e00fd92800fd9290fd2620f240da0fd92adaf5f0f4600fd8a8df0fd8bf0fd8d0dafd8dc0da0f460f5ff930fd4900da0fd4befd5b9fd5dedaf5ff460f46,0xf46fd762f46fd7cd0dafd8f4fd90bdaf5ff46f46f5fdaf46fd92bdaf5ff460e1fd9240e2b80e8fd92c0e0c9fd92dfd00afd00afd92ec90e1fd9250e2fd8ca0e6,0xfd5dc0c900fd03cfd03cfd92fc9fd9262fd916fd5df0fd5dcfd7cebd7bdfd9300e1440e1df0e080e1f26f26ccccfd263fd263fd927fd263fd92b6b9654fd92e5,0x5fd92ffd917dcfd930bdfd263fd86afd263e1bdfd263fd8a9cc4fd8c0fd8d24fd8ddbde0fd932fd933fd568fd934fd573bd7bdfd90c7fd935fd936bdf291e0f1,0x611fd89b1eaf60b91e331bc11fd264fd8e2115b415b911b911fd264fd90dfd91cfd9321ec5fd265fd90efd91dfd933f291f601f6011f60181e1fd93811b41e0f,0xff0f1e081edb41e2bed9fd90ffd93a11fd93bfd91efd934bb1fd93c1fd93d19fd89c4fd93e1424b91fd93abdbbfd93ffd940fd910fd935]) c l6 n6
 have l7_15:=lSF2 rd7_15 1655 rx6 (dH rP 1396 24 [0x1231b91f0dbdb1fd89d2323fd93bfd911fd936b1fd89efd8e331b915b13b91fd93cfd941b91b1fd89ffd8e433b1fd93da011bb0fd266fd86b8fd7d09fd8a14c1,0x44c1f0b401fd7d21bbbd0fd0fafd2679fd267f21fd267fd86cfd8a29fd267e0b3884c1f0b44224dd22ddd5d5fd942fd943fd1c5fd1c5fd268fd268fd763fd26,0x8fd7d3d588d5fd944fd268b3fd0fafd1c5fd1c50254010c7fd8a32332fd7d4b3bd3232fd945fd946bd7fd269c7fd269c7fd269fd86dfd8a4c7fd269e0b38cc72,0x273223f11f39bdbdfd26afd26afd764fd26afd7d5f1188f11bdbd77f44fd8a5037223fd7d70b69fd8a67b804fd7d8b60e04232299f3d1004552e011208142332,0x32252532e0abc2212122fd26cc62c60201010fd8e7db2525e082e00280fd26d339fd26d910403cae05570433872723e01130814fd26efd26e55b0f054343fd26,0xee09d79d7e0fd8e8d7e1fd947fd9488843433d7fd949232d7fd94af04d725b2022fd26f0055822452252e1fd94a2fd26fbf2fd8e9ca821212abc2e1fd94a200f,0xd2701001552208202fd270c62fd8eaca522582842fd104b04072bf20990e144034702703bb001b10e340e788b30e0fd94cfd271848fd27233fd104fd94dfd94c,0x8fd94e20e020f0510b10220ea20205002e00ec4043fd94ffd0dac20c2fd95030df00fd0da0fd95100df8fd952a2a0723209090e240e140147027301040e08800,0xfd953fd273f03fd94ffd9525fd95383fd954cc0527383fd954c4fd9502580b010e0fd955fd9540e0b10e0fd9510e2802050e5880020233929321040325225750,0x422b232e2fd9562e01120234399fd16e155455732fd956237a3113a814fd27433fd274553b9e035fd275353e08330843385b0454fd957fd9474332fd9585fd21,0x431fd95a8fd95b151f0553552fd948233213b1c8fd95cb41f0355f03fd27633f035b4f03b4fd27653f03b43fd276f038f03b9535e23b45b4a5b95855b433fd94,0x953e1fd94e38353c553bb5858383b41e2a1e0b412122b1f0a181b11e121b115b112b11b1181151515151fd8eb515b95fd27722fd94a5282fd95452520210e022,0xe6202020e55029595210705525e0252357055b2752bb151b1505275525bb5525f0a211515512525e0251552558552252b0231212e2b0220b001010c8b01125f,0xd2772e0fd95d50b0202bc221212e10b001010c8b011522508202b02b0255b02e11512b15e02b02b0b00201010c8b02e1110280b055b02b0fd27825225b022b0c,0x8b08b025f0a5e2b0a52bb5f0afd8ec585f0a52252e282fd9552b9b15252c62821074001508fd95e11488ccfd95e5cc0e29090e04002e00e0202e001040e02993,0x1041422b31270021124520233232e232e0fd95f2200fd2793fd16e9393fd2791e05143fd5751133fd1c03e2837a232fd95f73113458a33047014181df3411fd9,0x608cc8839921071007217211272303232e000220fd9614e1fd9618d44004488fd27afd27a8fd27bfd7da8e0fd9618e2044fd9628f260990e0404017702730104,0xe63300334e008fd96344f268fd9648fd9650044020e5fd9660e1f26f2680e0cccc44ccfd961fd968008f2848fd9618cc8ccfd27c88fd5e0fd27dfd7dc8e0fd2,0x7dfd96b8e0f26fd96c8fd96d]) c l6 n6
 have l7_16:=lSF2 rd7_16 1655 rx6 (dH rP 1368 115 [0x4334fd27e99fd27efd8a7cb43343223d7d7fd27efd27eccccdff2ffd963fd965fd27ee1fd96efd576fd8a7d7d7fd0f1fd96ffd970fd9688fd96b8fd96d047014,0x81dffd9531fd971cc88dc4884458868fd280fd2808fd972fd5778558e0fd9688fd96bcc88c8880e34034c20f20c230f200e8fd8a80e1f20f200fd973df0f20f3,0x500f20f200e07010cc8fd9740fd94c1fd973fd974ccfd8a9cc80e4b30e2b20e388fd975fd2810e1fd2820e2b304e00e3fd108fd108fd976fd2810e1440e4f200,0xfd9770f350df0df0e1f35f35fd978df0e2fd8a8f46f200f200f350f200f200f200e2f090f200f350fd9790df0df0fd4340fd4910f350fd5e10dfdf0dffd7dd0f,0x35fd962fd96cf35dfe1f35dffd97af35dfdffd9778ccf26ccfd97bfd975fd976fd8a9bd44fd123fd123fd978fd123fd97a5588fd97bccfd123fd123ccfd123fd,0x97cfd578ccf26ccfd96df26fd97dfd97eccdf1e831bc1fd28315151e5b91e1b9b91e1b9fd283fd96efd972fd97c4fd97f1434ccdf8fd980fd96ffd97d1213323,0x2f2fccfd970fd97efd95c38fd28433fd284fd2843003dbe0373734a07343e100fd285300553300fd28533ca3cae073373433fd98133b2fd1763040e6b2fd9820,0xe24404fd983c92332f3d929401032e0552e211202402993400142072e01120340233232e2fd98422fd2863fd16e9393fd2865545153b9b9f55553e1fd981fd98,0x3337a232fd98473113f2a34133c13c12430e03040e1fd9850600204400770e1662fd28700550225b2002fd28742bf25225fd9862e0fd987225992700152755b2,0x57551b1152bb0a70525e3252e0355fd98652fd98835272c4fd989250204f3963fd98a30e420e05a0e3220050525121551515e125225e12f0a5252bb5251e221,0xb115b112b11e2b11b11151515151b411a115155fd28822fd987521122fd9882fd98a2f0ab15252b11b112fd289c62c60201010bca2525e0fd98b2e311202b702,0xfd28a1001552e01120b7202fd28ac62bca5225fd98c2e0fd9872e00b001010bc2115225220b7202112e0b00021001e0522fd98d225fd2882202b00b0232212,0x12e030ea20205001b1002fd28b002e00e022fd28c0b703b6b8b81010fd98bfd98c2020e0fd988fd98e5252b01b012e000fd28d100100522521122b8bc2e00220,0x220e0b10e0fd98f0e2b80205010b00e5fd048fd0480020fd98ac9200b010012e111550b720b022b0b05252e1521b151b02b022b02b02bb55b0a2e2b1b92c62c6,0xb055b02b0fd28e25225c9b0c9b025f0a5e2f0a5f0a552252fd98e2c95252fd28f020b4a101022fd9902e1fd991225050e02121550e62020201020e3220050034,0x2423fd7dffd98b3d4fd8f2fd7e00fd8eefd1cc2bffd7e1fd29099340014307722731130340fd2903e1cae033f39fd9863fd98c3f28fd908fd5e2fd7e3fd9940f,0xd900242bffd5e3fd7e4fd9954343fd291fd29155b0fd10cd799fd291d7d74d73fd9813d7463d72fd9872d73fd996d7cbfd291d7fd291fd291d7e0fd997fd57ad,0x7e0fd0f1fd998fd999fd994fd9950e2fd5e40e0befd1e200440e3fd99bc9fd98244042042bf00fd5e4fd7e7d5fd10cb034423fd7e8f644f2a54fd98342fd99d5,0xfd99bfd57bfd10cfd99efd1ccfd9883dcfd920fd57cfd9945fd99f03272323fd5e5fd7e9fd99f2472042bffd7eafd9142fd9a0fd57dfd99540e2403c1004fd98,0x5c2fd9890c200c9fd98f003df00f460e0fd5e70e0c9fd7ec0e1fd9a1c90030e7fd5e60be00fd9a2c9322a024323fd5e80fd5e6fd7edf39fd9a3]) c l6 n6
 have l7_17:=lSF2 rd7_17 1655 rx6 (dH rP 1332 78 [0x5614f03fd9a15fd9a2fd9a3536fd98a3bdfd57ef393f03b43f0355f03fd29233f035b4f03b4fd2925fd292f03fd292f033b45b45b4b4a3e153c53bb53b43b4b9,0x535e0b45b45b95f5555b433fd9965fd99d3fd9a035b45b4beb9bee1fd9a4bef42f42558be5bebe5b9beb411bee0d8bed8f1dfd997fd9a6bebefd9a7f3abefd9a,0x8befd9a9be4fd9aa54235fd9abfd9a65b0fd99813511fd9acbefd293fd9aefd9af52355fd9b0fd10c523fd9a7fd9995f1c11b135fd9b1fd9a81b4fd941be5bef,0xd10cfd9b2c915f55b13fd9a91b4155fd9b3fd2941b4be4c1044c1d542dd0fd295fd7effd10cb0d599fd296884c1d544224d5d52fd9902d5ddddd5b3fd296d5d5,0xfd9b5d5fd1ccd5e0fd297fd7f0d58d58fd9b6fd297fd1ccfd1cc02340fd298233223fd7f13232f11fd9b7f11c7c7fd2998872273f112fd9912f113f2ef11bdfd,0x299f11f39f39f11e0fd29afd7f2f118f118f39f390020e780be0088037223fd7f47fd9b804242bffd7f50990e2430472070103440e260e166abc2212122332ce,0x2010102525e032e002ce03434240204340143203542240423434240202363e2fd29b3633fd7f6fd8edfd961334e33420431fd7f72342244224a23626232e032,0xe04248d44fd7f88f43f43fd9b938d4fd7f980fd29c3e2fd29c33fd7fafd8f183e1220e3808e00440e28f0b4e034f23403440343fd7fdfd8f4fd9624c24c2e034,0xe334343404014233262324a42aa32a4a0422404009904e0014701701bb001b10ea6016420421219191e1431472171e108403121e2fd7ff811f431919114e0514,0x72171e108104461e2fd801816616434240244024324c24c2e034e32424240401401309090e340147017101040e110101fd29e0e11f611212abc2e1f7d2003100,0x1552203202332522532434030fd5e9343fd9ba4014303fd9bb634643e0553e06fd29f939634e13d7433433fd1f5232f7d3fd9ba3fd9bb3e16334043fd9bd4243,0x4030342423fd5eafd9be63e043463e29fd2a09634e033432233fd9bd3fd9be443fd57f3e0611081301099040e043047207001b1003bb0e2f2a0e1f2ac90909e0,0x4e0014701701bb001b10e244010e116080e28fd9bf0e1884e23403134fd5ebfd803fd9c063363e14643e063fd2a19393fd580fd8f8fd963fd9c033d7334348,0x6433d143a332324419191e1430472171e1084031f431e2fd804811f431919114e001472171e108104421e2fd80581164034434043c2c24e034343404fd5ec3fd,0x807fd8fafd964c244c23443fd9c14e001401fd9c263ae03e1434663393f16fd2a23fd9c193d7fd9c233fd581fd8fbfd965433d14363e0434663223440e1b60e5,0xc2e03040f1504040c23c203e000303440e14034c20f15c230c9040e04034c20f15c23fd2a30fd2a3fd80900fd8fc00fd9660c244c243434340c23f15c23f15c2,0xf15c200c9300990e040147017101040e61f610e5303e00770e03a03007780fd9bf30e420882044]) c l6 n6
 have l7_18:=lSF2 rd7_18 1655 rx6 (dH rP 1773 93 [0x4341313fd5edfd80bfd9c363e4d3633f34fd2a493963363fd582fd8fefd968fd9c333d73e1464863e12324433fd2a533fd10f3fd5ee3fd80dfd9038fd9c433fd,0x9c53033fd9c633737300a3e283fd9c4f284fd5effd80f8fd9c7fd9c5fd9c83fd9c938f28fd5f0fd8108fd9ca63f3436363e263833d3fd9c6d3fd2a4f34fd2a4f,0x343f34fd2a43fd2a4f348f34fd2a4fd2a433fd124f343fd9cbfd9ccfd9cdfd5833fd901fd90788fd96bfd994fd9c733fd9ca383fd9ce3b433b438664464a4469,0x49fd2a646464b4242b486d1494946464242486466fd2a69fd2a69fd2a6929fd2a6989fd9cffd9d022fd584fd9d1fd90988fd995fd9d228240434043c2c24e034,0x34340434fd5f13fd812fd90bfd96cc244c23443fd9d34e004101fd9d433d163ae03e19f1693fd2a7fd9d33d73fd9d433d1322344633fd585fd90cfd96d334346,0x23224242e0c52332f1f92932fd9d522d742642e0b4324423fd9d62fd9d72f1634343e0bc33bc33b439f169f1633f16f1632243343e0fd9d83fd9d9d72fd53e2f,0xd5403bc3b43bc3e0fd9cf3fd9da3fd9dbbcf163bc3f16bc3bc3bc3bc3bcb4b4bc3bc33f16f163f16d7d7f16bcf1633f16bcf16e1fd53efd540d6bc33bc3fd9dc,0x3fd9ddbc33bcfd90dd7fd96ed7bc3fd9cbbcfd9d032f1f55224262422fd2a82f1ff1f929d72e032fd90ed7224262422fd9dffd9cc2e0d6fd9e02fd9e12422f12,0x2246229f1692f1ffd9e323422fd9e422462e0fd9e52fd9e62f1faa2e3de2f1ff1f22f88fd53e2fd5402d72fd90ffd99722fd9e72e1fd9cd2fd9e82fd9e924343,0xfd2a93553e099fd2a922433433f163fd9ea3fd9ebfd2a9332d723e0fd9d14949434344644a42642b44343fd2aa9fd2aa94b499fd2aa43929fd2aa9fd2aa94b4b,0x443b422fd9e73fd910fd947fd96ffd9982b4b44b4fd9ec4b4b43232e0fd2ab2322424239923232e044323223323223323242b42422323232fd2abb4232323232,0xe23233b4232fd2ac32322b4b432fd9ed3b42fd2acf1ffd2acf1f3223fd2acf1ffd2acf1f3223fd911fd948fd970fd9993232fd2ad3e04343e0fd2ad339fd2ad9,0x3fd2ad3d7fd9ee33fd9e8433fd9ef4363e1fd9d2332e0fd9f0322f1f2e3f004262422fd2ae2f1ff1f929fd9da2fd9f222d72e1824262422fd9f32fd9f02e1324,0x334399fd2af33d7fd9f433fd9f5fd9f634b43e0b443322fd2af3e4b4fd2af33fd9e93e28322fd9f7422fd2b02246299f1f2d72fd9f9422fd9fa22462e032f1f2,0xe2f1ff1f2fd9db2e0fd9ce2e1fd9f70e09094e10bfc00e14041660040240bfc0001b10e2660e020fd1d710b10220ea20205002e00e19904e0014401401bb001b,0x10e44401c00e16016004e10e460044006e10e09090e1470e14042102202bb001b10e210bb10c0fd9fb10e310101010e410e0fd9fc003fd1e3831010fd8ad1004,0xe1c0fd9fcf0bc144c0fd815fd9fdfd9fe006619914e0514721711b41e0b11151f2a1e1441e0fd99b6e21b421010106fd9ff8fd2b1fd2b1800fd2b2fd81600880,0x48648660048648440e140044004a440e32200224040e6600c00e0fd102fd102664e2004409440040e144c244c244c9fd18c443df404e004e2b81404b81fd818,0x1f364f0bfd9fdfd819fd0fac1423fd9fefd81af648fd2b3fd2b38fda01fd58888663368fd2b48c048648f5784e0fda02142bc113f57bcf57bc1fd2b51bcfd2b5,0xbcfd2b5221fda03bcfda041bcb4bc22151522bcbc5bcbc5bc3bcbcfd2b6bce0fda01bcbc4154bc13f5739923b4232fda05422442c52bb43232fd2b79fd2b7949,0x944b499fd2b74fd2b79fd2b7943344224fd913fd94dfd971fd99e4b4446443434242f572e042246442862f572f572e11b112232e0f574b143b13f57fda064fda,0x7fda08fda0948b138f574cd14cd121f37fd2b82a24422442c7fd2b922f11fd9ff2bf272272e0fd12d2e0f2e2a22440e42f0b20e2440422f432b84b82701fda0,0xa0604b81004fd81eb3dc45fd58a831fd9c7f43fda0b13073123fd5f5fd81ffda0b1171f361fd820fd2ba9291e0017bf24242112e0112024019191e3431472171,0xe284531f431e2fd58b81f43fd9c3f361080481fd821fd9c852fda0c35271fd2bb0b703b6b8b81010fd9b9fd9c92020e0fda0cfda0d5252b01b0122fda0c38dc1,0xfd58c853fd9ca5fda0e03170323232fd5f6fd822fda0efd2bcfd2bc4e1b6f784422c02fd8232fd824b3b36e0f0b66]) c l6 n6
 have l7_19:=lSF2 rd7_19 1655 rx6 (dH rP 1675 122 [0x4030fd43533fd825fd915f20fda0a0303e14040e033c23c23e2440484010fd8ca10fd2bd33fd5f73fd826fd91680033fda0f330073a7300a3a73223e1fda0f,0x3e08a3a3fd2befd2be33fd58dfd91783373a73e0833fd2bffd2bf1313f023e11313e0fd91cfd97215153e1fd9cbbcfda01bc3e053b43533fda10bcbcfd91d15f,0xd9ccfd2c052f02fda128fda13131dcfda14fd2c1131fda163fd91e1b9fd9cda2b41b41f6b3e0d13e3af6b33f6b3fd58efd91f8fda0b33fda0e2823e1232e1f6b,0x323f6b2323262e0a2bb2e0c52323f6be123323223f6b88f6b23323fda1022fd58f3fd91888fd99f2e23233232c8fda17fd9ceb4219191e1701472171e1781021,0xe131221200fd2c210010052252b82bc2e1022011712421fd2c39291e0047bf2e040421121fda18122112023019191e14e0514712fda18117a1e28154421e2fd5,0x90816e2108018124fda1941bc113fda1a42fd9cfbc11fd2c41fda1bbc11551bcbc5bcbc5bc3bcfd2c422fda1cbc2e1bce1fd9d0bce0fd11a4145bcfd9d1fda17,0xfd9d20e630e1fd924004034c20fda1dc203df00fd2c5fda1e0e0fa10e0df4fda1ffd2c50e74034c20fd5fac230fd2c60040e0df0030e1fd92500fd120fd12000,0xf0b0fda20fd2c6fa9300c20fd12503fd5fb30fd5fa03fd829fd926fd977c233c2e03433f153f0b0033fda2133003e10f20c24fda223fda23f18003f15fda243f,0x18dc3fda1f3fda2033c233fda2133c2f153e144faa33fda243fd593fd927fd9783c2f153c233434fd11a33c74f0b30e14034c20fd5fcc230fd099040e8fd9280,0xfda25fd2c90ec4f09003fd2ca40c2f1500fda26fda27c203df00c9fda280e0fda290e0f090fda2ac90e14304c2fda2b0c200fd2cbfda2c003df400f090e0fda,0x2e0e7fd92900fda2ffd2cb0e14304c2fda300c20fd0dc030e9fda31fd0dc030c20c2e00e74043fd1250f15c930c9040e0c2c2fd5fc00fda324fd2cc3f3d3fda3,0x34fd2cd003fd125fd09934f20f20033c200c2f18fa9f15fd5fefd125fd82cfd92afd979f23f15f15fd125fda34fd125fd1250040404044fd2cec244c244c9fd1,0x8c443df4099440e144fda25fda2afda2ffda314334c2f15e0fda34c23fda35fda3634f18faafaa4334c2f15f15c23fda37fda38fda39fd5943fd921fd92bfd94,0xffd973fd97afd9a1c2f1544fd9d3c2434343433dfdfc2f15c2f153fda3a3fda3b40f200fd128fd82dfd922f20fda3c0f2004f20c1343f20f15f15fd128c20c20,0xe03f203fd128c2c240e443040f200c903c2c20e3f15c9c20c2030a2a017322f11fda3d0517363fda3ec4fda1d25fd92cfd2cf0b010e0fda3ffda3e0e0b10e0fd,0xa1e0e2b802050e3fd92d00fd129fd1290020f03fda1f351fda3d53fd92e3fda3e6ccfd2cf00701010f61f61fda401fda20513fda40f614cc3fd92ff610e29090,0xe270e14042102200201040e019191e3431472171e1451631e0fda411e0fd9a2f61fd9d4f61100401010c1f6133f18f1833f18fda213fda3d3fda4033fda0fae0,0x322322f1833f183fd595fd930fd97bae03e1232fd11a3319191e1731472071e10a7021e13f18e12f1833f1823f1822f1833223f18e1233232233fda4222fd596,0x3fd923fd952fd974fd9a3ae02262d32fda432e0fda4423fda0f2fd2b432c52e0bb32a232320e020e2aa20e6a20e1a0331f1613fd2d0fda371331135b9531fda4,0x133533fda42335b4bcbcfd2d033fd2d03a3e1fd932fd97c33fd11033bc3bcfd11a1fda3825311fda45fd933fd04c63fd2d1afda47fda481fda4913f18fda4a36,0xfd12c1fda392ab411b43fd934afda4cfda4d3e22fda432311443fd2d23fd2d23fda4cfd935fd97d37a373383e023b1313fd2d37337a3328323e02fda44233113,0x223fd2d33fd2d33fda4dfd936fd97e33fda4e31fda3a28b41fda098fda4e63c91b44336fd2d41fda3b2b41b4fd1121fda3c0604cd10fd82eb30e08fd9bf20440,0xe3770088fd2d53fd16e9393fd2d53fd2d51e05143fd53b1133b433bc3bc33fda1a37a232c0733b41bc45fda50383e0fda5138fd2d6fd2d6989b4fd53c1e05158,0xfd9d8fda52b443438b47272383838b4151811fd2d799fd2d71551433472275fda5311b43b411b4fd2d7b4fd2d7b4e0befd53dbefd53f11b4fd9d9b4b43fda533,0xb41e94421e0fda52121e23e0131fd1f5fda551fda561e6fda511211fda531121e2b4fd9dabc1fd2d81131fda57b4131e931bc1b4131e3218121b4fd9db]) c l6 n6
 have l7_20:=lSF2 rd7_20 1655 rx6 (dH rP 2276 21 [0x3fd2d5fd2d53fd2d51313fd2d53fd53b1bc1bce033fda5831e0515331133b43e0fda1c35b43e0fd1f55fda5a3fda5b3bc113bc31551e05bcbc5bc3bc3bc3bcfd,0x2d9221bc1bc221122bcbcb4bcbc3bcb4fd2d6fd2d61fd2d61b4fd53cfda58b4e01b41fda5cb4fda5cb4b41e0515b4fd9dcbc3bc35b45b411fd2d711fd2d7fda5,0xcb41551bc33bc5b4b4511b4fd2d7b4fd2d7b4fd53dfd53fb4b41fda5c1b4e011b4fd9dd3992155411722fd2a8227a2114323223325532e2fd9df112322b1e09b,0x19b1b1b9b91515e0fd2dafd9e04343fda12fda47f0ab17272e03131e2899b1185b4581433472273113118b1b18b9b985588fd9e18fda488b1221e321b11f49b1,0x12b11e0b111b1b11b111f7512121f491fd53011b111fd938f751f75fd9a42fd1b222fd9e3221b112fda5d2fda142fda4a2bbbbf492f492f4afda5e1f4a1b1293,0x932321e051432112e1fd9e421212327a2e0f12724121b9223232e038b1b1989fd539de181818b451588fd9e5b1fda5f2243438de2272728118381318b911b1e2,0x9b19fd53af1c151511fcefd9e6434322f1cf1c7272e031b1b93fd2db11b1fd2db1e02e0bc2e41b11b421515fd93afd9a61127a2e072fda602fda612e1fd9e72f,0xda4c2e2b1fda5d234422fda62fda5f2b41121551e0722de227ab42b42b42fd93bfd9a72e2fda4db1e1fda5e33b1b4b1b488b4b1b41b1113b45153fd93cfd9a8b,0x4fd9e82fda632b47272e011b4b1b411b11b45b95b41fd55b2fda64b42722711b1b13e1b1b4b1fd2dbb4b1fd93dfd9a9b4fd9e9221e09191e141e251331e07a11,0x2c071141fda6518131e39191e58fd9ea3341438171721e35119191e5b41e44314712f00117a1e25b4fd9eb33b41e19914e0514712f0f117a1e2a1181fda66114,0x411b41e0fd9abb461b4b418fd2dcfd2dc989b4fda60fd93f815158868fd9ec6b4484848634a88b478a2728f333e013144fd2dd99fd2dd155143a47fda672f002,0xb47a311344b4fd2ddb4fda61fd940fd980b4644b4b43319191e74314721711b41141181fda683121e2b1fd9581fd2defd9d5bc1fd2de11fda693b11331fda6a4,0x4223311b133b1fda693e422fd2db3b1e49b19b1b1fda55b11515fd95afd9aefd2dffd9d6b1b14343e0c9b17272e031b163fd2db41b1fd2db1e0899b115514334,0x72273143118b1b18fda56b18fd9af8fd9d7338b1221e09191e342147217141e0a1181fda6b21e0b41e0fd9b02e01211b482fd2e0929b4215152e1fd9ed2e0842,0x1422b1227272e11413229fd2e19b42b421515b4242412e17227421122b4232e2b41e122f0022b42e0b42b12fda6c2e3fda4e42642e0321991e0431472171e2a1,0x151f1c1e3b41e0fd9b1b4fd9eeb411b4fd2e233fd2e23fd2e2fd16e9393fd4b33fda6315153e1fd9ef3e1fda063e073a2723c03134fda6d3b13418b1b1811fda,0x6e88fd9f0fda6db4882e18811b48fd2db3319191e34314721711b41e281521e2b181fd2e3fd9f21fda6cf371fda6e139921551e0722fd2ae227a2114a2342131,0x32131232e0fd2e42e0fd9f3221122323223112123122fda6f22fd2e4211232321e13b112b11e2b118112131fda5711b11181fd9b22f2eb132323131f0355befd,0x2e5be3be5b4beb4fd2e55bee1fd2e5be8beb9535e23b45beb95b95855b433fd9f453bebe3fda073833b4b458583be3be191dc11fda7091e54314712f0f117a1e,0x2a11815131fc41b41311b41e0fd55b1181f55b4fd9f51b4b41b41e0fd2e61fda711fd2e61313b41b4fd2e61e2fd2e6181131fda721b4fda7313b41b411fd55b1,0x181f553b433fd9f6331fda6a13b4fda083833b4b438383b4131fda74fd2e73fd16e9393fd2e715153fda643e1b43e2837a232c073143418a3319191e54314721,0x711b41e251b41221e2b11fd9b3fd2e8fd9f9fd2e811fd2db29393232151532112e1fd9fa112327a2e0fd2b07411223432e03fda753a2cd2404cd144fda75fd49,0x24cd121f37fd2e99fd2e99fd2e9fd2e9224f67fd49244224dd22ddb384d5fda76fda7722fd2ea2fd82f2fd83288fda78fd2eafd1c5fd1c5b3b31204212332232,0x32e0fd2ebc7fd2ebc7fd2ebfd2eb2272273223bda7f3922fd2ec2fd8302fd83388bdbd77114fd834bdfda79f3d9391e00143fd8311137a2327311303403e0d4c,0xd412fda7a3f2a241fd2ed020b4a101022fda7b2e1fda7c225050e02121554f2a044fda7ad542dd0fda7d2fd2eeb0d599fd2ef224fa0d544224d5d52fda7b2d5d,0xdddd584b3fd2efd5d5fda7e22d52d52fd83588fda7ffd2f0fd1ccfd1cc02140223322323232e0f11c7c7fd2f12272273f112fda7c2f113f2ef39a7bdfd2f1f11,0x22f112f112fd83688f39f392b42101f2a1fda7d6fda80fd2f2992fd4922d52a242242e162442c7fd2f222f11fda802bf272272e0fd12d2e0f2e2a7a224642199,0x14e0101146701711bb1e0b1105101141141e0fd29516fda76d5f1182dd2f6722d5dd2fd49222fa0fda77fda7efda802fd2f3fd2f3929bf2fda7822fda7f2e1fd,0x12d224642e444fd2f49d59d54d54e0d5d5fd942d56d566d5462d52fda834d5dddd2d52fda84d5c188d566fd2f599fd2f544d5d54224c0dddd2fda852fd839ddf,0xb88c16fd2f54d5d54c0fd83afd943fd9b56e1fd2f39fd2f394699fd2f344994bf929fd2f39fd2f3946644224bfc022fd839bffd944fd2f6fd2f6fd9b64e126d,0xd46464264264242bf2bf2]) c l6 n6
 have l7_21:=lSF2 rd7_21 1655 rx6 (dH rP 374 24 [0x19191e1412b311470171e14510121e2fd29812fd494fd4922a2bff71d53e0c73f2322722732233a7fd4803f232f11323fd83b332f112e1fd2f722c732f112fd9,0x45f11722722f2e2e0fda8722fc1f6922cccc2e03e0c73f2322732fda88237a332fda89233fd12d3a7fd44d322f113f1133fd2f82e3f112c7fd2f822372272e28,0x2fd425bf2fd946fd9b7220e62020201020e3220020e2fda8a020e1220841380210e0220e6202020e550e72020201020e3220050e0fda8a020e1220e09090e440,0x10330e07a0027301040e03302fda8b020e544042219191e1420472171e1084021e1240e44204020202c2c20e122c20c20e12fda8b02440e3770022080181199,0x14e001472171e10810441e06]) c l6 n6
 have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 (LNa l7_6 l7_7)) (LNa l7_8 (LNa l7_9 l7_10)))) (LNa (LNa (LNa l7_11 l7_12) (LNa l7_13 (LNa l7_14 l7_15))) (LNa (LNa l7_16 (LNa l7_17 l7_18)) (LNa l7_19 (LNa l7_20 l7_21)))))
 have n7:1364=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 1364 rx7 (dH rP 5101 12 [0x199116b242141e2f5b1f3f1e29191e06b216131e2f6d1f9f13b5146421411c01e0f8711b51b51619911bac5c53b5642141e2f531f4f49944699fd2f944994191,0x9fd2f99fd2f994664e214146464e2142434341642642423131fd2fa9db94699fd2fa44699fd2fa4469b69fd2fa4b6c5929fd2fa9fd2fa946644622fd41c4462b,0x22ba4ac5c522fb4c5f50dbf45db4644644646464a424246464664c52642c5e042f7a4624bb2c54c52bb462b3462f48c52c52469b64b69fd2fb16ba46646c54bb,0x1b1461bb466b3466fd42219194699fd2fb449941919fd2fb9fd2fb9461442141c011f9211ca1ca4e214246464164264242bf1bf1469b66c79fa86fd4244b6090,0x94699fa8449941919090906f4e4664a466fd4264646aba4bb16b1f6c4616bbc506f8d401440141c001fd4280e24e2142466406416426424001bf06c8fd2ff66f,0xd2fffd2ff9fd2ff96f6d6686686c06c0466486f5c6f5cf8db86e0c0fb61e0b21b24e0646e04242c51c5144fd2ffb8b8c86c8fd2ff68c8fd2ff8c0c8c8c0c888c,0x8c8fd2ff8b68b3c8b66b8f6d68b8fd42b8c0fd300b8fd300fd42cb8b3fd42d88b3b8b3f138b28b3b8b286686c06c066886c1668d286c1f058fd300fd42f8c0fd,0x3008e2a8b38a8f7bc088c8c0bb8b18bbc8b1866469b64b69fd30116f194664a46464a4bb1b1461bb86b31919499449941919c8989461442141c011f6e1181cf4,0xe21424864664164264242bf181f8d99f8df5c6b31b2b2146644224c511c54460f8d06f8d6f9f006e2c06c0406f5c4660660c0f931144660f8d0b60b60f8d0c10,0xb20b20f8b06fd435d20f05660afd436fd4370f486a0bbc9b10b1c0bb0660e16f8d0f8df8d060f8d0c00c90e260f9f060fd4380c0fd3020fd302f7d00f6f00fb7,0x6e2c06c006fd4356606fd302f7e6c0fd3020fd43d600c9c0049944994c493949943929fd3039fd303946e1b5fd43e4e2242464636b54e224243434622b543c0,0x22b53b53b5342642642423232199114611ba11ba14a4e012fd43f11461211c51e0f5d11fd4411fd4421e85112fd41c115ba1e2fd42b1fd438121141141e0b522,0x121e2b11f071b11c51c5c512f7f12fd44412fd4451f5d21fd4461fb81fd3041b61fd3041b61e12fd3041fd304fd3041ce121fd3041fd30411f87b52b2b21a2fb,0x41f922a1fd428fb6fd42c1f6ef93f7db2b2b51f872b2121ce1fd448b21b2b52e2f652f54ce2ce21010191fa811f7091e340611f1341610c111001f501bd1e101,0xb3fd42d110f6f1141fd44cfd44d114642141e2b20b510b51e2fd4481b511fd44efd44f1fd305199114601f8b11b30461140fd450fd451104642141e2b210101e,0x3001f451cc1e1018b3110fb70b5101e2b5f67f711fd3066b6fd307b66fd307fd3079fd1459336636633c0634668486fd4356fd454fd455b8336c0f65fd44ef67,0x1b21b266464fd4566fd456664242c51c5144fd145fd3089fa89fd457fd308f94fb96fd45a1b2b21fd45664224c511c54460fd30806fd3083300a66a3c063406c,0x146600330c0f54fd44ff71664fd45646e0469dc9fd3094dc19194699fd30944699fd30941919fd3099fd309916ba4664a46464a4b41b1461b4466fd42f466f7e,0x6b96164642141fd45b11f5d11b91b9464464414246462c5c54242fd45c1f8012c7fd30a22fd30afd30a9292ba22a22f7a22aba2e282fd43d42622b342622fd45,0xecd2e0bf2121b24262422fd45f224642e112144299fd30b04622f9502f482461b22142242e01124420fd30b02fd30b622ba00a22a2e108200220bf2e0424663f,0x239393f2360306434e0646030463db3e0535e036346232fd461434602b232ba04a33f07232fd4623fd4633fd4643e60360600360035533ba3e3036063fd30c93,0x96434e03ca3ca33533536346232f81433c0232fd4663fba3fd4683e0f96330e49090e2404e00e0600fd46a060500c0fd30d003f0000606630e146002fd46b40b,0xfc0002fbb0e266f2333b6f23030b83e0633b8e13f970303b23e4030e033d13e0f983e0f133e0fd46f33fbcfd471338b33e0f3b03b233b303b2335353e263600f,0xd30e600b2006b2fd47356653c063e0fd30e9b2964b24e0b2b26b266c0603306462b22f994b2bff192b22f9ab2c188b2660e0c40e0fbd0e0b20e0fd4770300c10,0xb200b200fd30f030503030e630e5303300300ad3003fd479003f05003f890e0c10e0fd47b0332fd3105b62b65fd3105de5b2565a265f1b2ba5a5b2b22f12bbc,0x55b12fd47cb1f825bb2f9b5b32b35fd47fc455c423325f1b2c42fd3105c43223fd310c4fd310c425355f1b5b25b55b23f1252b55b55b555f1b2fd4612f815f1b,0x2e23235f122f1bf12fd4805f122f12e05f1b2fd4815f1b2fd4823232fd310c4c4fd310b5b2b2f1bf81fd483f9cf1bf12e1fd485f12fd486fd487fd488fd489c4,0xb2b2c4fd310c4fd310c4f12c4f12c4fd310c4fd310c4b5b2b5b2f12f12b2f12b5b2b5b2b5b2f12e1fd46bf98f99fd479f12e1b1e2b5b2b2f00c5b1fd311b1f00,0xb1fd48afd48bb1f82fd153b1fd48cb1fd48dc4b2b2b1fd312b1fd312b1fd153b1fd312b1fd312b1fd312b1b5b2b5b2fd153b2b5b2b5b2b5b2fd153fd462fd466,0xfd153fbbfd46ff9af89fd153f73fd153fd48f0e1fd3130fd31300fd3130b60fd3130b6fd1610fd3130c90c900fd31300fd3130b50b500f0d0b20f0906fd1610b,0x50c9b50b5b50e0b200b206fd490f3bc160c1fd161fd463fbafd161c9fd314fd314c90fbcfd471c10c10afd491fd4920f9bfd161a0bbc9b10b1c9bb0b2b2c9fd3,0x14fa0fd161c9fd3140fd494fd16100c9c900b30b60b60fd3150f090b2060f0d860fd30f8b3068a0fd4958b30a8bb0b18b10bb0b2b20e1fd3150fd315080fd315,0xc80c800fd31500b30b50b5080b50c8b50b5b50e0b200b28fd464fd4688c8fd316fd316c808b380fd47b8fd316fd4968c8fd31608800880f0355f03633f03f03,0xfd3175dc5b9f03dc5f1bf03f1bfd31753f03fd3173fd317f03fd317f036b963b9565665e13b95b9b95b95b953bab95f1b33f9653e163635b9aba5b95b9f1bfd4,0x805a3b9b4fd4975b93b9b1f825b4b9fa05b9b9fd4965b93f00f005f1b5f1b3fc03fd499fd318c7cdc7fd3180fd3180cd2cd2e0f00cdcd0cd0bacd6f83f9d363f,0x74fd49dcdaba2cd2fd481af00b4f002cd2f73b4fd49488cdcdfd49efd49f02b2cd2b30cdb2f1bf005050e03f003f00550e630600f9b00b200b200fd4a00f000f,0x33030e620e3ba00aba002fd48200b4f33002fd48f0e2f1bf1b00503fd16a3fd319223313ba12fd4a13e0a32233f9e3fc1fd319331fd319123ca21e0b2133f843,0xe31131fbe1331133fa13fd4a7fd319cacafd16a2fd31933fd319232233fd3192b62fd3193b63223fd319fd16afd319fd16a23323ba22fc233ba2b2263a3fd2a8,0x22f693fd4aacaf85ca22fc322ba2a2b2262ba2e23232bafd4a122bafd2a8fd4ad2ba2ba32322bb2b12b12bb3fd4ae2b33b32fbf323211a1e3613f86131e2fd4b,0x11fd4b21e43112fd4a113ba1e2fd4b31fd4b41e421133131f3d1b61b61fd31a1662fc4f1b2fd4a1ba1bb1b11b11bb1c1fd4b6b31b3fd4b7fd4b81e12fd31a13f,0xd31a13ba12fd31a1e2fd31a1fd31a1131212131fd31b11fd4b911db1db2ba22f7622112232321ba12ba32323131e0b31e0f2b1e0fd4bb11fd4bc13fd4bd13131,0xe2f3e1001e00013131e2fd4bffd4c0110c11e00031e030c10c1b6c70b60c1fd31cfab0c1f8b3c1f3b0a3fd4c10c13a0bb1b10b11bb0c1f3e0e1f23fd31c03fd3,0x1c030fd31c01010e2101010101fd31e01fd4c30e23e211303f0b031fc513fd31e0fd4c5300130f2bc8c8f2bf53f5bb2b28f9efd4b38c8fd31ffd31fc81fd4bff,0xd4c018b3fd4c6f3efd4c6f3ef2bf2b11f2b1f2b1f53b2b2fd13ffd31ffd4c71e0b21b2336363fd4c8fd31f3fa13fd4c93131e0f2bb2b2c8f2bc8f2bc88c8f2b8,0xc8e28b38c8f2bc8f2b8b68b3c8b6f5bb2f2bb28b2fd4ca8c8fd31fb2fd31ffd4cbb2b3fd4cc88b3b2b3f198b286b2b28fd4cdfd4ce8c8fd31ffd173c8b38b38b,0x3fd4cfb368b286b3b58fd31ffd4d08c8fd31f8e2a8b38a8fd4d1c888c8c8bb8b18bbc8b18b3b311c11e3fd4d213fd4d313131e2f2b1e4313131e38b31fd4d5fa,0x31e231e031f3d1b61b61fab1b3f133b3fd30f1a3fd4d71b33a1bb1b11b11bb8b3b31e1f2313131fd3201e2c8181131b81b8131fd32111fd4d81181cf3e2113b3,0x38331fc613fd32138383131f3e00f3ef4ff3f00f2bfd4c6b3f2afc1fd4b4f2ac9fd322fd322c910c1fd4c61fd4d5fa3f3ee01f3e1e0f4f00fd13f1b21b2fd322,0xfd4da116363e1fd4dbfd4a733fd4dc1fd4dd1fd3223f5811fd4defd3220e1f3ef3e0f3ef3e00f3e0b60f3e0b6f2a0f3e0c90c90e0f3e00f3ef3f0f3e0060b20f,0x4e0b2f2a0fd4df0c9fd3220fd322fd4e000fd4e100fd4e2006fd4e3b5c160b2f2afd4e4fd4e5f2ac9fd322fd17cc90fd4e6fd4e7c10c10afd4e8fd4e90fbff2a,0xa0bbc9fd4eab1fd3230b1c9fd322bbc50c1c1c9fd322fd4ebf2ac9fd3220fd4ecf2a00c9c906fd13f6fd43e399fd13f3b26422432233fd13f3fd13f49494664e,0x226426466466499449943929fd3249fd32494e224243434264264242323211ba11ba11611a1e53f86116fd4ed1b211f581e0fc711fd4ef1fd4f01e45112fc211,0x5ba1e2fd4ca1fd4df1e421e031e0b5bafd4f11ba1b11f071b11c51e2f58b51fd4f2fd4f31f8ef8e1fd4f4fc81fc7fd17a1fc91fd4f71fd16d1b61b61fd3261f8,0x7b5b2e01af84f691fd4b9fd17aa1fd4c3fd4c7fd4cb1fd4d8fd4dafd4e01e1fd326fd3261fd326fd3261fd17a1fd3261fd3261fd32611f87b2e1b51b21b21fd4,0xf8b21b2b5fd17afd4f9fd4fafd17afd4fbfd4fcfd4fdfd4fefd17afd4fffd17afd500100110c111f1911b310611001fd4aa1bd1e101b3fd4cc110fd4e11e0f2b,0x11fd5011e83fd4bd116fd5021fd503131e2b2100b5b51e2fd4f81b511fd504fd5051fd32711b301f4e11601c11e403fd4d3106fd5061fd507131e2b21001e000,0x1f851cc1e1018b3110fd4e21e200b51e2b5fd508fd5091fd328399f234433432fc3234614a32b212ba34632233fd4cd3fd4e4633f2361314364146316463fd4f,0x93e463e21136363e0f1b611313613e21136363399fd329443e046232f76432233fd4ce3fd4e56343643fd4f13fd4fa3e2633fd50a33fd2b899fd32a44fd50b6f,0xd473004224bf22bf0b3b3061fd32a16fd32a1b2164004c0fd4fb663663361f8e163f5833663fd50c63663b63f23363e98b333fd4e6fd4e713c133b213b333b5f,0x233f2313133b833fd4fcfd504fd50813fd4d231b23b53e0fd50c3e8131636fd50dfd46a611fd32b1b2616636633113e0fd2ce99fd32b44b264224bf22bff0b88,0xc16fd32b4b264c0fd4fd6e033fd17f6610c133b513b330b2300fd1803600a33a3e103b3fd4cf330c1331f2b13fd180fd50e13b2b5331fd4bc3e411336fd18033,0x33fd4fefd505fd5093e2fd17f331fd16e1dc1dc1fd32c1663b9b91a3fbebafd4ad1ba3baaba1b41b11b11b41fc5fd4c8fd4d01fc6fd4defd4eb1e16fd32c13,0xfd32c13ba1bafd32c1e2fd32c1fd32c1163b96b961b9131fd50f11fc711b91b93ba33fd50a3311363633baf583ba3ba3131fd16fc7c7fd32d22cdf00a22ab422,0xb4fd4c588fd4ec1fd510fd511fa12b312b3fd512fd513fd514fd32de01fd32d12cdcd2fd32efd4ff1b21b26fd515fd516363fd517fd518baba3ba3fcabafca31,0x313301c18fd51afd51b0fd4a7fbf81fd51cfd32f11fd32f1b2b216336fcaba3113e0fd32f00fd32f2200a22ab422b40880fd32ffd32fbafd32f2002fd330fd50,0xbaba3fca3bac495949944699fd3314469b69fd3314b6bf929fd3319fd3319456445b25464a5b25de46bfb552b55b55b554644644646464a4242464646642642,0x642424bb26b1fd3324626bbc5462b3462fd51dbf2bf20e160fd333080fd3330c00c800fd3330c40b30c40fd3330b60b30b660b5080b50c0b50b5b500b50b20b3,0xb20f0d0b20f090b286686c06c0068b3860c1068d2860f058fd334fd51e8c0fd334068b3860fd51f0a8b38a0fd5200c08b38c00fd3340bb8b18bb0b1066c4b2b,0x2c46c4fd33366c4fd3336c0c4fd333c4fd333c4b3c46b2b566b2b56c0b5b2b5b5b2b5b2b3b26e2c06c06b36c16fd334fd5216c0fd3346b36fd522c0b3c0fd334,0xe2fd3350b6fd335c70fd335fd523fd5240b660fd335060fd3350f0c0c900fd3350c40fd3350c40f0d0b20f090b260b5060b50f0cb50b5b500b50b20b50b206f,0xd525d20f05660afd526fd5270fd51d6a0bbc9b10b1f0cbb06e4c06f0c06fd525fd528660fd5296fd336fd52a6f0cfd33606fd52bfd52c660fd52d0f0cc9fd336,0xf0cf0c0fd336]) c l7 n7
 have l8_1:=lSF2 rd8_1 1364 rx7 (dH rP 5782 22 [0xc4b2b2c4fd335c4fd335fd335fd52ec46c4fd33566c4fd3356f0cc4fd335f0cb5b2b5b26b2b566b2b56f0cb5b2b5b5f0c6fd528fd52966fd52ffd5306f0cfd33,0x6fd336f0c6e2c06f0c6fd336fd5316f0cfd3366b6b6fd3373366366336c0fd338663f13668b386fd525fd5286fd532fd45afd3379f3d963b83b8e20b8066c064,0x40e0664242b02b024400fd455009c4900fd5330e264204020b0440e46060a00c0fd339003f050e0c10e0fd5290e230e166404066469dc4dc9fd33a56b94664a,0x46464a4b426b1fd3324626b4fd53446e0fd51efd52146e0fd52afd531f0395949944699fd33a4fd33a929fd33a9fd33a946566b964554b9b952b95b95b954644,0x644242464626c04242fd5352fd53622c72fd33b2f0022a22a2e0fd33c2e0f00228b322fd52bfd52c42622b342622fd537fd33b92922cd2bf2cd0204262422fd5,0x38224040e02e14404600fd53900fd51d0460990e24204020202440e42020a002fd33d002f330e0fd51f0e0fd52d0e2200224040e0fd33e0fd53a0fd33e0fd33e,0xbd0cb00fd33e00b50f290f0f00fd33e00fd33e00fd53b0fd53c0acb0bda0fd53db50f0f0f290b2b2bdcbcbbdb500b5f29f0ff0ff290fd53efd53ffd5400fd54,0x1b5f60b5bdf0fcbbdf29f0f0cbbd0f29f0f0f0ff0fb5f0ffd5420e0b30b300f0ff290c49b29469b69fd33f4b64699fd33f44994bf929fd33f9fd33f94c56b26b,0xa4a46b26464622b54bfc022b5b2b5b2b5b24664a4c5464a4bb2b1462bb466b3466fd543446464424246646fd5444264264242bf2bf23f3d2b63b62fab3ba2b23,0xa2c52b2b22a2ba2ba2a2bb2b12b12bb3c12b33b32fd545c4b2b2c42fd34033fd340232233223fd340c4fd340c423b232b232233b522b53b5b2b5b222ba2ba2e3,0xfd546323fd54722ba22ba323232320e49090e2404e00e22002fd548005ba40600b240600fd549002fd341002f0f00224060420fd54620e0202202c0002fd54a0,0xe2fd342b6b8b6fd3420fd3420b83b83e0b8e0fd53efd53fb8e0fd54bfd54c0b80b8b2d1d163632020e0d1b8d1d15252b83f13b8b8fd2c1fd54d3b8fd54efd54f,0x8b88b3b8b8fd550fd55103b2b83b30b8b2b02b02e100fd343220b202b2fd55200522542620b240622fd5532e2b8fd3439296424e0b22fd540b222424202202e3,0xf192e0fd5542fd5552820e0c40e0fd5560e2b8020500c100b200b200fd557020b00e6a0e5fd54100aa60fd5440030fd5470020d30d3fd12c03f0500fd12cfd55,0x80e0fd5590e0fd55a0b1e2b5b2af0fc5b1fd55bb1fd55cad6d6b1d6ab1fd55db1fd55ec4b2b2b1fd344b1fd344b1ab1d6afd344b1fd344b1b5b2b5b2ab2b5ab5,0xfd542b2b5b2b5ad6d6afd54afd54dfd554fd558ad6ad60e1fd3450fd3450bd0cb00fd3450b6fd345c70fd345fd55ffd5600b6f3c0c900fd34500fd3450b50b50,0xbd0b500f0d0b20f090af3cb50b5b50e0b200b2bdcbcbbd06fd561fd562fd56360c1f3cfd346fd346f3c0fd54efd54ffd5550fd5590acbf8cbda0cbbdcbcbbdf3,0xccb0cbcbbd0cb0bbc9b10b1f3cbb0b2b20c9f3c00b30b60b60fd3470f090b3b2ba0a0b3f0d860fd5648b306cca0f048b30a8bb0b18b10bb0b2b20e1fd3470fd3,0x470cc0f040c80c800fd34700b30b50b50cc0b50c8b50b5b500b30b200b2b3ccf04f04ccc8fd348fd348c808b380fd55accf04f04ccc8f0408b3cc0f04088011b,0xa1e3ba1512fd41c1e2fd5651fd56619914412fcb11461211c01e0fd56811fd5691fd56a1e141141e0fd56b22122525e012fcb12fc45e065e02fd1a5552fd56c5,0x25252151521e0515e4fd56d5115525fd56e112fd56f55ba5e0b5552de151fd57052525e0f4c55f4c23322f4c5b65f3d2b65f1b22f4c53223f4ce12fd43f53f86,0x55ba5f005a565e13fd1a552fd5715fd5725fd57352bafc45f1b2f1b2fd574f1b522fd1a52fd1a222fd575323fd5765f1ba5b25fd483f12f125a2fd1a5bbc55b1,0x2fd577b1fd5785bb2fd5795b32b35c152f1b52f1b525232321161e361512fc21e2fd57a1fd57b1e52fc412fd57c1211fd31b1e0fd57d11fd57e1fd57f1e421e0,0xfd580221229954455f1b146512fd57c5e02c0552fd5815252551fd349152151511455455fd58251155ba5e0b25e01fd34a152de5fd5835fd5845525fd585112f,0xd58655fd349959469b69fd3494b649944994bf929fd3499fd34994a5f005ba464656fd4ed44554bfc052fd5875fd5885fd58954664a46464a4bb26b1f6c4626b,0xbc5466b3466fd58a44646442c046246646fd58b4264264242bf2bf21dedec511fac11fd58c1fd58df62f6212122fd58ed6fd58f1fd5901fd5911fac1b11b11fa,0xc1aa1fd5685fd56c1fd57d5fd5815b9b91fd5925fd5931fd5945fd5951e121fac15d612fac1fac1fac115151a5b95b9a1fd596515fd5975d622fd59852fd5992,0xfd59a5252b1b1facb1b1fd59bfd59cfd59df62b1fd59eb1fd59fd6fd5a0d6b1fd5a1b1fd5a2facb9b9b1facb1facb1ad6b1d6facafacb1facb1f5db9fc7b9ab9,0xd6afd5a3fd5a4b9fd5a5b9fd5a6ad6e0fd5a7afd5a8fd5a9fd5aafd5abad6ad611b31e0f4c1e0fd5ac11f04121212fd5ad1e251001e12120011fd34c1e0fd592,0x11fd5aefd5af110fd5b01e00021e0fd5b122120fd34d0fd34db6c70b60fd5b2fd34dfd5b30fd5b4f04062fd5b50c1262fd5b6f8c0bb1b10b11bb0fd5b0f1c0e1,0x20fd34d0bdcb02fd34d01010e2101010101fd34c01fd5b70e22e21120fd5b82021cb12cb02bd001fd08e0fd34e5c85e0fd5695fd57e5e1dede55defd59351fd5,0xaefd5af18b35e0f1c5fd34efd34e1515e31fd5b9fd5ba1515ba5155b55fd5bb255fd5bc5e5bb5de1515fd5bd11fd34e55c8fd34ec8fd34ec85c8f2c5dee1c888,0xc8c8fd34e5b65b3c8b6fd4415fd4ef5e2dede5defd5be5b3fd5bfb358b35b35bab3ba5b25a5b2b35f2cf2c5dee1b388b3b365b356b3fd5c05def2c5dede58b35,0x8f2c5a5b25a5b5de88dedebbdec55de5bbdedeb3fd5c18b3b311cb1e3cb112fd5c2112fd5c312fd5c41e251e42121211fd34f1e0fd5941e08b31fd5c5fd5c61e,0x221e0fd1bc22121b31b61b61fd3501b3f37162b3fd5c7fd5c81b32b36fd5c92b3f041bb1b11b11bb8b3de1e121fd3501cc121e2c81811cd12121cc1fd34f11fd,0x5ca11b381cfcf2e2112282b321f0412f04cc2cc2fd08f181fd351005e0fd56a5fd57f50055de5f1cf1c55f1cfd595510fd5b051fd5c5fd5c65fd35151fd35115,0x515a5155b5551fd5cbfd5cc155fd5cd5fd5ce25e81fd5cf15bbde110e1fd3510fd35105fd3510fd351fd35100fd3510b60fd3510b6f1c0f1c0e2fd4420fd4f,0x50500a0b20ba0b2f1cf1c0f1cfd5d000fd5d100fd5d205f10f10506fd5d3fd5d4fd5d560c1f1ce10fd5d6fd5d700a5b55a0b25f1cf105f1cf1c0f10f1050f1,0xbbf1cfd5d8f1cfd3230f1ce0bbc50fd5b0cb0f1cf1c01b1d6d61d61a1c5dec51e2dede121212fd5d9d6fd58f1d65d61fd5da1fd5db1fd3531b61b61fd3531a,0xa1f925fd5711fd4b95fd5875b2b21fd5b75fd5be1fd5ca5fd5d01e121fd35315d612fd3531fd3531fd353115151a5b25b2a1fd5dc515b55d622fd5dd52fd5de2,0xfd5df5252100110cb11ba11b310a1e0fd5721fd5880011f0d1e0fd5a3101b3fd5bf110fd5d11e0f4c11fd5e01e9fd5e112112fd5ad115ba1e251b51b510b5b50,0xbd11f601e0fd5dc11b511b5b5cbfd5e2fd5e3fd5e41f601fd3541e0fd35411bacbba1b31a1fd56d1fd582b5b5f0f1f601f601fd596f60fd5a411fd5b9fd5bab3,0x1b3fd5cbfd5cc11fd3541fd5e51fd3541fd3541bdcb1cbfd3541e2fd354fd3541fd354fd35411fd5e61fd5e71acbfd5e81bdcba1e1b5e0bdcbe0fd5e9bdbb11b,0xbfd5eafd5ebfd5ecfd5edfd5eefd5efbd1cb1bbf60bdcbbdcbbb1bb1e0b301ba11a01cb1e3f601fd5f012102fd5c4105ba1e251001e1fd5731fd5890011f2f1e,0xfd5a51018b3110fd5d21e200cc1e2b5f04fd5f1fd5f2fd5f31f045f2cb5fd355fd3555c45fd355fd56b5fd58055b2b2f3afcf5fcffcffd597fcffd5a65fd5b1,0x5b3fd1bccf55c45c45b55b55a5e0a5b5b55f3ab5e0f60fd355c4fd355c45f10c4f10fd3555f3ac4fcff3afd355c4fd355c45f10e0fd5f45f3afcffd1cbf3afd5,0xf5fd5f6fd5f7fd5f85fcff105f3afcf5f105f10f3afcff3afcf22b5f81f122f762b22fd1a72fd3566e022fd56efd5742f762fd5852fd3572fd3572fd598fd357,0xfd5a722fd5bb2fd5cd2fd356fd1a72fd356fd3562cafd5f9b22b2fd5fafd5fb2baba2e2fd5fc2fd5fdfd356cacafd1a72fd356fd1a7fd356fd3562bf22bffd35,0x6fd1a7fd356fd1a72cafd4f12bffd35722fd5ddbffd5e2fd5e9cafd5f1cafd5f42e2fd5fefd5ff2fd600fd601bf2bf2299fd3584414652fd60212fd603546422,0xfd57522460022c02e0fd5a820b32021fd35812fd3586215154004bf2fd5eafd5f5225225221fd34a122de2d322fd3592e0fd6042e1fd35ab6b6fd35a336336b8,0xb8fd2c03f13fd2c0fd599fd2c0fd5a93fd5b888fd5d61fd605fd60653b313b35fd607fd608d1fd35afd35a1fd35a13b8b83fd2c0fd5defd5e3fd5ebfd5ecfd5f,0x2fd5f61fd609fd60a515fd60bb5d1d1fd5fed1fd5ff2fd6042fd60cd3fd60cd1d15d1ba252fd60dfd60ebb1bb12241625fd60f45621fd610211fd35b125b5521,0xfd61122522521122d1299fd35b4e02242e1f192e0fd5aa2282fd5d7624264bf2fd5edfd5f72e1fd6002e0fd1d22210c15fd612fd6131fd614fd61550c1fd35c0,0xfd35caa6fd56f3fd5763fd5866fd58b00fd2d13f05fd2d1fd59afd2d1fd5ab30b3b30fd35cfd35c1f4c1fd616fd35cfd6171551fd60cd15fd6182fd6192d35b,0xabb11bb22fd35cfd35cd3fd35ca00afd2d1fd5dffd5e4fd5eefd5effd5f3fd5f8d3ad3fd601a2fd60c2fd1d2d3d32fd35db02b0fd35db0f00f002b1fd0a42b12,0xfd30d2f8efd30d22fd61a2fd61b22b0fd61c2fd61db0e22b0fd35d22fd35db0b6b0fd16d2b6c622b0fd35db0fd35db02f7fb0fd4f2fd4f322f07b0b2b0c52b2c,0x622b0fd61efd61fb0fd620b0fd6212b1b12e2fd6222fd6232fd624ad62fd6252fd626fd627fd6282a2fd629b0fd62a2fd62bb0fd62cc62c621b1b11b11b61b61,0xb11b1fd35efd35e2b1fd3111a2fd62d1b12a1b1b1fd62e1b1b1fd62f1b11e0b11b1f581b12b12b1f8e12fd6301b121b1fd6311b1b11e12b11b1b11c6121b11b1,0x11fd1e112121c61fd632fd1e11fd1e1fd6332e2fd6342fd635c62c622b02b0b0c0c02fd311fd30d2b12fd30d2b1f8e22fd6362fd63722b02b0e22fd35fb0b6b0,0xfd35f2b62b0fd35f2ce22b0fd35fb0fd35fb02c5b0b2b0f072b22fd444b0f8ef8e2ce22b0fd638fd639b0fd63ab0fd63b2b1b12a2fd63c2fd63d2a2fd63efd63,0xffd6402fd641fd642fd6432e2fd6442fd645ce2ce22fadb0f012f01b0fadb0f0ff0f2fd1ec2fd61a2fd6302fd636ab1a2b1d6fd5a0ae22fd646b0fd6472fd648,0xb0fd649b0e12b0fad2a22ab0fad2b62fadb0b6fadb0fadb02b0fd4f42ad622fd5d9ab0d62b22c5aafd64afd64bb0fd64cb0fd64da2fd64e2ad62fd64f2fd6252,0xfd63d2fd6502fd6512fd6522b1b1a2a2c6fd6532fd654c6fd6552fd656fadf01f0af01fadf01fadf01af01d6afadf01fadf01fadf01fadf01fd445f0afc8f0aa,0xd6f0ad6fd58fad6d6f0af0fc5afd657fd658f0afd659f0afd65aad6fd65bd6ad6fd65cfd65dfd65efd65ffd660fd661fd662fd663d6d6fd5a0ad6ad6fd664fd6,0x65fd666fd6671aa1b11b1b6f221b61b1b1fd6681b1fd361fd3611b12fd6691b12f8e2b1d61b1b1fd66a1b1b1fd66b1b11b11b11b11dede1b12fd61b1b12fd637,0x1a2b1d6fd5a0ab1a1b1b1fd66c1b1b1fd66d1e121b11ab112b11b11b111b912121a1fd66eb91b9fd66fad622fd670a2fd6712fd672a2a21b1b10b10b1b6f220b,0x60b1b1fd6730b1f2ff2f0b12fd6740b12f8e0a2fd6750b12a0b1fae1b1001b11b1f0d121212fd6461b12b1b1fd1f71b10b10e120b10c6020e2101010100f470e,0xfd6762e10fd6772002c60b0e2f05f05b1b0fd61cb1fd631b0b1b0fd647b1fd66cb0b1b1fd1f7b7b1b0fd678b0faefd678b0e1fd364b0fd364b0fd1b3b0fd364,0xb0fd364b0b7b0b0fd364b0b6b0fd364b0b6fd446b0fc9b0fd1b3b0fd5dab0fd679fd67afd67bfd67cb0b7fd67db0fd67eb0f07fd365f07b0b2b0c5b0b2fd67eb,0x5fd1b3fd67ffd680fd1b3fd681b7b7fd682fd683fd684b0fd62ab0fd641fd685fd686fd1b3b7b7fd687fd1b3ab0fd654b0afd688fd689b7b1b11b1b11b11b61b,0x61b11b1f47f471b12fd68a1b12f8e1a2fd68b1b12ab7b1fd3641e2b1f2f12fd61d1b1212fd6481b121b1b7b1e0fd68c1e121b11c6121b11b711fd36612121c61,0xfd68db71cfcf2e2b72fd68ec62b72b0fd36700b0fd367b0f42f42b1b0b1b0b1b0fd649b1fd66db0b0fd364fd6780b1b0fd678b1b1fd68c0e1fd3670fd3670fce,0xfd36700fd3670b60fd3670b60e1fb80fd4f70fce0fd5db00c5f42c50b20f070b2faeb50fd68ffd690fd69100fd6920faefcefd693fd694fce0fd63efd695fd6,0x96fd697fd6980fd62c0fd699fd69a00afd69bfd69cfcea0fd6560fd69dfce00b1b110010b11f071b10c51f0df0d1fd61e1fd6381fd64afd6571fd5a3d90fd679,0xfd67a10fd68f0f220b6f22f220f22fd69efd69f0b60f220b60b50b6f220f220d90f2200f2200f2200fd6a0b50fd428fd6a1fd6a20fd4c3fd6a3fd6a40afd6a5f,0xd6a60fd5b7d9a0b2b21fd4480b51fd4f80b51d90b51fd5dc0d90b2b50fd6a00b2b5b5d9fd6a7fd6a8d90fd6a9fd6aafd6ab0fd6ac0fd6add90f22b6b6f22f47f,0x47f07fd68df0dc5fd1dafd61ffd632fd639d9fd64bfd658fd66efd5a4d9f47fd67bfd67cfd68dfd690fd691f22b6f22f22fd6aeb6f22b6f22b6d9b6f22b6f22f,0x22b6f22f22b6fd6affd6b0fd6b1fd6b2d9fd6b3fd6b4d9b5e0d9fd6b5fd6b6d9fd6b7fd6b8fd6b9fd6bafd6bbfd6bcd9fd6bdd9fd6be1b10f071c50b10fd3680,0xb60b60fd3680fd6a0b5f221f6e0fd6bf1fd4d80fd6c01a0fd6c11fd5ca0a0b2b210011f2fb51fd6201fd63a1fd64cfd6591fd5a5fd1b60b7fd67d10fd6920e1f,0xd3680fd3680fd1b60fd36800fd36800fd3680101010100fd6a00b20cfcffd1b6fd6c2fd6c3fd1b60b7fd6c4b70fd6c50b7b70b5fd365b5fd369c4c4fd369fd1e,0x2fd621fd633fd63bf1dfd64dfd65afd66ffd5a6f1dfd676fd67ecffaecfc4cfc4cfb5cfb5cfb5cfb5e0f22fd369c4fd369c4f1dc4fd369c4fd369c4fd369c4f1,0xdfd6c6fd6c7f1dfd6c8fd6c9fd6cafd6cbf1dfd6ccf1dfd6cd2f402f5af07f07f622e1a2fd64ed6fd65b2d6ad62b12fd6252b12fd6ce2fd67f2fd693f5af40db,0xf402f5af40f5af5a2ad622f5aacef5a2b62fd16dceb6f5af40f5af402dbfd4f92a22acefd6cf2b22fd4b9ceb2fd6a7fd6b5dbfd6c2dbfd6c6ad6a2fd6d0ae22f,0xd6d1fd6d22fd6d3fd6d42d6fd6d0a2a2cefd6d52fd6d6cefd6d72fd6d82b12fd6d92b12fd63d2fd1c22fd36bc0e02e1ad62d62fd670d6fd5a7a2fd6802fd6942,0xfd36bfd1c2b62b6fd36bfd36b2f92cab22b2fd6dafd6dbae02fd6d0d62fd6dcfd6ddfd6de2fd6dffd6e0fd6e1fd36bcacafd1c22fd36bfd1c2fd36bfd36b2a22,0xafd36bfd1c2fd36bfd1c22cafd4fa2ad622fd5ddafd6a8fd6b6cafd6c3cafd6c7aa2fd6d0ad6a2fd6e2fd6e32fd6e4fd6e5a2a2200fd36cc0e00b12fd6e6fd6e,0x7fd6e82b1fd6e9f8e0fd63e2e3fd6602fd5a820fd68120e3fd36c0b60fd36c0b62fd36c0fd36cfd36c0ce020e3fd4280b20fd6ea0b220fd4fb0ce0200fd6b70e,0xfd6c82fd6ebfd36d0a2fd6ec0fd6dc2a0fd6edf8f2fd0bb2e0fd0bbfd6eefd6effd6f02fd6eb0fd6ed02ce0fd36fb6b6fd36ff13e0fd1e3fd622fd634fd644f,0x2fd651fd661fd671fd5a9f02fd677b7b7fd699fd6f1b1b7fd62ab7b1fd6f2fd6f3fd36fb6b8b6fd36fb6fd36fb6f02b6fd36fb6fd36fb6b7b6fd36ffd36fb6b,0x6b7fd16db6b6f65b8fd4fcb8f02b8fd5deb8fd6a9fd6aafd6b8fd6b9b8b7fd6c4b8fd6c9fd6f4fd6f5fd6f6fd6f7b8b2b7fd4d8b8b2fd6f8b5f02fd6d1fd6d2f,0xd6e2fd6e3f02fd6eefd6effd6f0b7fd6f9fd6fafd6fbfd6faf8ffd6fbf02b7b7fd6fcf02ab7fd6d6b7afd6fdfd6feb7fd36dfd6f92b12fd6ff2fd6412b12fd37,0xfd1efb62b6fd370fd3702f6eb2fd700b2b52b2fd701fd702fd703fd7042fd6ebfd36c2a2fd7052fd6df2ab7fd6f9fd36f2fd1ef2fd370f19e02e3fd6622fd5a,0xa22b72fd69afd370b2b2fd1ef2fd1effd3702ce22cefd370b7b7fd1ef2b2fd4fd2ce22cefd6abfd6bab2b7b2fd6ca22fd6d32fd6e422fd6ebb7fd6f9f0be0ce2,0xce20b1fd706fd707fd708b10fd62cfd37100fd371f05e0fd0adfd623fd635fd645afd652fd663fd672fd5aba0fd682fd68e00fd16d0fd371b6f220b60fd709fd,0x371fd70a0fd4c30b20b20fd70bfd6fafd6fbfd36f0afd70cfd70d0fd6d8aa0fd6edfd36c0e1fd371fd3710fd371fd3710a0fd3710e2f540fd4fe0a0fd5df00fd,0x6acfd6bbfd6bc00fd6c50fd6cbaafd6d4fd6e5aa0fd6edfd6fafd6fbf0be00fd70ea02f212fd372f00e02e1a2d62d6a2b72fd69d2b12fd6542b12fd70ffd372f,0x21cdf212f21fd3722a22afd372b7b7f21fd372fd3722b62fd372f21b62cdfd4ff2a22afd6adfd6bdb7b7cdfd6ccfd710fd711fd712fd7132b22fd5cacdb2fd71,0x4b5a22a2b72fd70e2fd715fd716fd7172fd6d62fd6df2fd718fd719fd71aaad6aa2fd71b2d6fd71bae00b12fd71c2b10fd656200fd373f33e02e1a2d62d6a0fd,0x687200fd3730b60b60fd3730fd5b70b20b20fd71d0fd6dc2fd71e0fd6d82fd71f2fd71bd60aa0e120fd3730ad602fd3730e220fd5000a0200fd6be0e0fd6cda2,0x2a0fd6fc200a2fd71baad6]) c l7 n7
 have l8_2:=lSF2 rd8_2 1364 rx7 (dH rP 5291 38 [0xd2d2c70fd72000f2d0fd7210fd7220f060fd723010100f0e00f2d00fd724fd7250fd726fd727fd7280fd729fd72afd72b0f06fd72cfd72d0fd72ef06f060f17,0x1f510f511f170f0ef0e101010fd53a1fd5e501f510f511fd69ef51fd6ae00f0efd72f0fd7240f0ef06fd730fd731f06f1711f170fd732fd733fd7340fd735f17,0x1fd7361f17f510fd737f06001f170fd738f0ef0ef2dfd739fd73afd73bfd73cf06fd73dfd73ef06f17f51f51f17f0ed2f2df2df70f0efd501f0ef06f0efd5e0f,0xef17f51f0ef51fd69ff17f51f0efd725f0ef06fd73ffd740f06f17f51f51f17fd741fd742fd743fd744f17f51fd745f06f17f51f06fd746f06fd747f17f51f1,0x7f510e1101010101010e0b20e0f0900fd7250e5fd7480fd7490fd74a0cc010100cf1010101001fd375001fd6a00e0b300cfb301fd3750b30e0fd3760f09f0dc5,0x101010fd74b1b3010fd3751b300b3b300fd3760fd7240fd3760fd376080fd376010100fd37600b300fd74c0fd74d0fd74e0801010cfcf8fd74ffd7508c811c80,0x8b380fd75181fd7521c8fd37508800180e1d200fd7530090fa800fd72690e5c100fd7540f3800fd756fd75700bdcb001fd377001f0d00f6f0e0fd758fd759004,0x6420401010e010e01fd6af0e1fd75a01c9f52f32f52e0fd727fd728f32f52e00f520f52f52fd74cfd7480fd758fd75903c1fd75bf38fd75b63fd75cfd75d33f3,0xbf3b3b8b81e0010fd53bfd5e6f3bf3bfd6a1f3bfd6b0b8fd75efd74cb800fd75ffd760110fd761fd7620fd763bdfd764fd765bdbb11bb0fd761d2d2b3b80b2fd,0x767f3bf52b8b8f32f5233f32f52f523b63f3df32b63f32f5233f32f3b3f52f32f52f32fd44cfd44d33fd4bdb8fd768f133f003b3b863b8fd5e133f3bb8f3bfd6,0xa23f3bb8fd748b83c1c133fd7693fd76a3e0f3b3f3b3fd76bfd76c3c13c13a3fd76d3fd76e3a3bb3b13b13bbfd490b53d2c163b233fd76f33f3b3fd7703fd771,0x3f3b3f3b0e0d20e0fd77200600fd7730f3b0fd7750bd010100fd4e10e0fd31c00fd7290e83c10fd776fd7770fd7780301010e010e01fd6b10e1fd77901c9f380,0xf38fd75bf3bf3b100100bdfd77afd77bbdbb11bb0fd77cd2d2b3fd77d0b5f389f38e0fd72afd72b9f38e1fd74dfd749046fd75b0fd776fd7774224bf22bfb2b,0x211fd53cfd5e7fd378fd378fd6a3fd378fd6b2b2fd77efd74db2fd77ffd780110fd77cfd7810fd782fd783fd378469b64b69f38466f00466f194664a46464a4b,0xb2b1462bb46e0d246e0b5b5f389b2949944994bf929f389f38946e0fd50244224bfc022fd6a4b2f38b2fd749b244646442c046246e0466fd7844264264242bf2,0xbf2f59f41f59e0fd72cfd72df41f59e00f590f59f59fd74efd74a2fd75cfd77820bdcb02fd5b6bde0abf22bfcdcd1cb1cbfd5e810cbf0f1fd785b30f8cf8cfd6,0xa5f8cfd6b3cdfd786fd74ecdfd787cbfd788fd764fd77bfd789fd78afd78b00cb1fd78c1f8c00bb11bb0b3bd0f59f41cdf412f41f592bd22bdf59f592b62f59f,0x41b6bf22bff59f41f59f412cdfd5032bdcb22fd5adbdcbf372b22b3bdabff8c22fd6a6bff8ccdfd74acd22fd78d22cb262fd76d262fd78e2e2fd78f2fd7902cb,0xfd5b622cbf8cfd7912f8c2f8cbdcb2bd2fd7922bb2b12b12bbcbb52f00bda2b2bf2bf20e0d20e0fd79300a00fd7940fd7950fd7960f8c010100fd5d10e0fd34d,0xfd72e0e7fd75d02002fd5b60bdcb01010e010e01fd6b40e1fd79701c900fd3790fd72f0fd3790fd379080fd3790c80c800fd37900b300fd37900b300fd75e0,0xfd77e0fd786080c90c80b2b20fd37ab3fd37a8fd798fd7998c8fd1fafd1fac80880b300b38fd1fafd79a8c8fd1fa088080b308fd79b0880c8b30b30c8fd1fab3,0xfd79c0b3b3fd37b9fd37bf5afd37bfd730fd73f9fd37be1cbfd37bfd37b0fd37b0fd37bfd37bfd74ff044fd75f3fd7693fd77f464fd7872fd78d2cb46046fd76,0x42fd76d02c1fd79d463223dbdbcbcb1010fd37cfd37cfd6a7fd37cfd6b5dbfd798fd74fdbcbbdfd79ebde0fd79ffd7a0fd7a1fd7a2fd7a3cbfd79ecbcbbb11bb,0xb3b30fd37d00fd37d4063fd7a4fd7a54fd77b630fd7a61001bdbdfd79ecbbb11bb0fd7a7b3fd7a8b3fd7a90fd7aafd37d9fd37dfd30cfd37dfd731fd7409fd3,0x7de3fd750f044fd7603fd76a3fd7804642243223cacacbcbfd5e2cbfd5e9fd37efd37efd6a8fd37efd6b6cafd799fd750cabdfd79ecbbdfd7abfd7acfd7adfd7,0xaefd7afcbfd37efd7b0cbcb090f4e00fd74190ea4600b500c104640fd76bfd76c00464204020bf0e2b500fd75400fd5ea0e0c9fd6b70e2b30fd7b10bd001fd37,0x700bbf0d00f63fd1c5fd1c5fd7b30e0fd7b4c9d2b6d2e0fd732fd742b6d2e0b6d2b6d20d208863363fd78ffd5b833f4dfd1773b8b8fd7b5b3fd7b6fd53efd5eb,0xf4df4dfd6a9f4dfd6b8b88b38b3b81010fd7a0fd7acfd7b30b3fd7b70fd7b800fd7b9f4dd4b3d4fd7babdb3bdfd7bbf25b3f25f4dbb1bb1b3b3d2b6d2d2fd733,0xb6d2d2b6b8d2b6d2b6d2b6d4b6d2b6f25b6d2b6d2d2b6d2d2b6b3e0fd75a6fd761fd779fd77c6d4fd78afd797d4f25f4df4df25fd7bcfd7bdfd7befd44eb8fd5,0x4b8d4b8fd53ffd5e3fd5ecb8f25f4db8f4df4dfd6aaf4dfd6b9b8fd7bfb8b2b3b8b2d4fd79ffd7a1fd7abfd7add4f25f4df4df25fd7b7f63fd7b8d4f4dfd7c0,0xd4f25f4dd4b3d4fd7c1f25b3f25f4db300fd37fb3fd7c2fd7c3100100bdfd7c4b3bdbb11bbb3d2d2fd37f9fd37ffd30efd37ffd734fd7439fd37fe0b3884c1f0,0xb44224bf22bfb2b2fd540fd5edfd380fd380fd6abfd380fd6bab288b2fd7a2fd7ae0b3fd0fa0fd7c5fd3800e0d20e0fd7c600c100b500b20060e0b50e0fd7730,0xd20fd7c70bd010bb0e2f0900fd7440ea3c1006fd7840fd7900a0c9030e0fd5ee0e0c9fd6bb0e1fd7510bdbd0fd7b70fd7b8fd0fa0fd7c8c90fd7c9bd00c9f290,0xfd2620fd26200fd7cafd262fd7cb00fd529b5b50b20600fd7ccb20b20fd7cdfd7b7fd7b8d20fd7ce0bd0c90f2900fd2620fd73500fd26200fd2620fd262fd26,0x20fd262fd2620bd0fd2620f290c900fd751f0906fd762fd7630fd781fd78260fd78b0bd0c90f29fd44f0fd5050bd0fd541fd5e4fd5ef0f29f630f63f63fd6acf,0x63fd6bc0bdbdfd7a3fd7afbdbdf29f63f63f29bdf63fd7d0bdf29f631f311dcf31f311f31fd736fd7451dc1f3111f311f311f311bdf311f31f311e2f31f311f3,0x1f3111fd752f0416fd767fd76f1fc5fd78361acbfd78ccbfd7911cbbdcbaba1b41b11b11b4b9e01b91b91b9cb1cbbd1fd7d11fd7d21fd5a3fd7d3fd5a41b9b9f,0xd79a1fd752b9b9bdcbe0fd7b0bdfd7d411fd7d5fd7b4fd7b9fd7c0fd7c5fd7c8fd7d0f0de0bdcbbdcbfd7d61fd7d71fd381c7fd381c7fd381fd737fd746c7fd3,0x81e0b3fd3810b30882fd770fd4c52a22ab422b4cdcdfd7d8b3f10cbcbfd382fd382fd6adfd382fd6bdcd88cd108b318b30b3fd7c9fd7d9b3fd7dab3b3fd7dbb3,0xfd7dccbcbbd0bd0e0bb1bb1bdbd0e3cb00ba00b200a0e0b50e0fd7940fd7dd0fd7de0b3010bb0e2f4400fd7470e7fd77102002fd79200aba020b40e0cb0e0c9f,0xd6be0e1fd7ba0cbc900bd0fd383fd383f2cfd383fd3830fd3830fd3839db9db0db0dbe0fd798dbe1f2c5fd7df5e0884343cafd7dff2cf2c4242b0fd212fd212b,0x8804db620b24062dbfd7e03dbf07232dbfd7e1f04dbfd38400fd384ca00ca55fd7dfdbb0fd214fd104b008804ca630b24063cafd7e2fd384e09ca9cae2fd79,0x9cae15fd7dff2c5884343f2cfd214fd7e3f2cf2c4ca6242cafd7e43cac0232cafd7e5f04ca0e69090ea80fd7e60500fd216fd38500b0f050e1fd7e788b30e040,0x4fd7e8fd7e9fd2164042bf0c00020fd7ea0e2c40e0fd7eb0e280fd7ec050f050b00e1fd7ed0eb8800b306003fd7eef05a00fd7ef30f0500f050fd7f000f09c49,0xb29469b69fd3864b64699fd38644994bf929fd3869b394c56b26ba4646b26464224bfc022b5b2b5b2b3b24664a46464a4bb2b1462bb466b3466f05464e064242,0x46b34664264264242bf2bf23f3dc4b63b6f23fab3bab2b23b2b5c53b2b23a3fd7f13fd7e03a3bb3b13b13bb3f05b3b33b3fd7e86c4b2b2c4f23fd38733fd387c,0x43c4fd38733c4fd1dd3fd387c4b3c4b53b23b2b23b2b533b5b2b5b53b5b5b2b3b5b23fd2753e0fd2753e1fd7e83b3e03e0fd7f233fd1dd3b33fd7f33b33fd1dd,0xf0355f03fd388f03fd388f035f2cf03f2cfd3885fd388f03fd388f03fd388f038f03f03fd3885dc5b9f03dcb95b95e2b9b95b9b95b9b9fd79a8b95b95b9b95f2,0xce0fd7e35fd7f4fd7f5fd104fd7f6fd7e988fd7eeb965b956b9fd7f2f05f0af0558585a5b95a5f2cfd7f788fd7f8b9b4b9fd7f95b95b4b9b1b9fd7fa8f04b90e,0x680808080b00e1f040eb200fd7f3880050a002b40f330020fd7fb002fd3895b62b65fd3895de5b25b25a265fd7fc2fd7e0565b2b22fd201bbc55b12fd7fdb1fd,0x7fa5bb2ba5de2b35ac455c42c4fd38925f2c22fd3895bf22c4fd38988c425b55e0b255b2bfb552b55b5fd79b585b55f2c22fd7e452e282fd7ef52f2c52f2c52b,0x35b32bf282b1e2b5b2b2f05c5b1fd7feb1fd7ffb1fd800fd801b1fd7fafd277b1b3b1f05c4b2b2b1fd38ab1fd38ab1fd277b1fd38ab1fd38ab1b3b1b5b2b5b2b,0x5b2b5b2b5fd79cb2b3b2b5fd277fd7e1fd7e5fd277fd7eab3b3fd7f0fd277b3b3fd7fb0e4b3b303b30e0630b3030b30ef501088b30b300cc0fd8020df010e1b2,0xe0f09fd803fd38b0e1f23fd30f03fd30f00fd30f0b60f3d0b630fd30f030f230e2fd450fd45103fd4d300f8b0f000c10630fd5f003fd38b0fd38bfd6bf0e23b,0x3b33fd1c03e0fd1c03e103b3e003a0fd8043fd8050a3bb0b13b10bb060b20b30f0533fd80633fd38b0b3300b3300990e2fd30f04600b3b34024bf020ef6010fd,0x8070cc001fd38c00dff2f0e0b30e0f0988b30b300fd808fd38d0909469b69fd38e4b64699fd38e44994bf9290909460f000f4e464606fd50644024bfc002fd6c,0xe24664a46464a4bb26b1f6c4626bbc54606b3b54606f05464e064242466b34606426426424002bf0e4fd74b20800ccb302b30e0a8020ef5080088010880080,0x10e620fd38f0ccf0402fd38f00fd38f0b60fd38f0b6bf020e220fd5070ccf0402fd5c400f040b20cb0abffd39002fd6c100fd74b0e0fd37a2e260fd804062fd8,0x92e108202b3b322f0422f0402b3ccb302bb0b12b10bb0a0b20b30ba0280fd39199fd391fd74fcb4334422414602fd80412b30463223dbdbfd391fd391f04fd3,0x91fd3910fd3910fd391fd3911010fd392fd6c2fd74fdbdbfd253f04ccfd80acce0fd80b8fd80c8fd80df04fd80af04f04df11df088014603fd80e13b3046fd39,0x399fd393fd750cb433442243223cacafd39300fd3931001ccccfd80af04df11df0fd80f8b38fd8100fd811fd393e1f04fd5f1fd394fd6c3fd750cacafd254ccf,0xd80af04ccfd8128fd8138fd814f04fd394fd815f04f040990e2fd7ed40b344024bf020ef4080fd8160cc001fd38c00dff2f00f0988b30e0fd817fd3958c88c8b,0x3b3d286b3b38b3b368e2c88c8868b288b3b3b5fd396b8b8c8fd396c8fd396c88c8fd3968c8e2fd39688b3c8f67b8fd508b88b8fd5f28c8fd397b8fd397fd6c4b,0x8b3b38b28b8b2b38fd80bfd80cfd812fd8138c8fd397fd397c8b3f09b38fd397fd8188c8fd3978e1c888c800fd7e70e36030a0b3030b30e3f090e0fd8190e280,0xfd81a0cc010df0e9fd7510e0cccc0b30b3b30fd81bfd3980b3cc00b3df00fd81cfd81d0e2fd751f63b360b306cc0b30df0b300f090f0900fd81ef09fd81f00b2,0xcf0b3e00fd8200cc0fd3980df0e1f09f090f09f090cc0f090df0f090f710fd5090cc0fd5f30dffd3980fd398fd6c50ccccfd80dfd814ccccdffd398fd398dfc,0xcfd398fd821ccdffd3981fd3991dc1dc1fd3991fd752f3116fd803fd8061fc6fd80861a8f041f04cca1b41b11b11b48b9b91e1fd3991fd3991ccf041f04fd399,0x1e2fd399fd39918fd39911b91b91b91cc1fd82211fd5a511fd7528b9f55e0ccf04e0fd815ccfd82311fd824fd8178fd8188fd81bfd821f04f04f2fcc8cc8fd82,0x518100f2c0e32080a0208020e98080801080e9808800cc0c4b2b2c4f23fd39a33fd39ac4f23fab3b63f3dc4b63c4fd39a33c4fd1df3fd39ac4fd39ac4b53b23b,0x2b2b5c53b23bab2b23b2b533b5b2b5b53b5b5b2b5b5b23b2b233fd8263fd8273e2fd828fd8293c13c13a3fd82a3fd82b3a3bb3b13b13bbfd4e3f3e3d2c163c13,0x3fd82c33fd1df3fd82d3fd82e3fd1df3fd1df469b69fd39b4b6c49b294699fd39b44994bf929fd39b9fd39b94c56b2466ba4664a46464a4bb2b1462bb466d246,0x6f8d46b26464224bfc022b5b2b5b2b5b2446464424246646fd82f4264264242bf2bf2c455c42c4fd39c25f1022fd39c55fd39c2b62fd39c5b6bf22c4fd39cc4f,0xd39cc425b55e0b255b25a5b25de5b2bfb552b55b55b555f1022fd8305562fd82a265fd8312e2fd8322fd8335b2b252f1052fd2075f10252fd8345bb2fd835b1f,0xd8365b12fd207bbc55f1c2f005a2cbbf2bf2c4b2b2b1fd39db1fd39db1fd288b1fd39db1e2fd39db1fd39db1b5b2b5b2b5b2b5b2f42c5b2b1b5b2b5b2b5b2fd2,0x88fd837fd838fd288fd839b1b1fd83afd83bfd83cfd83dfd83efd288b1fd836b1fd83ffd840fd288fd841fd288fd842fd323b1f42b1db99fd39edbdb4db3fd82,0x63db464224046db2fd82a02b2db463db2fd8372db3f07dbcbfd39edbfd39efd39ef10fd39efd39e0fd39e0dbf10db0db0dbe0fd39ffd6c6dbe0fd253f105fd84,0x35e0fd844fd845cafd843f10f10b0fd39ffd39fb00b3b304063cafd8464ca630b2fd3a000fd3a0ca00ca55fd843dbb0fd293fd10cb00b3b30ca99fd3a0caca4c,0xa3fd8273ca464ca2fd8302ca463ca2fd8382ca3c0cacbfd3a0cafd3a0fd3a0cae0f10fd5f4cae0fd293fd6c7cae0fd2545fd843f105fd847fd848f10fd293fd8,0x49fd293fd2930990e14600f3e00b204640fd828fd82900464204002fd83b00bfc00ecb200fd84a00fd5f50e0c9fd6c80e2b20fd84b0500c9fd3a100b0f4200fd,0x1ccfd1ccfd84c0e0fd84dc9b8b6b6fd3a28863363fd832b833b8fd3a3fd83cb8b83f13b8d2d2b8b3fd7c3fd3a2b8fd3a20b30b8fd5f6b8e0fd3a3fd6c9b88b88,0xb80cf0fd844fd847fd84c0b30e0fd84efd3a35b35fd84fb0b3b0fd3a3b2b3b3b2fd7b6b300fd3a4cf00b2005fd850b35b0fd3a1fd10cb0b3b8b299fd3a4884c1,0xb244224b2b22fd83d2b2bff19b2b3fd3a4b2f72f72b2fd5f7b2e0fd3a5fd6cab28b28fd845fd8480b3f640fd851fd3a500b200f8d00c10060e0c40e0fd8520e0,0xb20e0fd8530b80fd854050c90b00e73c1006fd82f0fd8330a00c9fd83e003f0500f630e2fd5f80e0c9fd6cb0e1f39f3900f640fd855c95b9f03dc5dcf03fd3a6,0x5b9b956b9fd82c5b9b965a5f105b95a5b4b9b9b1fd8365b9e0b4fd856b9b9f31f03fd3a655b9f03fd3a6f03fd3a6f035f10f03f10fd3a65fd3a6f03fd3a6f03f,0xd3a6f03fd3a6f03b95b95e0b95f105b9b95b9e0fd857fd5a65b9b95b9f55e05f10e0fd8495fd858fd859fd10cfd85afd84dfd84efd851fd855f42f0af425f105,0xf10fd85bfd85cfd85dfd85ecdc7c7fd3a7882fd82dcd2a22ab4cd2fd8412cdb4f00cdb3cdb3cbfd3a7cdfd3a70b30cdf10cde0fd294fd6cccd8cd8cd08b2cf8c,0xf0fd85fb3fd860b3b3fd861b3fd862f10fd2945050e0b0b3b0fd2945500b200ba00cb00a0e4b20e0fd8630fd8640fd8650cd0c90b00e6fd82e02002fd83400ab,0xa002fd84200b4f330e4f100e0c9fd6cd0e1f10c90050469b69fd3a84b619194699fd3a844699fd3a841919fd3a89fd3a8916ba4c5464a464a4c5464a4bb1b146,0x1bb466b3466fd8664661644661641fd3a911fd6cf11db1db464464414646464164664646fd3a91fd3a9123326020f23929646204644322525e022ba32e2fd461,0x2e1ba2e1026022f072e0fd8672fd8682fd8692]) c l7 n7
 have l8_3:=lSF2 rd8_3 1364 rx7 (dH rP 5455 113 [0x299f234422f1b22fc322b22e2fd86a2fd86b23326121146264632e432e0f762e0112626246949fd3aa4343466466c542424343fd3aa9fd3aa94699fd3aa44994,0x3929fd3aa9fd3aa943344622f7643c022fd6d03fd79efd7dffd80afd843466424243fd86c46342c04624242323263363f23633b6f23939633663363fd6d1fd79,0xffd80bfd86d33db3e1fd86c3e4464863e44362423fd86e3e14663486343623b343a23c1323244fd3abfa7fd3abfa73d1fa7d1fd3ab363363fa7f233fd3ab88fa,0x7f23fd3ab33fd3abfa73d1d1363363fd3ace0fd6d23fd7a0fd7a188fd80cfd844fd86f33fd8703d1fd86c33d133d138383ad133a3fd8713e166fd8723863c136,0xd1ba33a3c1383fd3ac3e186646949fd3ad46464a4e0a466fd359424286d1fd3ad9fd3ad94699fd3ad44994bf929fd3ad98942244224bffd3ae22fd6d3bffd7a2,0x88fd8454664264264242424246242f0bbf282339f5a93f23fd8733db3fd87433d1432fd875234604a32b302c1346322344633f23603060303fd6d4fd7a3fd80d,0x3a3ae143463e54063466009094699fd3af44699fd3af4469b69fd3af4b6c99c69090940644064460b20fd87646c9fd3b00c6fd6d50e2464e0646466ba4664a46,0x46466fd87246064a464a464664664664064bb66b1fd32346e0bbc506c10c6c9023326226f23929622632fd87722db2e332e0d32e3fd86e2e14664862e0c12e14,0x4fd3b1c8fd3b1c8233232233223c888c8c8fab2b62f3dc8b6233232233fd3b222fd6d63b388b3b3fd8782b22b3b3b22e63232c7b3c722d122d132322d1b33232,0x2bb2b12bb2b1866469b64b69fd3b3466b2466fd87946464a464a46464a4bb6b1466bb86b3fd3b39fd3b3949944994c89c69c898946644664c8fd3b4c6c6fd6d7,0xc8b388b34e2646486466466466486486c888c6229f5a92f23fd87a2db2fd87b22d122fd87522b32e144233260206020322a2ae132e640624660c10c1b6c70b60,0xc1fabfab0c10b20b20fd87c2c1d12c1d30bb2b10b12bb0660e12fd3b503fd3b50ad302fd3b503020e22030a0203fd3b602fd6d80e2aa22aa2e103c12f0b0a2d3,0xa2d302a0023060034664063e0ba553e30360fd3b7939634e132ca2fd5f93ca4334346232f81433c0232fd87d3fd87e3fd87f353353633fd880336113e0b24163,0x4663e2113636339fd3b89634e0334346232f76432233fd8813fd8824432fd5fa2fd5fb3fd6da3e2633fd883331fd3b81b61fd3b81b61e16fd3b813fd3b8131ba,0x1e2fd3b81fd3b811661a3f001ba361a3ba1ba3a1bb1b11b11bb1fd7a6fd884b31b3fd885fd8861631661caba1ba31fd3b911fd6db11ca1ca3e2113636331ba13,0xba3ba3ba3131469b64b69fd3ba460b2460fd8874664664bb26b1f6c4626bbc506d309094699fd3ba44994bf929090940644024bfc002fd6dc0e2464e06424246,0xfd888460426426424002bf063636363e64664863e0d363fd3bb9393fd5fc3fd6ddfd7a7fd80ffd88933ca3e143486433d143a3e0fd88a33224242323244fd3bb,0xc8fd3bbc863363c8d133c8c83c888c8c8fd3bb3b63b3c8b663363d1d133fd3bce0fd6de3b3fd7a888b3e0fd88b3b23b3b3b23e5663863363d23a3f0533d133d1,0x38b338d13a3b33a3d1383c83bb3b13bb3b1866469b64b69fd3bd466b2466fd88c466dd4664bb2b1462bb86b3fd3bd9fd3bd949944994bf929c898946644224bf,0xc022fd6dfbfb388b34e224248464264264242bf28260036003ae03e1b33e1406346e03393fd30cfd3be3fd88d93fd5fd3cafd88e33fd6e0fd7a9fd810a33a433,0xd1436343466424233fd88f33223223440e16fd3be03fd3be0a0d300fd3be0b6fd3bec70fd3befd890fd8910b630c90e26030a0d300fd7a60b20fd8920b23fd3b,0xf0fd3bffd6e100fd7aa00fd8110aa33aa0a3d2fd89336d3ba0f053e1063fd89366fd89400a3d3aa0c1a3d3a3d30d3d3a0d30bb3b10b13bb0660c93063b636363,0xe66383e0d3633f28fd3c093963363fd5fe3fd6e2fd7abfd812fd89533ca3e0fd86c3e3464863e2fd89633424232324463f28363633fd86cd13e16fd888383fd8,0x933d3fd897d3fd3c0f28fd3c0f283f28d133f28fd3c03fd3c0f288f28fd3c0fd3c033fd2ccf283d1e0fd5ff33fd3c1e0fd6e33fd7acfd7ad88fd813fd847fd89,0x833fd89933d1fd3c1fd89a3d13d138383a33a3383fd3c13e18664466ba4a4646949fd3c246464a46446a424286d14949464646642424686466fd894fd3c29fd3,0xc294994bf929fd3c29894622fd6004bfc022fd6e4bffd7ae88fd848426c0fd89b46264242bf28233d160036003ae03e30360339fd30c93fd3c3fd89c3ca3fd89,0xd33d14224322344633fd6013fd6e5fd7affd814a33a434633fd89e336fd3c4f166fd3c4fd3c46fd8806fd8836baba6c5fd89f6fd3c5f076fd88a6fd88ffd3c4f,0x16fd3c4f166fd3c4f16fd3c4fd3c46fd3c4f16fd3c4f16fd3c4f16fd3c4f166f96fd50a6fd8a0fd8a1fd8a2fd8a3fd5a7fd8a4fd7b0fd7e3fd815fd8496fd8a5,0xfd89f6fd8a6fd8a76fd896fd89a6fd89bfd89efd8a8fd8a9fd8aafd8ab0e490904600464e10e2600f4e060500c0fd8ac00b0fd1d7004046e10e040240bfc0002,0xfd8ad0e26609904400b2406440240bfc0002fd6e90e9460046440e260606001fd8ae00c0fd3c600fd8af6e00e0660f4e0b60b60f4e066160f001ba061a0fd8b0,0x1fd6030a1fd3c6bbc50b11fd8b1b1f8e0bb0c10b20f090f3e0e16f4e0f4ef4e060f4e01010e216010610101fd3c601fd6ea00fd7540e0fd84a6e211c00fd8b2f,0xd8b360fd8af61fd8b41c0fd3c60fd8b56001c0046949fd3c74046466c5464e06424286b3090949944994bf929090940044024bfc002fd6eb0e24464644264260,0x6f0b42642642400280fd3c89fd3c894699fd3c844699fd3c84469b69fd3c84b6bf929fd3c89fd3c89466442fd548246462b22fd60346bffd3c922fd6ecbffd7b,0x1fd7e6fd816fd84b46644646466dd46464a6424246fd8b646646642642646242fd8b74bb26b1fd3324626bbc5462f004a2c1bf2bf20909469b19fd3ca464699f,0xd3ca44994bf9290909460fd8ac0fd8ae4640644024bfc002fd6e90e24664646464626c0c506fd339464e06424266fd8b84606426426424002bf0e09f4e900fd8,0xb90e26b34204020bf0e49090e86f0b060a00c0fd339003f056630c1406e04240023009c190c10e2f056c53c1642040203090949944699fd3cb4499439294600f,0xd8af4403440243c002fd6ed04664e226426464e0642424264266b6fd3ccb660fd3cc0fd3cc9b39fd3cc9b396b8fd8b2660fd50c0c0fd6eefd7b3b3b3fd84cfd8,0xba0b3088366336c0fd338663f13336c1c186686c06c048630c10066424242423232bf2bf244fd3cc9fd3cc94994499449943929f2393946e0fd8b34433442243,0xc022fd6ef3fd8bb33fd8bc4664e226426e0c1c14e224236c1426426424232320e580fd3cc0c00c80e2c8fd3cc08b30e280fd6040c0fd3cd0fd3cdfd6f00e2b30,0x8006fd8b60fd88880c0fd8b80c0fd3cd0c1e38fd3cdfd8bd8c0fd3cd08808688680880c088c8866fd3ce9fd3ce9469dc9fd3ce4dc4699fd3ce44699fd3ce4fd3,0xce929fd3ce9fd3ce9466b96fd8b44646644224fd8befd8bf22fd5a8fd8c0fd7b4fd7e9fd817fd84d4664a46464a4b426b1fd3324626b4fd8c166d3466fd35944,0x64646242fd8c266fd8bd46e026c04242fd8c32fd8c422c7fd3cf22fd3cffd3cf9292cdfd8b52bf2fd8c502022a22a2e0fd33c2e0f002b322d32e08224262422f,0xd8c6224040e02e1440990e34600ba00c104a402fd8c70046020202440ec2002fd8b700aba002fd33d002f33002e00e0224040fd3d0b6fd3d0b6fd3d0e01b3133,0x63363fd8c8fd60533f13f133fd7bfd2d28b386b8e0b233fd54bfd609f13f13fd6f4f13fd6f6fd7bf8b38b3b83b313b3b8fd86ffd898fd8bbb3e0fd8c9b3fd8ca,0xf13f43b3b3fd8cbf361f361b3b31fd3d01b61fd3d01b61fd3d011fd3d01fd3d01fd3d01f431fd3d01e2fd3d01b311b3b31c5fd768f3b1c1b861afd8ccfd8cd1f,0xd606f43a1bb1b11b11bb1f0db3b316b8b21b8f971fd4d2b81b8fd54c1fd60ab81f131f131fd6f5f13fd6f711b8b31b3b8f43fd86dfd895f43f3611f36fd8baf1,0x3b3fd8c9f361fd8ce1f36f13f43b3b3fd8cff361f361b8b6b6fd3d13363363fd8d0b833b8fd3d2fd8d1b8b83f13b8b88b38b8d2d2b8f13f13fd3d1b8fd3d10b3,0x33b8fd60bb8e0fd3d2fd6f8b88b88b3b803b2b83b3fd870fd899fd8bc0b30e0fd8d2fd3d25b35fd8d3b0b3b0fd3d2b2b3494946646fd8d44664e224286d2c5f,0xd3d39fd3d39499449943929c8939433442243c022fd6f93b333b3446464424236f0b4264264242323233b6d233f23fd8d53b83fd8d63e666f23030f23030fd45,0x60303fd6fafd7b7b3fd8c90303e60c138f0b33a3a3e263600c100c10e23fd8d70c1303030c1b33f05d2c50e130fd3d4030c80e2c8fd3d403b3030fd60c03fd3d,0x50fd3d5fd6fb00fd7b800b30b303033fd8d833fd3d508303a33a308303e18f0bf0bfd3d6dcfd3d6dc633dc3d1dcd1fd3d633dcfd3d63fd3d6dc8dcfd3d6fd3d6,0x3dc3fd16edcdc63363d1d133fd8d9fd8dafd8dbfd5a93fd7b9fd7c088fd818fd84efd8cafd8ce3b93fc6fd8d2b93d13d13fd896d1fd89a3e266fd8bd863fd8d8,0x3d3fd8d83f13f1338383ad1ba3d13a3d1fd8dcfd8dd383fd8de3b43b13b43b1866fd3d7b6b68fd5b88b8806fd888303c18e038fd1773e08868fd3d7fd3d7080f,0xd3d8fd6fcfd7ba8fd8cf080882020e0883838a2a2b4282e0fd3d93b63fd6053b83e0d13e0c13e48383e0a3fd3d9fd3d933f6b3fd60d3fd6fdfd7c18fd8cb33fd,0x8d333fd871332823e2fd8dc3383323b333b33232e1fd3d93b62b63fd3d92fd6063b22b23fd8df262d12c12a2b3b32bb2b12b12bb2ba3b3263afd3d9f6bfd3d9f,0x6b23323d122fd3d933223fd3d988f6b23323d122fd60e33fd2b022fd6fe3fd7bb88fd84f22fd86e22d12e232322d1fd2b0fd8dd2d12d132b33b323232600fd3d,0xa466406b26b2f19005665b0c06b06b8fd3dab2fd3da9b294e122b22b22fd7008846644224b2bff192b22fd8e0b2b388b26606606e011fd3db6b2b2416b246e61,0x1f196b3fd8d4fd3db9fd3db9fd3dbfd3db4e06644224bf22bfb388b24422f192fd7012fd702886e2f0b661fd3db1b61fd3db1b61fd3db11fd3db161fd3db161f,0xd3db1e2fd3db1b3116616b2f001ba661afd8e1fd8e21fd6106a1bb1b11b11bb1f0db3b31b3b2b216b21661b2fd5521fd61161f191f191fd703f19fd70411b2b3,0x1b3b26e211f196b3fd8d46c1c161fd8e31f19f196b36fd8e4f191f191fd3dc9fd3dc949944699fd3dc4469b69fd3dc4b6bf929fd3dc98946644224462b22fd61,0x46bffd3dd22fd705bffd7c488fd8504644644646464a4242484646642642642b34624bb2b1462bb4a2b3462babf282469dc4dc9fd3de466b9466fd8e34664a4,0x6464a4b42b1462b486d1fd3de9fd3de949944699fd3de4fd3de929fd3de98946644224fd8e5fd8e622fd5aafd8e7fd7c588fd8514646466fd89b442424686e0f,0xd2b426f194242fd8e8282e0d1200fd3df200fd8e400a22a2e2829982828046202f0b42e34482bf2e002202242480f09f09c70c10fd8e90c10fd8ea3c1fd8d50c,0x13fd8eb0c13f150df3faf0c13df0c1fd8b90e1f23f9003fd1a3030fd8ec030c90e2fd45703030fd61603faf0faffd70900fd7ca00fd81e03f153e0f153e10c13,0xc1f0be033fd8ed33faf0fd8ee300c930fd8effd8f0fd8f1fd8f2fabfabf3df09f15fd8f3fd8f4f15dffaffafdffd8f5f09f90f90f94fbdfd50efd533f15fd556,0xfd617f15dffafe0fd70adffd7c6fd7cbfd7ebfd819fd81ffd852f15fd873fd89cf15dffaffd18cdffd8b9fd8d5c1c1dffaffd8f6f15dffaff15fd8f7f15fd8f8,0xdffafdffaf0e0c40e0fd8e900c100b20e0f8b0b80fd8f9050fd3e20b00e830e1fd7cc006030a0fd8fa003f0500fd3e2fd8fb0e0fd5290e0f090fd2cffd2cf00f,0xb0fd8fcfd3e20e0f8b0e0fd8ea00b200c10e0c10fd8d60fd8fd0f61010fd2c60e76030a0fd614030fd3e30e060e0f090030e1fd7cd00f61f6100f0b0fd8fefd,0x3e30f8b0b60f8b0b60e1f8bf8b0f8bf8b0f8b0f8b01010e3c1c11c50fd30f1b3061a0fd8ff1fd6150a1bb0b11b10bb060b20f090f8d10fd4771fd4bc010101fd,0x3e301fd70b00fd7730e0fd853f61fd874fd89df61fd2c611fd2c60fd8d6c10f611fd9001fd2c6fd3e30fd901f61001fd2c6033f18fa933fa9fd8eb3fd8f93fd8,0xfd33fd8d70ac102c1ae1322322fa9330fa903fd61830fd61403fd70cfd7cefd820a33ad3ae03e1d3232f0b0033fd90233003e10b3a0fa9f18fa9f182fa933fa9,0x2a22a3fa92b62fa93b63223fa9f18fa9f182332ad322fd619a3fd9032b22fd6153b23fd2ae22fd70d3fd7c7fd7ecfd81afd854aa2fd8752ad3ae12b3262c7d3c,0x72e23fd8d72c132c1c1a2d3fd2aefd904ad32d3ad32a2fd9052bb2b12b12bb3d32f00aa2632323fd16ef18faadcf313dcfaafd8edfaafd8f63fc5fd8fcb93b9f,0xd8fefd9003fd8d8d1aa3fd902d3fd9043d3ad3aba3b43b13b13b46e0faaf18faaf186faa33faa6ad3f18d3faaa3f18faa3faaf18faaf186336ad3d3a3fd906fd,0x907fd908fd5ab3fd7c8fd7d0fd7eefd81bfd821fd855ad3ad333fd89eaa3fd9093e0fd90a663fd8d866fd2b43f05f05ad3ad33fd90b3fd90c]) c l7 n7
 have l8_4:=lSF2 rd8_4 1364 rx7 (dH rP 3095 120 [0xfd16ffd3e4c7e0fd8eefd3e4fd8f7fd4c5cdcdfd90188a22ab422b4226e0fd3e4e00b30fd2d4fd70efd7c9b3fd90d0b30aa28286b3c1363b3d3e0a0a0e03b33f,0xd2d4aa00c100ba00600a0e73c1006fd90e0b30c9030e2f440e0fd8f80e28002fd90500aba020b40e7aa0020d3c900a01b41dc1fd3e51dc1e1fd3e51313b41b4f,0xd3e511b41f161fd3e51b4fd3e51fd3e511b4b11b43fd90f1b4361a3b41c53a1b4b41b4b4fd9101b4b4fd911131b91b4b41b431b9b41fd59cb4fd59d1b41b91b9,0x3b433fd8a033b41fd9121fd2d83b4fd8be3fd8e533b4b43b43b43b41fd9133b41fd914b4f16fd3e5b4fd3e5b9b9f16fd3e5f16fd3e5f16b4f62f16f62fd3e5b4,0xfd3e5f16fd3e5f16fd59cfd59dd6b4fd915b4fd916b4b4f62b4c5b4b4fd917b4fd918fd45bb9fd50fb9b4b9f62e0b4fd7d1b9fd822b9b4f62e0fd8a1b4fd8bff,0xd8d9fd8e6fd906b4f62b4f621e121b115b112b11e3b11dc1b91dcb11b11151515151b9b41b91b41b4b41fd7d2515b95fd3e622fd8a252112261b9162fd9192fd,0x8da2fd9072f0ab15fd3e6b9f9152521b1b9d6b41b41b9fd91a1b9b9fd91b1b91b11b1dcf311dc1b1b1fd91c1b4b4162fd91d1b1262b1d6fd3e81b9b91b1b1fd9,0x1e1b1b1fd91f1e121b11ab112b111b11b11b11b1b11b111b912121a1fd59cb4fd59d1b91b9b41fd7d3b91b9fd857ad622fd8a3a2fd9201b11b12fd9212fd8db2,0xfd9082dedea2a2b4fd9221b1b4fd9231b11b41dc1dc1fd3e91b4b95b41fd9245b4165a1b45c51a1b4b4f625b41fd9255b41fd9261e1fd3e91315b41b4fd3e91e,0x2fd3e91fd3e91151515b41b451b41b41b9b415155b433fd8a453113fd8c03fd8e733b4b45b45b43131fd3ea9fd3ea94b49dc9fd3ea4dc49944b499fd3ea43929,0xfd3ea9fd3ea94b4b4b9b4fd9274b4433442243b422fd9203fd7d4fd7f4fd823fd8584b464b4aba4b44b4c5c54a2b4b44b4b4fd9284b4b4fd9294b44b446b4fd8,0xa5426b44b42b446343fd9092b4b4424232321e12b113b113b112b111b111b111b11dc1b11dcb11b11131212131fd91211b111fd92a1b91b11b91fd7f51fd8592,0xfd2ab22fd89f226b4162b42b4b423232f07b12fd2abb1fd3c5323216631b13fd92b1b1fd92c1b1b1fd92d1b13b42dc3dc2fd3eb3b42b93b42fd92e2b4b12a2b4,0xb4f072c52b4aba2b4b43b42fd92f3b42fd930fd3ebb1fd3ebb123323b422fd3eb33b422fd3eb3fd3ebb1fd3ebb1233232233b422fd9213fd7d5fd7f6fd824fd8,0x5a2b42b42fd8a6b4fd8a722b42b426b42fd8c2323fd90a2b4b4323232fd9313b42fd3ecb1fd3ecb1fd3ec33b13b4e0fd3ec33b4b4dcb4fd3ec3dc3b4e0fd3ec3,0xfd3ecb1fd3ecb1fd45c33fd5353b4b433b4b4b9b4fd9323b43b4e0fd9223fd7d6fd7f7fd825fd85b3b433fd8a833b43fd933363b43e1fd8c33fd8e833a3b43a3,0xc53b4b43b4b43b4b43b4e1b1b4b4fd9343b4e01e121b118b112b11e2b11811b11dc1b11dc1fc01212181fd91311b11181fd85c1fd9351b91b11b92fd3ed22fd8,0xa9221b112fd931282fd90b26b1fd3321b1162fd936b1fd9372f00f0082822fd3edb1fb0b4b4fd9348b41b11b1b18b4b43b4b4dc3dcb4fd3ef3b4e0b9fd9383b4,0xe0fd939fd93a3b43fd93b3b4363a3b43c53a3b4b48b4b1fd3efb1fd3efb1fd3ef33b13b4e0fd3ef33b4b43fd3ef88b1f8033fd5363b4b433b4e0fd9233fd7d78,0x8fd85d3b433fd8aa3e0fd92b33b4fd8c43833b4b438b438b43b48b4e0fd2db1b11dc1dc1b11b11b91b91fd93c162fd93d1b1262b1fb1fb11b1b1b4e01e121b11,0xb4b112b111b111b11b11b111fd49912121b41fd91411b111fd7f81fd85e2fd3f122fd8ab221122fd8de2fd90c2f33b1b42b42b4b41b1b4b4fd2dbfd3f2c7fd3f,0x2c7fd3f2e01b312e0fd93efd5102a22ab422b4b38acde0b222f372fd7102fd71288cd2b312b3cdfd93fb3fd940b3b3fd941b3fd942cbf37bdb3bdb3cbb3f371f,0x371bdbd1fd3f21b61fd3f21b61fd3f211fd3f21fd3f21fd3f21bd1cb1e2fd3f21b311b3b316fd943fd9441fd511fd94561acbf8c1cbbda1bb1b11b11bb1f0db3,0xba1acdb21cd1cd1cdcb1cbbd1f371f371fd711f37fd71311cdb31b3cdbdcbcbbdf3711f37fd8c5b3b3fd90dbd1cb1f37f37bdf37bdcbf371f371cdc7c7fd3f32,0xe0fd946cd2a22ab4cd2fd9472cdb4f00cd8ab3cdf37f37fd3f3cdfd3f30b3022cd2cd2fd71488cd02b2cd2b3fd948b3fd949b3b3fd94ab3fd94bf10f105050e0,0xb0b3b0fd3f4552c7f7922f21f792f799292cdfd94c22f83fd5152dd2fd93f22fd94822a22a2e0fd33c2e0f0028ab322c72e682b322b342622fd94d224642e444,0xf799f799469b69f794b6469f219f79464994dd929f799b39466b26fd94e46466f9d6fd516464224dddd22fd715ddfd7d9b3b3fd85f4664a46464a4bb26ddf6c4,0x626bbc5466ba4a6f0546464646462dd462dd466b3466c14264264242dd2dd2f79f21f79f212f21f7928228dd22ddc888f21c8f792f212b3f21f212fd94ffd950,0x28228dddd22fd716ddb388b3b3fd9402b32b3b3fd9492e3fd95122dd282b32fd94dc7c722fd35922dd86b3862b32fd359b3dd2822dd2dd2dd2dd866f79f21f79,0xf216f21f7966f21fd3596dde1f79f21b3f216fd952fd95366fd359fd3596dde1fd717ddfd7dab3b3fd8606e2ddfd9546dddd6b36c16ddfd3596dddd6dd6fd359,0xdde1c72c72fd5102cd2e0a22a2e1b32a2e062c7c72c722c72f74fd5172bf2fd94122fd94aa22a2e282b322fd94d22b322b322ab3a2e4aa3c72b63b62c73fd511,0x2b23b22fd9552b3b3aa2d32c1aa2bb2b12b12bb3f052baaa26c7e12c73c73c72c7a22a3223c7e12fd45f3fd49d3fd5182fd538a22a3f2e22fd7183fd7dbb3b3f,0xd861aa2d32d3aa2f2e2f2e2fd12d2fd12d2fd8c63b32b33d3a2d3a2f2ea2a23232c72c72fd9562fd9572a22a2e1b32a22fd94dddddc7e1a22ac722c7c788c7e0,0x2c72c7e0a22abff2e22fd719bfb388b3b3fd9422b32b3b3fd94ba2d3a2f2eaab3aa2b32d3b3bf2822f2e2b32b32f2eae0c7e1fd958fd959fd95afd95bad3d3af,0xd12df2ee0d3b3afd8c6c7e1ac7c7ac7e5ad3d3af2ee1fd71af2efd7dcb3b3fd862af2ed3af2ef2eac7ad3f2eb3b3f2e0e620202020baba2baf00c50e120fd3f6,0xbf020e2c8fd3f602b3020fca0bffd3f702fd71b0e2b30202e108202b32e0b302802e18baba00b20e0f440e0fd95c0e020202fd792020200f100e3fd95d0e0fd,0x5b402020201020e3220020e4fd95d00b20e0f04080808080b00e820e120fd95e0a0200b4f33002fd95f0e2880050e0cb0e420202fd834002fd960002f3300cb0,0xe4b200fd96102020202020e3220050e4b200fd5b40e0fd96108080801080e72080a0208020e320e18800cc00fd3f80b60fd3f80b60e1fd3f80fd3f80ccf040f0,0x4fd3f801010e3fd5b4cb160fd9621fd51c061a0f041b30a1bb0b11b10bb0a0b20f090ba101010f041f0401fd3f901fd71d00fd7940e0fd863ccf04f04ccfd3f9,0x11fd3f90880cc1f041f04f0408cc00180e0c10e6202fd8b7002fd33d002f3300d30990e32fd9630046020202440e322002240402828282802fd96302c12e062e,0x432080822080bf2002200a22a2e108202e28f44e123322f443b63f3d2b63d122f4433223f4488f4423322fd9643b23fd51c2b232233fd3fa22fd71e3fd7dd88f,0xd8642c1c122d12d12e3fd8c7323c12a2b32d12a2bb2b12b12bb2ba3d2263a22d122d1323232320060e0f440e0fd9650e2202fd90502020060e72c102fd966020,0x2020e5aa002200a02998282822d1046202fd9662e34420fd3fb08220fd9670bf200a22a2e108202200224248fd3fb9fd3fb9469b69fd3fb4b649944994bf929f,0xd3fb989466b26fd9684646644224bfc022fd71fbffd7de88fd8654664a46464a4bb2b1462bb4a8d2468ba446464424246846fd90e4264264242bf282]) c l7 n7
 have l8:=(LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4)))
 have l9:=lSF2 rd9 293 rx8 (dH rP 2081 42 [0x6fd3fcfa8c7fd3fcfd3fc6c7fd3fcb5b5fa86fd3fcfa8fd3fcfd3fc66fa8fd3fc6c5fa8fd35ec5fd3fcfa8fd3fcfa8f5bf3ffb26b5b56ba6f6d6f9f6bac5c5c0,0xf6c6f6cc5c56f87f53f4f6fd41cfb4f50b5b5f45f5bf3f6b56b5f7a6c5fd35eb5fd35ef48c5fd422b5f92b56e1c5c06c56fd4246fd425c5fd35efd4266c5fd35,0xe6fb56fd428c5fd35ec5fd35ec4b2b2c4fd3fec4fd3fec4c4fd3feb2c7b2b5c4c7f1bc4fd3fec4f00c4fd311f00fd3fec4fd3fec4b5b5f45b5b5b2b5b2b5b5f1,0xbb2b5b2f00b5b2b5b5f00b5b2b5b2b5fb2b5f1bf5cfb6f1bf00fd311fd30df00fd42bfd42cfd42dfd42ef1bb5baf08b2b5e0fd42ff7bb2baf00b5c5f07b2b5e0,0xfd311f7cf00c5b5f6eb2b5b5f93b2b5f00fd311fd434f1bf00fd311f1bfd435f1bfd436f00fd311f00fd311fd400fabf2bc7f2bc7fd400fd400f5bf3ffd35eb5,0xe0babafd437fd438f7df6fbabaf58c5fb2e1f58c5fb7f7efd43dfd43efd43ff5dfd441fd442fd400f2bb5f2bfd400fd400f2bfd400fd400f2bbaf2bfd400baf5,0x8f2bfb2f2bfd400f2bfd400f2bf5bf3fb5e1f7fbab5fd444baf58fb2b5fb2fd445b5fd446b5fb8b5bafd448f65baf58fb2f8ef58f54f70fd44cfd44dbafb2fd4,0x4ebaf58fb2bafd44fbafd450f58fb2f58fb26b5c4c76c7c4fd401b2b5b56b5fd35e6ba6fd4516b56ba6c5c0b5f6cf6c6b5c0b5c5f076b5e0f67f716b5e0fd454,0xfd455c4b2b2c46c4fd40166c4fd4016c0c4fd401c4fd401c4fd401c46b5b2b5e0f7f6b2b56c0b5b2b5b5b2b5b2b5b26e2c06c06fd4566fd4576fd402f946c0fd,0x4026fb96fd45ac0fd402c0fd402c4b2b2c4fd403c4fd403c4bac4f08c4c4fd403b2c7b2b5c4c7f0fc4fd3e8c4fd403c4fd403c4b5b2b5b2bab5bab5b5b2bab2b,0xabaf0fb5b2b5b5b2b5fd45bb2b5b2b5baf08f08bab5fd45cb2b5b2b5b5f80f0ffd3e8fd341f0ffd45efd45ff95fd461b5f91b5f0ffd3e8f08baf0ffd3e8baf08,0xbaf08f0fb5c5f07b2b5e0fd3e8fd462b2c5b5fd463b2b5b5fd464b2b5f0ffd3e8f0ffd3e8fd404fd404f4cc7f4cc7fd404fd404bae0f81f9ffd466fbafd468f6,0xff96fd46ab5e0def91c5f07f91e0fd46bf91fbbdec5f97f98fd46ffbcfd471fd472fd473f99fd404b5b5f4cfd404f4cfd404f4cbaf08f4cf08fd404badef4cf9,0x1defd404f4cfd404f4cf7ab5fd444b5babab5b5bab5badef91b5f91f9adefbdfd477b5fd478b5fd479baf08e0f89badef91fd34adefd47bfd47cf82f9bdef91f,0x8badef91baf08baf08def91def91fd405f22f22fd405f07e0f8efd47ffd480fd481d6fd482fd483f9cfbbd6fd485fd486fd487fd488fd405b5b5f22fd405f22,0xfd405f22d6f22fd405d6fd405f22fd405f22f48b5fd445b5d6b5f9ab5fd489fd48ab5fd48bb5fd48cd6fd48df73d6fd48ffd490fd491fd492d6fa0d6fd494f2d,0xf2dd2c7f2de1fd495fd496d2c7f2df2dd2b5f2dd2f2dd2f2dd2cbd2f2dd2f0dd2f47f0df2df2dd2f2df2dd2fd497fc0f2ffd499f87f83f9df74f7efd49dfd49e,0xcbbafd49ffd4a0fd4a1f98cbbaf0dc5f47e0fd323f0dc5b5e0fd422b5fd446b5cbb5fd45bfbdfd477b5f0df47b5f47f47fd489f47fd48af0db5b5f9efd497fc0,0xb5b5cbfc1f84cbf0df47f47f0dfbefa1fd4a7fc2f69fd4aaf0df47f85cbf0df47cbfc3cbfd4adf0df47f0df47c4b2b2c4fd406c4fd406c4f2cc4fd406c4f05c4,0xfd365c4fd406c4b3c4c4fd406b2c7b2b5c4c7b5b2b5b2b5b2b5b2f05b5b2b5b5b2b5b5f9eb3b5b2b5b2b5b5f2cfd4aefbff2cf05fd365fd365f05f86b3b3fd4b,0x1b5fd4b2b2b5b2b5b5fd4b3f05fd365fd4b4f2cf05fd365f2cb3b3fc4b5bab2b5b2bab5fd4b6f05b3f05fd365f05c5b5f07b2b5b2c5b5fd365b5fd4b7b3f2fb5,0xb3fd407f09c7f09c7fd407fd407fd497fc0f47b3fd41cfd4b8fd4b9b3f5df76fd4bbb3bafd4bcfd4bdb3fd472f04bab3c5f2ff2fb3f2ff2fc5b3b5b5fd407f09,0xb5f09fd407f09fd407f09f04f09fd407f09f2ff09f2ff09fd407fd407f09b3fd407f09f92b5fb8b5f04b5fd478b5f2ff2fb5f2ffd48bb5fd497fc0b3b5e0fd37,0xaf04fd4befd4bff04f2fe1fd4c0b3fd4c1b3fd4c2fd4c3f04f2ffc5f04f2ff2ff04b3b3fd4c5f2fb3b3f2fb2b5c4c7b2c7c4fd408b2b5b5b2b5b5fd4c6b2b5b5,0xfd4c7b2bab5fd4c8b2b5b5bab2c5b5b5faefd4c9b2b5f42b5c5f07b5b5f47c4fd408b2b2b5c4fd408c4fd408c4f10c4fd408c4f42c4faec4fd408c4fd408c4b5,0xb2b5b2b5b2b5b5fd479b2f42b5b2b5e0faefd48cb2b5b5b2b5e0fd37af10fd4cafd4cbf10f42faefaef42fd4ccfd4cdfd4cefd4cff42faefd4d0f10f42faef10,0xfd4d1f10fd4d2f42faef42faefd409f5afd409f5a6fd409f5afd409fd40966f08f5af08fd40966fd409f5ac7fd409fab6c7f07e1fd409f5afd409f5a6f5cfd44,0x866f08f0866fd4d3fd4d4b5fd4d5f6f6b5f07e1fd48df07fc1fd4aefd4befd4ca6f08ba6fa36ba6baba6f076f076fd4d7fd4d86fc6fd4da6fd3c5fa36f07f086,0xf07f076f086f086c5f07f076f07f07c56fd4dbfd4dcfd4dd6fd4defd4dffd4e0f07e16fd40afd30cc76c7fd40afd40a6f9ffd4e1b56b5fd4e2fd4e36baba6fa3,0xf076c5c0f6c6f6cc0c56fd4e4fd4e5fd4e66fd4e7fd4e8fd4e9fd40afd30cfd40afd30c6fd40afd30cfd40afd40a66fd30cf086c0fd30cfd3c5c0fd40afd30cf,0xd40afd30c6fb6f6566f08e0f896c0fd3c5e0f73c0f84fbffd4bffd4cb6ba6fa36f08ba6c06c06fd4eafd4eb6fd4ecfd4ed6fd3c5f08fd3c5fc76fd3c5c0fd3c5,0x6f086f08c0fd3c5c0fd3c5fb3f4efb3f4e6fb3f4ec7fb3fb36c76fb3f4efb3fb366f4efb36c0f4efb3c0fb3f4efb3f4e6f87fd4efb5fd4f0fd4f16b56fd42bf5,0x466fd45efd47b6c0fd40ce0fd48fc0fbef86fd4c0fd4cc6fd4f2fd36d6ba6fd4f36fd4e46ba6c5c0fd4f4f6cf6c6f6cc0fd40cc5f07fc8fc9f8f6fd3596e0fd3,0x596c06c0fd4f7fd4f8fd4f96fd4f2fc8fc96fd40cfd4fa6c0fd40c6fd4fb6fd4fcc0fd40cc0fd40cfd40dd2fd40dd2fd40dd2fd40dd2d1d2fd40dd2f13d2fd40,0xdd2fd40dd2b3d2fd40dfd40dd2c7b3fabd2c7fd424fd42cf70fd456d1fd45ffd47cd1f13fd40ee0fd490f13fa1fd4a7b3b3fd4c1fd4cdfd4fdfd4feb3b5b3f5d,0xfd4ffb5d1fd4d7fd4d8fd4eafd4ebd1f13fd40efd338f13fd4f7fd4f8fd4f9b3fd500fd501fd502fd501f8ffd502f13fd40efd503d1f13fd40ed1b3b3fd504d1,0xbab3fd4ddb3bafd505fd506f13b3f13fd40ef13c5b3fd40ef13c5fd40efd40eb3fd36dfd5006fd40ffd30ec76c7fd40ffd40f6fd41cfd507b56b5fd508fd5096,0xfd4f2fb36ba6fd50a6fd4e76ba6c5c0f6c6f6cf19c5b3fd500fd40dfd40ffd30efd40ffd30e6fd30efd40f66fd30efd40f6f19fd30efd36df19fd40fb3b3fd30,0xe6fd42dfd44c66f95f826f19fd36de0fd491f19fc2b3b3fd4ce66fc66fd4ec66c06f196fd4f2b3fd500c1e06fd36dfd50b6f19fd36d6b36fd50cf19b3f19fd36,0xdc1fabf09f90c7f2df09c7f90fd50df90fd50ec1f7efd50fb5c1b5fd510fd511fd501fd502fd40dc1bafd512fd513c1fd4e0d3baf05c5f8ff8fc1fd323f05c5f,0xc8fc9fb3f90f09f90f09f90f90f09f90f90f09d3f09f90f09f05f09f8ff05f90f09f90f09fd425fd42efd44dfd457d3fd461f9bd3f05f8fe0fd492f05f69fd4a,0xafd4b1fd4c2fd4c3fd4cfd3d3fd4dafd4edd3d3f05f8ffd339f05fc8fc9fd501fd502c1e0f05f8ffd514d3f05f8fd3fd515d3fd516f05f8ff05f8ffd410f31fd,0x410f31fd410f31fd410f31baf08f31f08fd410bafd410f31fd410f31fd410f31fd410f31fd426fd434fd44ef94baf08f08bafd517fd518fcafd51afbbfd51bf8,0x5fd4b4fc5fd4d0baf08e0fc7bafd51cfd51dfd332fd51efd4fafd503fd50bfd514f07e0baf08baf08fd51ffd520fd521fd522fd411c7fd411c7fd411c7fd411c,0x7bac7f08c7f00c7fb1f00fd411c7b3c7fd411fd411c7c7b3fd411c7c7fb5fd435fd44ffb9baf08f08baf00fb1e0fa0f00fc3b3b3fd4d1fd523fd524b3b5b3fd4,0x72fd525b5baf08f08baf00fb1fd33cf00fd4fbb3b3fd515fd526fd527fd528fd529b3fd4ddb3fd4e7fd52afd52bfd52cfd52df00fb1f08baf00fb1babaf08bab,0xaf08fd52ef08fb0fd52ef00b3f00fb1f00c5b3fb1f00c5fb1fb1bae0fd412fd412f44c7f44c7fd412fd412fd52ff98fd530b5fd531b5fd532fd533fd534fd4e4,0xfd535fd536fd537fd4e0fd538fd539f08fd52efb1f33c5fb0e0fd323f33c5bae0fd412f44fd412f44fd412f44fd412f44baf08f44f08fd412baf33f44fb0f33f,0xd412f44fd412f44fd428fd436fd450fd45abaf08f08baf33fb0e0fd494f33fd4adfc4fd4c5fd4d2baf08f08baf33fb0fd33df33fd4fcfd504fd50cfd516bafb0,0xf08baf33fb0babaf08fd52ebabaf08f33fb0f33fb0]) c l8
 have l10:=lSF2 rd10 20 rx9 (dH rP 63 100 [0xfd413f2dfd413f2dfd413f2dfd413f2df08f2dfd413f2df07f2dfd413f07fd413f2dfd413f2df5bf3ff6df9ff08f87f53f08f07fd414e0f4ff07fd41cfb4f50f,0x45f08f7af48f08f07fd414f6cf07fd422f92fd424fd425f07fd414fd426f08f07fd414f08fb5f08fd428f07fd414f07fd414]) c l9
 exact lSr2 rB l10
def T_raw:=14766402540864670242
def wit:Circuit:=⟨[⟨.and,[1,5]⟩,⟨.and,[2,3]⟩,⟨.not,[7]⟩,⟨.and,[0,8]⟩,⟨.or,[9,6]⟩,⟨.or,[3,4]⟩,⟨.and,[2,5]⟩,⟨.or,[1,5]⟩,⟨.not,[13]⟩,⟨.and,[1,11]⟩,⟨.or,[15,12]⟩,⟨.or,[16,14]⟩,⟨.and,[17,10]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=1) (p1:=33) (p2:=37) (p3:=45) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_129096__k13
theorem PEqualNP.Outside.V_meta_129096__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402540864670242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402540864670242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129096__k13.upper, PEqualNP.Outside.V_meta_129096__k13.lower⟩
