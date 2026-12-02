import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128042__k13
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


def WD:=[[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xcccc0000cccc0000,0x8888888888888888,0x8888000088880000,0xfff0fff0fff0fff0,0xff000000ff000000,0xffffffffff00ff00,0xfff0f0f0fff0f0f0,0xaaaa0000aaaa0000,0xff00ff00000000,0xcccccccc00000000],[0xfffffffff0f0f0f0,0xf0f00000f0f0000,0xf0f0f0f00000000,0xf0f0f0f0f000f00,0xcccc000000000000,0xc0c0c0c0c0c0c0c,0xff00ff0000000000,0xfcfcf0f0fcfcf0f0,0xf000f000f000f00,0xcc00cc00cc00cc,4278255360,3435973836,0xff0fff0fff00ff00,0xff000000ff0000,0xfff00000fff00000,0xffff0000ff000000],[0xcc00cccccccccc,0xaa00aaaaaaaaaa,0xfcfcf0f0f0f0f0f0,0xcc00cc00cc00cc00,0xfffffffffff0fff0,0xfffff0f0fffff0f0,0xcc000000cc0000,4294901760,0xf0f00000f0f00000,0x33330000ffff0000,0xffff000000000000,0xff000000ffff0000,0xc0c0c0c0c0c0c0c0,0xffcc0000ff000000,0xffffff00ffffff00,3435921408],[0xf0fff0fff0f0f0f0,0xffffffff0f000f00,0xffccffccff00ff00,0xffccff00ff00ff00,0xfff0f0f000000000,0xfff0fff0f0f0f0f0,0x4444cccc4444cccc,4293984240,0xff00ff00f000f0,0xff000000ff00,0xf0f0f0f0fffff0f0,0xf000f00000000,0xffccff00ffccff00,0xf000f000f000f0,0xfff0fff000000000,0xffffffffff000000],[0xf0f0f00000000,0xaaaa000000000000,0xccccc0c0ccccc0c0,0x3333000033330000,0xf0f0f0f0fff0fff0,0xc0c00000c0c0000,0xff33ff3300000000,0xfffcf0f0fff0f0f0,0xffffff0000ff00,0xf3f30000f3f30000,0xff33ffff00000000,0xffffff00000000,0xff330000ff330000,0xcccc0000cccc,0xf0f0f000f0f0f0,0xccc0ccc0ccc0ccc0],[0xcccccccccc00cc00,0xcccccccc0000cccc,0x3330f0f0fff0f0f0,0xcccc0000cc000000,0xccc00000ccc00000,0x3333ffff00000000,0xf0f00000ffff0000,0x3333ffffff00ff00,0x3030f0f0f0f0f0f0,0xfff0f0f0fffff0f0,2863267840,0xff0000ffff0000,0xccccccccc0c0c0c0,0xa0a0a0a0a0a0a0a,0xcc0000cccc0000,0xa0a0a0a0a0a0a0a0],[0xf000f000f000f000,0xff33ffffff00ff00,0xff0f0000ff000000,0x55550000ffff0000,0xffffffff00f000f0,0xff00ff00fff0fff0,0xf0f0f000f0f0f00,0xfffffffffff0f0f0,4293980400,0xf0c0f0c0f000f00,0x88008888888888,0xffff0000f0f00000,0x33ff33ff00000000,0xeeeeeeeeeeeeeeee,0xf0fcf0fcf0fcf0fc,0xc0ccc0ccc0ccc0cc],[0xc0ccccc0c0ccccc,0xfff0ff00fff0ff00,0xff00ff00ffccff00,0xfcfcfcfcf0f0f0f0,0xcccc0000c0c00000,0xfcfcfcfcfcfcfcfc,0xfcf0fcf0fcf0fcf0,0xffcc0000ffc00000,0xff77000077770000,0xf0fcf0f0f0fcf0f0,0xc0c0c0c0cccccccc,0xf000f000ff00ff00,0xaa000000aa0000,0xff00ff00ffccffcc,0xcc000000cc000000,0x3030303030303030],[0x7070707070707070,0xf0f00000f0f0,0xcccccc00cccccc,0xfcfcf0f0fcf0f0f0,0x3300ff00ff00ff00,0xcc0000ffff0000,0xfff0fff00000fff0,0xf3f3f0f0fffff0f0,0xffff000033330000,0xcc00cc00000000,0xc000c000c000c,0xcccccccc00cc00cc,0xffffffffcc00cc00,0xffffffff00cc00cc,4042322160,0xfafafafafafafafa],[0xaa00aa00aa00aa,0xfc00f000fc00f0,0x3030f0f03030f0f0,0xf0fff0f0f0fff0f0,0xfcfcf0f000000000,0xfffff0f0f0f0f0f0,0xff0f0f0fff000000,0x8888000000000000,0x88880000aaaaaaaa,0xf0f00000f000000,0x2222222222222222,0xff0fff00ff0fff00,0xffccff0000000000,0xcfcccfcc0f000f00,0xfffff0f0fff0f0f0,0xaa0000aaaa0000],[2290614272,0xffcc0000ffcc0000,0xffccffcccccccccc,0xff00fff0f0f0f0,0xfffffffffff00000,0xf0f0f0f0f000f000,0xff00ff00ffffff00,0xffffffff00cc0000,0x5050505050505050,0xffff0f00ffff0f00,0x8888808088888080,0x3300ff003300ff00,0xaaaaaa00aaaaaa,0xfffcf0f0fffcf0f0,0xf0fffff0f00ff00,0xf0f0f0f0f000000],[0xf0f0f0f0fcfcfcfc,0xccccc000ccccc,0x3333ffff3300ff00,0xaa88aa00aa88aa00,0x33003300ff00ff00,0xff0fff0f00000000,0xfcf0f0f0fcf0f0f0,0xf0fff0ff00000000,0xf0f0f0f000000000,0x4444444444444444,0xffccffccffccffcc,0xccc0ccc0ccc0ccc,0xcccccc00cccccc00,0x88008800880088,0xff00f000ff00f0,0xcccc00cccccc00cc],[0xffc0ffc0ffc0ffc0,0x33ff000033ff0000,0xfff3f0f0fff3f0f0,0x30f0f000f0f0f0,0xfffcfff0fff0fff0,0xc0c0c000c0c0c,0xaaaaaaaa88880000,0xffff000000ff0000,0xfffffffff0f00000,0xff550000ff550000,0xffff0000fff00000,0xffffffffcccc0000,0xff00ff000000ff00,0xaa00aa00aa00aa00,0x8080808080808080,0x8800880088008800],[0xaaaaa0a0aaaaa0a0,0xff30f0f0fff0f0f0,0x880000aaaaaaaa,0x44440000cccc0000,0xfcf0f000fcf0f0,0xcc00ff000000ff00,0xffcc000000000000,0xcccccccc4444cccc,0xccc0c0c0ccc0c0c0,0xc0000000c0000,0x3330f0f03330f0f0,0xaa00aaaaaa00aa,0xcc00cccccc00cc,0xffffff00ff00ff00,0xffffffffcc000000,0xffffffff3300ff00],[0xff00ff0033003300,0xf0000ffff0000,0xcc00cc00cccccccc,0x3300330033003300,0xff0aff0aff0aff0a,0xf8f8f8f8f8f8f8f8,0x7777707077777070,0xfff00000fff0,0xf0ff0000f0ff0000,0xcfcc00000f000000,0xcccc000044440000,0xff000000ff0f0000,0x33000000ff000000,0xcccf0f0f00000000,0xfff3fff3f0f0f0f0,0xfffcfffcfff0fff0],[0xffccffccffc0ffc0,0xff330000ffff0000,0x88000088880000,0xcfcc0f000f000f00,0xff55000055550000,0xff000000ffcc0000,0x33bb0000bbbb0000,0xf0000000f000000,0xfff00000ffff0000,0xc000c0c0c0c0c,0xffffffff00ff0000,0xfff0fff0ff00ff00,0xff00ff000f000f00,0xf0f00000f0ff0000,0xffaaff00ff00ff00,0xf0f0f0f0c000c00],[0xcf0fcf0fcc00cc00,0x880088aaaaaaaa,0xcc44cc4444444444,0xc0c00000cccc0000,0xf000f0fff0fff0,0xff00ff00ff00,0xcccccccccccc,0xaa000000aa000000,0xff00ff00f000f000,0xb0b0b0b0b0b0b0b0,0xff003300ff003300,0xffffc0c0ffffc0c0,0xaaaa0000aaaa,0xfffffff0fffffff0,0xcc00cccccc00cccc,0xff000f00ff000f00],[0x7700770077007700,0xffff8888ffff8888,0xccfcf0f000f0f0f0,0xff00ff00ff88ff00,0x3000f000f000f00,0xcccc0000ff00ff00,0xff33ffffff000000,0x888a0a0a888a0a0a,0x4444cccccccccccc,0xffff000077770000,0xff33fffff030f0f0,0xf0c0f000f000f00,0xff44ffcc4444cccc,0xff00fffff0fff0,0x88000000880000,0xf0f0f0f0fcfcf0f0],[0xf0f0f00000f00,0x8888000088aa00aa,0xc0cc0000c0cc0000,0xcccc000000cc0000,0xfffffffff000f000,0xcccccccc00c000c0,0xc0ccccc0000cccc,0xf0f0f000f000f00,0xffffffff00aa0000,0xff00ff00ffaaff00,0xff55ffff00000000,0xccccccccccc0ccc0,0xffffffffc0c0c0c0,0x33ffffff00000000,0xccff00ff00000000,0xf000f000ff00f0],[0xf00ff000000ff00,0xf0000000f0000,13369548,0xff000000000000,0xf2f2f2f2f2f2f2f2,0xd0d0d0d0d0d0d0d0,0x3232323232323232,0xffffcc00ffffcc00,0xffff3030ffff3030,0xf0f0c0c0f0f0c0c0,0xffffccccffffcccc,0xffff00f0ffff00f0,0xcc444444cc444444,0xf0f0fff0f0f0fff0,0xa8a8a0a0a8a8a0a0,0x3f003f003f003f00],[0xc0f00000c0f00,0xf0f0ffff0f0f0,0xfff30000f3f30000,0xc0cffff0c00ff00,0xfff3f3f300000000,0xc0c0ccccccccc,0xffff000055550000,0xf000ffff0fff0,0xff88ff00ff00ff00,0x77770000ffff0000,0xfffcfff0ff00ff00,0xf000000ffff0000,0xccff0000ccff00,0x3330fff0fff0fff0,0xcccc0000ccc00000,0xaaaaaaaaaaa00000],[0xa000a0a0a0a0a0,0xfff30000fff30000,0x333300003f3f0000,0xfff00000f0f00000,0x3333000033ff0000,0xf0f00000fff00000,0xffffffffaa000000,0x55ffffff00000000,0xf0f0f0f000c000c,0x22220000aaaa0000,0x33303330fff0fff0,0x22aa22aaaaaaaaaa,0xfff0000000000000,4293918720,0xfffff00000000,0xff33ff0033330000],[0xaa00aa88aa88aa,0xaaaaaaaaaaaaaa,0xcccccccccccccc,0xaa0000aaaaaaaa,0xcc0000cccccccc,0xff33000033330000,0xf000f000ff00f000,0xf0000000ff000000,0xfff0ff00ffffff00,0xf0000000ff0000,0xfff0fff0fffffff0,0xc0c0c0ccccccccc,0xcc00cc0000000000,0xfff0fff0f000f00,0xff00000000000000,0xff00ffff00000000],[0xf0f0f0fff00ff00,0xf000f0f0f0f0f0,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0xcececececececece,0xf4f4f4f4f4f4f4f4,0x4c4c4c4c4c4c4c4c,0xeaeaeaeaeaeaeaea,0x5454545454545454,0xdcdcdcdcdcdcdcdc,0xaaa0aaa0aaa0aaa0,0xfffffcf0fffffcf0,0xfcf00000fcf0,0x33ff30f033ff30f0,0xc0c00000c0c,0xff00f000ff00f000],[0xff88ff88ff88ff88,0xf0faf0faf0faf0fa,0xaa0aaa0aaa0aaa0a,0x30f030f030f030f0,0x8a8a00008a8a,0xff003000ff0030,0xa0a08080a0a08080,0xfff0ffc0fff0ffc0,0xf0f03030f0f03030,0xf0f0f000f0f0f000,0xfc00f000fc00f000,0xfffcfff0fffcfff0,0x3000f0003000f00,0x3333ff003333ff00,0xcccc000ccccc000c,0xcccc0c00cccc0c00],[0x3330fff03330fff0,0x3f3f00003f3f0000,0xffff00ccffff00cc,0xf0fff000f0fff00,0x3333303033333030,0xff0f0000ff0f0000,0xff00fff0ff00fff0,0xf000ff00f000ff00,0xf7f0f7f0f7f0f7f0,0xcccc0c0ccccc0c0c,0xf0f0a0a0f0f0a0a0,0x8888000088800000,0xffcc0000ff440000,0x30f0f00030f0f0,0xfffc0000ff000000,0xfffcf0f0ff000000],[0xfcf0f000f0f0f0,0xf3f0f0f0fff0f0f0,0xfff3fffffff0f0f0,0xfffcf0f0f0f0f0f0,0x7774f0f07774f0f0,0xfffcf0f000000000,0xc0000cccc0000,0xcccc0000000c0000,0xaa880000aa800000,0xffccffccff44ffcc,0xfff3ff00f3f30000,0xfff3ff33f0f00000,0xf0cffcc0f00ff00,0xf0c0c0c0f000000,0x5550fff0fff0fff0,0xccc0fff00000fff0],[0xccc0c0c000000000,0xfff0f0f0fffcfcfc,0xfff0f0f033303030,0x333f3f3f00000000,0xccc0c0c0cccccccc,0xfff3fffff0f0f0f0,0xff330000ff000000,0xffccff00ffc0ff00,0xffcc0000ffff0000,0xfff0fff0fffcfff0,0xfff0fff03330fff0,0xfff0f0f03330f0f0,0xfff0f0000ff00,0x44cccccc44cccccc,0xffffffff88000000,0xcc44cccccc44cccc],[0xffffffff00880000,0xfff3ff00fff3ff00,0xfff3fff3ff00ff00,0xf3f3f3f3f300f300,0xf0fc0000f0fc0000,0xfc00fc00f000f0,0xfcfc0000f0f00000,0xff30ff30fff0fff0,0xcf00cf000f000f00,0xf0c0f0c0f000f000,0x33000000ff0000,0xff33ff00ffffff00,0xfcccfcccf000f000,0xccfcccfc00f000f0,0xfcfcccccf0f00000,0xffccccccff000000],[0xccccccccc000c000,0xcccccccc000c000c,0xcccccccc0c000c00,0xffff0f000f000f00,0xccccccccc0c00000,0xfff0ff00f0f00000,0xcc00cc000c000c,0xcc0ccc0ccc00cc00,0xcccccccccc000000,0xcccccccc00cc0000,0xc0c0c0c0ccc0ccc,0xc0c0c0c0c000c00,0xf0ff0000f0f00000,0xcccccc0000cccc,0xccccc0c0c0c0c0c0,0xcccccc00cc00cc00],[0xffccffccff00ffcc,0xc0c0c0c00000c0c,0x5500ff00ff00ff00,0x880000aaaa0000,0xaaaa000022220000,0xcf0f0f0fcc000000,0xcc000000ffff0000,0xfffff0f0f3f3f0f0,0x333f0000333f0000,0xcc000000000000,4291624704,0xc0c0c0c0ccccc0c0,0xfff0fff0fff0,0xccccccccccc00000,0xaaaa0000aaa00000,0xffffff00f0f0f0],[0xa0aa00aaaaaa00aa,0xc0cc00cccccc00cc,0xccccccccccc0c0c0,0xf000f0000000f00,0x8800000088000000,0xff0cff0cff0cff0c,0xf3f3f3f300000000,0x30303030f0f0f0f0,0xcc0ccc0ccc0ccc0c,0xcccccccc0c0c0c0c,0xaaaa0000aa000000,0x3f3f3f3f00000000,0x3f3f3f3f3f003f00,3422604288,0x88aa00aa88aa00aa,0xff00ff00cc0000],[0xcc000000cccc0000,0xf000f000f0f0f0f0,0xf00ff000f00ff00,0xf0fffff00000000,0xcc00cc00ccc0ccc0,0xfff0f0f0f0f0f0f0,0xc0c0c0c0c0ccc0cc,0xecececececececec,0xc8c8c8c8c8c8c8c8,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0xaaa0aaa0aaa0aaa],[0xfcccfcccfcccfccc,0x3330333033303330,0xe0e0e0e0e0e0e0e0,0xaa88aa88aa88aa88,0xaa88aa00aa88aa,0xf0000000f00,0xff08ff08ff08ff08,0xff70ff70ff70ff70,0x808080808080808,0xffa0ffa0ffa0ffa0,0xf0c0f0c0f0c0f0c,0xffffa0a0ffffa0a0,0xf0f05050f0f05050,0x22aa22aa22aa22aa,0x74fc70f074fc70f0,0x7474707074747070],[0xaa88aa80aa88aa80,0xffff8800ffff8800,0xffff0088ffff0088,0xff88ff00ff88ff00,0xff00ff88ff00ff88,0x88888800888888,0xffc0c0c0ffc0c0c0,0x3f3f3f003f3f3f00,0xc0c0ffc0c0c0ffc0,0xf0f0c000f0f0c00,0xcf0fcc00cf0fcc00,0xa0a8a0a8a0a8a0a8,0xf0f000c0f0f000c,0x88aaaa0088aaaa,0xff33f030ff33f030,0xfcf00cc0fcf00cc],[0xf0c0f000f0c0f00,0xcfcc0f00cfcc0f00,0xf0fff000f0fff0,0x8088808880888088,0xffccffc0ffccffc0,0xcc00c000cc00c0,0x888800008888,0xf0f0fcfcf0f0fcfc,0xff00ffccff00ffcc,0xfffff000fffff000,0xfff00000fff0000,0xc0c0ccccc0c0cccc,0x8f008f008f008f00,0xffff7070ffff7070,0xf0f08080f0f0808,0x8f888f888f888f88],[0xc0c08080c0c08080,0xff00aa00ff00aa,0x2222aaaa2222aaaa,0xaaaa2222aaaa2222,0xffffaaaaffffaaaa,0x5555000055550000,0x7770f0f0fff0f0f0,0x444c0000444c0000,0xff30fff0fff0fff0,0xcc000f0000000f00,0xf0c0f0c0f000f0c,0xbbbb3333bbb03330,0xfff5f0f0fff5f0f0,0xf5f5f0f0fffff0f0,0xff44ff00ffccff00,0xff880000ff000000],[0xffccff00ff44ff00,0xff000000ff880000,0x8880000088800000,0xccc0000000000000,0xfff0f0f0ccc00000,0xf0f0f000c0000,0xccc00000fff0f0f0,0x333fffff00000000,0xffffffff3330f0f0,0x3333ffff3330f0f0,0xff00fffff00000,0xf000ffff00000,0xffffffff00000,0xff00fffff000f0,0xff0ff0000ffff00,0xff00ff000ff0ff0],[0xf0f0f0f0a000000,0x55ff000055ff0000,0xaf0f0f0faa000000,0xf0f0f0f000a0000,0xfff5fffff0f0f0f0,0xfffafff0fff0fff0,0xf0a0f000f000f00,0xafaa0f000f000f00,0xfff0fff0fffafff0,0xfff0fff05550fff0,0xcc44cccc4444cccc,0x4400cc4444cccc,0x5555000055ff0000,0x55550000ff550000,0xf0fffff0c00cc00,0xcf0f0000cc000000],[0xf0f0c000c000c00,0xff3f0f0fff330000,0x44cc000044cc0000,0x77ff000077ff0000,0x77ffffff00000000,0xcc440000cc440000,0xff770000ff770000,0xff77ffff00000000,0x30f0f0f00000000,0xf0f0f0f0c000000,0xf0f0f0f000c0000,0xff33ffffcc000000,0xfcf0f0f00cc0000,0xffff000033000000,0x33000000ffff0000,0xffc0ff00ffccff00],[0xcc44000044440000,0xccccffffccc0fff0,0xff0f0000ff030000,0xf0f0f000f030f00,0xf00ff00ff000f000,0xffffffffa0a0a0a0,0x88cccc8888cccc,0xc0ccc0ccccccc0cc,0x22aa000022aa0000,0xaa220000aa220000,0xaaa00000aaa00000,0xaaaa0000a0a00000,0xa0a00000aaaa0000,0xaaaa000000aa0000,0xaa000000aaaa0000,0xff00ff00c000c0],[0xff3fff3fff00ff00,0xffc0ffc0c0c0c0c0,0xc0c0c0c0ffc0ffc0,0xc0ffc0ffc0c0c0c0,0xff00ff000c000c,0xfcf00000fcf00000,0xffffffff30f030f0,0xcf0fcf0f00000000,0xf3fff3fff0f0f0f0,0xfcf0cc00fcf0cc00,0xfcf0fcf0cc00cc00,0x33ff33ff30f030f0,0xcc00cc00fcf0fcf0,0xffffcc00cc00cc00,0xcc00cc00ffffcc00,4244435184],[0xffccff00cccc0000,0xf3f0f3f0fff0fff0,0xf000f000fc00fc,0xf0f00000fcfc0000,0xf000f000f0c0f0c,0xfff0fff0f3f0f3f0,0xffffff00ff33ff00,0xf0fff0fff000f000,0xfff0fff000f000f0,0xfffffff0fff0fff0,0xf000f00ffff0f00,0xccc0cc00ccc0cc00,0xff00ff00f00000,0xff0fffffff00ff00,0xf0f00000fff0ff00,0xf0ff00fff0f00000],[0xff0fff00ff00ff00,0xccc0ccc0cc00cc00,0xf0f0f0f0ff00ff00,0xff000000f00000,0xff00ff00f0f0f0f0,0xcc00cc00cc0ccc0c,0xcccc0c0ccccc,0xffffff00fff0ff00,0xf0fffffff0f0f0f0,0xf0fff0f0f0f0f0f0,0xf0f0f0f000f0000,0xf0f0f0f0f0fff0f0,0xfff0fffff0f0f0f0,0xc000c0c0c0c0c0,0xccc0ccc0c0c0c0c0,0xf00000f0f0000],[0xcccc00cccccc,0xff00f000f000f0,0xf0f0fff0fff0fff0,0xcc00cc00cccccc00,0xf000f000f0f0f00,0xfff0fff0f0f0fff0,0xf300f300f300f300,0xffffffff0c0c0c0c,0xfff0fff00000000,0xf000f0000000000,251662080,0xf0f000000000000,0xf000f00ff00ff00,16711680,0xf0f0f0f000f000f0]]
def WP:=[[16,17,20,21,0,18,22,19,6,23,24,5,26,7,25,27],[29,4,30,31,28,3,33,34,35,2,36,37,32,38,40,41],[39,42,43,45,47,48,46,49,44,50,51,54,55,52,8,56],[57,58,53,61,63,60,59,68,62,71,72,73,64,70,65,69],[75,77,74,76,67,78,80,81,79,82,83,88,84,91,92,66],[85,86,93,94,90,95,96,97,98,89,99,100,101,87,103,104],[106,107,108,109,110,111,112,102,114,115,118,119,120,121,122,123],[124,125,127,105,126,132,133,135,136,137,128,138,140,142,143,144],[145,146,147,148,130,149,150,131,152,139,153,154,155,117,141,158],[159,160,129,161,162,163,164,167,168,116,169,170,134,172,113,173],[174,165,175,176,177,178,179,180,181,182,184,171,185,186,187,188],[189,190,166,191,192,193,194,195,196,197,200,201,203,204,205,206],[207,209,210,211,213,214,215,183,156,199,219,220,221,202,222,223],[224,225,226,227,228,229,212,230,231,151,232,233,234,235,236,198],[238,216,217,157,218,240,241,242,243,245,246,247,208,248,249,250],[251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266],[237,267,268,271,272,273,274,276,277,278,279]]
def s0T:=0x6e6e6e6e6e6e6e6e
def s0E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6],[0,4,7])
def s0C1:=t16 s0t.cuts
def s0P:=[[0,1,2,3]]
def s0d1:=mD WD WP 6 14 [0x2fd1824fd18334]
def s0x1:=t16 s0d1
def s0d2:=mD WD WP 12 21 [0xf2a234f28be2dabac02ba]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 4:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s0C1
 have l1:=lSF2 s0d1 0 [] (dH s0P 0 0 []) c (LN0 true s0T 0)
 have l2:=lSF2 s0d2 2 s0x1 (dH s0P 2 2 [1]) c l1
 have l3:=lSF2 s0d3 4 s0x2 (dH s0P 4 4 [291]) c l2
 exact lSr2 s0B l3
def s1T:=0x3e3e3e3e3e3e3e3e
def s1E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 14 [0x3fd1444fd18404]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 15 24 [0x3f3604f603ba30f554f28304]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 4:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s1C1
 have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
 have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1
 have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2
 exact lSr2 s1B l3
def s2T:=0x1818181818181818
def s2E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s2C1:=t16 s2t.cuts
def s2P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s2d2:=mD WD WP 52 115 [0x9f360423fd144423fd145423fd18542fd119342fd21704fd1862ba2fd218bafd1462baf28f6f343fd18704fd2193bafd21abefd188bec0f4324]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 44 71 [0x9230423f36b6f6023b6f80bef2abe230f554f282304f6fbe2daba230f3b4c02304f43be]
def s2x3:=t16 s2d3
def s2d4:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 5:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s2C1
 have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
 have l3:=lSF2 s2d3 15 s2x2 (dH s2P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s2d4 12 s2x3 (dH s2P 12 13 [38780996754096]) c l3
 exact lSr2 s2B l4
def s3T:=0x7e7e7e7e7e7e7e7e
def s3E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s3B:bOK s3T R3 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,6],[0,7])
def s3C1:=t16 s3t.cuts
def s3P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s3d2:=mD WD WP 51 114 [0x9f360423fd144423fd145423fd18542fd11934f2a3f5542fd184042fd182ba2fd189bafd21b2ba2daf3b4fd21c304fd183befd21dbefd21ebe]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 44 71 [0x9230423f36b6f6023b6f80bef2abe230f554f282304f6fbe2daba230f3b4c02304f43be]
def s3x3:=t16 s3d3
def s3d4:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R3 s3T 5:=by
 have tp:TP true R3 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s3T s)
 have c:=mDC2 s3B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s3C1
 have l2:=lSF2 s3d2 0 [] (dH s3P 0 0 []) c (LN0 true s3T 1)
 have l3:=lSF2 s3d3 15 s3x2 (dH s3P 18 22 [0x345611789a22b0b1b2b3]) c l2
 have l4:=lSF2 s3d4 12 s3x3 (dH s3P 12 13 [57544366727856]) c l3
 exact lSr2 s3B l4
def s4T:=0xacacacacacacacac
def s4E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s4C1:=t16 s4t.cuts
def s4P:F (F Nat):=[]
def s4d2:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 3:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s4C1
 have l2:=lSF2 s4d2 0 [] (dH s4P 0 0 []) c (LN0 true s4T 1)
 exact lSr2 s4B l2
def s5T:=0x1bb81bb81bb81bb8
def s5E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s5B:bOK s5T R4 s5E=true:=by decide +kernel
def s5Z:=[(13107,4,[2,3,0],false),(43690,4,[1,2,3],false),(61455,5,[0,1,2],false),(39321,5,[0,2,3],false),(3855,3,[0,3,1],false),(255,3,[0,2,1],false),(65280,3,[2,1,0],true),(61680,3,[3,1,0],true)]
def s5C:=uC [0,4160,1,65602,36928,68162,66626,3,69186,4,2,5,6,7,33345,66113]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
def s5C1:=t16 s5t.cuts
def s5P:=[[0,2,9,3,7,11,12,10,13,5,1,6,8,16,17,18],[19,20,21,22,23,4,24,25,14,15,26,27]]
def s5d4:=mD WD WP 66 115 [0xf2a23f3b14f2a231b34f28f432314f91230f924f91230b34f56fad230423f2bf3b1423f2b0f924fd21f23014230fd220b0fd18a230b0fd221be]
def s5x4:=t16 s5d4
def s5d5:=mD WD WP 44 69 [0xf2a23014f28bef91bef56be230f3bb0f43230b02301f924fad2301423f2bb62301b34]
def s5x5:=t16 s5d5
def s5d6:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R4 s5T 7:=by
 have z:∀ s∈s5Z,SP true R4 s5T s:=zS 0 s5B s0B s0L (zS 1 s5B s1B s1L (zE 2 3 s5B s2B s2L (zE 0 1 s5B s3B s3L (zS 0 s5B s4B s4L (zS 0 s5B s4B s4L (zS 8 s5B s4B s4L (zS 4 s5B s4B s4L (zN))))))))
 have tp:TP true R4 s5T s5t:=mTP2 z
 have c:=mDC2 s5B tp 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,128,256,512,2048,4096] [1,2,4,64,1024,8192,16384,32768] s5C1
 have l4:=lSF2 s5d4 0 [] (dH s5P 16 19 [0xa130ba1399b04140b1]) c (LN0 true s5T 3)
 have l5:=lSF2 s5d5 12 s5x4 (dH s5P 212 121 [0x21024e0200112735aa1121b22b3321044011366721e08b48b051054e0500273211ba1e051b55b6351044038621151e06b76b0bd0b28484141810e020200b8976,0x63411420e027352b402002b1be0b56464141610e0505b992638004114502732005b705005b121bb10bc02b82b953e127733b38b66bf161060c02773e3]) c l4
 have l6:=lSF2 s5d6 10 s5x5 (dH s5P 24 34 [0x140b21b31b41b510b60b70b80b9bbbc77]) c l5
 exact lSr2 s5B l6
def s6T:=0x2afc2afc2afc2afc
def s6E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s6B:bOK s6T R4 s6E=true:=by decide +kernel
def s6Z:=[(43690,5,[1,2,3],false)]
def s6C:=uC [0]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
def s6C1:=t16 s6t.cuts
def s6P:=[[0]]
def s6d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R4 s6T 6:=by
 have z:∀ s∈s6Z,SP true R4 s6T s:=zS 1 s6B s3B s3L (zN)
 have tp:TP true R4 s6T s6t:=mTP2 z
 have c:=mDC2 s6B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,32,64,128,512,2048,8192] [1,2,256,1024,4096,16384,32768] s6C1
 have l5:=lSF2 s6d5 0 [] (dH s6P 2 5 [61312]) c (LN0 true s6T 4)
 exact lSr2 s6B l5
def s7T:=0x888fff00888fff0
def s7E:=[(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem s7B:bOK s7T R5 s7E=true:=by decide +kernel
def s7Z:=[(2863311530,6,[1,2,3,4],false)]
def s7C:=uC [0]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,19,23,27],[0,1,2,3,16,17,18,20,21,22,24,25,26,28,29,30,31])
def s7C1:=t16 s7t.cuts
def s7P:=[[0]]
def s7d6:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R5 s7T 7:=by
 have z:∀ s∈s7Z,SP true R5 s7T s:=zS 1 s7B s6B s6L (zN)
 have tp:TP true R5 s7T s7t:=mTP2 z
 have c:=mDC2 s7B tp 1 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,8388608,134217728] [1,2,4,8,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s7C1
 have l6:=lSF2 s7d6 0 [] (dH s7P 2 5 [61425]) c (LN0 true s7T 5)
 exact lSr2 s7B l6
def s8T:=0x388038803880388
def s8E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s8B:bOK s8T R4 s8E=true:=by decide +kernel
def s8Z:=[(42405,5,[0,1,3],false)]
def s8C:=uC [0]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
def s8C1:=t16 s8t.cuts
def s8P:=[[0]]
def s8d4:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R4 s8T 5:=by
 have z:∀ s∈s8Z,SP true R4 s8T s:=zE 0 2 s8B s2B s2L (zN)
 have tp:TP true R4 s8T s8t:=mTP2 z
 have c:=mDC2 s8B tp 1 4095 4 12 4096 68736258049 0xffffffffffff [8,128,256,512] [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768] s8C1
 have l4:=lSF2 s8d4 0 [] (dH s8P 2 3 [229]) c (LN0 true s8T 3)
 exact lSr2 s8B l4
def s9T:=0x2828282828282828
def s9E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s9B:bOK s9T R3 s9E=true:=by decide +kernel
def s9t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5],[0,1,2,4,6,7])
def s9C1:=t16 s9t.cuts
def s9P:=[[0,1,2,3]]
def s9d1:=mD WD WP 6 12 [0x9f2a4f28f604]
def s9x1:=t16 s9d1
def s9d2:=mD WD WP 12 20 [0x9204f60bef2a234f28be]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R3 s9T 4:=by
 have tp:TP true R3 s9T s9t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s9T s)
 have c:=mDC2 s9B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s9C1
 have l1:=lSF2 s9d1 0 [] (dH s9P 0 0 []) c (LN0 true s9T 0)
 have l2:=lSF2 s9d2 2 s9x1 (dH s9P 4 4 [257]) c l1
 have l3:=lSF2 s9d3 4 s9x2 (dH s9P 4 4 [291]) c l2
 exact lSr2 s9B l3
def s10T:=0x8b808b808b808b8
def s10E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s10B:bOK s10T R4 s10E=true:=by decide +kernel
def s10Z:=[(43605,5,[0,1,2],false)]
def s10C:=uC [0]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10P:=[[0]]
def s10d4:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R4 s10T 5:=by
 have z:∀ s∈s10Z,SP true R4 s10T s:=zE 0 3 s10B s2B s2L (zN)
 have tp:TP true R4 s10T s10t:=mTP2 z
 have c:=mDC2 s10B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,16,32,128,2048] [1,2,4,64,256,512,1024,4096,8192,16384,32768] s10C1
 have l4:=lSF2 s10d4 0 [] (dH s10P 2 3 [225]) c (LN0 true s10T 3)
 exact lSr2 s10B l4
def s11T:=0x2e2e2e2e2e2e2e2e
def s11E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s11B:bOK s11T R3 s11E=true:=by decide +kernel
def s11t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s11C1:=t16 s11t.cuts
def s11P:F (F Nat):=[]
def s11d2:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R3 s11T 3:=by
 have tp:TP true R3 s11T s11t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s11T s)
 have c:=mDC2 s11B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s11C1
 have l2:=lSF2 s11d2 0 [] (dH s11P 0 0 []) c (LN0 true s11T 1)
 exact lSr2 s11B l2
def s12T:=0x88b088b088b088b0
def s12E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s12B:bOK s12T R4 s12E=true:=by decide +kernel
def s12Z:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
def s12C:=uC [0,1]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
def s12C1:=t16 s12t.cuts
def s12P:=[[2,0,1,3]]
def s12d3:=mD WD WP 9 12 [0x93014f0623b6]
def s12x3:=t16 s12d3
def s12d4:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R4 s12T 5:=by
 have z:∀ s∈s12Z,SP true R4 s12T s:=zS 1 s12B s4B s4L (zS 4 s12B s11B s11L (zN))
 have tp:TP true R4 s12T s12t:=mTP2 z
 have c:=mDC2 s12B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,2048,32768] [1,2,4,8,64,256,512,1024,4096,8192,16384] s12C1
 have l3:=lSF2 s12d3 0 [] (dH s12P 0 0 []) c (LN0 true s12T 2)
 have l4:=lSF2 s12d4 2 s12x3 (dH s12P 4 4 [291]) c l3
 exact lSr2 s12B l4
def s13T:=0x2c2c2c2c2c2c2c2c
def s13E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s13B:bOK s13T R3 s13E=true:=by decide +kernel
def s13t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s13C1:=t16 s13t.cuts
def s13P:=[[0,1,2,3]]
def s13d1:=mD WD WP 6 14 [0x3fd2224fd18904]
def s13x1:=t16 s13d1
def s13d2:=mD WD WP 11 22 [0x3f3604f603baf2abef6fbe]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R3 s13T 4:=by
 have tp:TP true R3 s13T s13t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s13T s)
 have c:=mDC2 s13B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s13C1
 have l1:=lSF2 s13d1 0 [] (dH s13P 0 0 []) c (LN0 true s13T 0)
 have l2:=lSF2 s13d2 2 s13x1 (dH s13P 2 2 [1]) c l1
 have l3:=lSF2 s13d3 4 s13x2 (dH s13P 4 4 [291]) c l2
 exact lSr2 s13B l3
def s14T:=0xab80ab80ab80ab8
def s14E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s14B:bOK s14T R4 s14E=true:=by decide +kernel
def s14Z:=[(255,3,[0,2,1],false),(43690,4,[1,2,3],false),(13107,4,[0,2,3],false)]
def s14C:=uC [0,66113,2,1]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
def s14C1:=t16 s14t.cuts
def s14P:=[[2,0,1,5,3,4,6]]
def s14d3:=mD WD WP 9 18 [0xfd22301f924f0620b6]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 17 22 [0x201f9242301b34f0623014]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R4 s14T 6:=by
 have z:∀ s∈s14Z,SP true R4 s14T s:=zS 0 s14B s4B s4L (zS 1 s14B s1B s1L (zS 0 s14B s13B s13L (zN)))
 have tp:TP true R4 s14T s14t:=mTP2 z
 have c:=mDC2 s14B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,32,128,512,2048] [1,2,4,64,256,1024,4096,8192,16384,32768] s14C1
 have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
 have l4:=lSF2 s14d4 2 s14x3 (dH s14P 9 9 [4917899523]) c l3
 have l5:=lSF2 s14d5 3 s14x4 (dH s14P 24 25 [0x202424212410e11050011361]) c l4
 exact lSr2 s14B l5
def s15T:=0x188018801880188
def s15E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s15B:bOK s15T R4 s15E=true:=by decide +kernel
def s15Z:=[(3855,5,[0,1,3],false)]
def s15C:=uC [0]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
def s15C1:=t16 s15t.cuts
def s15P:=[[0]]
def s15d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R4 s15T 6:=by
 have z:∀ s∈s15Z,SP true R4 s15T s:=zS 0 s15B s2B s2L (zN)
 have tp:TP true R4 s15T s15t:=mTP2 z
 have c:=mDC2 s15B tp 1 8191 3 13 8192 67117057 549755813887 [8,128,256] [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768] s15C1
 have l5:=lSF2 s15d5 0 [] (dH s15P 2 5 [61376]) c (LN0 true s15T 4)
 exact lSr2 s15B l5
def s16T:=0x8b008b008b008b0
def s16E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s16B:bOK s16T R4 s16E=true:=by decide +kernel
def s16Z:=[(43690,4,[1,2,3],false),(43605,5,[0,1,2],false),(52275,4,[0,2,1],false),(52428,4,[0,2,3],false)]
def s16C:=uC [0,66625,2,3]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
def s16C1:=t16 s16t.cuts
def s16P:=[[0,3,2,5,1,4,6,7]]
def s16d3:=mD WD WP 10 15 [0xf812014f06c3234]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 20 27 [0x23f2b0142301b34f0623014c3be]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R4 s16T 6:=by
 have z:∀ s∈s16Z,SP true R4 s16T s:=zS 1 s16B s13B s13L (zE 0 3 s16B s2B s2L (zE 1 3 s16B s13B s13L (zS 2 s16B s9B s9L (zN))))
 have tp:TP true R4 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [16,32,128,2048] [1,2,4,8,64,256,512,1024,4096,8192,16384,32768] s16C1
 have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
 have l4:=lSF2 s16d4 2 s16x3 (dH s16P 10 10 [17804828979]) c l3
 have l5:=lSF2 s16d5 4 s16x4 (dH s16P 12 14 [297494720435047]) c l4
 exact lSr2 s16B l5
def s17T:=0x888b8000888b80
def s17E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,3,19)]
theorem s17B:bOK s17T R5 s17E=true:=by decide +kernel
def s17Z:=[(3435934515,5,[0,1,2,3],false),(202116108,4,[0,3,4],false),(3284386755,5,[0,1,3,4],false),(65535,5,[0,1,3,2],false),(2863311530,6,[1,2,3,4],false),(2290649224,4,[2,3,4],false),(2863289685,6,[0,1,2,3],false),(65280,3,[2,1,0],true),(252645135,6,[0,1,3,4],false)]
def s17C:=uC [38305920,1,32834,3,4,5,32832,32835,100932,66117,42532996,37440,99398,7,134318724,4751494,106007172,102984,103491,2,0,102980,103496,103492,8]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[7,8,9,11,15,19,23],[0,1,2,3,4,5,6,10,12,13,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
def s17C1:=t16 s17t.cuts
def s17P:=[[1,3,13,4,5,8,25,27,28,29,26,7,30,33,35,37],[11,31,32,9,34,40,41,24,0,6,36,38,12,42,20,21],[23,39,16,17,22,2,10,14,15,18,19,43,44]]
def s17d3:=mD WD WP 29 57 [0x915fd18b4fd18c9154f009cfd749fd11a1b6f00fd18d234fd22431d74]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 95 33 [0x9cff611549ba9015fd14749cf15d749cf05dd4f009cf05490fd11a1b0f1791d74f17f009014fd18e915d74f00931b09f8201542315fd18b4fd18c23154fd18db,0xef002cf3d7423fd11a1b0f0023fd18fb0]
def s17x4:=t16 s17d4
def s17d5:=mD WD WP 115 44 [0x9cf0154f179ba9315d7493015dd4f009301542cf3f61b02ba23015fd14742cf315d742cf305dd4f002cf3054230fd11a18f17231d74f17f00230142f0e315d74,0xfd18e2baf00231823fd18f15b0fd22523b62f8230154]
def s17x5:=t16 s17d5
def s17d6:=mD WD WP 34 45 [0x9301542cfbec42baf17be2315d7423015dd4f00230154]
def s17x6:=t16 s17d6
def s17d7:=mD WD WP 6 6 [2294100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17L:Lw true R5 s17T 8:=by
 have z:∀ s∈s17Z,SP true R5 s17T s:=zE 1 4 s17B s8B s8L (zS 2 s17B s9B s9L (zE 1 2 s17B s10B s10L (zS 0 s17B s12B s12L (zS 1 s17B s14B s14L (zS 3 s17B s1B s1L (zE 0 4 s17B s15B s15L (zS 8 s17B s11B s11L (zS 0 s17B s16B s16L (zN)))))))))
 have tp:TP true R5 s17T s17t:=mTP2 z
 have c:=mDC2 s17B tp 25 33554431 7 25 33554432 (oL [0x4000002000001,1099511660544,1073741856]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) [128,256,512,2048,32768,524288,8388608] [1,2,4,8,16,32,64,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s17C1
 have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
 have l4:=lSF2 s17d4 6 s17x3 (dH s17P 23 28 [0x6a6bd6778bd80bd7ca6a09798b11]) c l3
 have l5:=lSF2 s17d5 18 s17x4 (dH s17P 133 64 [0x334460a0e17be00809b13300beb600440b0b700b0b250b0b880e1b0b70b9b0b3009bf0be0b1b2b360cb0a00b4c07b4081b5b4c6ba90b1bab63c11bbb8b810b5b,0xb00b80b70e02b500b22cc00b50b9cd2b521100b3c7c72ba2c2210c2c8cebfcf0]) c l4
 have l6:=lSF2 s17d6 20 s17x5 (dH s17P 198 127 [0x30e24e50e460e5a0e470e0b089b0434340600200b10b60e31b7c310020e0b20b9b3433420e412210020e12002022433410e2c322bf0040a0e0210e11b4001c0,0x57005e31e1515e1b20201101b40c60ba01e1bb1c22d020e08c4c42c43c13b92d102011020c81121e12c1332c300202c9011219c5c521c5b321c0c91bb1e0211]) c l5
 have l7:=lSF2 s17d7 7 s17x6 (dH s17P 40 48 [0x36003303303e113310e1a07010800bc0bc0bc90bc11b1b61]) c l6
 exact lSr2 s17B l7
def s18T:=0x8282828282828282
def s18E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s18B:bOK s18T R3 s18E=true:=by decide +kernel
def s18t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,7],[0,2,3,4,5,6])
def s18C1:=t16 s18t.cuts
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 12 [0xf2894f60f2a4]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 12 20 [0x9204f60bef2a234f28be]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R3 s18T 4:=by
 have tp:TP true R3 s18T s18t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s18T s)
 have c:=mDC2 s18B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s18C1
 have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
 have l2:=lSF2 s18d2 2 s18x1 (dH s18P 4 4 [272]) c l1
 have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2
 exact lSr2 s18B l3
def s19T:=0xbcbcbcbcbcbcbcbc
def s19E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s19B:bOK s19T R3 s19E=true:=by decide +kernel
def s19t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,4,5,7],[0,1,6])
def s19C1:=t16 s19t.cuts
def s19P:=[[0,1,2,3]]
def s19d1:=mD WD WP 6 12 [0xf4434fd18604]
def s19x1:=t16 s19d1
def s19d2:=mD WD WP 10 19 [0x9304f80bef2abef6fbe]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R3 s19T 4:=by
 have tp:TP true R3 s19T s19t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s19T s)
 have c:=mDC2 s19B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s19C1
 have l1:=lSF2 s19d1 0 [] (dH s19P 0 0 []) c (LN0 true s19T 0)
 have l2:=lSF2 s19d2 2 s19x1 (dH s19P 2 2 [1]) c l1
 have l3:=lSF2 s19d3 4 s19x2 (dH s19P 4 4 [291]) c l2
 exact lSr2 s19B l3
def s20T:=0x782078207820782
def s20E:=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s20B:bOK s20T R4 s20E=true:=by decide +kernel
def s20Z:=[(255,4,[0,1,2],false),(42405,4,[1,3,0],false),(43690,4,[3,1,2],true),(52428,5,[0,2,3],false),(3855,3,[3,0,1],false)]
def s20C:=uC [68190336,4161,5186,33859,32835,32832,65603,3138,66624,73958531,100731523,2,1,4,65600,0,66627,68163,68675,3]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[1,7,8,9,10],[0,2,3,4,5,6,11,12,13,14,15])
def s20C1:=t16 s20t.cuts
def s20P:=[[2,3,5,11,1,13,12,15,0,20,4,28,8,19,23,24],[25,26,27,29,17,21,22,16,33,35,18,6,7,9,10,30],[14,31,32,34,36,37]]
def s20d2:=mD WD WP 4 10 [0xf449fd0f44]
def s20x2:=t16 s20d2
def s20d3:=mD WD WP 48 86 [0xf932fae14920fd2264920fd2274f28f44914f5690fd1904901fd0f4490b690fd19114f5690b349fd192014]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 88 18 [0xf9392014920faeb0fd228920b0f44be9201fd1904f8392014f289b6f56be9201b34f06920142301fd22942301fd0f44230b0f56f283014230fd191b0f56230b3,0x4fd18a23014fd192be]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 25 37 [0x92014f2a23baf28bef56be2301b34f0623014]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 5 5 [143380]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20L:Lw true R4 s20T 7:=by
 have z:∀ s∈s20Z,SP true R4 s20T s:=zS 0 s20B s18B s18L (zE 0 2 s20B s13B s13L (zS 1 s20B s19B s19L (zS 2 s20B s2B s2L (zS 0 s20B s11B s11L (zN)))))
 have tp:TP true R4 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 20 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,128,256,512,1024] [1,4,8,16,32,64,2048,4096,8192,16384,32768] s20C1
 have l2:=lSF2 s20d2 0 [] (dH s20P 1 1 [8]) c (LN0 true s20T 1)
 have l3:=lSF2 s20d3 1 s20x2 (dH s20P 8 9 [41037371396]) c l2
 have l4:=lSF2 s20d4 10 s20x3 (dH s20P 66 91 [0x199404aba201bb2b3b401c0c114404b5b64e0b38811b7400b42b02b0040b800b5b100c2b600b102b1b70b0c30b8]) c l3
 have l5:=lSF2 s20d5 18 s20x4 (dH s20P 137 49 [0x1e09babbb32b4b523033b602033b702b0b8261a11a002c4523a03605c56a1e10026c6c7662731b61160443bdb1b122bc11bc5c865003bcb73e0bd2002be7b0b9,0x7bec90607b9b91b915252e05e000ca511bf2257b8bf002552]) c l4
 have l6:=lSF2 s20d6 6 s20x5 (dH s20P 26 36 [0xb2911b23ba3bb373b33b21b2171b217b4b57]) c l5
 exact lSr2 s20B l6
def s21T:=0x3f808c003f808c
def s21E:=[(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem s21B:bOK s21T R5 s21E=true:=by decide +kernel
def s21Z:=[(2857740885,7,[1,2,0,4],false)]
def s21C:=uC [0]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[2,3,7,15,16,17,18,19,20,21],[0,1,4,5,6,8,9,10,11,12,13,14,22,23,24,25,26,27,28,29,30,31])
def s21C1:=t16 s21t.cuts
def s21P:=[[0]]
def s21d6:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s21L:Lw true R5 s21T 7:=by
 have z:∀ s∈s21Z,SP true R5 s21T s:=zE 0 3 s21B s20B s20L (zN)
 have tp:TP true R5 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 1 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,8,128,32768,65536,131072,262144,524288,1048576,2097152] [1,2,16,32,64,256,512,1024,2048,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s21C1
 have l6:=lSF2 s21d6 0 [] (dH s21P 2 5 [61409]) c (LN0 true s21T 5)
 exact lSr2 s21B l6
def s22T:=0x1a1a1a1a1a1a1a1a
def s22E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s22B:bOK s22T R3 s22E=true:=by decide +kernel
def s22t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s22C1:=t16 s22t.cuts
def s22P:=[[0,1,2,3]]
def s22d1:=mD WD WP 6 14 [0x2fd1194fd18704]
def s22x1:=t16 s22d1
def s22d2:=mD WD WP 13 23 [0x2f3604f802ba2dabaf432ba]
def s22x2:=t16 s22d2
def s22d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R3 s22T 4:=by
 have tp:TP true R3 s22T s22t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s22T s)
 have c:=mDC2 s22B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s22C1
 have l1:=lSF2 s22d1 0 [] (dH s22P 0 0 []) c (LN0 true s22T 0)
 have l2:=lSF2 s22d2 2 s22x1 (dH s22P 2 2 [1]) c l1
 have l3:=lSF2 s22d3 4 s22x2 (dH s22P 4 4 [291]) c l2
 exact lSr2 s22B l3
def s23T:=0x606060606060606
def s23E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s23B:bOK s23T R3 s23E=true:=by decide +kernel
def s23t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2],[0,3,4,5,6,7])
def s23C1:=t16 s23t.cuts
def s23P:=[[0,1,2,3]]
def s23d1:=mD WD WP 6 13 [0xf55f3b4f28c04]
def s23x1:=t16 s23d1
def s23d2:=mD WD WP 16 23 [0x30f554f2830420f3b4c0204]
def s23x2:=t16 s23d2
def s23d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s23L:Lw true R3 s23T 4:=by
 have tp:TP true R3 s23T s23t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s23T s)
 have c:=mDC2 s23B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s23C1
 have l1:=lSF2 s23d1 0 [] (dH s23P 0 0 []) c (LN0 true s23T 0)
 have l2:=lSF2 s23d2 2 s23x1 (dH s23P 4 4 [257]) c l1
 have l3:=lSF2 s23d3 4 s23x2 (dH s23P 4 4 [291]) c l2
 exact lSr2 s23B l3
def s24T:=0x38c038c038c038c
def s24E:=[(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem s24B:bOK s24T R4 s24E=true:=by decide +kernel
def s24Z:=[(21845,4,[1,3,2],false),(43690,4,[1,2,3],false),(50115,4,[0,3,1],false)]
def s24C:=uC [0,1,66112,33345,2,67649,37440,69185,38464]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
def s24C1:=t16 s24t.cuts
def s24P:=[[0,1,4,11,9,10,12,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s24d3:=mD WD WP 17 31 [0xfd1932314fd22abec4fad204f812014]
def s24x3:=t16 s24d3
def s24d4:=mD WD WP 48 68 [0x2da3014230f3bb02cf30b02301f924c423014fadbe23f2bb62301b34f0623014c3be]
def s24x4:=t16 s24d4
def s24d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s24L:Lw true R4 s24T 6:=by
 have z:∀ s∈s24Z,SP true R4 s24T s:=zS 0 s24B s23B s23L (zS 1 s24B s22B s22L (zE 1 2 s24B s13B s13L (zN)))
 have tp:TP true R4 s24T s24t:=mTP2 z
 have c:=mDC2 s24B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff [4,8,128,256,512] [1,2,16,32,64,1024,2048,4096,8192,16384,32768] s24C1
 have l3:=lSF2 s24d3 0 [] (dH s24P 0 0 []) c (LN0 true s24T 2)
 have l4:=lSF2 s24d4 4 s24x3 (dH s24P 34 36 [0x178011024012501310310926a010110b0b1]) c l3
 have l5:=lSF2 s24d5 10 s24x4 (dH s24P 23 32 [0xe210e210010e0452236b2b3b4b5b6b7]) c l4
 exact lSr2 s24B l5
def s25T:=0x8f008f008f008f0
def s25E:=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s25B:bOK s25T R4 s25E=true:=by decide +kernel
def s25Z:=[(43690,4,[1,2,3],false)]
def s25C:=uC [0]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
def s25C1:=t16 s25t.cuts
def s25P:=[[0]]
def s25d4:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s25L:Lw true R4 s25T 5:=by
 have z:∀ s∈s25Z,SP true R4 s25T s:=zS 1 s25B s13B s13L (zN)
 have tp:TP true R4 s25T s25t:=mTP2 z
 have c:=mDC2 s25B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,64,128,2048] [1,2,4,8,256,512,1024,4096,8192,16384,32768] s25C1
 have l4:=lSF2 s25d4 0 [] (dH s25P 2 3 [234]) c (LN0 true s25T 3)
 exact lSr2 s25B l4
def s26T:=0xf80b0000f80b0
def s26E:=[(0,6,7),(1,4,6),(2,0,4),(3,4,12),(4,0,16)]
theorem s26B:bOK s26T R5 s26E=true:=by decide +kernel
def s26Z:=[(2290649224,4,[2,3,4],false),(286331153,4,[2,4,3],false),(5570645,4,[4,1,2],false),(61680,3,[3,1,0],true),(2863311530,6,[1,2,3,4],false),(13369548,4,[0,4,2],false),(4027576335,5,[0,1,4,2],false)]
def s26C:=uC [67648,34368,66625,37441,2,1,3,0,69186,2626,109609092,66113,70287492,5,43615364,105481348,38465,76122244,140085892,104434820,32836,99396,6,68676,100420,100932,101444,101956,102980,4]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[4,5,7,15,16,17,18,19],[0,1,2,3,6,8,9,10,11,12,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
def s26C1:=t16 s26t.cuts
def s26P:=[[6,2,4,5,0,7,13,3,30,31,32,11,33,38,39,8],[9,35,36,34,37,16,41,42,43,44,22,29,12,15,20,40],[21,48,49,50,51,23,53,54,57,60,61,28,1,10,14,17],[18,19,45,46,47,52,24,55,56,25,58,59,26,62,27,63]]
def s26d3:=mD WD WP 9 26 [0xfd194fd195054fd1960fd197b6]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 56 109 [0x930f5754f84930b0f45bb9314f06215fd11b4fd194015fd1484fd19520b6fd196fd14901542fd1490fd197b02fd19801dd4f45231f704]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 198 55 [0x93d4015493015d74f45930154bbbe3015fd22b4f43f2a0154f2a015fd14a43fd22c0154fd11cf43bafd11c015fd14a42015fd11b42da1b354f062da01b0f062d,0xab02da015dd42015fd14842fd14901542fd198baf17f062baf172015dd4f172018f17c8201423015fd14b4f062315d74f45f06231542301f578230b023d401dd,0x4f84230154f842308f45bb2314f452301dd42301f705423fd199018]
def s26x5:=t16 s26d5
def s26d6:=mD WD WP 74 106 [0x930154f2abefd11cbe2dabaf432ba2015fd14a4f17201542301b3b0f062301823d4b623015d74f45230154bbbe23015dd4c8230154]
def s26x6:=t16 s26d6
def s26d7:=mD WD WP 6 6 [2294100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26L:Lw true R5 s26T 8:=by
 have z:∀ s∈s26Z,SP true R5 s26T s:=zS 3 s26B s22B s22L (zS 0 s26B s23B s23L (zS 0 s26B s22B s22L (zS 4 s26B s11B s11L (zS 1 s26B s24B s24L (zS 2 s26B s13B s13L (zE 2 3 s26B s25B s25L (zN)))))))
 have tp:TP true R5 s26T s26t:=mTP2 z
 have c:=mDC2 s26B tp 30 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,128,32768,65536,131072,262144,524288] [1,2,4,8,64,256,512,1024,2048,4096,8192,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s26C1
 have l3:=lSF2 s26d3 0 [] (dH s26P 2 3 [1233]) c (LN0 true s26T 2)
 have l4:=lSF2 s26d4 2 s26x3 (dH s26P 8 8 [344476055]) c l3
 have l5:=lSF2 s26d5 10 s26x4 (dH s26P 246 39 [0x4141821414291414a4141a300311220e041153110044030b4004403350b5001e13003110400225330441100b403044350e1b5011301013e0d20b10e0411b0b00,0xe1b0e00e010e01c10140011c11e0b1100770e25b80031606b644b750e144b96310600d331331003110400b20110c2707e0b277477c20e160baba00ba60e070e2,0x112211008d40e77729d50ef20b30ad677200b30]) c l4
 have l6:=lSF2 s26d6 34 s26x5 (dH s26P 596 69 [0x42312414514141451241341451421241451342e189ab12e1121e03225121212b812213313b6121213b71332e30e12e1121e0312212b91212e0513313b2121213,0xb31332e10e12e3131e0313313c3131313c313e1513313313c413360bbbcbd0e3be604454453e0454545d74503b6434534343453b24b4060e36b403b743453434,0x3453b34454e05b5060e25d8445006b5054453e013113113313d913313e1513313c5131313c513360c60e3c7c860c9262e101224140502b00bb00621034140500,0x2202e00020020e11441144122020dabf0261221caca21bcbd166c62022cbcc208db140510240e1140510340e320dcdd00220e3cd09de0e1102414050e1103414,0x50cb0e320202df0f000e01240451013404510020bf200af010e6cc0e1cecf01045401210454013002f020200b1f030e9ce262d07d07221414be6767c7c81414,0x2cdcff040bf02e00202210454212104540130e22e1620202e000620060c920e02022]) c l5
 have l7:=lSF2 s26d7 15 s26x6 (dH s26P 47 63 [0x28323c029525c02e25c02a53b1535b8253235b63b752b9b22b3c4bbbc2bd2be]) c l6
 exact lSr2 s26B l7
def s27T:=0x9898989898989898
def s27E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s27B:bOK s27T R3 s27E=true:=by decide +kernel
def s27t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4,7],[0,1,2,5,6])
def s27C1:=t16 s27t.cuts
def s27P:=[[0,1,2,3]]
def s27d1:=mD WD WP 6 14 [0xfd14624fd18834]
def s27x1:=t16 s27d1
def s27d2:=mD WD WP 16 24 [0x23f554f6f23423f3b4f43234]
def s27x2:=t16 s27d2
def s27d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s27L:Lw true R3 s27T 4:=by
 have tp:TP true R3 s27T s27t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s27T s)
 have c:=mDC2 s27B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s27C1
 have l1:=lSF2 s27d1 0 [] (dH s27P 0 0 []) c (LN0 true s27T 0)
 have l2:=lSF2 s27d2 2 s27x1 (dH s27P 2 2 [1]) c l1
 have l3:=lSF2 s27d3 4 s27x2 (dH s27P 4 4 [291]) c l2
 exact lSr2 s27B l3
def s28T:=0x19b819b819b819b8
def s28E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s28B:bOK s28T R4 s28E=true:=by decide +kernel
def s28Z:=[(39321,5,[0,2,3],false),(3855,4,[0,1,3],false),(50115,5,[0,1,3],false),(13107,3,[2,3,0],false),(65280,4,[2,0,1],true),(255,3,[0,2,1],false),(43605,5,[0,1,2],false),(43690,3,[1,2,3],false),(61680,3,[3,1,0],true),(61455,5,[0,1,2],false)]
def s28C:=uC [0,1,2,3,4,5,32838,33346,7,8,9,65600,33344,6]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[3,4,5,7,8,11,12],[0,1,2,6,9,10,13,14,15])
def s28C1:=t16 s28t.cuts
def s28P:=[[1,0,4,5,3,2,8,9,14,15,10,16,17,6,7,11],[12,18,13,19,20,21]]
def s28d4:=mD WD WP 18 35 [0x9f9130142f360f3bb0fd146230b0fd22dbe]
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 35 55 [0x92301423f36b6230f55b0f28230b0f91be230f3bb02cf30b0fad2ba]
def s28x5:=t16 s28d5
def s28d6:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s28L:Lw true R4 s28T 7:=by
 have z:∀ s∈s28Z,SP true R4 s28T s:=zE 0 1 s28B s3B s3L (zS 0 s28B s27B s27L (zE 1 2 s28B s2B s2L (zS 0 s28B s11B s11L (zS 8 s28B s19B s19L (zS 0 s28B s4B s4L (zE 0 3 s28B s2B s2L (zS 1 s28B s11B s11L (zS 4 s28B s4B s4L (zE 2 3 s28B s2B s2L (zN))))))))))
 have tp:TP true R4 s28T s28t:=mTP2 z
 have c:=mDC2 s28B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,32,128,256,2048,4096] [1,2,4,64,512,1024,8192,16384,32768] s28C1
 have l4:=lSF2 s28d4 0 [] (dH s28P 2 3 [481]) c (LN0 true s28T 3)
 have l5:=lSF2 s28d5 4 s28x4 (dH s28P 145 30 [0x1e1055042431e18b21e59b3067032230060e0161b006322300511560372e073a060070702241140730328b42e0323239b50716160050e1507322341b11440550,0x424244163122037a33004432424232]) c l4
 have l6:=lSF2 s28d6 8 s28x5 (dH s28P 24 31 [0x89110b0b10b622b70b850b922ba020a]) c l5
 exact lSr2 s28B l6
def s29T:=0x3838f8003838f80
def s29E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s29B:bOK s29T R5 s29E=true:=by decide +kernel
def s29Z:=[(2576980377,7,[0,2,3,4],false),(2863311530,7,[1,2,3,4],false)]
def s29C:=uC [0,1]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[7,8,9,10,11,15,16,17,23,24,25],[0,1,2,3,4,5,6,12,13,14,18,19,20,21,22,26,27,28,29,30,31])
def s29C1:=t16 s29t.cuts
def s29P:=[[1,0]]
def s29d7:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s29L:Lw true R5 s29T 8:=by
 have z:∀ s∈s29Z,SP true R5 s29T s:=zE 0 1 s29B s28B s28L (zS 1 s29B s28B s28L (zN))
 have tp:TP true R5 s29T s29t:=mTP2 z
 have c:=mDC2 s29B tp 2 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [128,256,512,1024,2048,32768,65536,131072,8388608,16777216,33554432] [1,2,4,8,16,32,64,4096,8192,16384,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648] s29C1
 have l7:=lSF2 s29d7 0 [] (dH s29P 4 8 [506523457]) c (LN0 true s29T 6)
 exact lSr2 s29B l7
def s30T:=0x78a078a078a078a
def s30E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s30B:bOK s30T R4 s30E=true:=by decide +kernel
def s30Z:=[(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43690,3,[3,2,1],true)]
def s30C:=uC [0,65601,2,1]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
def s30C1:=t16 s30t.cuts
def s30P:=[[0,1,2,5,3,4,6]]
def s30d3:=mD WD WP 9 14 [0x92fae14f5690b6]
def s30x3:=t16 s30d3
def s30d4:=mD WD WP 11 17 [0x92014f9123baf56be]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s30L:Lw true R4 s30T 6:=by
 have z:∀ s∈s30Z,SP true R4 s30T s:=zS 2 s30B s22B s22L (zS 0 s30B s0B s0L (zS 1 s30B s4B s4L (zN)))
 have tp:TP true R4 s30T s30t:=mTP2 z
 have c:=mDC2 s30B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,128,256,512,1024] [1,4,16,32,64,2048,4096,8192,16384,32768] s30C1
 have l3:=lSF2 s30d3 0 [] (dH s30P 0 0 []) c (LN0 true s30T 2)
 have l4:=lSF2 s30d4 2 s30x3 (dH s30P 8 9 [85852723]) c l3
 have l5:=lSF2 s30d5 3 s30x4 (dH s30P 18 20 [0x50e1124132620e51414]) c l4
 exact lSr2 s30B l5
def s31T:=0x380038003800380
def s31E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s31B:bOK s31T R4 s31E=true:=by decide +kernel
def s31Z:=[(43690,5,[1,2,3],false)]
def s31C:=uC [0]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
def s31C1:=t16 s31t.cuts
def s31P:=[[0]]
def s31d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s31L:Lw true R4 s31T 6:=by
 have z:∀ s∈s31Z,SP true R4 s31T s:=zS 1 s31B s2B s2L (zN)
 have tp:TP true R4 s31T s31t:=mTP2 z
 have c:=mDC2 s31B tp 1 8191 3 13 8192 67117057 549755813887 [128,256,512] [1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768] s31C1
 have l5:=lSF2 s31d5 0 [] (dH s31P 2 5 [61376]) c (LN0 true s31T 4)
 exact lSr2 s31B l5
def s32T:=0x38b8f80038b8f80
def s32E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s32B:bOK s32T R5 s32E=true:=by decide +kernel
def s32Z:=[(3284386755,6,[0,3,4,1],false),(2863289685,6,[0,1,2,3],false),(52428,3,[0,3,2],false),(2290649224,4,[2,3,4],false),(3435973836,6,[0,2,3,4],false),(202116108,4,[0,3,4],false),(16711680,3,[2,1,0],true),(2779096485,7,[1,0,3,4],false),(2863311530,7,[1,2,3,4],false),(11141290,3,[1,4,2],false),(84215045,3,[3,4,1],false),(3425946675,6,[0,1,2,4],false),(16711935,5,[0,1,4,2],false),(2852170240,3,[4,2,1],true),(4027576335,6,[0,1,4,2],false),(4042264335,5,[0,1,3,2],false),(2863267840,3,[3,2,1],true),(4278190335,6,[0,1,2,3],false)]
def s32C:=uC [98368,76054657,2,66115,106007172,5,6,32833,100665479,105448584,105447560,9,3,10,100932,99904,43614344,5699,102980,103492,134318724,32843,32844,42534023,110691463,42565767,45768346312,66632,2119,65608,99400,98376,68168,33347,100936,101960,104008,13,1,0,100696200,12,73292,42534024,109642888,110691464,38475,66631,105972872,98375,42565768,103383176,104431752,105480328,106528904,105481352,134285960,68167,104925832,137990792,110168712,10030728,109645448,101959,102990,106499720,15,14,16,134318728,104958600,11,106008200,136941704,17,134320776,104017,10065032,42570888,42571400,4,32840,33864,67656,68680,69192,7,100424,101448,102472,102984,103496,8]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[7,8,9,10,11,15,16,17,19,23,24,25],[0,1,2,3,4,5,6,12,13,14,18,20,21,22,26,27,28,29,30,31])
def s32C1:=t16 s32t.cuts
def s32P:=[[5,2,6,0,13,3,41,37,12,9,18,11,19,14,22,39],[80,7,27,32,35,42,34,28,20,68,21,36,31,94,50,74],[8,10,113,116,26,59,69,71,102,103,104,115,90,97,98,15],[105,110,111,112,114,118,122,124,128,134,100,101,106,109,117,119],[121,123,127,130,132,133,29,30,147,92,93,95,96,99,107,108],[16,120,125,126,129,131,137,207,85,91,4,25,136,138,149,150],[170,180,192,193,206,211,82,89,1,135,144,145,146,148,156,157],[158,159,164,166,167,178,181,184,185,205,213,219,87,139,140,141],[142,143,38,151,152,153,154,155,161,163,165,171,173,174,46,175],[177,182,49,183,187,189,190,194,195,196,197,198,199,200,201,202],[204,209,210,212,214,215,53,217,218,220,223,225,63,66,243,86],[23,160,162,168,169,172,176,179,48,186,188,191,203,208,51,216],[221,222,224,226,227,228,230,60,62,235,64,236,67,237,238,239],[247,248,249,250,252,72,254,255,76,78,17,24,33,40,43,44],[45,47,52,54,55,56,57,58,229,232,233,61,234,65,240,241],[242,244,245,246,70,251,253,73,75,77,79,81,83,84,88]]
def s32d3:=mD WD WP 10 17 [0xfd22e91549c51f714]
def s32x3:=t16 s32d3
def s32d4:=mD WD WP 243 29 [0xf949c5154f94960dd4f839c5154f83960dd4c0f2f9154f726c5b6fd22fbe9c51f08b0f739c51b096c51dd49c51b354c39c51b09fd19aba9c51fd19bb0f589c51,0xb0fd19cbe9c515dd4f009c5154f59961dd4c8960b349601fd11d49601f714c8c39604f72601d74fafbef84960149601f704fd19d901dd4f2f96014960f5ab09f,0xd19e01549fd19fbafaff0eba9f8501d74bb9f85014f2f2da6b02f0e01f13423c51f714c8fd1a02304fd14c30b354f95f0ec51b0f72c515d74f44f72f0e154fd2,0x30f0e0b6fd14c301d74f74f2f3054]
def s32x4:=t16 s32d4
def s32d5_0:=mD WD WP 369 22 [0x93015fd2314f94960154f949305dd493015fd2324f83960154f839305dd4f00f83930549301fd23389301fd2348c090b118c09015dd4f00c090154c8be960c5b,0x96b690ba9baf5996ba9601f08b0f73960189601b38c39601896015d7496018bb9601496015dd496018f00960154c896014930b1b354c8930b093015fd11d4fb,0x93015493015f714c8c393054f723015d74fafbe9f0eba9f0e0154930b11d74f00930b0f849301549301f708f00bb93014fd235301549301b9b09f82015dd49f,0x820154f2f93ba9f85b6930fd14db6930f5ab0230b1fb18f00fd1a12301426f0e01542da6c5b02da601dd4c82da60142301fd23654fd237230182daf82b6f2f2d,0xa3b02fd23830b02daf85b6]
def s32d5_1:=mD WD WP 383 95 [0xf74c030154f46c02b6c0f2f23b0fd239230b0f86230b3823fd23a0182cf30f708f2f2cf308fd23b30f391823f3915d74bb2301fd1a24fd23c230154fd23dba23,0xf13b3b0c3230f1382301f8782301f13d74fb0c423054c42305f7142301fd23e54c42f0e018f00c4230d74fd23f230154f00c4bb2304c4f2f23054c4230fd14d,0x8fd14e63c51823c51f088f7323c51826f0eb6263c51dd4fd14e30c515423c51b38c323c518fd14eba23fd19aba23c51fd19b8f5823c518fd19cbe23c515dd4f0,0x23c5154f59231f088f59f732318f592631dd4f5923158f00f5923154fd240230b0fd1a0be2f1a6b6c82630b3426301fd11d423fd24101542f376b626301f714,0xc8c326304f956301d7426f0eb6f8426301426301f704fd19d2301dd4f2f2630142630f5a8f17c8230b34f172301f704]
def s32d5_2:=mD WD WP 174 59 [0xf17f2f230142f0e01b354230b1b3d742301cb8bb230b1b34fb0bb23014f7430b354f462befd242be2fd11ebaf2f230182fd19ebafd243f37ba2fd19fbabb2301,0xf714fd1a3230154f95f0ebaf95f0eb6fd1a4f95baf72f0e3baf72f0e015d742f0ec5b6bb2f0e0154f72ba2f0e01fd244b0fd2452f0e018f74301d74f462be2f8,0x5baf74bb3014bbfd1a32babb2f85b6fd14c30154f74305dd4f2f230b154]
def s32d5:=(s32d5_0++(s32d5_1++s32d5_2))
def s32x5:=t16 s32d5
def s32d6_0:=mD WD WP 378 3 [0xf94930154f83beabefd246bec09b696ba9301b3b0c39301893015d74bb930154930b1b093015dd4f00930154c8be2301fb1823015fd11b4fd1a12301542da6b6,0x2da30b1b02da3015dd4f002da30154c8bec0230b18c023015dd4f00c0230154c8be230f61823015fd1474f862301542cf30b38bb2cf30182cf305dd4230f3915,0x423015fd1a242301f1354c4230b38c4c32308c423015d74c4bb230154c42305dd4f00c423054f17260182630c5b0263b0230b623b6f59263b6f592b626301f08,0xb02baf7326301826301b3b2c326301b2263015d7426301b2bb263014263015dd426301b2f002630154c8263014230fd2471542301fd2488f172301b38f172301,3444]
def s32d6_1:=mD WD WP 395 61 [0xf17bb23014f172301dd4f17c82301423015fd2494fd24a2301542f1a301b382f1a301b22301b35d74bb2301b354230b18c8230b02301cbb02301cbb223015fd1,0x1d4fb02301b354fb02301b223015fd14b4230182301fd1a5542301fd1a542f373015423015f714230fb2154c3bb230b0c8c3230b22301f57823d415d7423d401,0x5dd4f0023d40154f953015d742f0ebe2f0e301542f0e015d742f0e0154fd1a42015d74bb23babb23b0230b118f00230b0f842301542301fd1a68230b0230fd11,0xfb02fd24b301b0bb2301f708bebb23fd1a7018bb230b114bb23015dd4f00bb230154f00bb23014f7430154f462be2301b98230b15dd42f82301b02f823015423,0xfd199015dd4f2f23b6f2f2301542f85ba230fd14db02fd11e30b0230f5ab0]
def s32d6:=(s32d6_0++s32d6_1)
def s32x6:=t16 s32d6
def s32d7:=mD WD WP 83 117 [0x9301542dabec02ba2cfbac42ba26baf172ba23f2bb62301b38f0623018c3be23d4b623015d74f45230154bbbe230b1b023015dd4f00230154c8be]
def s32x7:=t16 s32d7
def s32d8:=mD WD WP 6 6 [2294100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32L:Lw true R5 s32T 9:=by
 have z:∀ s∈s32Z,SP true R5 s32T s:=zE 1 2 s32B s6B s6L (zE 0 4 s32B s30B s30L (zS 2 s32B s4B s4L (zS 3 s32B s1B s1L (zS 2 s32B s14B s14L (zS 2 s32B s13B s13L (zS 16 s32B s11B s11L (zE 0 2 s32B s28B s28L (zS 1 s32B s5B s5L (zS 1 s32B s4B s4L (zS 0 s32B s11B s11L (zE 1 3 s32B s24B s24L (zS 0 s32B s12B s12L (zS 9 s32B s4B s4L (zE 2 3 s32B s16B s16L (zE 2 4 s32B s25B s25L (zS 17 s32B s4B s4L (zE 3 4 s32B s31B s31L (zN))))))))))))))))))
 have tp:TP true R5 s32T s32t:=mTP2 z
 have c:=mDC2 s32B tp 93 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [128,256,512,1024,2048,32768,65536,131072,524288,8388608,16777216,33554432] [1,2,4,8,16,32,64,4096,8192,16384,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648] s32C1
 have l3:=lSF2 s32d3 0 [] (dH s32P 0 0 []) c (LN0 true s32T 2)
 have l4:=lSF2 s32d4 2 s32x3 (dH s32P 31 43 [0x3f0ff2d1e0511f1f53c2350153c2115c25e1c235312]) c l3
 have n4:46=s32d4.length:=by decide +kernel
 have l5_0:=lSF2 s32d5_0 46 s32x4 (dH s32P 296 68 [0xb6b61b61c50b61f0fc29c2b6b61b61b619f10f11c611f11b084300d203b68130b210115f2df2dd3f1251101df1f0011b21cd13e05335d4330ce0cf1b201e03e1,0x5d4f0f5f10515f2d1d5f01f13f141b2011f02d610130e01f151f9f1e0d71df1a1a1f001ced8c718c5d91cfd0b68b20155c855f038b20e011c7da51e10f041e0f,0x2b111c2f1155cdd711b1f16c7f0511aad651e0db11a1e1d8d040d835c7311f060d9dc10d05bdc83bd35f03f1753f17b201335d4353e21141f180f1f0dabf1f0,0x41f07b0114114e01e1a155331131d2f05553311f18f07b3b313351db4b6303dd3dd3]) c l4 n4
 have l5_1:=lSF2 s32d5_1 46 s32x4 (dH s32P 119 58 [0x4141d20215f7533114e01e040414fa0f19011330f19d34df1f00d30cd1f1f3533ce135f20133f08cf3e1d45533d5f01f2053101f135f2013f081f14f021d611d,0x7101f1a3d8f1ac7110c533d9f08d0c84bdc80010da2f04f16f05dddb11]) c l4 n4
 have l5_2:=lSF2 s32d5_2 46 s32x4 (dH s32P 108 36 [0x4044f0922442240f0615b0dc10353d4bdbd3d4f0abde122bd225d433f17dec8bddef0ac91c9d43f2e3e2b6bdf21c9300f194f1b22112242112241f1801e02114,0x4f07b0141f09b0f1b1e221e0212f2212f222]) c l4 n4
 have l5:=(LNa l5_0 (LNa l5_1 l5_2))
 have n5:163=s32d5.length:=by decide +kernel
 have l6_0:=lSF2 s32d6_0 163 s32x5 (dH s32P 1388 97 [0x4848b7044bc3400551f0fb61c6c6584584c2844f10b34848f0b0430551f11b61994845588484d2844d3f121b611f0c114bc31001df1b311814851e141141e0b6,0x8c10430b6f00b6b3558e04155184b68443303e203e603e100484848480e5cdcecfd5188b61b608c50c28d28188b6181f01f13f14f02130d61d71d810e0c70d91,0xd0c801f031daf04f161f05b80fa104e05350e2131c70e1b30b300dbf061dcf1713b3585b34bc3110b30e01f18b31b00440e1d900b300b3f07bb0554e0ddbc535,0xf19810b2010d0c80e0f08f1a1310e0101e0f09f0ab3dcb3de0035141331e001101f2e1b311b91141011f031e1011f21b01151841f1b11cd1e4f2201dbb3f0911,0xb111b31e099f10d345b65aceae0daf04ae0f42f431a1a00dc0f44b31b31e0b1b3b6554b1b1101b3b1f450f46b3011b3ab0b0b3f12b1cfb1b1f16b1f0af211b3b,0x3115141e2f2f101a11c011d511f0511f06f0711b31004e05450e01310e130e0f3071221004242f475252911020e02b41310e2312e300151431e0301017121e24,0x1e001f310fa20f0db403110200f32030e2f23f24841f4801f30221020f49f23f4a00f4b0f4c200f332f31121072f243031cd8f340f353030ce0f363003cf3013,0xd500b0045c5503013e10220e111221aa4525a2a121020f762202112215121e221011211001e3f4d21121440070e26f4d1102e03f7712f4e21baba2c6ac629212,0x1e0a2112f37220e0f754f4fbc5c55fa3903013e170f38001001221b1b1fa424525b12b11212f39020f78221120221e051941f7911fa51e3f25f501f7a01f5111,0x1021171e24470070e010e07f25007110077f52004420e0f53f50661170f54600f3802f51bf23f7bfa69f550f3a763f7cbf1f39176f2699221771e00a0a9aa71,0x1a7f3bb171e1f56679f7df7d2211b1b1f3af2621e0001e42121f01f5781300f321f0d1b210115c31c31f1311f58c31e0001f3c1f3d11f7e1e2b21f591c30f140,0xe05f2054f7fbc5c55c390013e10b4b413e20f5a0f5b1b201277210015c3b2f0211b25b2c3f805f205c3c35c3515c31b2b413e0b21b21e2f27f28f5cf5d1b2011,0xf5ef5f101b2010e011f1541f151d61e2f601f611e3f6210e2110e410e010e011004f154f151f15410101e3f63f641d7f3cf601121a1aa774545ae0121070f811,0xe2221aa1d8f3df611e0c7f5a067173f65f3e1f29f1c18f573f82211f66f671d9f5b02f53f2ad0f578b20012f0d1144f830c800f68f83200b20e0220e0110f3f1,0x10011f1cf691101e40f6a114fa71f031e401ba01daf5ef6311b1211f6baf04aaf6bf6b22f59f621212b1f84f23ae011f1cf6c11aaf16f5ff641e101e3f6d11af,0xa81f051e62f241f29f2a11411513113e1112171e421151e372011221e4762131f402124200110220110e1221121101122]) c l5 n5
 have l6_1:=lSF2 s32d6_1 163 s32x5 (dH s32P 1281 117 [0x1141e001ba1e10f6e1e02a211221120aa2fa92a21122f851e321e0211211f402004245250e01010e212e210015121e201012121e221100101270017034545007,0xfaa3300330e011221030bff3e0fabb8f860f6f67f8726221761216f701f88dbfac4646f896f8a0022f6ff706fad7e0227447f8b02200220076f067f29f40227,0x272607271e1541e3601f871102171e0dc72742bc5252927f1c2b42b413120ca2e60617272554211fae0621220e02122f17f8c2f8c2f522f882e100422745250e,0x21010e412e112e00e9274242270ef202e11e05411741e60010011001172117ba1e000110e34747174101010101e20e3100117ba14fafbc545fb0900330033010,0x12210320f660f18f8d2f8d45252f54f672fb11212f8e120ca2e10202012e01e0521e52012112101e021ca21b9f71f8e1f8f2ba2242f532002e2722f07fb2f2a,0x2004e05450e01010e31e2221e0221121e12f7210f90f91baddbe42bb29bdbdf682f922f9322bd2f9442e0f712e6ddbbf08bef92cbb21001b2b2f3f20304fb3bc,0x545cb9cb0f1a00c90cb330b20b23e027bf210010103e120f550f0d020fb4bebe2be2f9322c92cbfb5b2f3f0e2202f732e400cbfb6c9cbc9cb0c9cb02c9cb2be2,0x2c90b4b43e02fb7fb82f0d20e0f8602020f732e100110e22b4be2be2f94525280101e02e30e0f71b9f7311001e2001e02e011211210f09fb92242f9522112f96,0x2200f6f2112e642f9702202202200f0abe2be22f1ff1f2f3a22ba2e24552bf112021022120e021de7f69272e200274225450e21010e310e02e112210e7274242,0x270ef202e10e72b06b062422b00ef402e141151133013321bf1e331e1211baf2e7e04545f4e7cc1bf1f6af6e7f8f020ca117171710272171e0ba1121101e071e,0x341f981e101f70ba1baf911baf9021bafba44baf9900112277f21f9abaf9abaf264f1b11b0fbb4b04b02b0b02122141f3412161e226f8942612f9521f9812f9b,0x26114f1b11591e001312101e5f3521e0f8a6f96161e0f22fbc45c5511b4131221e120201001e2be1f9b21e2212f9c1e02c412f4221a2172e04545fbdaf43aa22,0xb4300a1e0221f4aaabf22ca20022f9dbac5554311b42207101221f44cae2f4bf36f37f3bf6cf857722baf9cbaf9d4545fbeb1f45b1b1220b43011021221f33b,0x12e1f97f9966f46f9e45c556f9eb41316f562e400112216c421151e101310121e3211f8b211f2ffbf42bc5252911b4131f6d21122110220100122]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s32d7 128 s32x6 (dH s32P 1218 3 [0x8b7b708bc0f0f8c28f108f11800b50d20b50b50b5d30b50b50f120df0f000cdcecfd5f010e090fc00e9484848480e6f130e060e0f140e0f020e9d60e9d7d8c7d,0x93bc00390e53b4003b4003b4003b40e0f2b0d20e6f2b8f2b8f2b8f2b80e13e00edd0c8f03da2f0bc69b0f0b298b500c6f0b0c6f0b02c6b02f0b22c666b7006f0,0x42b40e2262f16262f050e36e000b502006db026020f0622dc262bfb79e1b7b766f0b00ccf17bfb40e2bfccccf18bfccccf078b5009b709b70b79b79b79b790e1,0x660e1bfb50b5007dd06f190f080f1a67f096f0a71c189c1c1198c1b5d311c18c108c10c18c1818c111def0c10f2ef21f1bf221b40f420f4316f44f451ccf4661,0xe0d6101b5b51b5110b51de100f2f0f301f31f0d01f321f23f24f481f492f0c19291f0c1dec1001f4a2b410261f4b2cc161008b5118f0c08f0c028f0c2122101,0x121b511de1010b50f4c0212f3301f3412f3521f360e690fc10e32b0b02422b00ef7060e0f760e0f4d0060e52e1b8f1200b8b80b8b80b8e69b8bcb89b8e10e16,0xdb07dd0f77f4e007b400f2f0f4c0e06006e20f370f4f0e06f38767f39f78f797f25f50f7a7c40e090e0fc20eab80e1f51f520e1f54f7b0e7474747470ef0060e,0x167672bcb069b729b06f1df742b40e16f5566b80e0262f3a262f7cf1ddf00b0f1d0b0f1d026b0b0f1d2f1d22b00e12606f190f30020e066006020f26262e0f3b,0x110010090f4110e24f414f411f41411010101001010101e20e0100f56100610b90e3f5800101f3cf3d1bbf0000bbbb0bbbb02bbbb2bbbb22bbe1f7ef74292b,0xcbb9bbb700b200b220f080f31f0d02f330f59f7ff5af5b002b400f80b50f370200f5800f27f28f27b9f282f5c22f5d2262f25262f5e0e390e0fc30ecf5ff600e,0x16f6100bb0e72be42422be0ef60f722e11bcb9919b9b91b410101f62f27f28bb16f63f641c4f816100b9cd11b9b90b9b90b9e11b9e110101f061f1a11f3211f3,0x410f4f0f2610f27f2800f721f65f3ef29f1c1f2cce11b0f2cf2cb0f2cb016b096b7b0f2c6f82192b0b021221d71d0116101f66102161e306f67601626f386261,0x2f5c21f6526616c026f2a2616d1cf9a9d1d19d192d197d12be2297d1292f4799d8ac8a2dca7f092f23f2422f35af68f3f202cca02772f3c22f3ef6902f2520f6,0xaf8426f2a262c42c0c42662f47b0929b0f1e26b10206f6c206f6d266026626d1f1ed5b0b1b0f1ef1eb0f1eb026b0b0f1e2be22b0c7b1f03b126b16f0a2f4822b,0x12662f3d2f5d2f29f1c262626c41c029192c01cc10101f40102f6e1c4202c4d1166c0f0111c0e32c0c021221d91da121711f4911f36127f3972f3b1221162c42,1732]) c l6
 have l8:=lSF2 s32d8 19 s32x7 (dH s32P 42 101 [0xf0ef0fb7b5b7f0ef0eb7f74b7f0eb7f0eb7f0eb7f0eb7c2b5f10b5f11b5d2b5d3b5f12b5dff00cdcecfd5f01f13f14f02d6d7]) c l7
 exact lSr2 s32B l8
def s33T:=0xbebebebebebebebe
def s33E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s33B:bOK s33T R3 s33E=true:=by decide +kernel
def s33t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,7],[0,6])
def s33C1:=t16 s33t.cuts
def s33P:=[[0,1,2,3]]
def s33d1:=mD WD WP 6 14 [0xf6ff364f80f554]
def s33x1:=t16 s33d1
def s33d2:=mD WD WP 15 24 [0x2f3604f802ba23f554f6f234]
def s33x2:=t16 s33d2
def s33d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s33L:Lw true R3 s33T 4:=by
 have tp:TP true R3 s33T s33t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s33T s)
 have c:=mDC2 s33B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s33C1
 have l1:=lSF2 s33d1 0 [] (dH s33P 0 0 []) c (LN0 true s33T 0)
 have l2:=lSF2 s33d2 2 s33x1 (dH s33P 4 4 [272]) c l1
 have l3:=lSF2 s33d3 4 s33x2 (dH s33P 4 4 [291]) c l2
 exact lSr2 s33B l3
def s34T:=0x1998199819981998
def s34E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s34B:bOK s34T R4 s34E=true:=by decide +kernel
def s34Z:=[(39321,5,[0,2,3],false),(3855,4,[0,1,3],false),(61680,4,[3,0,1],true),(255,4,[0,1,2],false),(65280,4,[2,0,1],true)]
def s34C:=uC [0,1,2,3,4]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[3,4,7,8,11,12],[0,1,2,5,6,9,10,13,14,15])
def s34C1:=t16 s34t.cuts
def s34P:=[[0,1,2,3,4,5,6]]
def s34d5:=mD WD WP 10 13 [0x92301423f36b6]
def s34x5:=t16 s34d5
def s34d6:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s34L:Lw true R4 s34T 7:=by
 have z:∀ s∈s34Z,SP true R4 s34T s:=zE 0 1 s34B s3B s3L (zS 0 s34B s27B s27L (zS 4 s34B s19B s19L (zS 0 s34B s27B s27L (zS 8 s34B s19B s19L (zN)))))
 have tp:TP true R4 s34T s34t:=mTP2 z
 have c:=mDC2 s34B tp 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,128,256,2048,4096] [1,2,4,32,64,512,1024,8192,16384,32768] s34C1
 have l5:=lSF2 s34d5 0 [] (dH s34P 20 22 [0xe1122134430eb12213443]) c (LN0 true s34T 4)
 have l6:=lSF2 s34d6 2 s34x5 (dH s34P 24 24 [0x560012213443122134431212]) c l5
 exact lSr2 s34B l6
def s35T:=0x780078007800780
def s35E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s35B:bOK s35T R4 s35E=true:=by decide +kernel
def s35Z:=[(43690,5,[1,2,3],false)]
def s35C:=uC [0]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
def s35C1:=t16 s35t.cuts
def s35P:=[[0]]
def s35d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s35L:Lw true R4 s35T 6:=by
 have z:∀ s∈s35Z,SP true R4 s35T s:=zS 1 s35B s2B s2L (zN)
 have tp:TP true R4 s35T s35t:=mTP2 z
 have c:=mDC2 s35B tp 1 4095 4 12 4096 68736258049 0xffffffffffff [128,256,512,1024] [1,2,4,8,16,32,64,2048,4096,8192,16384,32768] s35C1
 have l5:=lSF2 s35d5 0 [] (dH s35P 2 5 [61360]) c (LN0 true s35T 4)
 exact lSr2 s35B l5
def s36T:=0x6a6a6a6a6a6a6a6a
def s36E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s36B:bOK s36T R3 s36E=true:=by decide +kernel
def s36t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,5,6],[0,2,4,7])
def s36C1:=t16 s36t.cuts
def s36P:=[[0,1,2,3,4]]
def s36d1:=mD WD WP 3 4 [11684]
def s36x1:=t16 s36d1
def s36d2:=mD WD WP 19 25 [0x2da342da042da4c0234f43204]
def s36x2:=t16 s36d2
def s36d3:=mD WD WP 4 4 [8964]
set_option maxHeartbeats 0 in
theorem s36L:Lw true R3 s36T 4:=by
 have tp:TP true R3 s36T s36t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s36T s)
 have c:=mDC2 s36B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s36C1
 have l1:=lSF2 s36d1 0 [] (dH s36P 0 0 []) c (LN0 true s36T 0)
 have l2:=lSF2 s36d2 1 s36x1 (dH s36P 2 2 [0]) c l1
 have l3:=lSF2 s36d3 5 s36x2 (dH s36P 5 5 [4660]) c l2
 exact lSr2 s36B l3
def s37T:=0x898089808980898
def s37E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s37B:bOK s37T R4 s37E=true:=by decide +kernel
def s37Z:=[(61680,4,[3,0,1],true),(43605,5,[0,1,2],false),(52275,5,[0,1,2],false)]
def s37C:=uC [0,1,32833,33345,2]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
def s37C1:=t16 s37t.cuts
def s37P:=[[0,1,4,5,6,7,2,3,8]]
def s37d3:=mD WD WP 13 25 [0x9f3601423fd145b62fd1193b6]
def s37x3:=t16 s37d3
def s37d4:=mD WD WP 16 25 [0x92301423f36b6f6023b6f80be]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s37L:Lw true R4 s37T 6:=by
 have z:∀ s∈s37Z,SP true R4 s37T s:=zS 4 s37B s33B s33L (zE 0 3 s37B s2B s2L (zE 1 3 s37B s2B s2L (zN)))
 have tp:TP true R4 s37T s37t:=mTP2 z
 have c:=mDC2 s37B tp 5 4095 4 12 4096 68736258049 0xffffffffffff [8,16,128,2048] [1,2,4,32,64,256,512,1024,4096,8192,16384,32768] s37C1
 have l3:=lSF2 s37d3 0 [] (dH s37P 0 0 []) c (LN0 true s37T 2)
 have l4:=lSF2 s37d4 3 s37x3 (dH s37P 10 10 [219111884145]) c l3
 have l5:=lSF2 s37d5 4 s37x4 (dH s37P 14 19 [0x34580e11e10e12e10e3]) c l4
 exact lSr2 s37B l5
def s38T:=0xbcecbcecbcecbcec
def s38E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s38B:bOK s38T R4 s38E=true:=by decide +kernel
def s38Z:=[(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
def s38C:=uC [0,1,2]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[2,3,5,6,7,10,11,12,13,15],[0,1,4,8,9,14])
def s38C1:=t16 s38t.cuts
def s38P:=[[0,1,2]]
def s38d5:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s38L:Lw true R4 s38T 6:=by
 have z:∀ s∈s38Z,SP true R4 s38T s:=zS 0 s38B s36B s36L (zS 4 s38B s33B s33L (zS 8 s38B s19B s19L (zN)))
 have tp:TP true R4 s38T s38t:=mTP2 z
 have c:=mDC2 s38B tp 3 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,1024,2048,4096,8192,32768] [1,2,16,256,512,16384] s38C1
 have l5:=lSF2 s38d5 0 [] (dH s38P 11 16 [0xe610e31e12e11e3]) c (LN0 true s38T 4)
 exact lSr2 s38B l5
def s39T:=0x383878003838780
def s39E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s39B:bOK s39T R5 s39E=true:=by decide +kernel
def s39Z:=[(3422604288,4,[4,0,2],true),(2863311530,7,[1,2,3,4],false),(52428,4,[0,2,3],false),(16711680,4,[1,2,0],true),(2779096485,7,[1,0,3,4],false),(3284386755,6,[0,3,4,1],false),(84215045,3,[3,4,1],false),(4042264335,6,[0,1,2,3],false),(2863289685,7,[0,1,2,3],false),(65280,4,[2,0,1],true),(3435973836,6,[0,2,3,4],false),(4278255360,6,[4,2,1,0],true)]
def s39C:=uC [0,32833,134318721,2,4163,100665476,98373,77104769,6,109610625,67137,98881,2624,110723205,32839,5800072,67657,77171841,33857,2116,32842,33354,34378,66625,32840,69185,103489,42565761,3,103383169,77171850,77172353,9,10,5,65601,98369,99393,67649,11,100417,100929,101441,101953,4,102465,1]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[7,8,9,10,15,16,17,23,24,25],[0,1,2,3,4,5,6,11,12,13,14,18,19,20,21,22,26,27,28,29,30,31])
def s39C1:=t16 s39t.cuts
def s39P:=[[3,0,4,8,28,1,6,16,2,18,33,25,26,5,39,17],[32,14,7,47,48,24,27,31,34,41,46,19,53,54,55,56],[58,59,62,63,65,45,49,50,57,61,64,66,69,72,35,36],[37,43,10,11,51,52,60,67,68,70,71,38,21,22,75,42],[44,9,12,13,15,20,23,29,30,73,74,40,76,77,78,79],[80,81,82]]
def s39d4:=mD WD WP 12 20 [0xf443fd1a8154faf96014]
def s39x4:=t16 s39d4
def s39d5:=mD WD WP 141 112 [0xfd120f9330154f933015fd1214f93960154960faeb09fd24c3089301fd24d4f44fd12030154f443015fd1214c0f449154f44960b6930fd1a8b0c0fd12090b0c0,0x9015fd1214fd24e930154c0c39b6c09015d74f00c09015490c5b09601d74f81901549fd24f3bafaf9ba9f0eb69fd1a9ba930fd11fb0c02be]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 196 41 [0xf93930154930faeb0f44930b0f94befd120be93015fd1214c09015496ba93f2bbac393b693015d74f45930154f00befd14f2daba2da3015fd11b4c32da301542,0xda3015d74f002da30154c023f2bb0c0c323b0c023015d74f45c0230154f00be230c58f59230b026301d74f812301542f37ba23d401d742f0e301542fd1a9ba23,0xfd11f823fd1a70b0f74301b02301b9b0f1823018]
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 59 86 [0x9301542dabec02ba2cfba26baf172ba23f2bb6c323b623d4b623015d74f45230154bbbe230b1b0f00230b0]
def s39x7:=t16 s39d7
def s39d8:=mD WD WP 6 6 [2294100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true R5 s39T 9:=by
 have z:∀ s∈s39Z,SP true R5 s39T s:=zS 10 s39B s33B s33L (zS 1 s39B s34B s34L (zS 2 s39B s27B s27L (zS 16 s39B s0B s0L (zE 0 2 s39B s28B s28L (zE 1 2 s39B s6B s6L (zS 0 s39B s11B s11L (zE 2 4 s39B s35B s35L (zE 0 4 s39B s20B s20L (zS 8 s39B s36B s36L (zS 2 s39B s37B s37L (zS 8 s39B s38B s38L (zN))))))))))))
 have tp:TP true R5 s39T s39t:=mTP2 z
 have c:=mDC2 s39B tp 47 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [128,256,512,1024,32768,65536,131072,8388608,16777216,33554432] [1,2,4,8,16,32,64,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648] s39C1
 have l4:=lSF2 s39d4 0 [] (dH s39P 1 1 [1]) c (LN0 true s39T 3)
 have l5:=lSF2 s39d5 2 s39x4 (dH s39P 127 30 [0x580205b26b26520b7b733223f0633221d7b8d8f070b7f083363e1b601220b7b812d7d806b6061122f090017606e0b7007700112b902001155110012121225112,0x2b955001155201e1203b423e02e033]) c l4
 have l6:=lSF2 s39d6 26 s39x5 (dH s39P 811 71 [0xb2b239933211202205533c0b233b8b9336cbf0a3f0133c0b23e26e051315651ccf01b2b22112022033531e035535231e032d9032da2300b7b73e2c1c23e0f023,0xc3c4f021121f0b232321022031331e02132112121e32cd23210220d71b8c121e1c511212121d80b9c2220020e1c600ba005251510102322db022121026656561,0xe061160066006e13c3311c50c630311ce0c73001c81005005cbccb2c4211200ba0e2cf0e11101e0211200c90e111011312332121e22d011321e02102201e0212,0x2dc231e3210220b01211ce112121e0218802322dd0c700c90e02d1101010020e122121022323001e020de00221e022df203020030e020027231e2217272301e0,0xb1121201c81101e1212001e1210201211020027232120131e2216ce200101c76101d2327261220c8bb0cf00bbbb35b250081010077002112180135530110e023,0x1e0324138001100330073030e03f0c0c90e230204110011355321e6022031d01131e12141435351121e6022016110e030e02020b6b600858580d188201001211,0x210010620e0353530de002001102112100130e0403dfb43b4b43e12b432322b43f0dd232442422424323242b6b62e10e32772bce10ed27270eb3e127320ed27b,0x53240040e835b250e0101220e12121180135530110e0231132b413800110e12332030e1]) c l5
 have l7:=lSF2 s39d7 36 s39x6 (dH s39P 837 47 [0x5e0b8b9c0cbcc11d90daba0a1aac11e20c2101ac311c40cdc5001c615e6a115e4115e2abd91e0341e1db400ce4340011aabd1e30101311c70c83001cf1699565,0x99abd51e0641e1bd400bd4640099ac1119e51190990abd1e161e10101c911d00dcdd001d11141e251e3d3e11e102201e141e041e301e041ef40402201e1410e0,0x50d4050d40c2110e0d4bbd4bb411bb0e7de0e0df001e1041e00101e40e011411400d20e1110110ba05050e340e040e041e1001e0001100d5e121120e2101e200,0x1e1021120040e1110113c311f00f0024353f00253e12112322424114f0e1131c91e24121e124b0202424201b31e02432242142412c0b0525b0b0241e14f0f1e0,0x24420242420b0c411b0e32b011b02b022b0c71d011411b314121241e0b3142242412140e650f10053e27340e410e010eb40e0101040e037340f030e6becd808b,0xebe8be828480be82484be852c085c80dc020400d200404f1101240124420f030240e342240242124212442ba35253f042401014f120e024241b321244f132443,0xc500b4f043e12b432022030dd02040e2243200240b600220e2550500d6f050e01010e140e11b301004f140e6d6bcd6bc47740e1d60ec47740e2b60e2b50e0110,0xcae10e05050ca0f150521120e21010011001e30110110e0f160f170021b51240040e2b11e20e0112ba75257b1241e17b5247b5247b50e01e0b1c611b1e32b11,0x1b120220cf1d111411b510110112411b5202420b5001e10]) c l6
 have l8:=lSF2 s39d8 14 s39x7 (dH s39P 42 70 [0xbfb85a5bfbf5f055bf5b35bf5bf5b9acbaccab3ad9adaac1b3b3c2c3c4cdc5c6b3dbb3]) c l7
 exact lSr2 s39B l8
def s40T:=0xf8000000f8000
def s40E:=[(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,0,16)]
theorem s40B:bOK s40T R5 s40E=true:=by decide +kernel
def s40Z:=[(2863311530,6,[1,2,3,4],false)]
def s40C:=uC [0]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[15,16,17,18,19],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
def s40C1:=t16 s40t.cuts
def s40P:=[[0]]
def s40d6:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s40L:Lw true R5 s40T 7:=by
 have z:∀ s∈s40Z,SP true R5 s40T s:=zS 1 s40B s31B s31L (zN)
 have tp:TP true R5 s40T s40t:=mTP2 z
 have c:=mDC2 s40B tp 1 134217727 5 27 134217728 (oL [0x40000008000001,281474978807808]) (oL [0xfffffffffffffff,0xfffffffffffffff,32767]) [32768,65536,131072,262144,524288] [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s40C1
 have l6:=lSF2 s40d6 0 [] (dH s40P 2 5 [61298]) c (LN0 true s40T 5)
 exact lSr2 s40B l6
def s41T:=0xf8080000f8080
def s41E:=[(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,0,16)]
theorem s41B:bOK s41T R5 s41E=true:=by decide +kernel
def s41Z:=[(2857740885,6,[1,0,2,4],false)]
def s41C:=uC [0]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[7,15,16,17,18,19],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
def s41C1:=t16 s41t.cuts
def s41P:=[[0]]
def s41d5:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s41L:Lw true R5 s41T 6:=by
 have z:∀ s∈s41Z,SP true R5 s41T s:=zE 0 3 s41B s31B s31L (zN)
 have tp:TP true R5 s41T s41t:=mTP2 z
 have c:=mDC2 s41B tp 1 67108863 6 26 67108864 (oL [4503599694479361,17592186306560,1024]) (oL [0xfffffffffffffff,0xfffffffffffffff,68719476735]) [128,32768,65536,131072,262144,524288] [1,2,4,8,16,32,64,256,512,1024,2048,4096,8192,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s41C1
 have l5:=lSF2 s41d5 0 [] (dH s41P 2 3 [238]) c (LN0 true s41T 4)
 exact lSr2 s41B l5
def s42T:=0x38a038a038a038a
def s42E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s42B:bOK s42T R4 s42E=true:=by decide +kernel
def s42Z:=[(42405,5,[0,1,3],false)]
def s42C:=uC [0]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
def s42C1:=t16 s42t.cuts
def s42P:=[[0]]
def s42d4:=mD WD WP 5 5 [143380]
set_option maxHeartbeats 0 in
theorem s42L:Lw true R4 s42T 5:=by
 have z:∀ s∈s42Z,SP true R4 s42T s:=zE 0 2 s42B s2B s2L (zN)
 have tp:TP true R4 s42T s42t:=mTP2 z
 have c:=mDC2 s42B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,256,512] [1,4,16,32,64,1024,2048,4096,8192,16384,32768] s42C1
 have l4:=lSF2 s42d4 0 [] (dH s42P 2 3 [225]) c (LN0 true s42T 3)
 exact lSr2 s42B l4
def s43T:=8867054473937034
def s43E:=[(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem s43B:bOK s43T R5 s43E=true:=by decide +kernel
def s43Z:=[(4042322160,6,[0,1,3,4],false),(2290649224,3,[4,3,2],true),(15728880,5,[0,1,4],false),(43690,3,[3,2,1],true),(3342387,3,[4,0,2],false),(2576980377,6,[0,2,3,4],false),(3435973836,5,[0,2,3,4],false)]
def s43C:=uC [43614336,1,41484418,66114,3,135366784,101779586,32832,32834,4,5,98368,65602,6,99392,66626,99398,99904,67138,100416,101440,0,2]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[1,3,7,15,16,17,18,19,20],[0,2,4,5,6,8,9,10,11,12,13,14,21,22,23,24,25,26,27,28,29,30,31])
def s43C1:=t16 s43t.cuts
def s43P:=[[1,4,3,0,9,2,13,21,10,22,14,23,8,11,15,17],[5,7,12,24,25,26,27,6,16,18,19,20,28,29]]
def s43d4:=mD WD WP 6 14 [0x2fd250fd1aa154]
def s43x4:=t16 s43d4
def s43d5:=mD WD WP 23 45 [0xf022015423fd1aab6fd251230b0fd252301b0fd2532be]
def s43x5:=t16 s43d5
def s43d6:=mD WD WP 31 50 [0x9230154b5be23015fd2544fd11c230154fd255be26baf172ba]
def s43x6:=t16 s43d6
def s43d7:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s43L:Lw true R5 s43T 8:=by
 have z:∀ s∈s43Z,SP true R5 s43T s:=zS 4 s43B s15B s15L (zS 3 s43B s4B s4L (zS 4 s43B s2B s2L (zS 1 s43B s11B s11L (zS 0 s43B s11B s11L (zE 0 1 s43B s30B s30L (zS 2 s43B s42B s42L (zN)))))))
 have tp:TP true R5 s43T s43t:=mTP2 z
 have c:=mDC2 s43B tp 23 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [2,8,128,32768,65536,131072,262144,524288,1048576] [1,4,16,32,64,256,512,1024,2048,4096,8192,16384,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s43C1
 have l4:=lSF2 s43d4 0 [] (dH s43P 0 0 []) c (LN0 true s43T 3)
 have l5:=lSF2 s43d5 1 s43x4 (dH s43P 26 32 [0x33005502b0020e020e02201b5b5bc130]) c l4
 have l6:=lSF2 s43d6 5 s43x5 (dH s43P 194 102 [0xe1b633050b101040e3b1b600b1101e108014b0133b25b7150e0110b2b2b71002002010e120e280e162e00b8303025020020b910114001a33151b35001bda11b,0x31001aab310e433b40be05010e01b40e01b4101811ba0110014133bf54150046011041400bb11433c054450011004644100144]) c l5
 have l7:=lSF2 s43d7 7 s43x6 (dH s43P 40 48 [0xb068872272992b8b9babb7722672692c16c262e172722929]) c l6
 exact lSr2 s43B l7
def s44T:=0xacecfcecacecfcec
def s44E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,12,28)]
theorem s44B:bOK s44T R5 s44E=true:=by decide +kernel
def s44Z:=[(1347440720,3,[1,3,4],false),(1426085120,3,[1,2,4],false)]
def s44C:=uC [0,1]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,4,8,9,16,17,20,24,25,28,30])
def s44C1:=t16 s44t.cuts
def s44P:=[[0,1]]
def s44d5:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s44L:Lw true R5 s44T 6:=by
 have z:∀ s∈s44Z,SP true R5 s44T s:=zS 4 s44B s11B s11L (zS 8 s44B s11B s11L (zN))
 have tp:TP true R5 s44T s44t:=mTP2 z
 have c:=mDC2 s44B tp 2 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [4,8,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648] [1,2,16,256,512,65536,131072,1048576,16777216,33554432,268435456,1073741824] s44C1
 have l5:=lSF2 s44d5 0 [] (dH s44P 4 5 [59153]) c (LN0 true s44T 4)
 exact lSr2 s44B l5
def s45T:=0x80bf000080bf00
def s45E:=[(0,14,15),(1,12,14),(2,10,14),(3,0,8),(4,7,23)]
theorem s45B:bOK s45T R5 s45E=true:=by decide +kernel
def s45Z:=[(3435973836,6,[0,2,3,4],false)]
def s45C:=uC [0]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[8,9,10,11,12,13,15,23],[0,1,2,3,4,5,6,7,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
def s45C1:=t16 s45t.cuts
def s45P:=[[0]]
def s45d6:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s45L:Lw true R5 s45T 7:=by
 have z:∀ s∈s45Z,SP true R5 s45T s:=zS 2 s45B s16B s16L (zN)
 have tp:TP true R5 s45T s45t:=mTP2 z
 have c:=mDC2 s45B tp 1 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [256,512,1024,2048,4096,8192,32768,8388608] [1,2,4,8,16,32,64,128,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s45C1
 have l6:=lSF2 s45d6 0 [] (dH s45P 2 5 [61425]) c (LN0 true s45T 5)
 exact lSr2 s45B l6
def s46T:=0x808f0000808f00
def s46E:=[(0,14,15),(1,13,15),(2,8,12),(3,0,8),(4,7,23)]
theorem s46B:bOK s46T R5 s46E=true:=by decide +kernel
def s46Z:=[(2863311530,6,[1,2,3,4],false)]
def s46C:=uC [0]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[8,9,10,11,15,23],[0,1,2,3,4,5,6,7,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
def s46C1:=t16 s46t.cuts
def s46P:=[[0]]
def s46d6:=mD WD WP 6 6 [2294100]
set_option maxHeartbeats 0 in
theorem s46L:Lw true R5 s46T 7:=by
 have z:∀ s∈s46Z,SP true R5 s46T s:=zS 1 s46B s16B s16L (zN)
 have tp:TP true R5 s46T s46t:=mTP2 z
 have c:=mDC2 s46B tp 1 67108863 6 26 67108864 (oL [4503599694479361,17592186306560,1024]) (oL [0xfffffffffffffff,0xfffffffffffffff,68719476735]) [256,512,1024,2048,32768,8388608] [1,2,4,8,16,32,64,128,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s46C1
 have l6:=lSF2 s46d6 0 [] (dH s46P 2 5 [61425]) c (LN0 true s46T 5)
 exact lSr2 s46B l6
def rT:=0x8b0f0f88800f00
def rE:=[(0,22,23),(1,21,23),(2,8,12),(3,0,8),(4,7,23),(5,0,32)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0x8888888888888888,7,[4,2,3,5],false),(0xf0f00f0ff0f00f0f,7,[0,1,3,5,2],false),(0x8888000088880000,4,[2,3,5],false),(0xffff0000ffff0000,8,[0,1,2,5,3],false),(0xc0c00000c0c0000,4,[0,3,5],false),(0xff000000ff0000,5,[0,1,5,2],false),(0xcc33cc33cc33cc33,7,[0,1,4,2,5],false),(0xffff00000000ffff,8,[0,1,4,2,3],false),(0x88008800880088,3,[4,5,2],false),(72340172838076673,3,[5,3,4],false),(0xc3c3c3c3c3c3c3c3,8,[0,4,1,5,3],false),(0x9999999999999999,9,[0,4,2,5,3],false),(0xf0f00000f0f0000,6,[0,1,5,3],false),(3435973836,5,[0,4,3,2],false),(0xcc00cc00000000,3,[2,4,0],true),(0xaaaaaaaaaaaaaaaa,9,[1,4,2,5,3],false),(0xa5a5a5a5a5a5a5a5,9,[1,4,0,5,3],false),(3422604288,3,[2,4,0],true),(2852170240,3,[2,4,1],true),(0xcc00cc00cc00cc,5,[0,4,5,2],false),(0xaaaa0000aaaa0000,6,[1,2,5,3],false),(0xaa000000aa0000,3,[1,5,2],false),(0x8888888800000000,3,[3,2,4],true),(0xff000000000000,3,[2,1,0],true),(0xff00ff0000ff00ff,7,[0,1,2,4,3],false),(2863311530,5,[1,4,3,2],false),(0xff0000ffff0000ff,6,[0,1,3,2,5],false),(0xaa55aa55aa55aa55,8,[0,1,4,2,5],false),(0xffffffff00000000,6,[3,2,4,1,0],true),(0xf00ff00ff00ff00f,7,[0,1,4,5,2],false),(0xf0f0f0f00f0f0f0f,7,[0,1,4,3,2],false)]
def rC:=uC [134320768,144736385,136843392,2,33346,66114,0x69a126208103,4,5,0x69b2e8498903,14641924289,0x6ab046821303,73285,0x6ab0c6821303,0x849b68308103,0x8e9326208103,167839878,114521344199,174617367232,8,9,82244042947,142373585091,112308814019,116641038538,208444884675,10813541056,44171393,34373,102981,167905409,32837,0x436e48a06a0814b,139036803,0x41228232658814b,72268,43061903563,112318251211,0xe48a06b0810b,0x688a06b0810b,43060854987,112317202635,0xe48a06a0810b,0x688a06a0810b,209518624963,116101513411,142408188099,178945853638,145092542659,32845,113382555843,0xebb12280810b,113418731715,0xea312280810b,43117482186,86520078303491,171935535296,174655622,14,218645498051,142382075075,113418799299,146409601,0x412282326b0814b,0x41228232658814f,110760579,113927393987,0xeab122808110,0xebb122808110,17,18,101814912,100766336,106528896,32851,102976,117712126147,150963519683,167839879,208415523011,72276,137990784,103841927,73299,211032277194,19,73293,212173652170,82245124298,105447562,13,32833,106498688,0x849b08308103,106499712,104925824,136941696,104958592,10064000,8456832,134318720,109580416,109642880,136937600,76120192,140050570,76121216,101815936,138969219,109644416,69238919,110168704,109645440,136347777,106007168,140085888,76123776,106008192,109609091,105386112,109641866,42570880,42571392,110657667,73300,0x8f1326208103,34381,10874360000,75074196,45678727,45744257,21,100948,42047119,103944847,106411201231,22,103945871,106411202255,103912079,106478277327,106445772495,103916175,106474087119,106378667727,102867599,105400345295,212175817923,142383647939,150938945731,131137,23,106528920,211032248522,207345028291,0x84b046ba0d03,25,44062717542667,44131437019403,111810186,133185,109676675,50728497348875,52340221051147,171053699,0xe59a2258810b,67654,44131432300811,50728502067467,0xe48a0658810b,0x6e312280810b,0x6fb12280810b,0xe59a2280810b,0xe4b08688810b,0xe48b6698810b,144736395,112230539,43121672400,113391993035,111181963,113390944463,137396355,44105866,110691456,33858,167872664,78219395,211032244432,112247996624,112784867536,208415523024,48965910736,12,141692035,139070595,111283331,0xe48a08b0810f,44062717542671,111741063,67674,0xe48a06a0810f,110725251,0x688a06a0810f,72780,44131438067979,0xe48a06b0810f,0x688a06b0810f,44197499928843,111284867,112857731,43088642256,73292,0x6c8a0848810b,0x6c8a0848810f,0x6d0a0848810b,47383609552,32857,44097106116875,44097106116879,52340222099723,106530968,0xe59a2258810f,0xe48a0648810b,0xe48a0648810f,0x690a0648810b,52443266711819,44166865781003,44131432300815,0xe48a0658810f,0x690a0658810b,211032244427,112247996619,0x6cb12280810b,0x6cb12280810f,0x6db12280810f,0x68b12280810b,0x68b12280810f,0xea312280810f,0x69b12280810f,0x6e312280810f,0x6eb12280810b,0x6eb12280810f,0x6f312280810f,0x6fb12280810f,0x68b14280810b,0x68b14280810f,41980042,0xe59a2280810f,0xed9a2280810b,0xed9a2280810f,86424447648011,82311226051,48965910731,0xe48b6698810f,137435276,135338124,0xe59a28b9850f,86418131129099,0xe11a064a130f,77208199,79305351,0xe01b22a2130f,135402136,137499288,0xf9966aa170b,0xe48a00b9970b,0xe48a08a9970b,0xe48a08a9970f,0xf9b6a48a10b,132184,0xe59a2a51a110,52309649367311,0xe59a2a11a10f,44044432,5696,4160,99392,98368,102793347,20,68180,69204,68672,2112,100416,42008714,109117578,102464,110166154,103488,110690442,104000,103874698,69184,65610,68160,32838,100928,101952,32835,32839,111809679,145331343,146379919,75006087,173056143,105387648,82245062864,36944,65627,106467472,99916,43651727,105418896,42078863,42079887,42046095,109617295,110665871,138973328,68692,67148,103913103,65607,103917199,102863503,67668,66124,112856195,145328259,170005123,71756,32842,98392,112240271,169976451,212173623504,208415527120,172597386,136387212,173646474,101447,172531850,78220426,82245125327,104010,168927375,207341359823,207341327055,1,28,102986,142316537039,68170,67655,68682,208444984515,135754,109088912,109613200,110137488,110661776,82285985995,116645724363,116646772939,82252431563,150971908299,136778,150972956875,100419,217034817739,43088642255,111808118987,113418731723,47383609547,135747,116639957195,117176828107,116641005771,113419780299,111708504267,112245375179,112782246091,113319117003,111774564555,112848306379,216464392395,186400669899,150967189707,145301127,43056136395,112849354955,218078675147,211099353291,107082,212173619403,208415523019,82251382987,82251907275,48965910735,145784971,171999376,3648,0,41975952,109084816,109609104,110133392,110657680,43028349135,134211,36938,43095457999,82252431567,150971908303,69191,43060854991,112317202639,43061903567,112318251215,113391993039,113418731727,47383609551,138969232,116639957199,47384658127,116641005775,43089690831,113419780303,112245375183,113319117007,43055087819,43055087823,216464392399,150967189711,43056136399,41975947,211032244431,211569115343,116542963915,116542963919,107075,117616705743,112247996623,108099,112784867535,113321738447,100440,212173619407,208415523023,82251907279,34384,211636225744,151475816643,82186961103,75042439,112352396495,218616172751,185331224783,43117581003,45265064651,49023161035,108078961355,106468348619,24,111774667467,111774667471,42078864,114395583183,48964440779,109187727,48966013643,44176016,206202606283,116545163983,117082034895,135768,82245194443,82245194447,146377872,186398151371,186398151375,111810192,109096605387,43061483215,44672095947,44672095951,105338509003,105338509007,216464496335,14602081995,150967293643,150967293647,111775717071,185331226319,217535616715,185324410575,145329296,206303695051,113426075855,217541808331,102488,218616074443,218616074447,212173623499,212173623503,208415527115,208415527119,185331126479,207341262539,48964343499,104024,212173625035,212173625039,211032314575,186336252623,112786510539,48964408011,186403361487,109154959,48965456587,152038380239,6,42961835723,43095004875,43095004879,47389972171,47389972175,206204147403,102471,217474766539,217474766543,172531856,211032315595,211032315599,152038381263,206330962123,114526036175,115599777999,112378552527,113452294351,116136648911,116673519823,117210390735,117747261643,117747261647,114526560463,115600302287,112379076815,113452818639,212175724747,212175724751,212173627595,212173627599,218616078543,212173629131,212173629135,112379142352,82847047887,49024180431,112374948047,47417237707,135256,136792,212173693135,182172885711,180025402063,49028899531,211160244939,211160244943,47322866891,47322867403,211035989707,211035989711,212240795851,206236650699,78220432,137799,212209339599,211136646351,135247,67648,101440,42575,41039,101455,100431,101443,41034,106570,107594,108106,101450,10,7,134215,27,138969227,140017803,39354507,105414795,106463371,73287,109084811,109609099,110133387,110657675,75335,32848,78676111,144736399,145784975,111181967,112230543,138969231,140017807,39354511,105414799,106463375,41975951,109084815,109609103,110133391,110657679,111808655,29,109711503,110760079,110761615,167907979,135760,140120719,105517707,105517711,172597391,78226575,110760591,44176011,44176015,45748879,111809167,173646479,177836687,112333455,78227087,145331855,112858255,44177039,45749903,111810191,112334479,112858767,102992,105518735,104016,136784,106567307,106567312,106567311,43652751,109188751,107088,109713039,100432,102897291,102897295,145264783,146313359,111710351,109088907,109088911,109613195,109613199,110137483,110137487,110661771,110661775,109090443,109090447,109614731,109614735,110139023,110663311,145330319,146378895,30,110204559,43618959,110203535,176263823,169972363,169972367,12162699,136272,146380431,45717135,172531855,45654160,111714447,112763023,110141583,78161551,111715983,109618831,110143119,173121680,106575,173121679,45719695,109682831,172073611,172073615,110207631,169976459,169976463,45720719,45721231,172591247,176785551,177309839,78220431,145329295,146377871,3,32843,32847,136783,135759,136271,36943,38479,102479,104015,102991,103503,138831,138319,107087,15]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[8,9,10,11,23,27,31,32,33,34,35,40,41,42,43,48,49,51,55],[0,1,2,3,4,5,6,7,12,13,14,15,16,17,18,19,20,21,22,24,25,26,28,29,30,36,37,38,39,44,45,46,47,50,52,53,54,56,57,58,59,60,61,62,63])
def rC1:=t16 rt.cuts
def rP:=[[7,8,3,20,58,69,0,49,90,19,35,151,192,85,12,2],[29,75,70,4,31,350,5,1,156,403,211,331,81,65,86,203],[131,80,279,295,297,28,16,209,441,294,160,23,97,124,136,83],[30,276,132,274,444,161,74,134,300,723,369,89,118,275,91,208],[291,73,410,289,329,181,299,349,99,308,139,92,375,77,354,593],[18,293,287,133,216,522,78,116,123,45,594,464,50,166,278,71],[302,21,298,100,112,122,145,641,96,108,186,745,751,758,107,150],[273,281,309,519,750,57,296,757,94,470,587,628,741,767,798,201],[277,301,743,744,27,769,770,782,317,746,26,753,754,768,771,776],[119,187,254,255,280,282,323,402,33,762,772,778,785,788,795,805],[806,808,817,821,822,855,856,761,114,411,437,742,748,22,749,765],[775,777,44,789,790,797,799,800,801,802,803,804,818,820,823,826],[838,844,863,752,760,763,773,126,137,141,328,346,740,747,779,783],[787,793,815,819,828,830,843,846,851,857,862,872,755,756,759,764],[103,164,195,269,696,791,792,794,796,807,812,814,824,825,827,829],[833,840,864,865,866,867,76,82,786,1001,1011,1042,182,283,303,314],[347,348,642,686,781,784,832,835,842,848,858]]
def rd3:=mD WD WP 49 92 [0xfd1ab1f2274f23aceb14aceb1f034abff96b44abfcdb94f10abfb6afd122b1b44f10af4774f976b9b44f10f1d264]
def rx3:=t16 rd3
def rd4_0:=mD WD WP 343 75 [0xa01fd1ac74ab81f22b0a1f14b6a1d8b6f88a1d8b0afb301b0bbbdab814a01f3c74af471c9b00f1e1f3db0f1d961b096cdb9b09b8cdb954fd1ab01f3c7491f3cf,0x22b0fd1ad91f3cb0abf1b9b0abf0b1b4426b8cdb94c726b6f1d26174f98a1b9b0f98a0b1b44fd256a6174afb41b9b0afb40b1b44a6fd123b974f99ab1b3b0ac5,0xb17d24deac5b174ac5dbb3b0c6ac5b1c14ac5fb5174f58a1b9b0a01fd1aeb0af5b1b9b0a01fd1afb0a0f5bb1b44f99a1b974af11c5b1b0f15bdab6fd150a1b9b,0xa1f62b6af3eb1b3b0a1f19b9b0a01f19c94d0ab97b44d0f10a074f1da61b0aceb1f09b0ace1d8b0fb6ace1b0f48aceb1b0af9ace1b0d5ace1b44abf1f2274ab,0xfceb1b44f23ace154aceb1b374ace15f034c3aceb174aceb1f9bb0fd124aceb1b0ab11f22b0]
def rd4_1:=mD WD WP 341 79 [0xfd1b0ab1174aceb17b44c6aceb174f24a1d8b0abf1f96b0f24abfb1b44a1f09b974a1f09f22b0abffd1b11b0d5f23a014abf0b1d24abf0b1f034bbbdabf14abf,0x1b9c14abf0b1cd4bcabf1b94a1d8b974f18a1d8b0abf1b9f0d4f12abf1b94abfb1b9b44f1dabf174abf1b9b44b7abf1b94abf1b9f304f0babf1b94afd122b117,0x4f18abfb1b44f10abf014f23a0b174f23abf0b14f23a0b1b44bdabf0b14f10bef10abf0b44afd1250b174f23a01c94a6f49b974a1f63b6ab1baabaa1fd126baa,0x1b9fd1b2b0a6cdb9b0a1f9cb6a0b1f9cb44ab11fd1b374fd1b4b11b9b0af1fbaf10a6b6fd257a1b6fd1b4baa1f757f304f31a1f7574a1b9fd1b5b0fd1b6a1b9b,0xafd1b7baaf47b17b44f10af1f074f9761b9b0f9760b1b4426f19b9b0d0fd1271b974f2326ceb14]
def rd4_2:=mD WD WP 171 45 [0x26ceb1f03426f96f0974f4826f96b02bf6f96b44f1d261c142bf6cdb94f1d261f0d4f12f1d2614f1d26b1b44f102bf6b94f1d261f304f1d26fd25874f1d2fd25,0x96b0f1d26fb714f1d261b44b7f1d2614fd127bf1b97426fd122b1b44d926cdb942f20f63b974cc60cbd24f292ba26cddcb94f3126cdb0f1026dcb026fb71f304,0xfd151261b94f1026f4774fd1b831f22b001f3dfd152b0]
def rd4:=(rd4_0++(rd4_1++rd4_2))
def rx4:=t16 rd4
def rd5_0:=mD WD WP 390 76 [0xfd128a015b44a01fd1b9574af9d015b44b7af9d0154a301fd129b44c0bda1574c0a01c98a0f16b358a01fb8b0bba01f168a01f165c14c4a01c974a01fb958ab8,0x1d88f32a0158bba01f148a01d8b0a01d88b7ab80b354ab8015d24af6401574ab8015f034b7c3ab8054bbab801b44b7bbab8014dfab80154ab801cd8ab801c97,0x4bdab80154ab801c9b44ab80f01154bbbda3174a01fba58a301f2d8af1b01c98af1fbaa301f658f330f1e158901fd1bab0bd9f1e1b0fd15390b690f1e1c98c0b,0xd9158c0bd9b1b0c8c0bd9b0c001f3db0c0bd91d654d1c0bd918c091f385749f3915f668901fd12a58bc91f87b090fbbb3b090f16b35c14f4a90b3574901fd1bb,0xb0f4abb9018f4a9015c14fbcf4a01574c49f07b3b0c490f4bb09c5c2b3b0b79c5b69c51cbb38]
def rd5_1:=mD WD WP 374 54 [0x9c5157d24de9c515749c5c215c14c69c5b6df9c515749c51f04b09f11c51b09f01ba96ceb118960b1f0989601d889bf61b989bf60b1b44fd12b9015749fbdba9,0xbf015f034bd9bf0154960dbb374bbbd9618960b1cd89601f2d8bc961b989f20ba961dcb0f0b961b0bd960b18601f3d89601f65b09601f388f32901589f5af4cb,0x69b81f22b0f3290b1b0c8f3290b0fd1bc901b09d401d8891f14f2258f8891f14b091d8f22b0f8891d8b09f9e1b3b0b7d590b354d5901cd8bdd59018bd9b8b69f,0xb301574bc9f640154c89f640574c89b805f034c39b80cd54f769b8018bd9b8d4b0bbbd9b8b09b80b1cd89b801f778bc9b81b98fd1bd901574f0b9b81b954f789,0xb8018bd9b80b18c8bd9b80830f3db3574b79f1c0b354f3fbd91574]
def rd5_2:=mD WD WP 404 12 [0xf3f901c974901f3c58901f3c8301f3d5c1493cdb95749f1c01cd5491b9fd154574fd15591b9b0bd9f1c01549f471c9574fd25a901b0ab501d8830fd12cb358fd,0x25b301b0bb301fd12c8bbbdf02318301fd12c5c14f02301f2d74f02301f658bcb531fd25c8b7fd1beb53054b53fd25d1b374b7f2eb530b34b7c3f2eb5304bbbd,0xf0cb5314dff2eb5308f2eb5301cd4bdf2eb53014f2eb530f018b5301fd1ac74f25bbbdb5314bdb5301fd1564b5b831f2274b531f14b0b531d8b0f88b531d88b5,0x3fb3018bbbdb5b8314c7bbbdb5b0f6730b35d24f05f6730b354cab50b35d24f05cab50b354fd12db53b6fd157b53018bbbdb53c274b7bbbdb538b5301f3c8b53,0xf471c98bd26f1e18fd153260b030f1e1fbe8c0bd26b18c0261f388bc261f878a3ceb118a301d88abf31b98abf30b1b44af1c0158b7af1c0154a60b1f1474a601,0xd88d5a601b44]
def rd5_3:=mD WD WP 408 108 [0xb7d5a6014a6b81b974a6b80b1b44a60fbf174a601f4db44c7a61b974c7a60b1b44abf0158af9f61b974f89abaf1d2631826b81f228f32260b18261f14f228261,0xd8b0f88261d8826f9e1b382fd1bf6018b7d5260b34d52601cd4bdd52601426fb30174bbbd26b81426b80b1cd4bc26b81b942fd1c061b974f0b26b81b94bd26b8,0xb1426f791b974260fbfb38bd2601f4d4c7bbbd2614c7260b1cd4c7bc261b942bf61b974261b9fd1c18261fd1c2b98c7f0b261b942bf60b1b44c7bd260b142f4,0x61b974263cdb0f7a261b0fd1c3be261b9fd1548fd155261b982fd1c4bafc06018fd12ea61b9b0a01fd25e58f98a0b118f98a015b44b7f98a0154a60b1fd1587,0x4a601fd25f8fd159a601b44b7fd159a6014f5ca61b974f5ca60b1b44a01fd260574afb40b118afb4015b44a60b1fd12374a60fd26118]
def rd5_4:=mD WD WP 388 71 [0xa601fd129b44b7a601fd1294f68a61b974f68a60b1b44ac5b11b374ac5b1b0ac5c2b35b0b7ac5b6ac51cbb38ac51cb8ac5157d24deac51574bbac5c218bbac51,0x7b44c6bbac5174b7beace157c14ac5b11b0ac5c2158c6ac5b6dfac51574f58a0b118a01fd15a58a0f5bb118a0f5b15b44ac5b11b974ac5b6f99a0b11b0a0c5b1,0x7b44c6a0c5b174ac51f0458a0c51c98af11c5158af01baa0c5db18f15ab11b98f15a0b17b44c6f15a0b174f15bda158f15a01c98f15a0db18a1f08b98a0b11f6,0x2b0a01f625b44a01f09574a01f08c98a0db1f088d0a61b98af3e1b358af3e157c14a0f3eb1174a01f13f198a0f19b358c3a0f19b0a01fd1c5b0bba01f198a01f,0x195c14a0b11f1974a01f195b44d0a0b1b374d0a01cb8d0a0cbb38a01fd12a58d0a01b98]
def rd5_5:=mD WD WP 398 70 [0xd0a1b974d0a0b17b44d0a01c974d0a0db18a6ceb1b0a60b1f098abf61b98abf60b1b44ace1f09574f48ace1b0d5ace18abfceb1b6abfce15b44ace1b3574c3ac,0xe1b0a01f9bb0a0ceb118ace1f9b58fd124ace1b0aceb118ace157b44c6ace1574f24a1f09b0f24abfb118f24abf15b44abf0b1f0974abf01d88fd12ba0158bba,0x1f098a0b1b6a01d8b0fb6abf018f48abf0b18af9abf018d5abf01b44abf0b1b374b7abf0b354abf01cb74abf015d24afbd01574fc1abf018abf015f034c3abf,0xb174b7c3abf054bbabf01b44b7bbabf014abf0b11c14dfabf0154abf01cd8bcabf0b114a0b11d874abf01b98abfb1b6abfb6f18abfb11b0abf0b11f0d4f12ab,0xf0b114abf0b11b44abf0b178abf0b18c6abf0b174b7abf0b114f23a01574f23abf0154]
def rd5_6:=mD WD WP 404 82 [0xf23a015b44bdabf0154abf01c9b44afd12501574abf0f01154a60b1f4974d9a61b98d9a60b1b44a0b11f6374a0b1b0a01fd1c6b6a0b11fd1268f21ab11b98f21,0xab6f21a0b17b44c6f21a0b174f21a01c98fa0a0b1b38a60b17d24dea60b174a60dbb38a601fc28a60b17f034fd15ba60174c3a60db8bbbda618a01fd1c758af3,0xa0b118a61b97c14c6a60b18a60fb5174a60b1cd8a601f2d8bca61b98c6bca60b14a1f69b974a01f697f0d4a0b1f697b44a0b11f9c74ab11b9f758fa0ab11b98a,0x61b97f0d4f12a61b974a6b1b97b44fd262a61b974af20baa1b9f758a61b97b44b7a61b974a61dcb0a61b97f304f31a61b974f0bbef18a6b17b44af1f0b1174af,0x1f0b17b44f7bababda60b174f10a607b44a60f11b174af47157b44f7ba01c974a60db7b44a601f6574]
def rd5_7:=mD WD WP 398 120 [0xa0db1fd1c874a601f3882f20c5b1b38f9926b626c5b17d24de26c5b17426c5dbb38c626c5b1c1426c5fb5174f58261b98260b1fd15a82601fd1ae826f5b1b982,0x601fd1af8260f5bb1b44f99261b97426f11c5b18f15bd26b0f7c61b98f7c60b17b44f7c601c974f7c60db182f201f08b98b726b6fd150261b0261f62b0260b1f,0x62b44fd15cb726074fd15c26b98f1226f08b6fd15026b1b0fd15cf12260826f3eb1b38f9760b118f976015b44261f19b974260b1f19b442601f19c94d0fa121b,0x974d026b97b44d0f102607426ceb1f09826ce1d88fb626ce18f4826ceb182f9a6ce18d526ce1b442bf61f22742bf6ceb1b44f2326ce15426ceb1b37426ce15f0,0x34c326ceb174260b1f9b826ceb6fd12426ceb1826b11f228fd1b026b11826ceb17b44c626ceb174f2426b1f098f24261d88f24fb62618f24f4826b18]
def rd5_8:=mD WD WP 407 5 [0xf242f9a6174f24d5261b442bf61f9674f242bf6b1b442f9a60f0974fd12b260b18261f09b9826b1b6f1826b1f098261f09f2282bf6fd1b118d5f2326014fd15d,0x260b174b7fd15d260542bf60b1d2426fbd0b1742bf60b1f034bbbd2bf6142bf61b9c142bf60b1cd4bc2bf61b94261d8b974f18261d88f1d26018f1d26b1b02bf,0x61b9f0d4f122bf61b942bf6b1b9b442fd26361b974f1d2bf618f1d261b98f1d26182f20bf1b9b0fa12ba2bf61b9b44b72bf61b942bf61b9f304f0b2bf61b9426,0xfd122b1174f182bf6b1b44f102bf6014f23260b174f232bf60b14f23260b1b44bd2bf60b14f10bef102bf60b4426fd1250b174f232601c94f8a61b974261fd26,0x4b6fd265261b026fd12fb1b38260b1fd1c98260f49cb8260f49b9826b6260b1fd1cab0d9bbbd2614d9260b1cd4d9bc261b942601fd1cb74261fd1cbb98d9f0b2,400276]
def rd5_9:=mD WD WP 386 103 [0xd9bd260b14f5d6b11b974f5d6b6f5d60b17b44c6f5d60b174f5d601c98261f63b9826b1b626b6261fd126b6261b9fd1b282fd26661b98f212f20b6bd26b1b382,0x60b1f0ab44260b1f0ad242fd15e0b1b374cc60cbb0cc60b35d24f05cc60b354f2920cbb374f2920b35d24f05f2920b354260c2cbd24fd12d260b354bd261cb74,0x261f38b38b726b626dbb6fd15f601cb8fd157260154bbbd26c274b7bbbd268261dcb9c14f0b261b974bc26cdb0261b626b1b626b6fd1cc260cdb0bc26f4eb982,0x61f77b0f05261b0bc261dcb94f31bc26182f201f69b974261f9cb0260b1f9cb4426b11fd1b374f78261b98bd26b1b0260b1dcb44bd261b974fd1276b1b626fb7,0xb11b942f1f61b974261dcb9f0d4f12261dcb94f1026b97426b1dcb9b44fd13026b1b974fd267261b0261f757f304f31261f7574]
def rd5_10:=mD WD WP 380 116 [0x261b9fd1b574fd12761b98261b9fd268426fb71b97426fb71b94fa12617f304f31fa126174261dcb9b44fd130261b974b7261dcb94fd1b6261b974f0b261dcb9,0x4261dcb9f304fd26921b9742fd1b76ba261dcb0f31f0b261b94f0b26cdb97426f47b17b44f102f1f6074fd13160b17b44f10bd26074f2901f3d826f471c9b0fd,0x13160b6bd260db82b83cdb954c72bacc0f6ab35c14ccf6b30b354caf6b2b6ccbd3b6ccbd3b0cc30f01b6cc3b6cabd20b6cabd2b0ca20f01b6ca2b6fc030b3574,0xcc30b35f6c4cc30cb5d24cc3f07b3574ca0f3db6ca20b35f6c4ca20cb5d24ca2f07b3574f26230cbd24fd26a230b354fd26b23018fd26cbefa230b35d24fa32b,0xafd26d230b354bbfc030174f26bbbd238fd1b8301f3c8231f3cf228fd1ad231f3c8fc03015c14ca01f3db023cddcb954f3123cdb0fd26e230574]
def rd5_11:=mD WD WP 41 76 [0xfd151230154f1023dcb98fd151231b0fd160ccbd318fc301f3d574f3301fd152b0fd26f230b0]
def rd5:=(((rd5_0++(rd5_1++rd5_2))++(rd5_3++(rd5_4++rd5_5)))++((rd5_6++(rd5_7++rd5_8))++(rd5_9++(rd5_10++rd5_11))))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 417 64 [0xfd1cda01574a30157fd1ce4afd1cf01574a30157fd1d04fd128a01574a301fd158b0f5ca3015b44af9d01574a301fd123b0f68a3015b44f68b7a30154c0a0c21,0x574c0a0157b44c6c0a01574b7bea0f39b0f4fa0b6a01f16b0c4a01b3b0c4a0b0c4c3a0b0c4bba018c4a0157c14c4bca01574c4a0157b44c4b7a01574a0f4cb0a,0xb801f14b0abaf7dab801b0ab801b38c3ab8018bbab801b2ab80157c14ab8015b2bcab80154ab80157b44ab8015b2c6ab801574b7ab80154f50a01b3574a30c2b,0xb7a30b0a30157d24dea301574af37b6a30157f034b7c3a30574bba30c21b2bba3017b44c6bba30174b7beaf270157c14af2701574a30c215c14c6a30b0dfa30,0x1574a301cd8c6bca30154fbc301574caabaa301f04b0af1b0157b44af1b01574]
def rd6_1:=mD WD WP 412 90 [0xbda301574a301c97b44a301c974af510158a30f11b6a30f01b0901fd1d1890f1ec21b090f1e157b44c690f1e1574b7be901fd1d28c090c2b3b0b7c090b0c0901,0x57d24dec0901574c090157f034c0c3bc91574b7c0c3908c090c215c14c6c090b0dfc0901574c0901cd8c6c0bc90154c091b9574c090157f0d4c090b157b44c09,0x157fc44c8c09057b44c6c8c090574f33c0018c0901f04b0f26c0901890fd1d3157b44c09f6db6c0bd901574c0bd9157b44c0bd91574c0901d65b44d1c09018c,0x901c9574c090f1118c0901f8b8c090f0118c090dbb0d1b7c090154c09015fc574c09f0715b2c0901f6eb0bc90f391890fd1d4b090f391d6b0d090b38d0c390b,0xd090157c1490f13b3574901f87b0bc901f13b0901fbb8f4f90b3b0f4fc390b0f4fbb901b090f16b38901fb8b0]
def rd6_2:=mD WD WP 425 74 [0x9d401f16574bb9ba901f165c14f4a901574c4901cbb0c490b357c14c490cbb3574d1c490b0c49015f5e4c4901f7e54c4c3bc90574c4c390d68c490f578c490fc,0x6b0c4901d65c14c4901f34574c490f528c49f2c01b0d1c4bc90154c4bd901574c4901c98c49015f66b2c490f0715b2c490f6e89c51b3b09c5157c14f58901574,0x90c5c2b690c5157b44c690c51574b7be96fa4b0960157fa54960157f8c496ce15749601f09b09bf60b11b29bf6015b44901f09574c39bf01b09bf015c149bf01,0x5b449601f49574d996015b44d9b7960154901f63574960b1b38960c2b358b7960b09601cbb3b29601cbb2960157d24de96015749fd132b6960157f034b7c3960,0x574bb960c21b2bb96017b44c6bb960174b7be9f3a0157c149f3a01574960c215c14c6960b0]
def rd6_3:=mD WD WP 387 57 [0xdf96015749601cd8bc960b11b2c6bc9601549601b97496b6960b17b44f33601574f299ba9601f04b09f1f0157b449f1f01574f7b90157b44bd96015749601c97,0xb449601c9749fd1330158960f11b6960f01b0960db1b290f4c1b358901fb98fd1d5901b090fd1d6b6c890f4cb69b80fd1d789b8fd1d80b0f329b801b09b801d8,0x89fd1d901f148f329baf3290189d401f14b0bb9ba90b1b0c890b6901d8b6901d88fd1da901b09b80f9eb6d59babe901fd1dbb0d5901b3b0d59015c14bcd59015,0x4d59015b44b7d59015490fd1dc15749b8015fd13449b801b35c149b80b1b3574b79b80b3549b801cb5749b8015d249fd1dd015749b8015f5e49f64015749b80f,0xb2b69b8015f034c3bc9b80154c8c39b80574b7c39b805490fd1de1574]
def rd6_4:=mD WD WP 406 95 [0x9b8015fa649b8d4015b44b79b8d40154bb9b8015b44b7bb9b801549b801f34574c89b8015c14df9b801549b801f345c149b80f525749b80fc7b09b801cd54bc9,0xb80b118901fd1df5749b801b9b09b8b6f189b81b09b8015f0d49b80b15b449b80f5a1574c89b805b44bd9b8015749b801c989b8f6d015b44bd9b8b6bd9b80154,0x9b801c95b449b80f011549b80f0715749fd1e00b0901b3fd161b0f5090b1b38f50901cb89f2701b38930c2b35c14f4690b3574f333baca9baf2693ba930dbb0d,0x1b7930b354f7a901b3574f7a901cb8f7a9018bd93ba9fd1e1b69f1c01b3b093f07b69301f4b89fd1350189fd135015f5e4bc9f37015749f3701d689fd1e2018b,0xc93015f034c893057b29301d65b2c3930cd57493015fd1e3b2f3f90c215b2f3f90157b44c6f3f901574b7be9fd1e4b6]
def rd6_5:=mD WD WP 375 84 [0x9301fd1e5574f7693018bd93d4b093d401c9b2f33bb3015b2cabb9b6f26bb9301b2bb9f1b015b2bbbd93b0bb9f510b09f2701d65c149f2701f34574901fba8fd,0x162901b0c89f27bac6c89305c14f333018ca9baf2693ba9f51b69301f8bb09f1c0189f3a01f34574fd1e690f5289fd1e701b0930b1cdb09301f2d8d19301cd54,0xfd1369f2c01574fd1369b69301f77b0f46bc9018bc931b98bc9f510154bc9f1cb6f89901b9574f899b6931dcb6f0b931b09fd1e8018f7893babd930b18c890f3,0xe189fd1e90b0c8bd930b0301f3d8fc3901f04b09301fd1638bd9f1b0189f1b01c98fd1649018fd1ea90157b44fd1ebbd90157493fd10db6bd9301d654d1bd930,0x1b29f1c015b449f1f01c957493015f65b293fd165015b2930fd1ecb0fd1ed90b09301f38b0b79f1c0154]
def rd6_6:=mD WD WP 442 76 [0x9fd1ee015f66749fd1ef015b2fd13793ba901fd1f08fd1f190f071b0f5cb53015b44a30157fd1664a30157fd1384a301fd10e574af0c3015b44a301fd139574f,0x25a3015b44f25b7a30154ab501f16574ab501f148ab5b8015b44b7ab5b80154ab5301c974f02f1a01b35b2f02f1a018f0230c2b3b0b7f0230b0f0230157d24de,0xf02301574f0230157f034b7c3f0230574bbf0230c21b2bbf023017b44c6bbf0230174b7bef0230c215c14c6f0230b0dff02301574f02f40b6f02301cdb0c6bcf,0x230154301fd12c574caf0201b0f02301f04b0bdf023018f02301c97b44f02301c974f0230f11158f0230f01b0bbb53017fd1664fd270b5301574fd167b530b3,0x8bbfd167b5301b2fd271b530b3b2b5fd27230158bbb53017fd1384bcb53015b2fd273b5301574b530fd13ab38b5301fd2748bbb5301fd13ab2b5301fd13a5c14,0xb5301fa7b374b530b0c3b530fa78b5301fa77c14bcb5301fa774b5301fa77b44f41b5301c974]
def rd6_7:=mD WD WP 474 12 [0xb7b5301fa774fd128b53015b44f2eb5301fd10e74b5301fd2755b2fd276b53018bbb5301fd10eb2fd1f2f2eb5301b2f2ef0cb5301b44fd1beb5301574f2eb530,0x1b3b2b7f0cb530b354f0cb53015d24b5fd277301574f0cb53015f034c3f2eb530174b7c3f0cb53054bbf0cb5301b44b7bbf0cb53014f2eb5301c14dff0cb5301,0x54f0cb5301cdb2bcf2eb53014f2eb5301b44bdf0cb530154f0cb5301c9b44f0cb530f01154b7f2eb53014b5301fd1b9574b5f9d3015b44b7b5f9d30154b530fd,0x139b3574b5301fd2788bbb5301fd139b2b5301fd2795b2f25b7b530b354f25f05b5301b2f25bbb5301b44f25b7bbb53014b5301fd156c14f25b5301cd54b5301,0xfd156b44f25bdb530154c0bdb531574c0b5301c9b2bbb53017f8d4fc8b5301574f35b530b38bbf35b5301b2b53fc9015b2bbb53017fa84bcb53015b2fd168b53,0x1574fd1f3bab530f16b3b0b5301fb88bbb5301f16b2b5301f165c14c4b5301c974fd169b53015b44b7fd169b530154b5301fb9574b5b8301d8b2f32b53015b2,0xbbb5301f14b2]
def rd6_8:=mD WD WP 448 60 [0xb5301d8f1474b5301d8b2fd16ab530158b7b5b830b354b5b83015d24b53f6401574b5b83015f034b7c3b5b83054bbb5b8301b44b7bbb5b83014dfb5b830154b5,0xb8301cdb2b5b8301c974bdb5b830154b5b8301c9b44b5b830f01154fd1f4b53015b44b530f53b3574bbb5301f53b2c7b7b530b354c7bbb5301b44c7b7bbb5301,0x4c7b5301cd54c7bdb5301b2f6730b3574cab5bab530c2b35d24f05b530c2b354bdb531b3574b5301f0a5b44b5301b3c974b7b530f0ab354deb7b5308b5301f0a,0x5d24b5fd13b01b3574b5301b3fa9b2def05b530154f67bb30174cabbb5b6bbb530c27b44f5fb53018bbbdb53b0bbbdb53174b7bbb5307b44b5301fba574f6730,0x15c14cab5babcb5301f2d74b5301f2dcdb2b5301f2db2f67bc30154cabcb5b6bcb5301c974fd27a3015b2fbccabafd27bbebdb530c2b0fd27cb5301b2b5f1b30,0x1c98b7bdb5305b2bdb5301c9b2f5fbdb5301b2b5f1f301c9b2b5301f65b2]
def rd6_9:=mD WD WP 420 126 [0xf5fb5301c974fd27db5301b2cc30fb158ca2bacc3015fd13c4ca2babd2daf1b1574260f1ec21b2260f1e17b44c6260f1e174b7becc30f1e15b2ca2ba2301fd1b,0xa8bd23f1e18fd153230b0230f1e1c9b2c0261b9b2c0260b17b44c0bd261574c02601c9b2c0260db1b2c0bd2315b2c0bd23b18c8c0bd238c0301fbe8c0bd231d6,0x54d1c0bd231b2c0231f3857423f07f611823fd1f50b0f86a601b2f86260b38fd16b30b358fd16b3015c14ca20b3574ca2015c14a60157f8d4bb26018fc826015,0x74fd27e23b6fc82301d6542fd1f630b3574f35a6018f35260b38bbf352601b2d1f35230b3542cf60cbb37426fc9015b22cf3f07b382cf30f4b8c323fc90823fd,0x27f018d123fc90154fd280230157423f3915f66b22301fd12a5b2a601f13b2260f13b382601f878bc2601f138c720f13b35b2c7bc201f13542f1a0f13b3574]
def rd6_10:=mD WD WP 442 107 [0xbc231f875742f4001f1382301fd28182601fbbb2230fbbb358a60157fa84bb26018bc26015b2fd1682601574fcabafca30b3b0fcabb301b0fca3015c14a601f1,0x6574260f16b382601fb88bb2601f16b22601f165c14230f16b38f4a230b35742301fd1bb8f4abb2301b2f4a23015c14fd1f3f4a301574f29f4a2b6c4f8ab6c42,0x601cb8c4260cbb3b2c42601c9b2c7c4bd20154c423f07b3574c4230f4b8a3fa418a30157fa54a30157f8c4a3ce1574a301f09b0abf30b11b2abf3015b44a301f,0x49574d9a3015b44d9b7a30154a601f14574d5a601b2a6b80b1b0a6b8015b44b7a6b80154a601f53574a601f4db2c7a60b118c7a6015b44c7b7a60154a631b974,0xa630b17b44a6301c974a630db1b223c5c2b35b2b723c5b023c51cbb3b223c5157d24de23c5157423c5c215c14c623c5b0df23c51574]
def rd6_11:=mD WD WP 458 117 [0x23c51f0457423f11c51823f01b6263ceb11b22630b1f09b226301d8b22bf631b9b22bf630b1b4423fbd015742bf3015f034bd2bf3015426f1c015b44b726f1c0,0x1542601fb957426b801d8b2f3226015b2bb2601f14b2260b182601d8b02601d8b2d5260f9e18bed52601b38d52601c14bcd526014d52601b44b7d526014fd16a,0x260157426b80b1b3b2b726b80b35426b801cb7426b8015d2426f640157426b8015f034b7c326b8054bb26b801b44b7bb26b8014df26b8015426b801cdb2bc26b,0x80b11426b801b97426b8b026b80b1b44bd26b8015426b801c9b4426b80f01154260f79b1174260f53b35b2bb2601f53b2260fbf1b22601fd1f782601f4dc1426,0x1f4db44c7260b1b374c7b7260b354c72601cb74c7bb2601b44c7b7bb26014c72601cd54c7bc260b114c72601b974c726b0c7260b1b442bf60158]
def rd6_12:=mD WD WP 411 117 [0xc7bd2601542f1a60b1b3742f1a601cbb2fd1f82601b22601b3fd1618f50260b1b3b2f502601cbb22630dbb3b22f20601cbb2f7a2babbbd2631b22601fba5b2fd,0x1622601b22f4060b1b02630b1cdb226301f2db2bc2631b9b22f9f60b0f892ba2f2063b02f9f6b0f892ba2631dcb0f0b26318bd2630b1b2fcb6015b2fd1313015,0x7b4426f1b01c974fd1642601b226301f65826301f38b2fd282a015b2fd283a6018a60157fd1ce4fd284a601574afd285b6a601fd2868a60157fd1d04a601fd28,0x7574fd12ea60b11b2f98a015b2a601fd158b0fd159a601b2f5ca60b1b0f5ca6015b44b7f5ca60154afb401574a601fd123b0a601fd129b2f68a60b118f68a601,0x5b44f68b7a60154ac51b3574bbac518ac5157c14f58a01574a0f5bb6a0c5b118a0c5c2158a0c5157b44c6a0c51574b7bef15a0b11b2f15a0c2158]
def rd6_13:=mD WD WP 412 58 [0xf15a0157b44c6f15a01574b7bea6fa4b0a60157fa54fd13da601574a0b11f08b2a01f0857b44b7a01f08574a01f628a60157f8c4a601f19574d0a60b11b2a0f3,0xe15b2d0a01f138fd1f9a0158d0a0157f8c4d0a01f19574bed0a01b3b0d0a0b0d0c3a0b0d0bba018d0a0157c14d0bca01574d0a0b11b2d0a0157b44d0b7a01574,0xa6ceb0a601f09b0abf60b11b2abf6015b44b7abf60154abfce1574a0baabaf24abfbaabf01f09b0abaf48abf01b0d5abf01b2abf01b358c3abf018bbabf01b2a,0xbf0157c14abf015b2bcabf0154abf0b1174abf0157b44abf015b2c6abf01574b7abf0154a601f49574d9a60b11b2d9a6015b44d9b7a60154a01f63574f21a0b1,0x18f21a0157b44c6f21a01574fa0a01b38a60b11b3b2a60b18a60c2b358]
def rd6_14:=mD WD WP 407 44 [0xb7a60b3574a601cbb3b2a601cbb2a601f0a58a60157d24dea601574f05beafd132b6fc1a6018a60157f034a60f8e1574c3a60b1b2b7c3a6058bba60c21b2bba6,0x17b44c6bba60174b7beaf3a0157c14af3a01574bca6157c14a60b118a60c215b2c6a60b0dfa601574a601cd8bca60b11b2bca60c2154c6bca608a0b11f6974a,0x60b11b98a60b0a6b1b6a6b6f18a6b11b0a60b117f0d4f12a60b1174a60b117b44a60b18c6a60b174b7a60b118fbc6015b2f29abaa601f04b0a60c257b44af1f0,0x1b0af1f01574f7ba0157b44bda601574b7a6057b44a601c98a601c974afd1330158a60f11b6a60f01b0b7a60db1b2be2f20c51b35826c5b11b3b226c5b1826c5,0xc2b358b726c5b026c51cbb3b226c51cbb226c5157d24]
def rd6_15:=mD WD WP 440 34 [0xde26c51574bb26c5c21b2bb26c517b44c6bb26c5174b7be2f3ac5157c1426ceb626c5b11826c5c215b2c626c5b0df26c51574f58260b11b22601fd15a5b2260f,0x5bb11b2260f5b15b4426c5b11b97426c5b0f99260b118260c5b17b44c6260c5b17426c51f045b2260c51c9b226f11c515b226f01b6260c5db1b2f1526b11b9b2,0xf15260b17b44c6f15260b174f15bd2615b2f152601c9b2f15260db1b2bc26fa415b2fd288bebb26017fa54fd2892601574fd13d260b38bbfd13d2601b22f4260,0xcbb3b226fd1f5015b2f7c60b11b2f7c60157b44b7f7c601574261f08b9b2260b1f087b44b7260b1f0874260b11f62b226b1f08b9b2260b1f087f0d4f12260b1f,0x874fd1fa260b1b22f1f01f08582601f625b442601f095742601f08c9b2260db1f08b226f3e1b35b226f3e157c14260f3eb11742601f13f19b2bb26017f8c4bc,0x26015b2fd28a2601574f97ba260f19b3b0]
def rd6_16:=mD WD WP 440 13 [0xc3260f195742601fd1c58bb2601f19b22601f195c14260b11f19742601f195b44d0201fd28b574d0f8a018d0260b1b38d02601cbb2d0260cbb3b22601fd12a5b,0x2fd28c26018d02601b9b2d026b0d0260b17b44d02601c974d0260db1b2260b17fd0ef4260b182601fd28db0fd28e26fd13e01426ce1f09574f4826ce18d526ce,0x1b22bf6ceb1b02bf6ce15b4426ce1b3574c326ce182601f9b8260ceb11b226ce1f9b5b2fd12426ce1826ceb11b226ce157b44c626ce1574f24261f098f24f482,0x618f24d5261b2f242bf6b1b0f242bf615b44d52601f09742bf60b182bf601d8b2fd12b26015b2bb2601f09b2260b1b0260b182601d8b0fb62bf601b2f482bf60,0xb1b22f9abf601b2d52bf601b44f8abf01574fd15d26ba2bf60b1b3b2b72bf60b3542bf601cb742bf6015d2426fbd01574fc12bf601b22bf6015f034c32bf60b1,0x74b7c32bf6054]
def rd6_17:=mD WD WP 464 33 [0xbb2bf601b44b7bb2bf60142bf60b11c14df2bf601542bf601cdb2bc2bf60b114260b11d8742bf601b9b22bf6b1b02bf6b0f182bf6b1182bf60b11f0d4f122bf6,0xb1142bf60b11b442bf60b17b22bf60b1b2c62bf60b174b72bf60b114f232601574f232bf60154f2326015b44bd2bf601542bf601c9b4426fd125015742bf60f,0x1154f8a60b1174261b97f8f426fd12f1b35742601fd1c98260fd12fb11b2260f49b35b2bb2601f49b2260b182601fd1ca58d9260b1b3b2d9b7260b354d92601,0xcb74d9f05260154d9bb2601b44d9b7bb26014d92601cd54d9bc260b114d92601b974d926b0d9260b1b44d9bd260154f5d60b1174f5d60157b44c6f5d60157426,0xb11f63b2260b182601fd1c6b0260b11fd126b2f2126b11b9b2f2126b0f21260b17b44c6f21260b174f212601c9b22f2060b1b3b22f2060b11b2fa0260b1b3b2,0x260b1b37b44b7260b1b374260b11f0ab2]
def rd6_18:=mD WD WP 424 107 [0xf05260b1174260b1b37f0d4f12260b1b374260b1f0a8260b1b37d24260b18de260b1b374de260b1b2f05260b1b38cc60b35b2f292ba260c2cbb38260c2b35d24,0xf05260c2b354bd261b35742601cb7b442601f0a5b22601b3c974260db1b3b2b72601cbb2b7260dbb3b2beb7260cbb0b7260f0ab354deb726082601cbf0a74260,0x1cb7d24de2601cb74f05be2601fd16c82601cb7f6c4fd16d2601cb74fd16ebe2601f0a5d242fd15e01b35742601b3fa9b2def052601542601fc2b3742601fc2b,0x2260b17f034fd15b260174c3260db8ccbb6018f29bb2b6bb260c27b44f5f26018bbbd26b0bbbd26174b7bb2607b442601fd1c75742f3a60b11b2261b97c14c62,0x60b18cc60158f292ba260fb51742601fd28f582fd11360b11b2bc260b1cdb2bc2601f2db2260b11cdb2260b182601f2db02601f2db2]
def rd6_19:=mD WD WP 408 95 [0xbc26f4e0b174260b11f77b2f0b260b11b2bc26b11b9b2bc26b0bc260b17b44c6bc260b174c6bc260b14ccbc60154f29bc2b6bc2601c974261f69b9b22601f697,0xf0d4260b1f697b44260b11f9c742601b97f0d4f122601b974260b1b97b44260b11dc742f20601b9b22601b97b44b72601b9742601dc82601b97f304f312601b9,0x74f0bbe2f206b1b026b11b9f75b2fa026b11b9b2fa1be261b97f0d4f12261b97426b1b97b4426b11dcb974f0b26b1182f206b0261b9f758fa1261b98261b97b4,0x4b7261b974261dcb0261b97f304f31261b974f0bbef1826b17b442f1f60b1174f782babdbe2f1f60b17b44f7b2babdbebd260b174f102607b44260f11b174fd2,0x9060158fbcf29babd260c2b026f47157b44fd13160b6f7b2601c974b7bd2605b2bd2601c9b2f5fbd2601b2260db7b44]
def rd6_20:=mD WD WP 417 13 [0x2601f6574f5f2601c98b72601f38b2260db1fd1c8b2260db1f38b2260b020fd16fb358ccf0f0b62fd29101b0201fd16f5c14ccf0f01b023f5af4c15742b831f2,0x28f32230b18c8f322308fd1bc2301823d401d8b2231f14f225b2f88231f148231d8f228f88231d88d52fd1fb01823f9e1b382fd1bf3018d52f1ab6b7d5230b35,0x4d52301cdb2d9bcd5201b2bdd523b0bd2b8b623fb301574bc23f640154c823f640574c82b8305f034c32b830cd54f762b8301b2bd2b83d48bbbd2b8382b830b1,0xcdb22b8301f77b2bc2b831b9b2fd1bd23015742fd1c031b982f9fb8b6f0b2b831b954f782b8301b2bd2b830b1b2c8bd2b830b22301fd29257423f791b98230fb,0xfb38fd17030b0fd1703015c14230faab3b0bd230faa54fd2932301574bd2301f4d54c7c3230cdb2c7f762301b2c7bd23d48c7bbbd238c7230b1cdb2c72301f77,0xb2c7bc231b9b2]
def rd6_21:=mD WD WP 397 114 [0x231b9fd1c1574231fd1c2b98c7f0b231b954c7bd230b1b2c7c8bd230b22f1a3f071574cc301b35c14ca2bacc30b357b2ca2bacc30c2b35b2cc30b020c2f6ab6c,0xa20c2b0ca20b0fcc230c2b0f6b230c2b354ccbc308cabc2b6bd23b1b3574230b1f0a5b44fd17130b3574fd1722badef1223054230b1f0a5d242fd13b0b1b3574,0x230b1b3fa9b2fd17330b35b2fd1742bacc30b35b44ccb730b354cc3015d24ca20b35b44cab720b354ca2015d24bd230c2b354bd23b0230f01b623b6fd12d2301,0x8cc0f6ab3574ccca0b6cc30f04b6fcb30b030fbeb6cc30cbb6cc30b35d24f05cc30b354d1cc30b3574ca20f04b0f33ca0b020fd175b6ca20cbb6ca20b35d24f0,0x5ca20b354d1ca20b3574fcc230f048f26230cbb3b2f26230b35d24f05f26230b354230c2b35f6c4230c2cb5d24fd12d230b35423f07c2b3574]
def rd6_22:=mD WD WP 419 25 [0xbd2301f0a54bd231cb574d1bd231b3542301cbc974fab23015b442301f4b8cc30b3574231f38b6b72301f4b54b723f38b357423dbb6fabb7230b354fd1fcb723,0xb2b723f07b3574b72f1c30b354b7230f4b8fd15f301b35742fd1fdba2301f0a5f6c4fab2301cb742fd13b01cb5b22301fd16c5f6c4fd15f301cb5742fd1fdba,0x2301cbd6f6c4fd16dfd16e230154fab23015d24fd157230154230f90b35d242301f4b8fd1fe301b3574fd1fe301b3fa9b22fd15ebaf052301f4b5423fd176f07,0xb3574fd13f23b6fa230b0fa32bacc3015f5e4ca2ba2f403015f034ccc3305c14cac32b623fd2940cd574ccc3bc3054cac3bc2b0f3fbd231574f3f2301c9b2cc3,0xf575b2ca2bacc3015fa64ca2baf76230c2574bd23d4b0b7f762308b7bd23d48bd23d41c9b2f5fbd23d41b2bbfcb3015b2f33cabbb6f26bb2307b44bbbd23c25,0x74b7bbbd238bbbd23fd10d1b2]
def rd6_23:=mD WD WP 402 124 [0x2301f3c5742301f3cb2231dcb95c14f0b231b9574fd1713015c14fd1722bac6fd1ff23054fd1733015c14fd1742bacc01f6ab0ccca01b0cc301f04b0ccf6b301,0x54fcb3015c14301fbeb0ccdf30154ca201f045c14caf6b20154f33ca015c14201fd175b0cadf20154f6b2301f048cc3015c14fcddf23054fa23015c14fa32bac,0xc30f52574ca2ba2f4031b9b0fd140230cd823f2c01f2db2bc23cdb95b2bc230f90cd54231cdb957423b1b623b6fd1cc230cdb0cc301cd54ca2ba2f1c3babc23f,0x4eb9574bcfd2003018bc2fd201b623fd1770fd1788fd179fd1402308fd2003f2c0182fd201ba231f77b98f05231b0bc231dcb954f31bc2318fa2bc301574fa3b,0xc2b6fa2bc30154fa3bc2b6f78231b95742301dc5f0d4bd23b1b9574230b1dc5b44bd231b95742301dc5f3042fd20201b9574f31f0b230154231dcb95f0d4]
def rd6_24:=mD WD WP 331 17 [0xf12231dcb954f1023b957423b1dcb95b44fd13023b1b9574fd1c3231b0231b9fd1548231dcb95b44fd130231b9574b7231dcb954fd155231b9574f0b231dcb95,0x4231dcb95f3042fd2021b9574231dcb6f31f0b231b9542fd1c431b9574f0b23cdb0c8bd230b1b2f10bd2305b2c8bd230c9b2cc30f01154fc0301574cc3015fd2,0x954fd160cc3015b44fd296301574ccbdbecc3f6d015b44ccbd3b6ccbd30154cc30f071574ca20f01154ca01f3d574fc3f3301b0f33f29baca201fd152b0cabd2,0x18ca2f6d015b44cabd2b6cabd20154ca20f071574bd231f04823f07b6f26bd2308bd230db8fcebd230154bd2f1cb623f471c957423fd1760fd17a8fd13ffd20,0x323082fd2970f0718]
def rd6:=((((rd6_0++(rd6_1++rd6_2))++(rd6_3++(rd6_4++rd6_5)))++((rd6_6++(rd6_7++rd6_8))++(rd6_9++(rd6_10++rd6_11))))++(((rd6_12++(rd6_13++rd6_14))++(rd6_15++(rd6_16++rd6_17)))++((rd6_18++(rd6_19++rd6_20))++((rd6_21++rd6_22)++(rd6_23++rd6_24)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 341 110 [0xfd204a301574fd12ebef5cbef68bec0ab6c4beab8baa301b3b0c3a3018bba301b2a30157c14bca301574a30c2b0a30157b44c6a301574b7be901fd205890f1e1,0xb090fd206b6c0901b3b0c0c39018c090157c14c0bc901574c090b1b0c8c090b0c090c2b0c090157b44c6c0901574b7bec0901d68d1c0901890f39b0d090b6901,0xf13b0f4f901b0901f16b0c4901b3b0c490b0c4f06901b0c4c3908c49d401b0c4bb9b6c49f7fb6c490157c14f54c4901574c4bcbac4c8bac490157b44c4b79015,0x74c4901d68d1c4901890c5b09f4260b6901f088d09601b09bfba9bfb6d996baf219b69601b3b0c396018bb9601b2960157c14bc9601574]
def rd7_1:=mD WD WP 393 29 [0x960b1174960c2158960157b44c69601574b7be9b80f4cb09bafd2079b80b69b801f1489baf7d9b801b0d5bed59b69b8f2bba9b801b38f069b8018c3be9b8d4b6,0xbb9b8b69b80157c149b8015b2f549b801574bc9b801549b80b11574c89b80b09b80157b449b8015b2c69b801574b79b80154d19b801574f819b6930157fd1344,0xf50901b35749301b357c14930b1b3574c8930b0930c2b0b7930b09301cbb09301cbb2fd14193018930157d24de9301574d19301b389fd20801b2930157f5e493,0x15b29301f7e549f3701574930fb2b6930157f034c3bc9301574c8c3930b2b7bec39301d68f3f901b29301f57b0930157fa6493d40c2157493d40157b44c693d,0x401574b7bebb930c28bb930157b44]
def rd7_2:=mD WD WP 391 26 [0xc6bb9301574b7befd17b9b09301fc6b09f270157c149f2701574c8930157c14930c215d3c6930b0df93015749301d65c14d1930189301f3457b29301f345749f,0xd2090189301f52b0930b0930fc7b09301cdb093f2c018bc930b1b0c6bc930154d1bef469015749301b9b093b6f18931b0930157f0d4930b157b44d0c89015749,0x30f5ab0930157fc44c893057b44c6c8930574f333018ca9ba9301f04b0f26930189f1b0157b449f1b0157493f6d0157b44bd93b6bd93015749301d65b44d1930,0x189301c957b29301c95749f51018930f11b69301f8b8930f0118930dbb0d1b793015493015f667493015fc5b29f1c015b2930f07b69301f6e8f5cb53018afcfb,0xaf41abaaf0cbaf25abac0ab5b6]
def rd7_3:=mD WD WP 450 58 [0xc4ab501574ab5b8b6ab5301b38c3ab5301b2bbab5301d3ab530157c14bcab5301574ab530c28ab530157b44c6ab5301574b7bef02301b3b2c3f023018bbf0230,0x1b2f0230157c14bcf02301574f0230c2b0f0230157b44c6f02301574b7befd1cdb5bab530157fd1664fd167b5301574fcfb530b38bbfcfb5301b2bcfcfb53015,0xb2b5fd1cfb6b530157fd1384b5301fd13a574f25f413018f41b5301b38f41b5308f41c3b5308f41bbb5301b2f41b530157c14f41bcb5301574f41b530157b44f,0x41b7b5301574fd128baf0cb5301fd10e8befd1f2f0cb53018f2ef0cb5301d3f0cb5301b35b2c3f0cb5301b2bbf0cb5301d3f0cb530157c14f0cb53015d3bcf0c,0xb530154f0cb530157b44f0cb53015d3c6f0cb5301574b7f0cb530154b5f9d301574b5301fd1398f25b5301b38f25bbb5301d3f25b53015c14f25bcb5301574f2,0x5bcb530154f25b53015b44f25b7b530154c0b530c21574c0b530157b44]
def rd7_4:=mD WD WP 428 8 [0xc6c0b5301574b7befd298bab530f61b0b530157f8d4f35b5301574b5cf30b38bbb5cf301b2bcb5cf3015b2fd299b5b6b530f39b0f4fb530b0b530157fa84fd14,0x2b5301574b5301f168c7c4b5018c4b5301b38c4b5308c4c3b5308c4bbb5301b2c4b530157c14c4bcb5301574c4b530157b44c4b7b5301574fd169bac7b5b8b6b,0x530f4cb0b5b8301f148b5baf7db5b83018b5b8301b3b2c3b5b8301b2bbb5b8301d3b5b830157c14b5b83015d3bcb5b830154b5b830157b44b5b83015d3c6b5b8,0x301574b7b5b830154fd1f4b5301574b530f79b0b5301f538c7b5301b38c7bbb5301d3c7b53015c14c7bcb530154c7b53015b44c7b7b530154fd29ab5301b3574,0xb5f1abab5f1a301b2f50b5301b38b530c28b5301b357b44b7b5301b3574b7b5308b5301f0ab0b5301f0ab2b5301b357d24b53018deb5301b3574deb5301b2f05,3039828792]
def rd7_5:=mD WD WP 414 127 [0xf05b5301574b5f37bab530157f034b530f8e1574b7c3b5308bbb530c21b2bbb53017b44c6bbb530174b7befd29bb530157c14b5f27bab5f27301574bcb53157c,0x14b530c215b2c6b530b0dfb5301574bcfd29cbeb5f40b6bcb5301cd8bebcb53f4e018bcb530c2154bcb530157b44c6bcb5301574c6bcb530154f67b5301574f6,0x7bacab5becab5b6b5301f04b0b530c257b44fd20ab5301b0fd20ab5301574b5f1b30157b44b5f1b301574bdb530157b44bdb5301574b7b53057b44b5301c98b5,0x301c974fd29db530158b5f51bab530f11b0fd29eb530b0b5facbab530f01b0230c2fb18b7230b0b7fd14f2308230c215fd13c4fd29f23015742301fd2a08c6fd,0x20b230154ccda3015742301fd2a18ca2da018fd20c230157b44fd20c23015742daf1b0157b442daf1b01574bd2da3157b44bd2da315742fd2a230b02fd2a3ba]
def rd7_6:=mD WD WP 478 34 [0x260f1e1742301fd1d158230f1ec218230f1e157b44c6230f1e1574b7befd2a423082301fd1d28c0260b11b2c0260c215b2c0260157b44c6c02601574b7bec023,0xc2b3b2b7c02308c0230157d24dec02301574c0230157f034c0c3bc231574b7c0c3230b2c0230c215c14c6c02308dfc02301574c02301cdb2c6c0bc230154c02,0x31b9574c0230157f0d4c0230b157b44c0230157fc44c8c023057b44c6c8c0230574ccc0301b2cac02b6c02301f048f26c02301b2230fd1d3157b44c023f6db0c,0xbd2301574c0bd23157b44c0bd231574c02301d65b44d1c02301b2c02301c9574c0230f111b2c02301f8bb2c0230f011b2c0230db8d1b7c0230154c023015fc5,0x74c023f0715d3c02301f6e8c420157f8d4c42cf0b3574260f6118230f61157c14230fd2a51574d1230f61b02cf3015fd2a642cf3fd2a701542f4230b3574bc2f,0x423018f862601d3f86230b358fd16b3018]
def rd7_7:=mD WD WP 421 105 [0xca2015742fd17c30b3b02fd17c3015c14fc82cf301574260157f8d423d4babb23b6fc823015742301d65f8d4fd20dbc230154230fd2a815742fd1f630b0f3526,0xb6f35230b38c3f352308f3523d4018bbf3523b0d1f35230154acf6015742cf60b38bb2cf601b2bc2cf6015b22cf30b357c142cf30cbb3574d12cf3082cf3015f,0x5e42cf301f7e54c3bc2cf30574230fd2a91b22cf30f578230fd2aa182cf30fc68fd2ab230182cff27b62fd2ac3b62cf30f52823fc90182cf3f2cb6d1bc2cf301,0x54bd2cf30157423015fd2add32fd2ae3015b22cf30f07b02cf30f6eb2260f3918bc23ba230fd1d48230f391d68c7d0201b2d0230b38d0c32308d0230157c1426,0x1f1374c7201f1358230f13b382301f878bc2301f1382301fbbb2f4f26018f4f230b38f4fc32308f4fbb23018260157fa8423d4ba]
def rd7_8:=mD WD WP 436 109 [0xbb230157fa84bc23015d3fd1682301574fd14226b6fd142bb23b6fcab62601f16b0230f16b382301fb8823d401f168bb23b62301f165c14f4a2301574c4a6b6c,0x420157f8f4c42601b3574c42608c4c32608c4bb2601b2c4260157c14c4bc2601574c4260157b44c4b72601574c4201f4db2c7c420b38c7c4c3208c7c4bb2018c,0x7c42015c14c7c4bc20154c7c42015b44c7c4b720154c42301cb574c42f1a0b3b2c4230b357c14c4230cbb3574d1c42308c423015f5e4c42301f7e54c4c3bc230,0x574c4c3230d6b2c4230f57b2c4fd17b2018c4230fc68c42301d65c14c42301f34574c4230f52b2c42f40018c423f2cb6d1c4bc230154c4bd2301574c42301c9b,0x2fcec4201b2c423015f66b2c4230f0715d3c4230f6eb2af423018d0abaabfbad9abaa6b8b6c7a6b6a630b11b2a630c215b2a630157b44]
def rd7_9:=mD WD WP 460 100 [0xc6a6301574b7be23c51b3b223c5157c14f582301574230c5c2b0230c5157b44c6230c51574b7be263fa482630157fa54c7201f085742630157f8c4fd20e30157,0x423015fd0ef423fd13e0154263ce157426301f0982bf630b11d32bf63015b442301f09574c32bf30182bf3015c142bf3015b44f8a301574fd20f2be26301f498,0xd9263015b44d9b72630154f5d3015742301f63b0260f4c1826b801f14826b6f7d26b8018d526b801d3d526b026b801b358c326b801b2bb26b801d326b80157c1,0x426b8015d3bc26b8015426b80b117426b80157b4426b8015d3c626b801574b726b80154260f7915742601f5382601f4db2c72601b358c7bb2601d3c726015c14,0xc7bc260154c7260b1174c726015b44c7b72601542f20301b35742f20301b22f1a601b382f1a601b2f502601b382630b1b3d3]
def rd7_10:=mD WD WP 396 38 [0x2630c2b3574b72630826301cbb3d326301cbd32630157d24de263015742fd132b62f376b62630157f034b7c32630574bb2630c21d3bb263017b44c6bb2630174,0xb7be2f3a30157c142f3a30157426f270157c1426f27015742630c215c14c626308df263015742fd113b62f406b626301cd8bc2630b11d3c6bc263015426301b9,0x74263b02630b17b44cc6301574f292baca26b626301f0482f1f30157b442f1f301574f7b230157b4426f1bb626f1b01574bd263b626301c97b4426301c9742fd,0x1333015b226f51b62630f11b02fd2103082fac6b62630f01b02630db1d3fd204a6015b2fd12ebef5cbef68bea0c5b0f15a0b6af426baa01f088d0a601b0d0ab6,0xabf6baabfb6d9a6baf21ab6a601b3b0c3a6018]
def rd7_11:=mD WD WP 425 80 [0xbba60174a60157c14bca601574a60b11b2a60c2158a60157b44c6a601574b7be26c51b38bb26c51b226c5157c14f582601574260f5bb0fd2af260b0260c5b11b,0x2260c5c215b2260c5157b44c6260c51574b7bef15260b11d3f15260c215b2f15260157b44c6f152601574b7be260fa4826b6260157fa54fd13d26015742f4260,0xb38bb2f42601b2bc2f426015b2f7cb6d9201f08b0260b11f08b2260b182601f0857b44b72601f085742601f62b2fd1fa26018260f3eb0d02601f13b2fd1f9260,0x15b2d0260157f8c4bed02601f19574bed020157f8f4d9d0201574d02601b38d02608d0c32608d0bb2601b2d0260157c14d0bc2601574d0260b11d3d0260157b4,0x4d0b72601574fd20eb6260157fd0ef426015b226fd13e0157426fd13e0154f73260b1742bf6ce158]
def rd7_12:=mD WD WP 454 99 [0x260ce157426b6f242bf6b62bf601f0982baf482bf6018d52bf601d32bf0157f8f42bf601b3574c32bf601b2bb2bf601d32bf60157c142bf6015d3bc2bf601542,0xbf60b11742bf60157b442bf6015d3c62bf601574b72bf60154f8a601574260b117f8f4fd20f2601574260fd12fb02601f498d92601b38d9bb2601d3d926015c1,0x4d9bc2601574d9bc260154d9260b1174d926015b44d9b7260154f5d6015742601f63b0f21260b11b2f21260157b44c6f2126015742f20601b3b22f20601b2fa0,0x2601b38260b11b3d3260b18260c2b3582601b357b44b72601b3574b726082601cbb3b22601cbb22601f0ab3582601f0ab22601b357d2426018de2601b3574de2,0x601b2f052601b38f052601b22fd132bafc12601b2260157f034260f8e1574c3260b1b2b7c326058bb260c21b2bb26017b44]
def rd7_13:=mD WD WP 406 62 [0xc6bb260174b7be2f3a60157c142f3a601574bc26157c14260b118260c215b2c6260b0df2601574bc2fd113babebc2601cd8bebc26f4e018bc260b11d3bc260c2,0x154bc260157b44c6bc2601574c6bc260154260b11f6974260b11b9b2260b026b1b626b6f1826b11b0260b117f0d4f12260b1174260b117b44260b18c6260b174,0xb7260b118cc6015b2201fd2b0b0f292601b0f292b62601f04b0260c257b442f1f601b02f1f601574f7b260157b44bdbebd2601574b726057b442601c982601c9,0x742fd13360158260f11b02fd21060b0260f01b0b7260db1b2bef0f20c2b358b7f0f20b0f0f20157d24def0f201574f0f20157f034b7c3f0f20574f0f20c215c1,0x4c6f0f20b0dff0f201574f0f201cd8c6bcf0f20154201fd16f574ccf0f01b0]
def rd7_14:=mD WD WP 448 15 [0xf0f201f04574bdf0f20157b44bdf0f201574f0f20f11b0f0f20f01b0c7201f148c7d52018c7bb2b8b6230f4c1b3b22301fb9b2fd1d523018230fd1d6b0c8230f,0x4cb02b830fd1d7b22b83fd1d808f322b830182b8301d8b223fd1d901f14b2f3223b6f322301b223d401f148bb23b6230b18c8230b02301d8b02301d8b2fd1da2,0x3018230fd2b1b0f7d23015c14bcf7d2301542b830f9e1574d52babe2301fd1db8d52301b38d523015c14bcd5230154d523015b44b7d5230154230fd1dc15742b,0x83015fd1344fd16a23015742f1ab8b62b8301b35c142b830b1b3574b72b830b3542b8301cb5742b83015d2423fd1dd015742b83015f5e423f64015742b830fb2,0xb02b83015f034c3bc2b830154c8c32b830574b7c32b83054230fd1de15742b83015fa642b83d4015b44b72b83d40154bb2b83015b44b7bb2b8301542b8301f34,0x574c82b83015c14]
def rd7_15:=mD WD WP 460 19 [0xdf2b8301542b8301f345c142b830f525742b830fc782b8301cd54bc2b830b11b22301fd1df5742b8301b982b83b0f182b83182b83015f0d42b830b15b442b830,0xf5a1574c82b8305b44bd2b83015742b8301c9b22b83f6d015b44bd2b83b0bd2b8301542b8301c95b442b830f011542b830f071574c3230f798fd2b2230823fd2,0xb3b6230f79b1b0230f53b3b2c3230f538fd2b42301823d401f538bb23b6230fbf1b2fd17030b02301fd2b5b0230faab38230faa15c14230faa5b4423015fd1f7,0x742301f4d5c1423015fd2b6742301f4d5b44c7f81201574c72301b35c14c7230b1b3574c7b7230b354c72301cb574c72f3701b2c7c3bc230154c7b7c3230d3c7,0x23d4015b44c7b723d40154c7bb23015b44c7b7bb230154c7dfb6c72301cdb2c7bc230b11b2c7f46201574c72301b98c723b0c7f182318c7230b15b44c7c82308,0xc7bd230154c7230f018]
def rd7_16:=mD WD WP 452 30 [0x2fd1e0301574fd17d2ba230fd2b7b0b7c323082f1a30b1b382f1a301cbb2fd1f82301b22f1a30157c14d12f1a3015742301b3fd161b2f50230b1b3b2f502301c,0xbb22301b357f034b7c3230b3574c32301f0ab2f05c32301b2b7c323b3b22f27301b0230c21b35c14230c2b357d3230c2b35d3c62301b0b7230b357d3230fd118,0xb0230fd118b3574df230b357c14df230b35742301f0ab35c142301f0ab2de2301b382301f04b35742301f0457c142301f04574230cdb3823f4e0b0230f1118bc,0x230c2b354debc2301b22301b357f0d4c8230b1b374230b1b357b44b7230b1b3574230b11f0ab2f05230b11b2f46230b3b2230fd17eb0230b1b357f0d4f12230b,0x1b3574f122308230b1f0ab0230b1b357d24230b18de230b1b3574de230b1b2f05230b1b38c82301cbd32fd11e30b35b2fd1432ba230fd17fb0c8230cbb3b2c82,0x3057d24dec8230574cc301b38ca2ba]
def rd7_17:=mD WD WP 412 90 [0xfcc2301574230c2b35b44b7230c2b354230c215d24cc30c2b3574cc30b020c2f6ab6ca230b0ca20c2b0ca20b0230c2f04b6fcc230c2b2fcc230b38f26beb7be2,0x30c2cbb0230c2b35d24f05230c2b354d1230c2b3574bd23018bd23b02301cb57b442301f0a5d3d12301b382301b3c9574230c2b3b22301fd2b88230f011b3823,0xb6230dbb6b72301cbb2deb7230154d1b72301b3b22fac30b3574b7230f01b0b723b0b723fd211b0b7230f528b7230dbb38beb7230cbb0b7230f0ab354deb7230,0x8b7230b3d6b2d1b7230b3574d1b7230b354f7a2301b35742301b357f6c42301cbf0a5742301cb57d24de2301cb574f05be2f20baf7a2baf7a2301b22301fd16c,0xcb82301cb57f6c4fd16d2301cb574fd16ebe2301cbd6d3fab2301b35b22301f0a5d24fab23015742fd13b01b38]
def rd7_18:=mD WD WP 409 100 [0xd12301b35d242301b3fa95742301b3fa9d3bd23015b2dfbe2301d65d24def052301542fd1e13015742301fc2b38d1f052301b354230f0115742301cd82301fc2,0x8d1f05230154231b35f667423015fd2b9b2fd1fc23015b22f1c301b3823f07b0230f6eb0230f90b02301fd17a82301f4bb382301f4bb22fd1353018230c215f5,0xe4b7230b02fd135badf2ba2301f7e5b442301f7ecd54ccf06301574caf062b6f06bd23b0f0623f01b0bc2f3730b02f37301d6b2c3bc23015f034c3bd23015742,0xfd1e2b6bc23015f034230b157b2c8230b02301d65b2c3bc230f8e154230f8e15c14fd15b2301574d1230f8e154c3230c25c14dfc3230574bcbd23018c32f40b6,0xc3bc230cdb2c323018c32308c3bc23f4e08c3bc230c254f12c3230574fd143beccc3b6cac32b6b7fd17d23b6c3bec32facb6]
def rd7_19:=mD WD WP 444 20 [0xc3230db574b7c3230d654d1b7c3230b223015fd1e374fd2ba23015b2c3230f6e8f3f230c218f3f230157b44c6f3f2301574b7be2fd2bbb6230c2f578b7230b0b,0x7fd21223082fd1e43018230c215fa64fd2bc23015742301fd2bd8c6fd213230154cc3d401574ca2ba2301fd1e5823d40c257b44f7623018f762301574bd23d41,0x57b44bd23d41574b723d4057b4423d401c9b223d401c97423fd2be015b2230fd2bfb02301fd2c08ccbb3018cabb2bacabb2b0f26bb2301b2bb230c257b44f5f2,0x3018bb2f1b301574bbbd23157b44bbbd231574b7bb23057b44bb2f51301574bb2facb62fd2c1b6fd1802ba230fd2c2b0c6bc2301542f27301d65c142f27301f3,0x45742301fbab2fd16223018c82f27ba2301cd57c14bc230fd1181574231b957c14230fd17e15b2fd1ff2301574c6230b15c14230b11f34742301fd17f5c14fd2,0xc32301574c6c82305c14]
def rd7_20:=mD WD WP 415 120 [0xcc30157c14ca2baf6b2301574cc30c215c14cc30b020c21f6ab0ca23018ca20c2b0ca20b0230c21f04b0f262301b2f6b230c2154f6b23015c14df230c21542f5,0x13015c14230c2b02301f8b8c6df230154230fd2c415742fd2c530b0230fb5b0df2301d654d1df2301b2fce23015c14fcdbe2f1cba230f90b02f3a301f34574fd,0x2c62301b223015fd2c7b22fd2143015b2230c2f5282fd21430b0fd1e62baf54cc3018f54ca2b62f4030b1b023f2c01cdb2bc230b18bc2301f2db2d1bc2301cd5,0x42fd1e7301574bd2301cd8230b1b0230b18c8230b0230c21cd542301f2dcd5742301f2db2fd179230182301cdd654d12301cd574d12301cd5423f4ef2c01574b,0xc23fd177b0bc23f4e0b1b2d1bc23f4e0154fd140bc2301574c6bc23f2c01542fd1133f2c01574fd1362bafd13623b023fd177f2cb623f2c01fd178b2]
def rd7_21:=mD WD WP 431 118 [0x2301fd178574fd17923f2c018fd140be23f2c0157b44c623f2c01574bc2301f77b2230b1b0230b0f0b230b118f46bc2308bc23b11b9b2bc23b0bc230b157b44c,0x6bc230b1574c6bc230b154bc23015fc44c6c8bc23054ccbc301b2cabc2b6f26bc23b6bc2301c9574c6fd180230154bcbebc2f51b6bc2301f8bb2fcdbc2301b2b,0xc230f901574bc2f1c30154bc230f9082301b957f0d4f122301b9574230b1b957b44230b11dc5742f9f301b9b2f892ba2301b957b44b72301b95742301dc82301,0xb957f304f312301b9574f0bbe231b957f0d4f12231b957423b1b957b4423b11dcb9574f0b23b1182f9f3b0f892ba231b957b44b7231b9574231dcb0231b957f3,0x4f31231b9574f0bbef1823157f0d4f18f12231574f1823b157b44f18231b0f18b7231574c8230b17b44fd171301574fd1722ba2301fd215b023b6]
def rd7_22:=mD WD WP 398 104 [0xf78230b115742fd1e8308f782ba230fd2c8b0bd230b1b0bd230b157b44bd230b1574f1023057b44230f11b1574c8230f3e18c8230db1d3230fd2c915b22fd1e9,0x30b0fd2ca2bac8230fd2cbb0c82301c9d3fd1733015b2fd1742ba2301fd2ccb0c8bd23018c8bd23057b44c8bd230574c8230c97b44c8230f11574cc01f6a8ccc,0xa01b0cc301f04b0ccfd1813018ccb730154f33cc301574fcbbafd160ccbef67be301fbe8cc30157b44cc3015b2d1cc301574201f6af048ca201b0cafd1812018,0xcab720154f33ca01574fd2cdca2bafc3bef29be201fd1758ca20157b44ca2015b2d1ca2015742fd2ce301f048fc32ba2301f0457b442301fd163f045742301fd,0x163b2fd2cf2301f048d1be230f11c2b2f2623057b44230f01c2154bd230c2157423f6d0c215b44bd23b6bd230c2154bd230c2574]
def rd7_23:=mD WD WP 366 95 [0x230f07c21574bd2f1b3082f1b301c9b2fd1642301b2fd1ea230157b442fd216ba23fd10db6b7bd2301574b7bd230b2bd2301d65b44bd2301c9574c6bd230154f,0xd1ebbd2301574bd2fd216b6f05bd2b6f5fbebd23fd10db0bebd2301d68bd2301d654d1bd2301b2230db57b44fce23015b22f1cba2f1f301c9574fd2d02301b22,0x3015f65b2f5f2301c95b223fd1650f111b223fd16508230fd1ecb0230f011d654d1230f011b2b72301f38574fd1ed2301b2230db1f388230b0b7230f0718b72f,0x1c301542fd1ee3015f6674fd2d123015d3fd1372301d682fd1ef301b2fd13723015fc5b2fd13723015d3230fd2d2b02301fd1f082fd1fb30f0718fd1f12ba23f,0xd176b6230f071fd17ab2fd13f230f071b2fd13f2308fd203230f07b02fd2d3308fd2d42bafa2bafa32ba2301fd2d5b0]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++(rd7_9++(rd7_10++rd7_11))))++(((rd7_12++(rd7_13++rd7_14))++(rd7_15++(rd7_16++rd7_17)))++((rd7_18++(rd7_19++rd7_20))++(rd7_21++(rd7_22++rd7_23)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 338 105 [0xa301574c09bac4be96ba9b8ba93f2bba9301b38f0693018c3be93d4b6bb93b693f7fb6930157c14f549301574bcbe930b1b0c8930b0930c2b0930157b44c6930,0x1574b7be9301d68d193018ab5baf02bafcfb5bef41bef0cbef25bec0beb5cfbac4b5bab5b8bac7b5bab5301b38c3b53018bbb5301b2b530157c14bcb5301574b,0x530c2b0b530157b44c6b5301574b7be2301fb18fd14f23018230157fd13c4fd20b23015742da30c2b02da30157b44c62da301574b7be2301fd205b2230fd2d61,0x8230f1eb0230157fd2d74230fd2061574c0260b0c02301b38c0c32301b2c0230157c14c0bc2301574c0230b18c8c02308c0230c28]
def rd8_1:=mD WD WP 374 27 [0xc0230157b44c6c02301574b7bec02301d6b2d1c02301b2c42cfb02cf30f61b02bafd1932cf30b02f42b6f862ba2fd17cba2cf30157f8d42bafd20d2301574f35,0x2cfbaf352b62cf6b62cf301b382cf308f062cf3018c32cf30b22cf3d4018bb2cf3b02cf3f7fb02cf30157c14f542cf301574bcbe2cf30157b44b72cf3015742c,0xf301d6b2d12cf301b2230f398d0230b02301f138f4f23018230157fa84fd14223015742301f168c426018c7c42b6c42301b38c42308c4f0623018c4c3230b2c4,0x23d4018c4bb23b0c423f7fb0c4230157c14f54c42301574c4bcbac4c8bac4230157b44c4b72301574c42301d6b2d1c42301b2a6b6230c5b02f42630b02301f08,0xb2d0263018f732b62bf6ba2bfb6]
def rd8_2:=mD WD WP 377 8 [0x230157f8f4d926301574f212b626b8b6c726b626301b38c326301b2bb26301d32630157c14bc263015742630b11d32630c215b22630157b44c626301574b7bea,0x6b0260c5b6f15260b02f42ba2601f088d026018f73be2bfba260157f8f4d92601574f21be2601b38c326018bb2601b2260157c14bc2601574260b11b2260c215,0x8260157b44c62601574b7bef0f201b38c3f0f2018f0f20157c14bcf0f201574f0f20c2b0f0f20157b44c6f0f201574b7bec72b8b62b830f4cb02bafd2072b830,0xb02b8301f14b22baf7d2b83018f7d2b6d52b8bad52b62b83f2bb62b8301b3b2f062b8301b2c3be2b83d4b0bb2b83b02b830157c142b83015d3f542b8301574bc,730005844]
def rd8_3:=mD WD WP 432 73 [0x2b830b11574c82b83082b830157b442b83015d3c62b8301574b72b830154d12b8301574230f7982301f538230faa182301f4d8c723f2b018c72301b3b2c7f062,0x301b2c7c3bac723d4b0c7bb23b0c723015c14c7bc230154c7230b11574c7c82308c723015b44c7b7230154f812301574230157fd1344fd2d8230157423f2b1b3,0x823f2b0157b44b723f2b015742f1a301b3b22f1a301b2f502301b38c3bec323b02301b357c14bc2301b3574230b1b0230b18c82301b0c82308230c21b0230c28,0x2301b357b44c62301b3574b7beb723082301cbb02301cbb2fd1412301b38fd1412301b22301f0ab382301f0ab22301b357d2423018de2301b3574de2301b2f05,0x2301b38f052301b22301b3d68d12301b3b22fd208301b2230157f5e423015b22301f7e574]
def rd8_4:=mD WD WP 417 75 [0x2301f7e54f06230c21574f06230157b44c6f062301574f06b7ba2f37b6fc12ba230fb2b0fd2d9230b0c3230157f034befd2da2301574c3230f8eb0bec3230157,0xc14c3bc2301574c3230b1b2c8c32308c3230c28c3230157b44b7c32301574b7c3230b2c32301d68d1c32301b2f3fba2301f578fd21223018230157fa64fd2132,0x30157423d40c2b023d40157b44c623d401574b7befd2db23b0bb230c2b0bb230157b44c6bb2301574b7befd17bba2301fc68fd2dc2301823f7f157c1423f7f01,0x57b44c623f7f015742f2730157c142f27301574bc230157c14bc23b0230b1b6c8230b0230c2b0230c215d3c6230b0b7230157b2230fd118b0230fd1181574df2,0x30157c14df23015742301d657c142301d65d3d1230182301f3457b22301f345742fd2093018]
def rd8_5:=mD WD WP 381 33 [0x2301f52574230b0230fc71b0230fc78f54230c21b0f54b723082f40b6bc2301cd8bebc23f4e018bebc23f2cb6bebc230b1b0c8bc2308bc230c2154bc230157b4,0x4c6bc2301574c6bc230154bc2301d6b2d1bc2301574d1bc230154f462301574230b11b98230b023b1b623b6f1823b11b0f1823b0c8230b118230fd17e15b2230,0xb1157f0d4230b0f12230b11574f122308230b1157b44230b18c6230b1574b7230b118d0c823082fd11eb6230f5ab0fd141c8230b0fd143befd143ba230157fc4,0x4fd2ddc823015742301fd17fb2c8230157b44c82308c6c8230574c8b723018cc30c28cc30b020c21f6ab0ca23018ca20c2b0ca20b0230c21f04b0230b0fd1812,0x30c218c6230c2b2f2623018b7230c2154]
def rd8_6:=mD WD WP 277 121 [0x230c2157b44230c215d3230c257b2d1230c215742f1b30157b442f1b30157423f6d0157b44bd23b6bd2301574c623015b44b7230157b2b723082301d6b02301d,0x65d3d1230182301c957b22301c95742f513018c6230f11b0bec623fd2de0b02301f8bb2c62301d682fac301b2b7230f01b0beb723fd2110b0b7230db8beb7230,0x1d654d1b72301574d1b7230154fce23015742301d65f66b2230182301d65fc5b223018fcd2301d65b2fcd2301b22f1cba230f07b02301f6e8230f9018]
def rd8:=((rd8_0++(rd8_1++rd8_2))++((rd8_3++rd8_4)++(rd8_5++rd8_6)))
def rx8:=t16 rd8
def rd9:=mD WD WP 130 53 [0x9301574b5be2dabec02ba2cfbac42ba26ba26b6f0f2ba2b83bac72ba23f2bb62301b38f0623018c3be23d4b6bb23b623f7fb6230157c14f542301574bcbe230b,0x1b0c8230b0230c2b0230157b44c62301574b7be2301d68d123018]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [36705652]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 3 rB s5B s5L (zE 2 4 rB s7B s7L (zS 19 rB s1B s1L (zS 16 rB s17B s17L (zS 18 rB s9B s9L (zS 16 rB s12B s12L (zE 1 3 rB s21B s21L (zE 4 5 rB s26B s26L (zS 3 rB s4B s4L (zS 0 rB s11B s11L (zE 1 2 rB s29B s29L (zE 0 1 rB s32B s32L (zS 16 rB s16B s16L (zS 2 rB s12B s12L (zS 34 rB s11B s11L (zS 1 rB s32B s32L (zE 0 2 rB s39B s39L (zS 10 rB s11B s11L (zS 9 rB s11B s11L (zS 2 rB s12B s12L (zS 17 rB s14B s14L (zS 17 rB s4B s4L (zS 35 rB s4B s4L (zS 48 rB s11B s11L (zE 3 5 rB s40B s40L (zS 1 rB s12B s12L (zE 3 4 rB s41B s41L (zE 0 3 rB s43B s43L (zS 32 rB s44B s44L (zE 2 3 rB s45B s45L (zE 2 5 rB s46B s46L (zN)))))))))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 739 35184372088831 19 45 35184372088832 (oL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [256,512,1024,2048,8388608,134217728,2147483648,4294967296,8589934592,17179869184,34359738368,1099511627776,2199023255552,4398046511104,8796093022208,281474976710656,562949953421312,0x8000000000000,0x80000000000000] [1,2,4,8,16,32,64,128,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,68719476736,137438953472,274877906944,549755813888,17592186044416,35184372088832,70368744177664,0x800000000000,0x4000000000000,4503599627370496,9007199254740992,0x40000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] rC1
 have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
 have n3:10=rd3.length:=by decide +kernel
 have l4_0:=lSF2 rd4_0 10 rx3 (dH rP 19 40 [0x6bce3b42bc6bcbcb8b8bcbcf91f91f41f41bbf41]) c l3 n3
 have l4_1:=lSF2 rd4_1 10 rx3 (dH rP 40 100 [0xbce0f70f70bc2f41f47f47bcbcfd006bcb8f47bcf30f30f91fd006b8e0f47bcbcb8bcfd006b8e3bcbc0bcf4ef4ef92e01f91]) c l3 n3
 have l4_2:=lSF2 rd4_2 10 rx3 (dH rP 16 53 [0xf41f70f47fd009fd006fd009fd00af300fd00bb3fd00db30f4ebc]) c l3 n3
 have l4:=(LNa l4_0 (LNa l4_1 l4_2))
 have n4:158=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 158 rx4 (dH rP 31 78 [0x6fd00e2fd00fbcf91bcbcf4166bcf70bcf47bcfd0062f48f30e0cbfd011f15f71f71bcfd00e930]) c l4 n4
 have l5_1:=lSF2 rd5_1 158 rx4 (dH rP 44 94 [0x3bcbc0300bcf26bbf156e0f72f15f73d0fd018f39f39fd019f39b83933996bcf91bcf41f70bcf47f48bcf30f31e033]) c l4 n4
 have l5_2:=lSF2 rd5_2 158 rx4 (dH rP 43 107 [0xcbf4fbccbf4ff50f513f39f31fd011f49ca66f91f41f70f15f47f48f15f30b3fd00bb3b5b3fd00db3b5b3b5cbf15fd0116bc6bc6d52]) c l4 n4
 have l5_3:=lSF2 rd5_3 158 rx4 (dH rP 82 79 [0xf72b8d0262b9b8f72b8d0b92d0b8bcb8bcb8f73fd020f91f41f70f15f471f48f15f30f3cb4f3cb4f3cb3e0f32f32f72f15f5db4f32d0b3f39fd022f3cf32ab83,0xe1cacab4cbcbb4fd024fd0242fd0256d522fd026d5f5eb8fd02726fd0286fd028fd028fd029f746]) c l4 n4
 have l5_4:=lSF2 rd5_4 158 rx4 (dH rP 117 17 [0x2b92fd02af74b9b8fd02bb922b80b8e0fd2fe00f42f5230f4ab8e1bce1f42bc0f5223320bcbbf26f4bf4230f4bf530bcf5f6f26fd306f75f54f54bcf76b8e1f5,0xfbcbcfd306b8bcf76fd2fef42f542f60f4bbcf60bce0f4abc0bc0f93f930bcb8b8b9b8b8f77fc9b8fc966f1eb8b8f4cbce0f4cbcfd00ef942fcaf4cfd02ebc6b,0x9fd02ebce0fd02eb9]) c l4 n4
 have l5_5:=lSF2 rd5_5 158 rx4 (dH rP 207 62 [0xb4b4b8b8bcbcfd02ff94b8b8fd02eb8f61b92f61fd030fca67bbbbd5d5f95b82f62f78bbf79bbbbfaabbbbbcbcf79fabbbbb3bbf967f78f79f62faafacf63f96,0xfadf63f7abcbbbcbcbbf43f7b2fd00fbce0f7af7bbcbcbbfd00ff7cbcbbbcbbf43bbf7dbbe1bcf7ebcf7fbcf7cf7dbbbbf80f64f80fd011bbf64f65f26faef65,0xf66f66f62d0f78f65facbcbcfd329f1efd32a6fd32bf79d0faafabf96faff7afd32dfd006bcbcf722fd32df48f48f72bcf43fb0fb0f7bf97fd330fd32df67f67,0xf81f98f82f7ebce0fd330f81f98fd02ff7ef68f69f83b4b4b8b8fd329fd02ffacbce0fb1b8b8fb2f84fb3f99fb4f72f82f9af68d0d0f69fb2f21f80fcb22f63f,0x66fb5fd342f83f9afd32dfccf21fd345f85d0f64fd011d0f84fcbfadfaffb5]) c l4 n4
 have l5_6:=lSF2 rd5_6 158 rx4 (dH rP 181 87 [0xfd342fd347f97fccfd347d0f85fb6f72fb6b9b8d0b922fd3492e40fcdf9b0e12e0f862f86b8fcdb8e0fd349f9bb8b8fd34db8b8f72b8b8d0f85fcbf4c02f42fd,0x32d2f52f4a6fb0262f97cbf26cbd5bbfd330d5b8f4bf5362f67f9cbcb8f9cf81b4b4b8b9bcbcfd34fb86b9fce2fd34ffd3516fcefd0330f76b80f68f9db8fd02,0xfb8b8f69f61f83b8b9fd034fd355fd035bcfd019bcb8bcbcb8b8fd033b80b8f5fbcbcf6af6bf9eb8f61fb2f9db8b9fd02fb8f84b8fcfd5b8f6afb3d5b8b8fd35,0xb0b9f6bbcb8f9cb8f99f9a0fd0366f9dfd35cd02fd35dd02f93fccfd345fd35df60fd35cfd011fd037272bc]) c l4 n4
 have l5_7:=lSF2 rd5_7 158 rx4 (dH rP 98 128 [0xbcbcfd2fef42f52f4af4bf53f5f66fd306f15f75f15f54b8f76f602f93b4b42fd038f3a4b80f77fc9b824b8b84402f4cf9ff87f87f94b4f9f1b8fb7f871fb7fc,0xafb814fb7b8f6142fd0304f62f78f15f15f79faafabf96facfd03bf63fb9fadfb9f7abbf43fbafbaf7bf7cbbfbaf7df7ef15f7ff80f64f3af15f65fd03bfd365]) c l4 n4
 have l5_8:=lSF2 rd5_8 158 rx4 (dH rP 120 13 [0xfaef3afd365f15fd03bfd366fd366f66fd329fd03cfd32afd32bf15fd03bfaffd009fd32d2fb0fbaf97fd330fd367f67fa0b8fa0f81f98f15f15f821fd3670fd,0x369fd36afd36bf68fd369b4f69fd36af831fd36bfd03dfd03bf15fb101b8fd36dfd36efd36ffd36dfd370f95fd020fd371fd372d5fd3734fd03efb21fd371b8f,0x84fd372fb3fd36db8b8fa0f99fb4f15fd374fd374f9a2f21fcbfb5fb9fd342fcc2f21fd03dfd345f85fd347b4b4b844b80b8f3afb6fd03f2b3b30fd375b3fd37,0x514b84b3fd375]) c l4 n4
 have l5_9:=lSF2 rd5_9 158 rx4 (dH rP 113 43 [0xb3b4b4fd349fcdb8b8f9bb8e1fd376b8e14f86b8fd34db8fd038fd3761fd377fd00bb3fd377b5b31fd378fd00db3fd378b5b3fd377fd378b5b3b5b3b444ab8b3,0xb30b3b3f9cfd022fd040fd040fa0fd375ab3fd379fd37aaab30afd379b4b3fd37afd038fd34fb4f15fcefd351f15aab3b3ab3b8fb8f9df150b3b411fd034c2c2,0x4fd03d4c241fd042b3ab8b3ab8f6afd043d5f150f6b]) c l4 n4
 have l5_10:=lSF2 rd5_10 158 rx4 (dH rP 108 34 [0xf9ef15b4b8b8b4b8fb8b8fd00afd373b8e144b8fd03bfd37cb8b8fd37cfd370fd37cfd044fd03efd03b01b3ab8b3b801fcffd379b4fd37db8e5fd35bfd03bfd3,0x7db3fd37ab8fd379fd35cfd37efd35dfd37e4393399fd011f31f3cf32b5b555b3e344b5e155b3e344b5e13cab7fd377fd00bb333fd378b7fd00db3fd378b5b3e,0xcbfd37ff50fd37fd5f5133fd3790fd37a]) c l4 n4
 have l5_11:=lSF2 rd5_11 158 rx4 (dH rP 5 21 [0xfd042fd37d5fd380fd380]) c l4 n4
 have l5:=(LNa (LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa l5_3 (LNa l5_4 l5_5))) (LNa (LNa l5_6 (LNa l5_7 l5_8)) (LNa l5_9 (LNa l5_10 l5_11))))
 have n5:711=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 711 rx5 (dH rP 498 25 [0x623362e03722b4b43323e0662e2332e1373323e0662337cb2e63e0fd2e37cb6cbfd2e3f2462e233f91cb2e0623e0f41f70cb6cbf41b9fd0482f70f060323300f,0x48f30203cb022900cbdb0e0620bc37223cbcbb6cbf1ecb73f1e3e1277299f4edbf927fbbf71f73726db77fbbcbcbdb60b9b93062003f4eb8b822300b90b8fd02,0xeb80e23db22b9090e0bcbc2200223f71262e300f73cbdbcb77dbcb2f392cb67bbbb2230030bbf26bb007f3130bc263cb7f882d063cb2266f31f50f12f51cbcbf,0x12f1277fa1f12fa2f12f1226b6d0273f31cbf72f3cf327fa33f8973f6c26bcbc2e500f5132200f5ef8a07bbbb30220e47f32fa42e0670f7473030e2db7f1b266,0x22d0d0dbdbd0f5ef32f42d0d077f52d0b6d02e06f4a77d0f06f217e0f21f3cf6cf21f8adb06f7733b930f3cfd03432f3236f1b26302290e062003700f89360f1,0xb23f6c2323bc0f5e320f4b2332f8a0622bbbb30e0f53cb0026003e00cb60fa436f74f5f203e09933b933b9373e3b9b9323233623b9cb7993e3b9b963b9d06f8b,0xfd04f226633b6cb3fd04f2633]) c l5 n5
 have l6_1:=lSF2 rd6_1 711 rx5 (dH rP 375 82 [0x36bc2f48f42f4bf52f8b62c66e1f306f39f1b6f1b6f75bc229933623b9263e1b9b963b936f4a660e5550bc772f54f76050f600f93fd30c250075660e57700730,0x3003636c1fbc2030fd01830c100c1d40030030030c100b4b40f776b4b46bc0fd0540660b430f4c302f949e13fca99533f54373e1b2b263bc0363c1360c3d4665,0x5fd057f6066f48c1e0f4cf94d4c3d4c3f61fbdf612fbdbc0fd30cf3063bc03603f95030660fd058bc06600503393660e0bc0bc22bcbc3790f6203bc302230350,0xe0b9b8b850e0903c3b90e0f0083f7800b2009b8b83055b4b4660b4f770bcbc0bc0f790e0bc77bc7f79766f1ef1efaa4f03bcf1e4f1e4339f1e7f1e3e2faa353f,0x1034fd05d3343499433f3dbcbc355f4efd05f99fd00efd00efab55f96335566f92f2d997700f03bc73]) c l5 n5
 have l6_2:=lSF2 rd6_2 711 rx5 (dH rP 551 27 [0x59fac947bcbcf71f6344f73d1fab4774e0fad33f7a6fd0626f03bc229937fbbfbbf96b2fbbf63fad899b2b277205f0db40fab3b25f0dfd02eb8fd02eb23f4305,0xf7b330e334330e1330e13700330e1d439660035660e1b8b8660037660e14394f28330060060034660e19359d4d4305d4053b45f39f62395fd05893f43594566f,0xd030fd03066fd030fd03054b8e8bc00b8b8f7cf7df7eb8b8bcf7ff80bbe67bbe0f00f26bcbbf64f65f7ffaebbe0bc00660bc2e0b437220023f660f7cf6423f7f,0x532fd329023f65fd32a032f7d7b8b4e0b8b4e1b8bcb83b4b43b8b83b4b8fd065362fd06632bbbbf26bbe5fa53bbbcbb3bb3bbe03bb3bbbb3fd32bbbf12fd068,0x3362faf62fd028fd32b069faf92fb0f97d0fd04842f973366f12f125fd06933f125776422f673f817fd0693c3003030e1755d0d0554d05e0f98d0d077fd06a32,0x3442d0b952f2424772f3322662e10e12e177b42732200b8b80522b200900443fd05ff7c3b930f82f10f7d5fd034f7e500bcb20200fd038066b80bcb805606bc6,0x50b4f2eb4b80b42fd06d36f7f5324fd06e2230fd06ff804660e0bc2290370090f29f813240fd06e234f3dc32323fd07100f6804f28f0002660030f2830f26bcb,0xb53302200403d1f64330f6df654]) c l5 n5
 have l6_3:=lSF2 rd6_3 711 rx5 (dH rP 683 83 [0x32240fd073fae5f1c325f69f8320f6990fb1d43fd075d40b4e2660b80b8220b20909040fb122b4f2eb4eeb8b2b8fb2b8fd071b8fb0b84b89b2b809494f8444fb,0x3f01fd027f554e0f974224e0f999944993993399b9fb433b9399373e399b9b936363bc2299373b93e399b9b9f2df662bcb9fd078d02663633f00bc3533422d06,0xbc2fd0712c1fd057f98f68f9942f1b6e05566f9afd071b42663b93bc2299223399b9b9fd079fd3292bcb9b2f2afd32a32824f1dd26e046764477fd33f4f824b4,0x244343e046646f31fd06dc14fd00ffd00f33454e0f03f034bc6e13e04343e093fd07333fd07d3660030f2803f26bcbc0bbbcbc53bcbc2240fb503bc533003300,0x430e544990099430e3440e0440433c3f8824e0fd3420d02c143664453bcf030033f50c155fccfd344c3c34fd345f85bcbcf5133f12f124e0fccf1e445773e054,0x477f12f125fd34455fa1fd347fb6435446e0f12fa266f03fd349f03fcdbcf85f12535544224466f03bc4f1e46e0f12f12402bc6600bcbcf9b00bc550bc0066f1,0xef1e5454e0f1ee039f1ef9b55bcf864830e34e1040fd34d830e04d09d0e04f9cd0d0f2144d0484d077f21f21f864660e163006600660e36754734054e2f3cf10,0x445f8644fd006fd006f0d435b447f32fd06d4664654e0c14454e166003300430060060e14433006600430e3446633fa3f294c14633fce4664fd3514fd3524434,0xf89f29664fd018f814994c14f9d4674c17fd3513fd3543fd352f9d4e25f6cf3dc34660e1bbbb430bc66]) c l5 n5
 have l6_4:=lSF2 rd6_4 711 rx5 (dH rP 463 51 [0x660e34e0fd355fd3564754f5ef6af8af282040566004744fa4fd073445454f2800433003300430e34499009900430e34466f74f1c56955fd34d5fd3544c177,0xf6b5f9e7f6bfcf066f12f124fd35b6364664fd054434fcf47b4b4f72b4e04e0fd054f72f72b4b44e0fd35c0e3990099430e144d0d066d0d0994fd35d67d0e199,0x4e0f9f4d0f214fb5344d07d0e25e0f875d00904e1c3f1b294d0c1d444c366494457c1c1f42c144f98f9c55fd356f6af9ff87f52d094d07566f4af2a0084774e2,0x2040660e1630066f0df77f7705060bc9002bcf0df77343e000350e09b8b83e0fb73353353599b93e0553e05353fd05f99b93e05533b93f820fb8060f776bcf0d,0xf77660b400bc0370030e036c1c1663fd06f930034663344343fb848f43fd0589f7b6326600330043006006004433003300430e34439339663f293363346633fd,0x18300f9df813fd35403600323300fb9fba20330660e1430066]) c l5 n5
 have l6_5:=lSF2 rd6_5 711 rx5 (dH rP 365 126 [0x6336fd355fb9fd356fbaf4f3393bcbc33033bcbc32fd057f4bf68f6abcbc30f28064334664f53fd06d4c133454e0fd364fd365446e10bc443066003453e0fd36,0x6334334343e07443e04343d13e07443e0f6d340034e030e44e0f28f0364330e334330e1663f1c3353350033f69f6bfd367f5f36f830fa006e00053bc0e436f9e,0x397fd054b4fd3679fb1fcf43553fd0753d440fa080e196b4b40f77b4b4bcf77fd054fd369b4b4f77b4b4fd36af84fd054b4fd367b8fb3fd35c663fd04f3363,0x646636fd35df4cf99f9f0bc2652663b93322396633b9b9f94f879fca9e4b9fb499f8c9fb7933fd366f8c9e0396fd07f639364c1f8b66466f03bcf1e436e0fd04,0xffd04f306463f61f98fd36bfbdd0e294fd36bd0d0f2144d0f1bfd36c64f7536f15f9a36f4f63936e033433f1e393f1e33f9563fd33f484d0f21f217f21fb84]) c l5 n5
 have l6_6:=lSF2 rd6_6 711 rx5 (dH rP 185 76 [0x86e03fd04f3353642236e0f12f124fd0693346446646f2433636cbfd2e336cbf412f70926332fd36e6f0666c666fd0193e10e3fd36f3ca0fd0802fd37036fd08,0x1200fd0812fd371223fd08200fd372fd3733003300330e1fd374203ca3c5cacafd36fcacafd371fd3737ca7caca9ca3e2ca9ca3e3cae0fd0822fd3722c66fd37,0x5fd08236ca1e0b8b8221100c51c513321d733b8b8322d7d731122139923f18b4d26b4fd081c5]) c l5 n5
 have l6_7:=lSF2 rd6_7 711 rx5 (dH rP 145 64 [0x1fd2e37f2423f2427c502fd377dc32dcdc7fd377fd087fd080d320d3d37f8dfd08afd37b2e037d3f0fb5b5fd08cf8e2273f8e79c622d3fd08e77fd08ffd37b9c,0x5fd09022fd09077f24fd087fd08af916e0f41f70fd08002b7fd080b72fd381223b7e0b3b722b7f2bb7e111fd092fd3816f48f3010fd0933399373e3db7f4e31f,0xd094f92f71231f7333f39b7b7f31323fd095f342f88b0fd383f492f50f490f51]) c l5 n5
 have l6_8:=lSF2 rd6_8 711 rx5 (dH rP 269 70 [0xfa1fd3842fd36e6fa26e2b0f34fd385f34fd386f4906fd03bf3cfd03df326fa30fd3872f89f6cf5efd3882f8a0fa4f74f1bf42fd388f52f4af24b00b012fd389,0xb30b3fd3893e21e63e0fd38afd38b33113e01e43e0fd38cfd38dfd38afd38cb5b3fd38eb50fd38bfd38db36b8b3b3b0fd042fd38eb0fd38fb0b0fd38f393e111,0x3133113e09113e013311fd390fd09800fd391b32e1f4bfd372fd37bfd381fd388fd389b3fd390b3fd3912fd391f53323fd39223e0b53b53e1b37b5b53e0b53b5,0x3e1b37b5b5b0b02af5ffd37466ae0b0af493e0b373b3e13b3b33e0b3b373b3b33b33b3b33b0339ca3ca3e3caca339933b933b9373e3b9b9339ca3ca3e3cacafd,0x390b06633f8bfd391f492b02b0f1bfd393af75fd375f3422b0f15f15b0e0af49f49ab0]) c l5 n5
 have l6_9:=lSF2 rd6_9 711 rx5 (dH rP 254 27 [0xf49663933113e0b7351133553e053b71133553e0b0343e0b3443e043d13e0b34e02310fd3940fd395401f54fd39613f540f766f60fd3946f93fd395fd30c3b4e,0x10b8b8010f3a016b4b46b46fd0990400b422fd3976fd394f48fd39710f300fd3986c1f4cfd397f941fd3963f61fbd6f95fd39810026260062e30220010e2b8b8,0x2201331e533553e0b53b533b37b5b5331e533553e0b53b533b37b5b563320cb2f0631010e1b3f623f78b4b42e062022cb2e0cb6320e12200b8b822b20010e0b4,0xb8b822b20090fd39922fd3991b3]) c l5 n5
 have l6_10:=lSF2 rd6_10 711 rx5 (dH rP 308 93 [0x9f79fd39916033663e1b42faa30932fd0933e0fd09a993e399b2b23e0b73599fd09b3e0553e2bd343e074423932f4e31fd094f92f71231f7333fab3e01f96fd0,0x94fac031f6333fad6f7a93f7a93fd0622e13726002b4b400b22b4f39b35f43f7b6b8b4e13b43b8b43b4b8bc33636bbe13bb3bb3bb3bbe23bb3bbbbbcfd39abb3,0xcb366fd39a6fd39cfd39dfd39dcb6cbd0b92f2163cb32fd3a0fd3a1226226300b9b92e2032e000fd3a2fd3a3fd02822b9fd3a0b9fd3a4fd3a56d02fd3a2fd3a5,0x22f067fd3a3f062cbfd3a62e162e0026220e1b9b9fd3a772fd028b922fd3a8fd3a9d0b9fd3a7262fd3a9772f06b4b4b8b4d7b8b4b8dbb8bcfd39cb8b9b4dbb4f,0xd3abb4fd3acb4fd3a4b4fd3a8b4c6fd39d2fd3a5fd3a9c666d266f7c330f7df7ef7f33f15f030f80f64330f650fae]) c l5 n5
 have l6_11:=lSF2 rd6_11 711 rx5 (dH rP 373 31 [0xf661fd3291fd32a3fd39afd32bfd09dbbbbf15faffd09e6e3fd39cfb0fd02ab0f15fd3adfd39df97fd02bb0f6700f81fd09ff98d044f214f31363fd0954cf2f8,0x8441fd3aed52f50fd3afd50f51fd3a0f55224e0fd3af4411fa1fd3b0426fd3a1fa26e144cffd3b1cffd3b2d5b42d500220d5fd3b3011fd3b314fd3b4fd3b548b,0x5b500bbbb2204e02240fd3b68b3b3001194fd3a2f24224fd3b7441122484411fd3a3f33fd3b540464e1f3cfd3b5fd03d4b4f32244fa30fd3b824f8944f6c4f5e,0xfd3b92f8a0fa44f74fd3b6fd3bab4fd3bab3b3fd3bb04fd099044fd3bbfd3a4b4e2f5db84b8e014f3a1fd3bc4fd0994b4b44e0fd3bdfd3a5f55f554da4221199,0x4e0fd3be44f42fd3b7fd3b9fd3bef5294f4a4fd3bf1b00fd3c0d50fd3a6fd0a266cfd5fd3c04b424400bbbb22500d5071100bbbb2207b5b555fd3a7fd048225f,0xd3c117117e01e045b007b412fd3c2b305fd3c3b3fd3c30fd3c40fd3bf4074fd3c4b4e14b8b8f5d14f3a14fd3c64fd3c7b4b4fd3a8b4b8b84e0fd3c84f554da17,0x71e1fd3a9f5544224e0fd3ca44d04da]) c l5 n5
 have l6_12:=lSF2 rd6_12 711 rx5 (dH rP 638 7 [0xb3fd3c1fd3c2fd3cab7060b266006600b8b8b2002902f3af82fd0a3f0d1b860cffa6f4bf68fd0a5fd3b9fd3c2f533634f22266001100bbbb10fd3cbf69fd0a7f,0xd3bafd3c3fd3ccf5ff83fd0a866fd099b4b4fd3cbfd3ccfb1fd0a9fd3bbfd3c4b4b41b469fd035fb2fd035fa6b4e1fd3abb4cfb8b8d51b20b8b4b4fd3bc44fd3,0xceb8b8b4e1d5b8b8cfb80f3a1b4b4fd09944fd3cffd3acb4b8b8f84fd0aafd3bcb4fd3d0b4fd099b4b4fd3d1fd3ccb8fb3fd0abfd3bdfd3c8f99fd0acafd397f,0xd3befd3ca3e4cafd3d2993e399cacaf8b16e1336633f75f9afd0adaf156fd33ffd0aecffd3986263bc2e132372e13323b923226632263362e232232e0323233f,0xd06533232f8c32622b4b433fd0afbc32e0623237332392b4b492e0926b4623232e0cb2926b4323e122fd0663323f8c32392e2fd3d3263bcfd0b0cb3262e63e0f,0xd0242fd025fd0b0fd068cb2cbfd3d8fd3d9232266322633b9b92e132232332e133fd3dafd3dbfd024fd0b10fd3d9b9fd3d8b922fd3dcfd3ddfd025fd3dafd048,0x2fd3dd22fd0b2fd3dbf06262e133fd0b3bc3fd0b3cb32e33e0fd0282fd029fd0b3fd06acb2cbfd3e1fd3e22e133262632e1323326232e13e1b9b9fd3e3fd3e4f,0xd028fd3e2b9fd3e1b92e1fd3e5fd3e6fd029b9fd3e32f242fd3e6fd0b4fd3e42f33b8e2bcb8e2bcb8b800fd3e7b8fd3e8b8b8fbefd3eafd3ebb8fd3ecb8bcfd3,0xedfd3eebced2ef10fd3effd3f0fd3f1fd3f2bbe4bcbbe07bbe0fbff26bcbbfd3f4bbfd3f5fd3f6fd3edfd3f7bbe0bc00220bc2e132372e10020fd3f82e403f26,0xbc200700fd3f932232e0fd3fa2fd3fb72e5020fd3fcfd3fd0bc0fd3e7fd3e800fd3f402e0fd3febc22fd3f82fd3fa2e0fd3fffd40023fd4010fbefd3effd3f5,0x23fd3f0fd3ed0fd3fb32fd3fffd4022fd403023fd3f1fd3f6fd400fd4040322fd405fd3eafd3f272b4220e0cb0e0cb0fd03602e3bcfd406bc0bc0022fd407fd4,8436771]) c l5 n5
 have l6_13:=lSF2 rd6_13 711 rx5 (dH rP 818 41 [0xbc00fd409fd407fd40a20bcfd408bc02fd40bb4e2b8bcb83b4b43b8b83b9b8fd065332cb2f8c32e30b9fd40c0e12022b92f0acb2fd40d2b9b6fd40ef122fd410,0x2cb22fd411772e30020e0f12cbfd40d2fd40e72e1fd0663223f8c32332e2fc00bc2230bcbcfd4130e0bce0fd41402200bcbc37fd41502b43cb2e1cbfd4162e13,0xe1cb226cb3fc1bccbcbf12cbf1ecb73f1e3e1cbf1e7fd416cbcb232772fd0b7fbb33fd417fd418fd4197fbbfd41afd41b722fd41cfbbfd41d77fbbcbcb7fbbfd,0x4132bcb9b9fd41e0fd41f23022303fd417b8b822300b90b8fd02eb80fd4200e0303fd41822b90b9030e0bc03bc223bce00223fd41a2e1b902e100fd414fd41bc,0xbfd421bc772b4fd415cb2e2cbfd41c2e1fd422b9fd423b9b9fd41eb922fd424b9fd41dcb2fd424fd4252cb272fd426fd030bbe1fa53bbbcbb3bb3bbe03bbfd01,0x1bbbb3fd427bbfd0683cb32fd428fd3a12fd4270fd3a1b9fd428b92e0fd429fd42afd048fd3a22fd42a22f06fd3a33bbfd011bb3f26bbbb003fd42b3fd42c3f2,0x6fd42dbbbb3e0bbfd42ef26fd42f70bbbcbb2230bcbc0fd4300fd43100bbf26bce10fbf07fd432300bcbc22fd43303bbbcbb3bb3bbbbfa5f263bbfd011bb3fd4,0x343fd4353bbf26bce03fbf0bbf26fd436bbbbf26f267fd437fd4387f26bbfd011bb03f260e33e0033fd439330e0fd43a0fd43b7fd42bfd4393cbfd43c7fd43d2,0xd023cb22fd068f12fd432fd43ef12fd43fcbcbfd440f12e077fd441f12fa2f12f1222f12fd4422d02fd42cfd44372e133fd442fd4442e133fd42d332233fd445,0x7fd4303fd432bcf72fd446fd447fd4482fd4497fd44a3fd44b2fd44c7fd4313fd44dfd44e22bc0bc322fd44b02e33bce00fd43f32200fd44ffd450fbf07bbbb3,0x223030e37fd4510fd449fd4522e170fd4537303030e0fd45402b42e3fd42efd433fd436fd036fd43afd43dfd455fa2cbfd442fd43cfd440cbfd44322fd456fd,0x457fd458fd459fd44bfd446fd44dfd451fd45422fd45afd45bfd45cfd45dfd45efd45ffd460fd437fd461fd45d7f1b2fd048d022fd42ffd43bfd445d0fd462fd,0x463d0fd44ffd449fd464fd45cd0fd45ed0d077fd465d0fd466d0fd438fd45f2e1fd46777d077f06f217e2f21fd447fd44ef21fd450fd460f21fd06acb2cbfd46,0x8fd3a62fd028fd3a6b9fd468b922fd469fd46ad0b9fd3a72f242fd46a772f332e50e12022fd46b2fd46c2277fd46d2e07cb2e102fd46e22fd46bfd46c2e0fd02,0x82e30fd46ffd4700e122fd471fd472d0fd466fd4717fd4732fd461fd472fd41302f77fd474bc0fd3e700fd41e2cbf2eb90d70b8b822b80fd3e80b80fd41e20fd,0x4742fd4460f2e00b900fd475fd4763fd05ffbe3b9]) c l5 n5
 have l6_14:=lSF2 rd6_14 711 rx5 (dH rP 722 116 [0x30fd477f10fd3eafd447fd034fd3ebfd42000bcf2e02f0d0b8b826b80fd3ecbcb80fd41f202bc6fd44800f2ef2eb8022f8c23fd06d32fd3edfd44932fd475f1b,0x2230fd06ffd3eefd476bc22fd478f8c726300bc22303700b90260226d5d50f2e0090bcbc0b9fd44b0f29fd44c32fd4790f1b2f8c3272fd47a22022b9b9022fd4,0x79b990e1b9fd44d0b903fd47bf3dfd44e23fd3ef23d50fd3f0fd44f320fd47c23fd3f10d532fd3f2fd450f28fbf0226bbbb30f2830f26bcbbfd47dcb302200fd,0x47e0bb2f8c7fd3f40fd451fd47e2fd47ffd480fd475b93d1fd3f5330f6dfd3f6fd480cb22fd4810fd073fd3f7fd452f1c32fd453fd482fd48320fd0362fd482b,0x90fd454fd484fd48503f8c33fd075fd4852e0622b4b400b9fd4860e32022cb2b9fd487b972e0cbfd488b9fd4892fd3fcfd4060fd4222cb00d5f2eb902b4b40b8,0xd5b8220b80fd3fd0bcbcb80fd422202bc2fd45600f2e0b90d50fd47f0fd48422b4b4b9b8fd3d3b4b8b8b9b8b9fd486fc0b9fd423b4b8b9b9b8fd48afd48bfd45,0x7fd46fb8b800b9fd48cb9fd48df2eb8fd48eb9b4e0b9b8fd3d3b8fd48fb8d5b8fd3dcb8fd3e5b8b9b8fd40cfc0fd423b8fd490b8fd491d5bcb8fd429fd458b8f,0xd469b8fd470b9f2eb80b9fd492b9fd493fd494fd495fd496fd4970e0b9f2e0e190fd0b8b9fd0b8b90e0b90e0b90fd4590e0fd498b9fd487fd45afd4992fd48cb,0x9f012cb2f0127fd45bfd48db9b6fd424fd45cfd4992fd492f1db9b9fd027fd027fd3ddfd3e622fd3fffd407fd488fd424fd42afd45dfd45efd46afd471fd49a2,0x2fd49b2fd48efd498fd475fd49cb9b9f1dfd49db9b922b922b9fd49eb922b9f0199fd400fd408b9b9fd45ffd472b9b9fd480fd485b9b9cb2f1bf017fd460fd49,0x33e0b9fb433b933b9373e3b9e132363bc223b9cb73b93e3b9e1f2dfd4012bcb9f8c7fd0b9fd49fd02fd49af1bfd04f26e033fc1bc3f12cb3fd04f2233fd499fd,0x4fd03fd49bfd4a02bc2d52c1fd409fd464fd47cfd49cfd4a12f8c7fd465f1bfd4a0f0126626fd402fd40afd410fd425f1b266f1bfd473fd4a2d52e063b93bc2,0x23b9223e1b9e1fd079fd4032bcb9fd49ef2afd40432fd4672d5772fd4a177d2d226fd405fd40b2fd4a3276fd411fd42677fd4a4d5fd477fd47b22fd4a1fd0b9f,0xd4a5fd3e7b8b8b40b8b8fd3e8b8e3fd4a5b8b8fd4a61b800fd4a7fd4a8fbe3310fd4a9fd3ea1fd3ebb8b81b8e0fd3ecb8e4d5fd3ed3e0fd4a7cf]) c l5 n5
 have l6_15:=lSF2 rd6_15 711 rx5 (dH rP 321 56 [0xfd3eefd4a8fd3ef2323fd3f032fd3f10d5fd3f2fbffd3f4bbf2ffd4aafd4a7fd3f5330fd3f6fd4aafd4ab0fd3f722fd3f8fd4acfd3f9fd4ad62fd3faf2ffd4a,0xffd4b01fd4ad1fd4b1fd3fb4fd4b1fd3fcf56b4b4b8fd4b2b4b8b8b4b8e0fd3fdb8e1f56b4b8b4b8b4b8b8cfb81b8fd4acb8b4b8d5b4fd4afb84b802e0fd3fef,0xd4b2fd4a6fd3fffd0bcc6fd4a7fd4b1422fd4b322fd400fd0bd9fd4aafd40111fd402fd0be6cf26fd40311fd4b3fd4043d5fd405fd0bfd2d5fd4a92610d50e0b,0x4fd40600fd407fd4b400fd4082fd394fd409fd4b400fd40a00fd40bd5110e01002b42e30b9fd4b50e122fd4b6b932fd4b6fd4b722fd4b8b8b8fd40cb8e3fd4b5,0xb4b8b4b8b4b81b8e1fd4b9b8b841b8b801fd4bab1b8fa6b8fd4bcb84b8fd4b6c62fd4bd4f222e044fd4bafd0c1fd40d2fd4bcf221fd4bdb8e71b8fd0c2001fd4,0xc0b8fa6b8442424fd4c0fd0c142200442e340e04436fd40efd4bdf12f2262fd410fd4b76264fd411fd4b8d224fa7fd4136b8fd4c3cffd4143fd415cffd4c3202,0xfd416b431fd0933e0fd09a373e3fd4c4fd09afd4c58fd41731fd094]) c l5 n5
 have l6_16:=lSF2 rd6_16 711 rx5 (dH rP 424 76 [0xfd41831fd419fd41a231fd41b33fd41cb4fd4c41fd4c621fd4c7fd41dfd4c51fd4c7fd4c822323722002042fd4c3022fd41e2fd0c2cf06b4fd41f100fd4200fd,0xc2fd4210cfd5022fd422fd0c21f3ab4b4fd0c41b4b8b80b8d5b1f3a4f3afd4c6fd0c4fc0fd423fd0c4fd0c41b8b81f3afd4c944fd0c2b8fd4ca14fd4c722fd4,0x2442fd4cafd0c16b4f1bfd4c8fd4256b448fd4262e412e310e41e32efa012e20010e41e12e012e10e11e12e300112e10011fd42bfd4ccfd4cdbbfd4cebbbbfd4,0x2cfd4cfbbe03fd4cefd4d033fd42d33bbbb3bbfd4d18fd42e0fd4cdfd4cefd4ccfd4cffd4d2fd4d3fd42ffd4d1fd4d4fd4d3fd430bb1b8fd4d5cfbb3d5bbfd4d,0x6fd431fd4d7fd432363fd095fd4d8cf2fd433cfd5fd4d5fd4d7cf1fd4d81fd4343bb3bbfd095fd4d9cfbbd5bbfd4d6bbfd435fd4dafd0c5fd427fd436fd0c5fd,0x9dbbe1cffd4dbcffd4dcd5fd4d9fd4dabbbbfd4ddfd4defd437fd4ddfd0c6bbfd438fd4defd439fd4dffd4e00fd4e100fd4e280e5fd4e1fd4e30e1fd4e48f2f,0xfd4e5fd43afd4e0fd4e1fd4dffd4e2fd4e6fd43bfd4e4fd4e6fd4e712842fd43cfd4ccfd4df1dafd43d4fd4cdfd4e01fd4d2d52fd43efd4e8d50fd43ffd440fd,0x4e9fa7fd428fd09e22fd4eafd4ebfd4d8fd4e8fa7fd0c711fd441fd4ecf2226fd4edfd442fd4cefd4e1f22dafd443fd4cffd4e2fd44422fd4d0fd4e3fd4e71fd,0x445fd4d1fd4e4fd4ee2230b0332e104200422fd03bfd4effd4f0fd446fd4d50fd4d8fd4ef2fd4f1fd447fd4f0fd3b5fd03dfd448cf0cf4f5dfd44942fd4f1fd4,0x4a00fd3b82fd4f2fd3b81f5dfd44bd50fd44cfd4d64fd4f3fd4f21fd4f3fd44dfd4d70fd44e4]) c l5 n5
 have l6_17:=lSF2 rd6_17 711 rx5 (dH rP 477 60 [0xfd44ffd4f42fd450fd4510b5b5fd4f5fd4f10fd452b54fd453fd3b6fd4f62fd4f6fd454b3b3fd4f7fd455fd4f8fd4f9fd4db0f222fd4560cfd50cffd4fafd4f5,0xfd4f7fd4571fd4f8f3a1fd4ea1fd4dbfd4fbfd4fcfd4fdfd4fefd0c8b4fd0c8b4fd0c8fd429fd458fd0c8fd02a441fd4e9f3a1fd4fffd4d2cfcfd5fd500fd501,0xfd502b8b8fd503fd504b844b8fd505fd506fd507fd508fd5090f5dfd459fd4f91fd4eb1fd50afd45a11fd4fcdab4dafd45b11fd4fdfd45c1e0fd505f44fd45df,0xd4ddafd50c4fd0cae0fd42afd45efd0cafd02b44fd4d3fd4e611fd50dfd50e22fd4fefd50afd4f1fd50ff44fd511fd512dafd45ffd4dec42f1bdafd46011fd50,0x692fd461fd50cfd462fd4d4fd4eefd50d9fd463fd50efd513fd464fd3b7fd4f4fd50ffd4659fd513dafd466fd512fd46742b42e242e0424204fd5140e12244b8,0xe3fd514b4b8b4b8b4b84b84b8e11b8b84fd515b8b8fd5164b81b8fd517cffd51882cffd517cf1fd5181b00fd3c0fd5194d50fd468fd0cc22fd51a4fd51b44fd5,0x184e022fd51c722fd5170fd3c01fd518fd51c45b0cf0fd5191874712fd51db305fd51eb3b3fd51e0fd51f0cfd50fd51a1cffd5204fd51f4b4b4fd0cd4f5d144f,0xd51bf3a4114cfd5fd521b8b8fd469fd0264e0b8b84e1fd5224fd0ce4da1441e02212fd46afd0274e0224e1fd52344b3fd3c1fd51dfd5232b42e10fd524fd5250,0xe122fd526fd527fd526fd5282fd527fd46bfd5292e0fd46c2e840fd52afd52b0e12211fd46d22fd46efd52c22b4fd524b4fd52cb8b4fd52a1fd46fb8b8b4e0b8,0xb8fd525b8e1fd529fd52bb8b811b8fd52db8fd52eb8f5db8b8fd470b8e1fd52fb8e14c6fd526dafd512fd471fd50c9fd527fd4726fd528fd473b0fd0cf1b82fd,0x4a5fd035b406020cffd4c302fd4740fd530c2fd53140a4a0c2f0401fd531]) c l5 n5
 have l6_18:=lSF2 rd6_18 711 rx5 (dH rP 430 58 [0xaacc4a0a0c244fd532fd0d2d7fd5330fd530bffd5324fd475fd0d4fd0d54e0fd4a7afd4f14422424aa4b5b54e22211004afd476fd0d6fd4a8c44e0c44e0aa331,0x13e01e43e0fd5341fd535fd5363e21e63e0fd5371fd538fd539fd534fd5371c4fd53afd535fd538b5b3fd53bfd53ab50fd536fd539b36b8fd530b3fd53c10fd5,0x3c110ccfd531b3b00e0cc10e0a014e0fd53efd477fd0a3fd4a9bffd53fbf11004400c2fd042fd53bb0b0f04fd0d7f0dcf04fd53cafd53acc044aacc10f04fd54,0xf0dcf0410014a0ccfd532fd541b0fd533cfb0b0002fd541cc002fd478f1966cfd5b42fd479fd0d9fd0da4fd4f342211ae11e241166cfd500fd47af19481c241,0xfd47bfd0db3e091e13e013311393e11e1313311fd542fd0dc00fd543b32e1fd47cfd0a5fd0ddfd0ddfd4f4fd51db3fd542b3fd5432fd543fd47d363f22f222fd,0x47ef2ff221f2210cffd47ffd0defd0df4f56b44b4bbbbfd4f54cfb8d5b8b5b51414fd5444141cc00b5e1fd480fd0e0fd4aac4b5b5b34b5b53e0b53e0b53e1b38,0xb5e13e2b53b53e1b38b5e1fd481fd0e1fd4abbf66cf44d5bf4b4244f2282fd0e281f2210cf1fd546b3b0fd547ccb3b30fd482fd0a7fd0e3fd0e322fd4f6fd51e,0xafd548fd549ae1ccfd54ab3b3a1b31b0a2afd483fd0a866ae0b0ad5b42]) c l5 n5
 have l6_19:=lSF2 rd6_19 711 rx5 (dH rP 820 17 [0xab3fd54bfd54c0a2b30a2ccb31fd54ccc1fd54811b3e0fd043b4b4f56d5b8b8cf1fd546fd547fd549ccfd54b114cc100fd484fd0a9fd0e4fd0e4fd4f7fd51fb3,0xb3fd54efd54fc4b3a4b3a4b5b3b3fd485fd0e5b3b333b3b383b3b33b33b3b33b3b33e0b383b3e13b3b33b3b3b0b4b8fd486b4e0b8fd0e6b4e3b8b4b4fd550b8b,0x84b4b8b81b1b8d5b8fd551b84b8fd4874626fd488fd0e7c6421fd552422fd489b4fd551fd55306f221fd552040fd554004cc0e0c21a4fd5551c2fd5564accf04,0x1001fd556fd0350b41b82cfd50a040fd557110cc04cc0a0c210101fd544fd54ef56b4cf0fd5540110014fd54f4a0fd035b4b10b4b1b8fd550f3afd48af56b40f,0xd4b2b8e000fd48bb4fd558b4b1b8b4b114fd559fd033b8fd4c90b8fd48cfd0e8fd0e94fd0e9b44b4fd4fc4fd55ab8f3ab81e1b81fd55b4b140cc11fd0eab4b44,0xf3ab8b84b841e204cc411fd48dfd0eafd0ea4fd4c01fd4fd4c211411fd55c4fd48efd0eb1fd0ecfd0ec41fd4cafd4fe4b8b81a1e1414c2fd55e44cc1e0b110fd,0x55bfd55cb11fd55efd54cfd5481b3e0fd0edb4fd0edb4fd490fd038fd035e0d5d5b4b10b8e0fd4ff44fd560fd4b9f3ab8cfd5b8fd503fd52fb8b8fd491b8e3f5,0x6b4b8b4b8b4b8cfb8e201b8b8fd4acd5b8fd561fd562fd563b84b8e0b4e0b8b8fd564b8e1b1b1b8b811b8cfb8b84fd565b8b8fd566fd567b8e1fd033b8e0fd4c,0x9b8e0fd03efd504b8b80fd568fd569fd492fd0eb1fd0ecfd0ec4fd0ecb44b41fd4cafd5054fd55ab8f3ab81a1e1414fd56a4b140cc11fd0eeb4b44f3ab8b8441,0x4cc411fd493fd0eefd0ee4fd4ba1fd5064c211411fd56c4fd494fd0aafd0efb4fd0efb4fd4ffb8fd56db81b110fd56afd56c44fd56eccfd56f44fd56efd495f,0xd0f0fd0f14f564f56b44b44b4fd561fd568fd5074cf4cfb8d5b84fd570b5b514b84fd56f4e0cc4e1b4b4fd0f24b8b8fd571144b104114f0444fd496fd0f2fd56,0x2fd5694e1fd5734fd043b4b4f56d5b8b8cfb8fd574fd547fd549cccc1144fd56ef04fd497fd0abfd0f3fd0f3fd508fd522b3b3fd56e4fd5734a1ae1fd498fd0f,0x4fd0f54fd50a4001e0411fd499fd0f6066f2226fd55a0a0fd554b30cc0afd557fd530ab3b3fd49afd575ada124fd576c6fd5771dafd49b4244afd578b3224aac,0xc11fd49cfd0acafd0f7e0afd4b4fd50ffd523fd555a4ab3b341e0fd49dfd0f8fd0f94fd0f94fd5114fd57644fd57811fd49efd0fafd4b3c4221e14400a43e4ca,0xfd3d233993e399caca3e0b9fd57933b933b9373e3b9e1fd542b0fd49ffd575fd0c6fd0fb6fd577fd57b26fd57b621fd4a02b02fd57cfd543d52b0a2b0fd4a1f1,0x984844fd57c141411]) c l5 n5
 have l6_20:=lSF2 rd6_20 711 rx5 (dH rP 237 80 [0xfd4a2fd0adb0b0cfab022b0b0ad5d5ab022d54421fd53efd4a3fd0fcd2464d5fd53ffd4a4fd0aebffd0fdcfd522ccbfd5d54422551e3f575115e1115531e2f58,0x5e044b0fd06d434e054454e0b5b5f57b5b37b5e0344b5b533f58b5b37b5b5fb53fd342fd383fd3aefccfd3affd344fd345f85f4ffd347fd384fd3b0fb6fd349f,0xd385fd3b10f15fcdfd386fd3b26f9bfd3b3162fd3b44f86fd3b5fd34dfd3b67f9cfd3b7c1fcefd387fd3b8f150fd35100fd352f9dfd354fd355fd356f6afd388,0xfd3b9f6bfd3bafd57df9eb4fd57dfcffd3bbfd35bfd3bc4b4fd57dfd35cfd3bdfd35df9ffd3bef87330fd3bf1fd3c00331e533553e0b5b533b53433b37b5b533,0xb54b5b3b3d4d4fd100fd100b3e1d4d4b3e7fd3c1b30b3e0fd389fd3c2b3fd3c3fd57e0fd57efd3c4]) c l5 n5
 have l6_21:=lSF2 rd6_21 711 rx5 (dH rP 475 71 [0xfd3c6fd3c7b4fd57efd3c8b3fd3cab3fd101b555b5b3b555b5b355fd57f3b5fd5803e2f583f583b5b5335e0fd57f3fd1023b5fd5813e2f573f573b5b5335e0b5,0xb5fd580fd5813e0b7535535b3e13e0553553b7b3e1afd530b3fd531331e53355331e533554e1b0b7b04fd532fd5333fd533a331e53355331e533515e111991e3,0x55fd5825fd583115e0755114fd584fd5855445541e344b5b54e0b5e0445b5b34b5e044b555991e555fd5865fd587115e0755114fd588fd5895445541e34e0b5e,0x44b5b5445b5b34b5e044b5fd582fd58655b3b3b7b3fd583b3e15b3fd587b3e05b3e1fd584fd58844b5b5b7b5fd585b5e14b5fd589b5e05b5b54e3b5e15b5551,0xe3fd57f5115445331e5335515353e0fd58a353599ca3e0553311b7b71e1f58b731b71b7e0fd5341e0fd58b5fd58c55fd38ab75544fd5355e0b5b5fd00bfd00bf,0xd5825fd583fd58c5e3fd584fd5855e1fd38bb7fd5365b3e1fd58d315353e0fd58e3353353599b93e05e111551e1f5753155fd537b71e0fd58f5fd5905544fd53,0x85e0fd38cb755b5b5fd00dfd00dfd5865fd587fd5905e3fd588fd5895e1fd5395fd38db7b3e1fd59135fd5371fd592fd38afd538b5b3fd592b5fd38bfd539b3f,0xd58bfd58ffd103fd58cb7fd590fd53ab5b3fd5925e3fd38eb7fd53b5b5e1fd58dfd5914]) c l5 n5
 have l6_22:=lSF2 rd6_22 711 rx5 (dH rP 201 14 [0xb7fd53c5b35b3f4fb3331e53355ccb424fd53efd53f05445e0b0b7b050fb8fd1046b7cf4fd104b7fd5404fd105cf4fd10455fd38fb7fd5415fd596fd597b3fd5,0x98fd104b0e0fd533cfb02033991e533fd596fd10633991e533fd597fd1073e0b53b53e0b3b5b53e0b53b53e0b3b5b5fd1083e0b5b53b5b53b5b343e0b5b53b5b,0x53b5b343e1b3e2343e0b3e13e1b3e2343e0b3e1fb9fba331e53355331e533553e0b53b53e0b3b5b53e0b53b53e0b3b5b54e0fd5993e0937fd59a4fd390fd542f,0xd59afd391fd543]) c l5 n5
 have l6_23:=lSF2 rd6_23 711 rx5 (dH rP 375 98 [0xfd36436fd392f4f3f22f4ff15f4ff4ffd365f4ff4ffd59bf4f4cbf22cbf4f4fd59cfd59dfd544ab8cc3e0b53b533b37b5b53e0b53b533b37b5e04b5e24e0b5e1,0x3e0b53b533b37b5b53e2b53b533b37b5b544b5b5fd57fb5b37b54b5e13e0b53b533b37b5e0b33b344b5e0b34b5e2fd580b53e0fd59e343e074433b5b5f58b5b3,0xb7b5b53344b5e0b34b5e05b5b5b33b344b5e0b34b5e2fd581b53e0fd59f334334343e074e1b5b5f57b5b37b5b53344b5e0b34b5e05b5b53e0b53b533b37b5e04,0xe0b5e13e0b53b533b34b5b53e0b53b533b34b5b53e0b7341133443e043b7113344fd109fd3cb6fd546fd547b3b30fd548b3b3fd367fd10aaafd10bfd10bfd3cc,0xafd549aafd57dfd57eab3fd5a0fd5a1aafd54a55b3b37b3e05b3b5b3b37b3b3557b3e25b3b5b3b37b3b3fa0afd54bfd5a2fd5a2b7fd54cab300accfd5a0b4fd5,0x4eb3fd5a1fd54f4433b3b343b3e13b333b3b343b3e13b3a6fd554b3afd555b3fd556b3a6fd557b3fd5a3cffd5a3fd55bb3]) c l5 n5
 have l6_24:=lSF2 rd6_24 711 rx5 (dH rP 302 11 [0xb4fd55c11fd034411c2441c21144c2411fd55e1fd042b3ab8ccb3ab8fd3cefd369fd3cffd56a1b3ab8ccb3b8fd56cfd36afd3d0fd5a0b4fd56efd56ffd5a544b,0xb04b0cf44f04fd5a5b3fd5a1fd573fd10cfd3d1b8fd5a0fd574fd57844b5e1b37fd584b5fd585b5b54b5e0c53ca3993cafd3d23cafd58acacafd599fd59e7ca,0xca3e0b0343e0b344514fa8fd5a69939939939393933991b3154c351b351754c3d4d4fd5a6fd10eb3b34b5b3b3c3b3d4e0b3e0fd582b3fd583b3e3fd58d4b344b,0x5e1b37fd588b5fd589b5b54b5e09fd5a79e4b9fd57999f8c9fd58e933fd59ff8c9e039e1533fd5a837993fd5a73e1b2b23993399b9fd57933b9399373e399b9b,0x9fd5a813fd10f1b3154c351b351754c3d4e2b3e04b5b3b3c3b3fd110fd110b3b3fd586b3fd587b3e3fd5914b366fd59ab0c3fd57cc3b3fd36bfd36cfd393fd0c,7685216916905]) c l5 n5
 have l6:=(LNa (LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa l6_3 (LNa l6_4 l6_5))) (LNa (LNa l6_6 (LNa l6_7 l6_8)) (LNa l6_9 (LNa l6_10 l6_11)))) (LNa (LNa (LNa l6_12 (LNa l6_13 l6_14)) (LNa l6_15 (LNa l6_16 l6_17))) (LNa (LNa l6_18 (LNa l6_19 l6_20)) (LNa (LNa l6_21 l6_22) (LNa l6_23 l6_24)))))
 have n6:1586=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 1586 rx6 (dH rP 3081 113 [0x3232fd2e3033f3533002232d83f91372e132b4b42323223233233232f4103302232f023f70372232e33232cb223233233232f47033f3533003f483b932d62e53,0x22323223223e0f3073232f4e03303f923b932f452e232232e1323223223e0f71f7302e102e00e1fc10e0220e0fc10e22202232322b6032320e22020e4220f39f,0x31f88f500202cb2e1303f51cbfc102e0cbf0a22dbf0acbfa1dbcbdbfa20232322cb2e0b6b632320f3cf320b9fa302f0a20f890f6c0f5eb922b9b9f8ab9fa4f0a,0x2f0a2322322023232322b6b632232203f743fc103fd2fef423fa1f523fd0b322f23f232e00f4a0f4b02f2320f530f5ff8b07fd306f2322f237f75f54f767f607,0x2f1b2d70b8b83e0232f100e3f3cf3206020f93fc1600f4a0e1b90b90b8f2eb80e2fd30cfc902207f4cf947322300626b90fcab90e1220b9f61b97c503390e3b9,0xfa300f4b00b90e3b9fbdbc22bc60bcbc2bcbc02e0bc0bc0bc0bc02c70022bc2232323232020e020200f8920f532020e6f95f62f78f79f590bbbbd103e02320e0,0xf6c0e0f5ff8b0e0faafab606020e2707f96facb9f4cb9f630e020200322370fc16062070b9fad7b90220e0f360f1c0330e0f5e0e07fd3060e27007f7a00c5ca3,0x2b923b9f432997f3936b923b9f7b6b9e1770f7c0b9fd30cb9b9f95f967b9e022b9b97b97b9b9c6b666f30f713232b6f31b6f8af01b6b6f75f54b6b63f7df7e63,0x6b62f01f620f4c0f7ff01f01b97b97e0f01e0f80f642f1b2f012b9b932233b9626b93f650faeb90b9e022b9b9b6c5ca99dbf88b9e1f76dbb9f78facf7ab9e273,0x22373fa1676230f66707b6722f1db9b9d27f06f067f737f507fa4f1d7e0f6077fc9fbdf1df79b97b977f1d0e1b255b20060060e35f5af5a50e560e9f000e25e1,0xe480e6202026026fc22fc22202e00fc22fc220e02260e22020e5fd3290e880220fd32afd32bfaffd32d02020e36006fd11c55fd11c0e378870e260edfb00e8f,0xe175570e2b70e250060605f000e050f1003e06360e2b20b20e3f97fd33002208f67f8180e2b2f006090e2b20e0fd06903663b20e1220b2f98b2890330e0b2,0xe0f8200b2f680f000e0f0000f000e2f00f0060e1f000e03e06360e0808f69f83b2f67b2fb10e02020e07f00006060b70e050070e1366380b2fb28b20220e0f1,0xc0e0330f820e08008f8400b4e10e2b2f0000b200fd11d0b4b436360e1b2fb30e322b20b2f99fbc8022b2fb4b250f000e236630e122b208f9afbc82e105005022,0xe1b2202fd33ffcb9e130b203b2f00055fd11efd32a779936b2b63b2fb56f39f170fd3420b2f97b2f698b2e022fccb28b28b2b26e155fd078fd32b553fd078f0,0x30fd344066f31b6e036360fd3450f670f85fd347fb6fb4fd33fb28b28e0fd349fcdf9b2fbc2b2b2350e053f0036630f86b20b2b2fbc22fd34db2b69e155fd1,0x20faf5599f88f08f83f84b2fcbb2e0873f000700336630f9c808b6822fd34fb2b2f06b77755fd122fd32d77f06f06f50f058f05fd330f68b28b288fce2e10507,0xf000e4702236360e5b2fd351b28fd3498fbc02e00fbc20e2fbc0f0036630fbc0fd3520e1fbcf9dfbcb2fbc02e30fd1240080220e1fcdfcefbc22009309969969,0xe13f51009f1639393f00b20b2b20b290e240fd3540069b693fd355009b238939b2900b29494fd35604032626303ce3f0002e0b2e0385358023232322f0a2e0f0,0xa323205f6a0b9f6b02200f9e05b9b222b2b9b95b9552f0a20b4f02b49b49b49b469b462f0ab42b4f0af02b44b40b2fcf09b20b2fd35b09b20220040fd35c99b6,0x2b4692b22b9b29494b2b2f0a9b24948f0a242336363e0ce3f00348b638f1e34fd35d7b2b23e25343fa1f1e3f06f05343735f9f34f873f1e3fb734374f1ef1e57,0x4477f1e4f1ef179f179e46b29b296f17fa29fbb9f17794995fb859b29b2fb9b29b2fbafbbfbbfd36474fd36547899b6996959594b297b29b2fbb9b2fd3667b28,0x7447b259b2b2590e060635f0095b255353b23636f3cc8090b29b299b9b900b2005e2fd36722554453e103b230b200635b63f6a00b2fcf3f9f535fb803303563f,0x1063f3200f10c83f1035b2e000fd02e0fd02e00fa005fd369005e30fd36a0090b630f0063390b20e33506630e05c80220e04fd36b005fd36c330e290e29e1093,0x3f6b009b23f87939b2996969b2b2c8900b9949409303fa3009f1639390e240fd36dfd36e04022090b230f3b0e022003fba0636220022005fd36f009b20e0405,0xe02203bcf00009bcb222002200fb7fd3643660229050e050402230f890e220233090b230f3b0e4370636330e35fd370009b20220050e04004d14f0000f9e4e2,0xfd36534f3b9394b2d14f6cc93e0636fa04040454e09494fd3714fd3722420e19b2003f3b06630e14fd373009b2022004330e334330e4437f009397b2f1c5fd35,0x45005fd35c755783663449559522fd374005f1cf5ef27335fd36d04045e0fd3753b9f0a9262622b2522b999b9b25536630b95022995b94b922b9b95b992925b9,0x664566544994b23486394b666f8ab654363654040fd376459494e054fd3772429937893676454577547997b2366304504452249954fa4f055454fd030fd03094,0x945422fd3565223789397b25f0a77223636f0af0a5fd36e0fd37805fd37159595e0442e0442349b2943f3b36630fd37940944fd37a449b2452e14fd12422f0a4,0xe022f0af0afd36a44fd3754e02242e662262ed0200fd37b0e02e300fd37c0e02e1fd37d2e36282e5fd37efd37ffd380fd3812e26262b4b422b4b42f0232f0a03,0xfd3820e12232d83fd38338202e032b4b432002092eb62262e80e12e202e10e12f0a22b22e3b95b952e0b62e16282e6662320e12232b23fd3843822f0a2e5d80,0x20232e432320020b22262622fd0b32e5f4532030fd3850e13fd3863b932d62202023232e232e10e0fd3872fd3888326326023232322fd0b32e0f453232038cec,0xe3f000835fd38938588d62e0050fd38a022008fd38b078f2322575fd38c578728226623280e13fd38d3b93282e7d620232232e20e042fd38efd38f2e06262e10,0x2e2fd3902e162e382ef200e12e10e12e175572e300b703e063600f100c8b80fd37b0b80e05f6a020205f0020050e1b90b90b8f2eb80e0b20fd39100fd392fd39,0x3fd3940fd395202208fd396fd39783663002e0b90fd398b90e090b220220b9fd399b980090330090f160e2b9f6b00fd38a00b90e190b200b9fd39a02626002e0,0x602e00b20e5202e00020232323232022022020202020e5fd39bfd39cfd39dfd39e00d10e0d10c93e0636bb0fd37c0bb0f9e0e08fd38b0e0fd39ffd3a0202020e,0x280840fd3a1fd3a2b9fd396b9fd3a30e020200366370f002022080b9fd3a48b90220e2b70e0f1c0f27330e050e0780e2800fd3a508fd3a600]) c l6 n6
 have l7_1:=lSF2 rd7_1 1586 rx6 (dH rP 2717 62 [0x2f0bb42b4fd0240b4f02b49b469b469b49b4f02b44b40202922b2b6b2b2b46922b2e022fd3872420b2fd3a7b2fd3a80b29b20b2fd39109b2040fd3a52e094949,0x4fd3a99b24b999ca36b923b9fd3aa6b999b9f17fd37efd11e32b923b9fd3ab2b9b999770fd3ac0b9fd392b9b9fd39bfd3a18b9e022b9b9899b98b9b9f0166fd0,0x25f0166b6e13636fd37ffd0785566fd3885fd38cfd38e53fd3adfd3ae232fd3af2f01fd39c0fd3960fd3b04f01fd3a94f01b98b98e0f01e0fd3b1fd3b22fd06e,0x2f012b9b936633b92e0b93fd3b30fd3b4b90b9e022b9b9b6b999cab999b9f08fd380fd120b9b99955b9fd39dfd3a2fd3a69b9b29b9e183663738272230fd3b58,0x8b6842e04f1dfd3b6b9b9f1df06b7d2f1df06f06f1df058f05fd381fd1225577878fd38f7fd393fd39af1dfd39e44b98b988f1d3e26363d33e0033f000e0343,0x430040033f263e17834343224334c900664403303363363d1343f7400d1c934383f00f000fd3b70400f260f26008408834fd3b83fd3b943fd3ba004f033b6400,0x6400fd3bb4e18040066303ce0e14fd3bc004fd3bd0220604c9007b63300330030430e6784456463e0636fd2feb66654543483484e0545466040fd3be45334574,0x478fd3bf224744b646e0b66b664b665b66b666466b6f426b66b656464554fd3c04fd3b84fd3c1fd3c2fd3c3f12f12fd3c454454884fd3c5545fd3c6484e08fd3,0xc7fd3c84f124fd3c94b644665445366344b60540334225644b6447b69933f52d39945343454994545744783663220fd3ca404e13362478242f23d32204804e13,0x88232e048447742626d30fd3cbfd3cc4f03044fd3cd4fd3c948e026244b602d6242d622f232e0d682420fd3ce04022004fd3cf08fd3d0422f2344fd3d144fd3d,0x28824289906360099030fd3d33080e0430e440220e04fd3d40078040e144f1053e0636f4ac8f105fd3b753535f9f345fd3b835f0045fd3ce0e0404e0f72f72fd,0x3d5500fd3d65e2fd3d7fd3d8225754fd3d945780663003fd3da00380e050220e04fd3db007833003300530e440e1553663344fd3dc44384500422fd3dd744fd3,0xde44789933f4bf16994fd0693434f87fd38a40e04044fd3df4fd3e04e1fd3e12206360022030fd3e23080e0fd3c33002e105040e14fd3e300780220e0fd3e4fd,0x3e53660bc3f000bc4f030224050e070402230f53002200fd3c4fb70022020200fd3e6fd3e748f5fd3343836364f0044840e370878774e58040fd3e8242003e10,0x3303d1343f8b00d1c93463d16033034343fd38b004fd3cf0e1fd3d5040e18e0400fbe44fd3d944fd3eafd3eb040066303ce0e14fd3ec004fd3ed022004c93300,0x3300430e474438676337b606088c975fd3ee78570083e10330353f1c3fd30600f1cf27038308353538008fd3d0050fd3df0e1fd3ef005b4b43636f23f02b4b44,0xfd11d344fd3f03484e0fd3c544f234b4b40fd3f14fd3f204fbf4fd3d644fd3ef2245744fd3f444784224e0fd3f5443663538454fd3c930fd3f6502244744722f,0x23d822fd3bb5e0fd3c65e0f23225fd3e0fbe5424255fd3f75566f75b6564636364544546644b25445040fd3f845474478775d04d0fd3f9242445646b66b66465,0x6b6f546d06b6b6664665454e25fd38cd0d04fd3d14b2b24554fd3e4d0d0fd3e6fd3fa4fd3d94fd3fbfd3fc4fd3f5d0d05fd3f7488fd3fdd04d0366344b605407,0x7422544b699f76d399454454994545744774676477b676774fd3fe78448b67f21747447f05f06f05f064554f05f60f21f21f06f05747474874878f2174fd3d24,0x5fd3d754fd3e1fd3e5f21f21fd3e74f21f21536632e00fd3ff404e1772e1f1bd3224844842248447227006060e060e260b60e580e59e10e339390ef0094940e1,0xd30e03e06360e040e04fd3d40e04fd400606060e39e06970e020200f1055b2b20e265fd401553e053f10f93c80505b25f77f7700fd4025e0fd403005e2fa00f0,0xfd3d5fd4040fd405b2584b2497d70330e4b2fd4060fd40200fd39100fd3d600b20e19b8b800505522443350f6a0e0b90e022025055b70e3500500b9b8b85202,0x55b753535fd407fd30cfd05f5f973535fd40855fd3925e00099b9b9fd4055e1fd4095e04453353f9f530440044005fd40a55b75fc9f105f105fd33055fd3935e,0xfd3d75544fd034fd03454545fd40bf0dfd3690fd40c0fd403fd394b2b8f2e005205f0d0363600fd0380f0d0e0fd36706060fd40dfd40e600fd39500fd3d802b,0x4f2eb42b800b8b80b402005507447503663bc0f006bc660b90e0507447b70e350050b8bcb74f4cfd06d5434f35636464f6744fd3964e0fd3d94434ce63646c14,0x454e354dd4dd24242443663346e043fd4100590940e049422544b74f94fd06f4f8144fd3974e15454e10fd411fc005b2454fd413fd36a2fd124fd40b48006006,0xe1353b20e33f5a350060e4f000e580ef405e10e1b70e0343536360e040e04fd3db0e34fd414606060e54e194940e22020e0f460e235340e334350e7fd36b0e5,0xfd4150ef204e10e2bd0e2353d438370edfd36c0080ef6075570e599699609309e13fca009f16393909b23f000e069b693fd398009b238939b20b2090e240fd41,0x6900b99494fd417040c5036360e2b9fd398606060b900fd3dd02020e1220907b94b990f294f61f29f29436364f9844fd3994e0fd3de4434fd418636464fd4190,0x40c14fd41a94940406074fd41b4dd2429e0c1970fd416fd4197fd0690fd41c9f82fd36dfd3dfd40033b90f6b0e190c3b90b9b9022fd41ab9c50e4fd3e0044334,0x3f874300c34994e0544f3d4fbdf3dc344f68fd39a4e0fd3e144c342fd4179fd41d97fd41b7fd36efd38a09c3c30262602260e4f3b0e0220e080e22023232202e,0x32320e22020e4220fd41efd41ffd420fd4210202b703e06360e45fd36f060605f3b60050e02020b8b80e15502207447d30e03e06360e040e04fd3e30e04fd4,0x22606060020204494940e020200239fd41e230fd4230959476fd41ffd3e432040fd4240fd425fd42622305909fd420453204707fd421fd3e554fd11e990f0302,0xfd427f952fd428fd39b2fd429fd0786f03040f62fd39cfd3e6fd42a20fd42b]) c l6 n6
 have l7_2:=lSF2 rd7_2 1586 rx6 (dH rP 2492 91 [0x90052fd42cfd1209f78fd39d7004fb72fd1227f79fd39efd3e7006060e060e4f3b0e5f000e5353fd11c0e338370ef0075570e1b703e06360e45fd370060605f3,0xb60050e877022076974d1faad33e043d14f0044fd39f434c90e16040484e4fd42d4fd42e040e033633603303d1343fab00d1c9343803ce3f00034fd42f3f3b43,0xfd3a0004fd4303b640060fd404040e2408400fd4314e18040f9e0485b94b9fbefd4312fd4325b9d143434fd433f96d14f693434fd43444fd3a14e000fd405477,0x4e0fd4354e33e0443fd43604404e0fd43704400f6d4facf6d4f8344fd3a24e0544fd4324e1366343f3b646630470445224740e049b74f63fd073544fb144fd3a,0x34e0fd3ea4454e254bd0330e2fd37108fd38b0e1fd42d0e17445540e022330040fd43804004e0002202d30e34004004e1220f28fd39f0fd3ebfd42e0e02404f2,0x80363600f280f280e0fd3720fd439fd3a06060600fd3e802020e0959540402002040060060e13d3340e334380060e4f3b0e5b60e060ef004e10e1b7035343636,0xe64fd3730060604f3b60040ec4e1022094470f250e235340e334350e7fd43a0e5fd3ec0ef204e10e2fc30e29e10e339390e7b20e5fd3ed0ef4094940e1b7536,0x36fadf1c5f1c5fb25535fd43b63656fd3a45e0fd3ee5e0fd41c040c177fd43c55757fd43d22550065905fd43ebd036360e06060fd43ffd44060e0fd374008020,0x29559700220e070fd11db49fd44179fd43c90fd442fd3a5fd3effd44307d4d4553e0553fd4440077d45e04455b75f7afd0755f8455fd3a65d45003300fd1300,0xfd44500d4d4708040fd43e822f8e0e3fd375009b46b46909b23f0002b469b693f0ab429b238939b20b43b49b49b42f0ab42b4f0a3b43b40b2fd40609b2022004,0xfd442922b99494f0a242b4e46b460b4e30fb3b4b4b2b46b46b4fd446f006b40fd3a7b4b4fd3f1b40b209090b8b80040fd443202002207447b4e9f2eb4e9b2b4,0xe2fd447b4e0f2efd3a8b4e3fd3f2b4e19b2b80b4b8b8b99494f2eb8b8f03fd44844fd449f2eb84b80ef90fd13109e10e339390e1b20e5fbf0e594940e1c64f01,0xfd065fd065436364f9944f014e0fd3f44434fd44a63646040fd44b992627f014624299c64f01f01f5544fb44e0f01fd3a94e1fd3f54e4fd44c45979744f01422,0x9922622fd44d52e05b9b25532230b95022b9b9b25b95b9e05b9b92b925b9c5036360e2b9ce606060b900fd3f600b9b90e122002207b94b9b7cab9b936364f9ab,0x9e1443b9fd44e636b96450b905b9b99292b9e02924b955447b9b9772252b75f01f015fd1325fd33ff015e0fd3f75e2fd44f5f015225b9e35b922b95b9b9997b9,0xb7cab9b95fcbb9b955fd43259bdb23939e23f43939fd450393939b23fb59e0b29b293fd3aa939b238939b295fd40739b23b93fd42734fd4333789b99b994b297,0xb27b94b99b2969b26939b23f009e069b693fd3ab939b238939b23939e23f7b939f17393995fd40839b23b93fd42834fd4343789b99b994b297b27b94b9f2db23,0x636f7cf2db2fd342b2b236b263fd451f006fd3acb28b29e1b9b9779090fd45222f037007b93f436b9663b93fd3ab6b96630b9f0309229e0722b9fd062cab9b9b,0x2fccb9e18b2fd409b9b9fd429fd435899b98b9b97b966f7db65436364fd07844fd3ad4e0b646e1343fd453454e354fd45444fd04f44366366363636363f7e636,0xb6363633ce3f00334b63863fd3ae434fd4553b6436635343fd04f3fd42a343545454e154456fd456fd345fd3fa30c140fd07860fd347fd3fbfd453c144c3d436,0x63fd4573f006c1663440570f0322fd4580490c1e1f7fc1e3f85fb6c1fd376fd3b0c1c1fd3f8fd3fcc1c155fd425fd42b44fd44cfd44fd4c3d4c3fd459fd45ab7,0x55fd048f01fd0485fd3495e1fd38c55f015e1fd4599797f0157744b9b9224f244e1fd45b94494592242f244f01f244fcd44f014e1fd45a4f014e0224f80fd3ad,0x6fd3b1fd3fdfd45464755924e06e4f01f646e0f9b6fd3776fd45cfd3ae6e3f01fd3b266fd3f960fd45d0f03fd426f01b452755442492449969963939e23f6593,0x9f08393939b23f009e069b693fd3b3939b23b6939695393b93fd42c34fd43635fd4449b99b994b294b25b94b9b753636faefd0795f86365635f00655fd3b45e0,0x9e1b9b9449009fd45e2250440b25e0b7ca3636b9b95fd34db9b93b9fd3b3636b96b9b9550b905fd4375929299b9b9992b942b94f2a43636f66f2a844f9c34ce6,0x364644fd3b54e0fd3fe447744770440fd45f22470094484d243636f1df1d4fd34f364634fd46064e0f1dfd3b64e10fd46104fd40a4b44427792274e177b9b94f,0x334e1fd46299774e084422f334f1df334fce44f1d4fd40b4fa50bbbb003636bb080bb0fd3780e0fd463ce606068050e1707959502022002b75f01fd06836365f,0xd35155f01535fd4646365655050fd465f0157e162422692326326023232322f232e0d6323203ce3f00034fd4663f3b438224d63b642260fd41104022004fd438,0x8fd445422f2344fd45b44fd4628242f3600fd13336360e3fd35206060fd467f0060fd37900fd3ff004fc00e040955902200220b74453636f1dfd06a4f9d4e1f,0xd37a364634f3b6f1d4e0540504e154e022792273232033f0e33001f373132d62e432e03e0fd46872e2362e132b4b42262632fd2e3033f35330022323fd469372,0x323223233232e1612e06632f4103302232f023fd46a372212e332323223233232e2362e332e06632f4703303fd46b3b932e1323223223e0fd46c72e1632e0626,0x32f4e03303fd46d3b932e332232e1323223223e0fd46efd46f2e1002e20220322302202e2b602023232e0323220]) c l6 n6
 have l7_3:=lSF2 rd7_3 1586 rx6 (dH rP 1670 106 [0x2e11cb2e23e02e13fd4702212e2b62302323232e0323233232e232e0b6223232232e002323232e0323233fd47132e23e0fd472fd473b8b8133232f10d7b8b83e,0x232323b81223322323139c53e002e1660bc2e0bc6002e402e002e012323232e3c702e0bc2232323232202332bbbbd13e0232f593e02323323223322332f1c33,0xf363e012329c53232236fd468b03232c6fd46cfd46e3232fd47232fd474212233223239c53223322332f067b0d27fd46ffd473d70d7d72d72d70e2fd475fd476,0x606020e2ca0ca0b8d7b80e2fd477fd47802207fd479fd47a72c5ca20660ca0e1220cafd47bca7c50c5ca0e4ca0e3cafd47c200202202e00e52c7020202c72c72,0xc72c70202020202020e5fd47dfd47efd47ffd480f590e0f59f592f592f590e26060e2707fd481fd482cafd479cafd4830e0202002f36720062670fd48470cafd,0x4857ca0220e0f360e0f3670e47007fd48600c5b92c5cafd4872ca2ca9ca36ca23cafd4886caca0fd4890cafd477cacafd47dfd4817cae022caca7ca7cacac6b6,0xc6c66b6c6c62c62c6c6b6e03636c6fd47e0fd4790fd48ac6c6ca7ca7e0c6e0fd48bfd48c2c62c62caca2c5ca236630fd48dca0cae022cacab6c5b9c5ca9cae1f,0xd47ffd482fd486cae272d27236630fd48e707b6722d2cacad27b77d27d27e0fd478fd47cd2fd480ca7ca77d23262e1120330262e06223db3722fd2e32e01b4b4,0x12e133123fd469c611c613e0232113e06361fd48f0b00fd136112121e121211322336630b07021121221e077b71331133fd49111fd4921e2313011001fd13711,0xfd1381fd49133b8b82231e3b81b831010f491f3402b422131223013f341100221fd48f1fd492332e0112311fd49471fd1360b7b3b32362e3f412232e13320330,0x2e0626223b0373223223323fd46ac5b7b7331212c5c53636c5fd495b0fd4960c50fd136c5c51212c5fd081c52fd081233771271712b7b737373636c57fd498c5,0xfd13907c5fd49afd49b71212c57722c5337c531e03e013313b72233223b03e073b03e3b0b0c500232fc41321e1330330022023d7fc43fd49833b8b8322d73b7,0xd733d7113b8d7b8331e0330031fd13b3c52213e11c531e03e00e03f49f34113223033f343300223fd4953fd49a2e133221221c73e0fd13cb0fd49b3c53c533c5,0x37f18fd4967233f4dc5c53232b032fd4a223232fd13ec5723b03262e13203301731262e062e1f472e233223223223e0fd4a47b0331fd4a57c62fd46bc63e0232,0xb7b7c6b03636c6c60fd13f0fd4a7c6fd4a833c6c677c622c62112c6c6213fd4a972e032b723e2223e3fd4a53fd4a92e033273233fd4aa7fd13f0133fd13f3fd4,0xabdc32d7fd4adfd4ae71fd4af13fd4b0713f8dfd4b23030f493f3402e13e0223033f3433001fd4a83122332e0c73233fd4b3fd4b4d3fd140373e1003b53f0ff0,0xf3fd1413e0bd223f593e07fd4aefd4b602e00722373fd4b773e10330b3b33f36fd1423e0b73733d3c5b07f5b2b0c6fd468fd4a411fd4aac6fd08ec5c5fd46cc6,0xb7b722c6e0fd4b3fd4aefd4bac6c677fd4bbc6e0d312e017227fd4bc77c67d27717717d2fd14477b7b7d27fd4adfd4b2d2fd4b42362e3f4e2e0322323203301f,0xd4be31262e262e0323e0fd4bffd4c0fd46dd23e0232b7b73e0636d2d2fd4c1b00fd13f0b0d2fd4c333d2d2b0b0d222d21221fd13f0fd4c113fd13f3fd4c4b73d,0x7fd4c5b0fd4c6330e03f49f343e0223033f3433001fd4c3312e33322c73322c733fd4c7fd4c83e103303b53b0fd1450220233b033d3322b03b03e0b0e0fd146b,0x73b03fd1473e100b3b33bdbd22b03fd4cafd4c633f3633f8e3f3633b0c6b0fd4bf1b0b01b0c6f2b12212fd46ec6c6b0f24f24b022c6e1fd4c7b0fd4ccc6c6d2b,0xb0c6c5c577b0fd4c011b0d2bd7272b0fd4c6b0c6fd46fd2d2b0f33f33d2d2fd4c5b0d2fd4c81030f3923233030f310fd4cdfd4ce2]) c l6 n6
 have l7_4:=lSF2 rd7_4 1586 rx6 (dH rP 1492 80 [0x1003f883003f50122662033062e032f023c5372212e132122312300b8b8323230e16060e01010b81b80200602203b037b6b6663e02321e13e06361fd4cf0b00f,0xd4d0112161e121211322336630b07061121221e077b71331133fd4d111fd4d21e2300b8b83010e41fd4d1660e010b81b80260e1221232002210e2221fd4cf1fd,0x4d22012001fd4d371b3b33226620330226232d83b0372e03b4b422332330f5100323290e16060e03db0e162002203db373223e003303b6322fa73733fa13e0b7,0x3773e2dbdb993232b0db331616b0fd4d4b0fd4d50db0fd4d6dbdb1612b02db23e0223e0033037332e03b0f5b3db33663b633fd4707fa277327237fd4d7299167,0x1716f8f73737fd4d8db0fd4d907f8ffd4dafd4db71216db7722f8f3e01e03e013313b02e13b03e073b73e3b0b0db00602f3c132113310030e06202003fd4d830,0xf3200b8b8303660e13010b8fd0c2b80e03310e23db661030fa30090e130e3322310e2223fd4d43fd4da262230f89002212200300b0fd4db3db3dbf6c33db37fd,0x4d5723f5e3dbdb3632f8ab032fd4dc23236db723fa4b032266203301f373132bd62e332232e13e0fd4ddfd4de332e037223b7b033b0223e1b0730f7400bbbb32,0x3230e16060e030bbf2fbb0071fd4df3102202006fd2feb03317fd4e02b66fd471b6f42b6b63e0232663e0636f09b6b6b00fd4df0fd4e1f09fd4e233f09f0977f,0xd4e3f09fd4e42f0922f092116b6b62f52137f4a133fd4df3fd4e532f5dfd4e6fd4e771fd4e813fd4e97f4b13fd4ea260e122323230f53002230e21fd4e2312e0,0x3200fd4ebfd4ecf5f0373e00f8b003030e03b50e3660e07fd4e7fd4ed02260066370fd4ee73e00fd3060030300300b3b30e3f75dbb07fd4ef2fd468fd4ddfd4,0x72b6f54b6b666b0b611dadadbdbdab666dafd4ebfd4e7fd4f0dada77fd4f1dab6b6f76122617667fd4f277b67fd4defd4737f6077b7b77717717f44f447fd4e6,0xfd4eaf44fd4ec32266203301f373132d62262e3323223223e0fd4f3700323230e16060e030070173102200620773232b7b73e0636b07fd4f4b0070b0b0fd4f53,0x377b02271621fd4f4137373b0fd4f6b070e1322330e21fd4f5312e06220022033220e0fd4f7fd4f83e0003003b50e06202003003003660e17b0b0003e00e0b3b,0x3006670fd4f970030030e1b0fd4f3b0b617711b0b016212b6b666b6b0b0b6b066b6b0fd4f7b0fd4fab0b077b0b077b07e011b077676b077b677f06f067b0b07f,0xd4f6b0b0fd4f81b8102b7d73d73b7d7fd475006303fd14a32320030fd47630302006200602203b0370e030030e0db06f9330fa6fd30cfd477c5c51131fd4fbb7,0x1e031fd4fc11001e3c0e01c41e0c2fd4fdb0b0fd4fe10fd4ff1c2fd500b00a07fd5010b000a701e07b03e10b0b000b0b000c2c211fc9fd478fd080fd080b7c2f,0xd4adfd4c5c2c2fd4e6fd4f611c21c21bffd502b0fd503b0c2c2f0410fd502b0fd5047e03232b7b73636f0470101f04c0c071010fd5007722f0477fd13fd7fd50,0x50b0fd4fffd4fdbffd504b07fd5060f4cfd479b7afd4aeb03b0f0e232b02aafd4e7b03b0fd14c636b02ae0b0aab5b0b5b0e0ae0b0f5b2a2a2b0b0017b0fd503b,0xfd5073223366301101b00e0b01fd08122b0b0af94fd47ab7b7b0e0c4b0c4b0e4aaccfd4fe7fd507]) c l6 n6
 have l7_5:=lSF2 rd7_5 1586 rx6 (dH rP 1868 7 [0x322336637b07a722cc7e1b7b77fd4c6cc7e0ccbfb3b37cc323230fca0090102006062002203db370010e1300f61fd47bf291fd4b0b0323211fd4e9b036361ae0,0xa0a1e2b0010101b01e0b0f5b2121211773232b717b0363611770b0071bfb0701101221e4b013e1001e2c2b01fbdfd47cf3d1fd4b2b011fd4eab01bf11c591e0,0xf490f95fd47dc5c5121c731fd5082121031fd50920c001c01c0c01e0bf1fd50a11a611f49fd50bf340f490a0f62fd47ec6afd4b3fd4c73232fd4ebfd4f73232,0xa0a0afd50cfd50d1fd50a1fd50ebffd50e1e000f49122312230c4101e0ac5911f78fd47fc5c5c4c41e0fd098f4900f49322332230bfbf0fd50ea11d2b711f79,0xfd480d2d2fd4b4fd4c8fd4ecfd4f8bfbf1fd50e1fd098d33023b03faa006303323230fab00303020061fd50f31022020060030e130e3277b7b77b0b07e1b07b0,0xf96fd4813b53b5fd510d1b53b53b5fd511b5b500c0b5b5c0b37b5e2b0b5b0b5b53e10b5b50b5e10b5b500facfd482f6db5e1c4b3b0b5e2b0322336630b070b,0xab022b01b00e0b51f63fd483b7b7fd4b6b0e0fd4edb0bfb0b0bfb5b0b5b0e0237b703e02320030fd48430302006173102200620e130030e07717fd51200b3fa,0xdfd4853232b7afd4b7fd4ca3636aafd4eefd4f9aa0a0ae077aab37b37fd513afd5142a22aa001b310ae0170b3b37b50b30b307b3e077b3b33b3fd515b7b3e03b,0x3fd516b3b30b30b3c0b3b3c0b3e1c47fd5170b3ab0b3b3ab33b3300b3e1b0b5b3b3f7afd486b7b3e1c4b3b31136630330122131bd32273e51e1313c537113113,0xe0113f433e0fd5183e11e2bd13c5373e11e7373711fd4fb1e5fd5083b0fd51037fd5151eb33f432322311033016211221362733f7b3e1fd488913e11e5373731,0x13e0113fd51933fd51a3e21e737373e11e2bd13c53711fd4fc1e5fd5093b0fd51137fd5161ebf7cfd489c5c53232f2d136361e7c077101012217007e011b71e2,0x771fd50ab07b0fd51b1e071b0fd14d11b01e0b7c612b0c63f5bc63e066303302c6323c6fd14e21123e1c6366c633c633f7db616b0b63fd51dfd14f323233f7e3,0x3663303302b636322fd14f211633b633b6b63e0fd50b10fd50cb0afd51efd51fab332233663b0a0a70fd520af342a22a0110f7ffd48aafd150c1afd4bafd4cca,0xfd4cdaafd4f0fd4fafd4ffae2fd50db0ae0b3fd51bb3fd51eaa7b01e1277b7b77b0b07e0b0fd50eb0fd51e7b0e011f80fd48bb66fd4bbb0f5bc6fd081c6fd4f1,0xb0fd51d6b06b0fd50bab0afd51fb0b01b01b0e11e0211fd474f6466c6fd48cac6fd151a1c6fd4a21f5bc62fd08166f5bc6fd081c6a6fd4ce616fd4dc6fd5216b,0x6fd4ef6b061fd501a1ab0fd522afd523f34ab0afd5171b01b01b01b0e01e136630330122131fd5242c532331131c531e03e011323233f653391e00330162112,0x212db361e1db313e011faefd48dc5c53232b7136361e7c4b0b0100112210ab001e0fd14d3e066303302d2323d2bd122133d233d2373d23e22323e0f063303302,0x736322716217337373e1f66fd48e3232f2af2afd4bcb03636b0b0fd4f2b077b0e0bf770ab00b022f341001b5b5b0b0553535fd525c0b73535fd526c050011c05,0xe1c05e04453e10e044005bf5e1bfb75b7bf5e0c2154545bf413e1001e1c21414411c34114411443434fd527b0d13434fd528b0400c04b5b34e0b04e336633663,0x4704a5224140e04144b0b754b04e054e254553636aa5b73636aa55aa0a0a77aa5757a22aa006510aa5a3e10077d45b5b35e1c4b7c45d4539393e0f583399135,0xfd5253311311f58334fd527337893393b23e1b2e13636c0f2db2c036b263fd1526c0b261611010c022c070073e013133193393b239393f5799135fd526331131,0x1f57334fd52833783e1b2b20c3d4366336636aa60a70a22a0110c1c1aac1c1aac1c1aad4c3d4c3aa44363fd5293e0b633ce3366533fd15343e3fd15304afd529,0xc1c3d44afd1546c16ac1e0aac1c1ac15ae04ae0c1c1aad4c3d4c3aa363655c4b7366361161001c42250a40c45b25e0363644b0f2a84366364760a40b02241001,184869508]) c l6 n6
 have l7_6:=lSF2 rd7_6 1586 rx6 (dH rP 919 44 [0x202e000202020232323232022022022026020202020e02260ea10e1fd52afd52bfd52cfd52db70fd3290036360e0560606002020e25502207447fd32a2fd52e1,0x2fd52ffd52a0fd5300151fd32b6fd52b0fd531040fd532fd53320510faf1fd52c0470fd32d1fd52d5136630660e522014310eb44b70fb00036360e06060e9770,0x2207613fd0b1b4b400220b4b4100b20e010b20fd0f6040e02e06220b2fd5340e122fd535b211030fd52af3923231fd52b3030f310fd536fd535fd537210031fd,0x52cf88b230032fd5381fd52df5000f97330e0fd3303636f673636c1fd155210030f81fd09f43030f98c10e0c1f82d400f6800f69330e0f8330030fb13030fb2c,0x10e0f84b4e10b410b2016b4b46b460b8b80fd156040b4b4fb3b4b40b4fd15666b4b40fd534b4b43030f99fb4fd535fd53a3010f9a2fd33ffd53bfcb393933fb5,0x3e0fd53c33991531311fd52e343739933b23e1b2b2310030133fb53309903b23993991531311fd52f34373f173e1b2b21636fd3423630013636fccfd344303fd,0x345c1363663f85a6440fd347c3d46c1646c1c1aa55fd154fd53144c166fd154c1c1fb6c1c1fd4cdc1e0fd536c1e0fd53afd53bd4c3d4c3fd53dfd53efd349fd5,0x3d2fcdfd53e30301fd533f9bfd4cefd5371636f86363010fd34d3636f9c363030fd34ffd538fd53f0fce3030fd351fd1330e0466060fd1570e04fd1580fd3520,0xe1fd157660e0153030f9d66119969113e151e161e30099691e0311001151e200363600b8b802020e01010b81b802006002230cf3b03810303314170036360e06,0x6002b41b42b800b8b80b4002303437fd5400354351483e10e130e834340030e030e0b333b30e1b30b35b370e9b30e2130e110010e210150e01b8b81fd54171f,0xd1590b3b3122112e06101e0cf02621e42fd5422e0d80232121232320202122122323201fd5430110b0051e13110e110e110510e3fd5430e01b8b8509b29e0b23,0x9391e7393939391e7393911fd5441e434fd5453781eb]) c l6 n6
 have l7_7:=lSF2 rd7_7 1586 rx6 (dH rP 1423 23 [0x9b299b2939391e7393939391e7393911f901e434f903781ed31fd544331e03fc500151e051e333553e1fd5453e0b533fc6003b53b5343b533b37b5b5057055b3,0xb3fd548b6113e063611663e02321fd5490b00fd54a1e12161e121211040fd54bf03040fd4cffd54936633663440a70f0322f0c0110c1c1fd4d0c133fd54ac133,0x44b3b3fd54cba55331e133115fd54c1e141e022b35b33b3300b3e143b3b333b3e3443636b0f2a3e0636b04337e10a40b02241001b5b5843636441136630f0c40,0xb4112711221e0fd54d171366332230b08061121221e0fd54ef1911337133fd54f11fd5501e33e10e15fd54d1155fd4d1b733fd54f5331e15e0fd5511e053e100,0x1e14411331133110470517040fd4d2fd550113e11171481122441e1fd55112e7b62e232f0a0e12e332fd5423fd5483fd54e202e032e0320020b92130e310e410,0xfd5431fd54fb8b8220e010b81b80fd5520e21cf026221012320e0220e2221fd5491fd5502e1001fd5538105b3b331530f0d005fd5521b8151fd55405fd555fd5,0x513e10e130e834340030e030e0b333b30e1b30e4b35b370e3b30e3fd5561b30036360e0606002020b8b8600602203437130e110e415660e1b8b80036360e0606,0x30e3600602203617330e130e437660e13663366304706a465224140e03144b0fd07333b043354b5b5543e0b033ce3e1003b043343e043e06360e2660e260e26,0x22014310e33e10e130e83434660e1553636fd4d3f1c3e063655fd55353304c106a76fd5572255006b3105fd556b3b35fd558151551b3e0fd55880a7005ab3b3,0x5e01136361e13636050fd5596161621226123636441136630540611612211221e051fd54001515fd5545115441e045114114166115430f510036360e02020e03,0xb20e1620e02e090b23b23b290033993fd3543e00fd3550036360e0606002020e122090343790fd356fd55a0393931e03e011352e1343e073b73e144553310030,0xe02202303530f6a0e130e1301b8b850e03310e0903c31030f6b0e43fd15f048343fd55bf9e32fd55cb42b4f020b43b41b49b49b49b43b43b402021223221223b,0x4632320b2fd55d01b20b2fd55e09b2040fd55f11922b4141494944f021e077114b0b4b4b0b0fd56044fd561464e13377fd1600fcf00330e0100fd5620e0fd55d,0xe0fd5600b20e11b8b8003055b4b4fd35bb4e06b460b4e1fd1616b46b46b40fd55eb4b4b20090e0fd563202002207447b4fd5649fd56579fd35c0fd55ffd561f,0xd56307d4bd4fd35d443636fa7bd34636463fa7fd56634e0fd56740f0c04b4424e0339227e03663e02e03303303b6332e03fa7fd5663b233fa13e0fa73743e244,0x3e10330033003fd5673533f9f3e0b735355334fd03c3343e100349943e0f873e0f3d34433004fb733fd568f08b0b03636991212b0fd569b0fd56a0b20fd56b99,0xb2b21612b02f1b233450905]) c l6 n6
 have l7_8:=lSF2 rd7_8 1586 rx6 (dH rP 1510 90 [0x5090fd4d4fd5693344553355fd4d5b733fd56a53b300b3b35d436633663991001522f0c043055fd4d6b7fd56b53399fd093fd093443663e02e033033038332e0,0x3b0f133b23e0b6663344300f03fd1630339b29e0b23939e23fd4d7939bd39393939e23fd56c939b2393995fd56d39b23fd09a3fd56e34fd56f378959594b297b,0x27447f19fd570fa2f19f1936b223b2fd56c6f8ff1912b21b2129944fd571b20fd5720b2f8ffd573fd5748121699b2e022f8f33b75fb8553535fd56dfd4d8b715,0x35fc555fd571535350099fd094fd094fd5755e1fd5763355f2db2fb9b2b23636fd4d9f2d3636fd572b23399771010f0c22f037003fba231590fd577094790f03,0xfd3642fd56efd4da1fd5732fd578d14fd365443434fd56ffd4dbd13434fc6fd574433fd57540077b5b54e0fd57933fd57a3fd4d76fd062663fd57b116b2610f,0xcf0301221993227fd062b2fd366b2b2f8ffd062f8fb2b28fd576b2f8ffd578fd579899b2b2772e1cb2f0a2e2320e12e432fd55c3fd5683fd5702e3b6020232e,0xcb2e132320020db2e2442292e4fd57c220012e16320b2006020b2f3c13211b20fd57d2330010030e062020030fd55d3fd57130f320e1b8b83220e13010b8fd0,0xc2b80fd57e0e0330010e290b23b222101030fa30e430e490b232230220e2223fd5693fd57326221030f89002e10e14b0fd5743b23b2f6c33b23b200fd55ffd56,0xa823f5e3114b2b23632f8a4324fd57f23236114b2b22324fa44422711715b07733b0b05b0b05115533464433fc513e35350033633fd5603e053b734b03e05531,0xe03e3b00e134399443443b03313e0fc63e6b53b063003439943b03e04e0338b330033b333b33599003fd56143553b73341e04451441451641166544694b0b754,0x4fd580454471e0799451771457967e0544544b0b75454020b450fd367b736fd57db400133033fd562353e0b700355335fd16430fd5753b2fa030e05fd369b730,0xfd57eb2b8fd0c2b2330fd58105fd5822fd36a3e20e8343430fd36b0e130e33003e1b30e435370e130fd36c0e1b30e130e193d403fd36d339fd36e03e010e1660,0x6003530fd36f0e13660e1300b8b80e11330e3373010e2630e33e00e16606003730fd3700e13660e130044fd3713393904fd3723e20e36006060e1343430fd373,0xe13660e1300331313133003fd5643e073e0b713313563e1939fd3743651d4d43d4fd3753030a5d4d40fd376fd5805323b451fd377fd4dc36fd57f31e03e0133,0x13563223b0373b73e155fd55a03939fd37850fd1573939fd37936fd581515411454664654e0b74fd37a44fd0c1b74664fd0c14e0542e062e1b4b432f0a030fd5,0x830e122323fd584372023223200202262320e122323fd585372e3020232cb2e232320020db2e162e332030fd5860e13fd5873b932e002023232e2323220e0fd5,0x882fd5897226232f230e13fd58a3b932e7023223220e0fd58bfd58c2e5b62e03fd0b32e132202023232e032232e00e13fd58d3b92e132fd58e2e00e0fd58f2fd,0x590fd5912e632fd0b30e13fd5923b92e132fd5932e3b62e00232232e20e0fd5942fd595fd596b4b422c7262e202e0db622db2fd58820202b962db622b92db2fd,0x58f2fd59420dbfd5970e122fd598db9ca2393232323276c66fd589fd58b3232b6fd590fd5953232fd598fd5992]) c l6 n6
 have l7_9:=lSF2 rd7_9 1586 rx6 (dH rP 1703 117 [0x322332239ca9dbdb322332232fd59ab7d2f067fd58c7fd591fd596b8b8fd37bb8ecfd165b8e21b8e01b4b8e100b8b8fd59bfd59cfd59db8e0fd59efd59fbbbbf,0xd37cbbeefd15fbbe07bbe088bbbbfd5a0fd5a1fd59efd5a2bbe100266226620e12e2b4343722fd37d2e300fd37efd166923123fd5a30fd59bfd5a01232fd37ff,0xd16761fd59e0543232fd5a401223fd380fd16891fd5a1fd5a503223fd381fd169b71fd59c74b4b8fd583b4e4fd382b4e1fd16ab8b4b8b43b83b8b4b81b8b4b43,0xb83b83b43b41b41b4e0b8b4e03b43b4b83b4b8fd584fd065fd383fd16b33623243e063622112272e8003242e05522b62672e0fd585b7fd384fd16c3312124331,0x6162ef1062e912e80e12e10e12e11e12ef2112e80e12e10e12e31e12efc10e11e12e10e12e5bbbbfd586bbe1fa5bbbbfd385bbe1fd16dbbe13bb3bb3bb3bbe03,0xbb3bb3bb3bb3bb3bbe383bb3bbbb3fd5a6bbfd587b7fd386fd16e3362323e06365fd5a762fd588fd387fd028b0fd5a6061fd5a7122fd5a9fd5aafd589fd029fd,0x388fd0294b04225fd5aab75fd389553e0636f09b73e0636f095e0050fd16f33f09577622426121fd5ab13fd5ac7fd38afd16f013c33e00fd38b0e130030e03b5,0x30e375e0b7b75fd38cfd029fd029dab75e1114455da55fd5adda5772ef1062e9fd57c2e5ba2e10e12e10e12e174472e266226620e12e2b414312e700224422fd,0x58ab7fd38dfd1703e02323e06364e025da152fd58bfd025fd38efd02522447f44722fd58cf33fd38ffd0b242ef1062ef400e12e10e12e175572e3fd3902e0626,0x2e46262e250e32e177b42e076132230f7400363600bbbb02020e030bbf2fbb0081fd5b031002230cf200640fd2fe44331448fd5b12b66b6fd58df42b6b63e063,0x6f09b63e023266440fd5b00fd5b2f09fd5b3334f09fd5b44f0988fd5b5f09fd5b62f0922f092116b642b62f521131448262233443e02323232e0033034342233,0x44322332e0630fd5b7fd5b84cf0414e0122442fd58e2e0d6023232323232020232323223220fd5b90404fd5ba08fd5bb44fd5bc44fd5bdf4a032133fd5b03fd5,0xbefd5b9f5dfd5bffd5c0fd5c12fd5c281fd5c31342fd5c48f4b01344fd5c5260e13cf0224030f530032320202e20e11fd5b3312200fd5c6fd5c7f5f0340830f8,0xb00330e23bbbb0022003b50030fd5ba0e2840fd5c2fd5c802230226080fd5c9830fd30600330e230e0300b3b30030fd5bb00fd5ca0fd58ff02f02b44b4df2422,0x62e104fd0f6014e11e044fd5b44411b4b4fd5cb4fd5cc44fd5bf44fd5ca224e1fd5cd44f75144b248f132b6fd590f54b6e1dab6da4b04662211da44dafd5bcb2,0xb2dafd5c6fd5c2fd5ce4dafd5cd4da88fd5cfdab6b6f7614e022412261fd5d088b644f19fd591f60f19f198f19f44f4484b04771881844f44fd5bdfd5c0fd5c5,0xf44fd5c7440036360e02020e030080183100223080620fd5d10fd592f053636b0b0323277fd5d2b0080b0b0fd5d33344884b0fd5d42422816212fd5932e0f450,0x23232323232323202023232322326322322050b008fd5d507808fd5d607871551775fd5d757877220fd5d21383853b0fd5d8fd5d9fd5da2b080e130832230220,0xe21fd5d3312e062240e02e100fd5dbfd5dc33003003003b50030fd5d6062020e1bbbb03003220e1840b0b000330030e0b3b3003082280fd5dd80e230e1fd5de0,0x4b4b4f02422df0fd5d140174471e0441b4b4fd594f0224b6462442e0fd5df4fd5e044fd5d844fd5de224e1fd5e144b6b6b055da18811b055b0fd5d716212fd59,0x5b6b0b65566b022b0b0fd5dbb0fd5e34b0fd5e14b088b0b0b2b2b08b077811b077887272b088b644fd596f05b0b05577fd5d9b0b0fd5dc44fd1721b8002303fd,0x14a36360030fd172003023b4b40b82b40023034370e030030e0b70e065fd165303fd14afd5e4fd5e5036360030c80e12e03020062006002230fd5e63b038b800,0xb8030030e0b200b2060fd5e7f9330fa6fd5e8fd5e90e0fd1730fd39100d70fd17300b8b805220e110b20fd5e40fd5e80fd5bf0fd5d80b20010044]) c l6 n6
 have l7_10:=lSF2 rd7_10 1586 rx6 (dH rP 2027 105 [0xfd30cb7fd392fd1743fd59bc01313513e10fd5eafc9b7fd393fd175fd59cbf5fd1035fd5c0fd5d9c2b7fd394fd176fd59d5005fd552fd57e0fd5e50fd5e90b20,0x200fd0380f0df0d0fd39500f0d0fd17600b800b8056065650e210fd57d0fd5eb60fd5ec606fd5c10fd5da0b4f11b4b80b42f4cb7fd396fd17836fd59ea543232,0x4fd5c2b036364f132322336630f94b7fd397fd179fd59fc444363630fd3980e110200202209034370010e130010363630fca0e32e01020060620e02e090b23b2,0x3b20010e130010f61f29fd399fd17afd5ac432324fd5c4b0363640f1323e14fbdf3dfd39afd17bc344fd5c5b099f95fd39bfd17c2323123266cf0f62fd39cfd1,0x7dfd5c6fd5db32320fd5ed122399f78fd39dfd17e04322377f79fd39efd17ffd5c7fd5dcfd39f8bb002303363630fd3a00e13023080bb215313020020030e130,0x40faa0fd15f303400630fab0036360e0202032bb00bb30e1320061fd5ee31002230fd5ef20060040f96d1fd3a1fd1803fd5a0c03e143e10facf6dfd3a2fd181,0xfd5a1c44432233663240f63b7fd3a3fd182fd5a2bf544fd5c8b036360030fd183003020021531300220e130030e036360030bd0e12e030200618310022308062,0xe130030e0fd5f00fadb7fd3a4fd18432325fd18536365fd5c9fd5ddfd5f1fd5f220fd0f6b4b4fd5f0fd5f11fd3a5fd18600fd5cafd5defd5f3d4b33b33f7ab7,0xfd3a6fd1875d40b4e0fd3a7b4e1fd0e6b4e10b40b80b822b40b1b4e10fd534b4e01b4b2b4fd5f46b4fd5f56b46fd5cbb4fd5dfb40b20101040fd5f322b4fd597,0xb4e4fd3a8b4e4fd0e6b4ea1b4b4b8b2b8fd5f6b8cfb8fd5a9b84b8b41b4e0b2b4e0fd5f7b4e0fd5f8b4e0fd5ccb4e0fd5e0b4b41b2b801414fd5f944fd5fafd5,0x98f55f554fd3a944c64fd0e7f5541144fd5aa422a4fd535a144144fd5cd4e0fd5e14e5fd5fb11441133f439393bd33fd3aa3e1fd5fc1e13e11e19134373e11e4,0x91b23b23b23113e01e133f4363663110330122191322733fd3ab3e1fd188113e11e53b23b23113e01e133fd3aa636231e122121103301621e02291b2362b233f,0x7b9393bd113e11e19134373113e01e1f7cf2dfd3acfd189fd5a3c032323636b21fd3adfd18aa512b0636e3fd3ae663636033ce3300b4532342112366336636fd,0x5fd1156fd3afb02b0f7d14434b6164fd5fefd14f33f7e3e06363b632323323353664303302b63633223fd14ffd5ff2116334432233663cf2f7fc1fd3b0fd18ba,0xfd154fd5adbaafd536c1fd5cefd5e3fd5edfd5fbf80fd3b1fd18c64e06fd5cfb0fd5fe6b06426fd599f646e1fd3b26e1fd18c16aa556e04644a6fd537616fd57,0xf6f1366b06e0f136b06fd600cfb42363633fd3b3331e1033012219124321e153e01e133f653e06361e021211211914303301621e02291b22b23613e01e1faeb7,0xfd3b4fd18dfd5a4c43232363651b236363e0b0330330b44323712214334343e06363e0b0332e03303302836332238816215337373e144f66f2afd3b5fd18efd5,0xa5bf32328436364fd5d0b024fd59afd0fcfd18f4fd3b644d24fd0fc11646764477bf4fd5384464464614414e1fd6014fd5ea4b42443232fd190033fd19133002,0x232fd6033fd6043fd6052e132e0f02232e032e0323323b923232fd0af03302232fd6073fd6083fd6092232e2d823232e0cb2e0323323fd60a23232fd0b0033fd,0x19133003fd60c3b932fd60d2e3f45223223232232e23e0fd60e2fd60ffd6103232fd0b303303fd6123b932fd6132e2322d632e13232232e23e0fd6142fd615fd,0x6162ef300200fd6170e02e302fd61800fd6190e02e1fd61a2e7fd61b2e2fd61c2e1fd61dfd61efd61ffd6202e1bc22bc202e0bc00bcfc10e1bcfc10bc0e022bc,0x2232322f5c032320e220bce00e2fd6212200fd622fd623fd624fd6250202e8f0232f0a030fd6260e12232fd5423fd6273fd628202e032e0320020b92ef300e12,0xe202e20e22f0a22fd6292e3b9fd62ab9fd62b2e0be2e3fd62c2e9320e12232fd55c3fd62d3fd62e2e3d8020232e432320020fd62f2cb2e1303fd630cbfc102e0,0xf0afd631f0acbfd632fd633cbfd634fd6350232322cb2e0d8f0a32320fd636fd6370b9fd63802f0a20fd6390fd63a0fd63bb9fd63c22f0ab9b9fd63db9fd63ef,0xa2f0a2e6f452232030fd63f0e13fd6403b932fd58e2202023232e232e10e0fd6412fd642fd643322322023232322f45f4532232203fd644fd645fd6463fc10f,0xd6473fd648fd6493fd632fd64af23fd64bf232e00fd64c0fd64d02f2320fd64e0fd64ffd65007fd651f23fd65222f23f237fd653fd654fd6557fd65672f1b2e2,0x32fd0b30e13fd6573b932fd5932e3d62e00232232e20e0fd6582fd659fd65a2e202e2fd65b2e8fd0b32ee0e12e20e22fd65c2e17fd65dfd65e72e3d70b8b83e0,0x232c80c8b80fd6170b80e0fd636fd63702020fd65ffc1200fd64c0e1b90b90b8f2eb80e0fd6600fd66100fd662fd663fd6640fd66520220fd666fd667fd668fd,0x6693223002e0b90fd66ab90e0b90fd66b20220b9fd66cb9fd66dc5033f160f160e2b9fd63800fd64d00b90e1b90fd66e00b9fd66f]) c l6 n6
 have l7_11:=lSF2 rd7_11 1586 rx6 (dH rP 1904 7 [0x2e100bc2e0bc202e00fd66b0e52c70022022323232320220fd6180bc220200fd63920fd64e2020e6fd670fd671fd672fd673f590bbbbc90c93e0232bb0fd619,0xbb0fd63a0e0fd64ffd6500e0fd674fd675202020e2fd6760fd676fd6770fd678fd679b9fd667b9fd67a0e020200322370fc120220fd6760b9fd67bfd669b902,0x20e0f190f270f27330e0fd63b0e07fd6510e2fd67600fd67c0fd67dfd67e002fd024fd02402fd0b12b922fd60a22b922fd60a22fd60e2fd614202fd61c0fd621,0x2b922fd67fbefd62ffd63c22b922fd629fd62ffd63c22fd641fd6522fd6582fd65c0fd680fd681fd682fd6830fd684b9fd66b0fd660fd6610b9fd66e0fd6770f,0xd67c2e0b9fd685b9fd686b9fd687fd688b9fd689fd68ac5ca32b923b9fd68b2f17b9f17fd61dfd62232b923b9fd68c2b9b97b9770fd68d0b9fd662b9b9fd670f,0xd678fd67db9e022b9b9f1db9e0fd68eb9b9fd025fd025b6e0fd60ffd6153232fd61efd623fd62afd63db6b6fd642fd653fd654fd659fd65d3fd68ffd690232fd,0x6912f01fd6710fd6670fd692fd687f01fd688f01f01b9fd68eb9fd693f1dfd693f01e0fd694fd6952f1b2f012b9b932233b92e0b93fd6960fd697b90b9e022b9,0xb9f01c5caf08b9f08fd61ffd624b9b9dbb9fd655fd65eb9fd672fd679fd67eb9b9fd689b9e2fd0b9322373fd632272230fd698fd6690fd693f01f1df1d2e0fd6,0x99f1dfd69ab9b9d2d2f05f1df05fd610fd616fd620fd625fd62bfd63e77fd6437fd656fd65a7fd663fd66ff1dfd673fd68af1db9fd693b9fd0b9f1df1db8b8fd,0x617b8ecfd69bb8e21b8e011b8e11b8b800fd69cb8fd69db8b8fd69efd69ffd6a0b8fd6a1b8b8fd6a2fd6a32e602e20e62e0fd6182ef41fd6a4fd6a5fd6a6fd6a,0x7bbbbfd619bbeefd6a8bbe28bbe0fd6a9f2fbbbbfd6aabbfd6abfd6acfd6a2fd6adbbe1002662e20e12e432b23b03822fd61a2e50020fd6ae2e0fd61b2e06262,0xe7003f2f0e02008001fd6af312e232d622fd6b02fd6b182662e20e11b0312e23282e80e042b0b022fd61c2e3fd194b42b42f02202e5020fd6b2fd6b30e0fd69c,0xfd69d00fd6aa012e0fd6b42b4612e0fd6ae2e0fd6b0242e0fd6b5fd6b6fd61dfd195c52323fd6b70fd69efd6a4fd6ab123219fd61efd196b6fd6a5fd6a2016fd,0x6b1b03232fd6b5fd6b82fd6b901223fd61ffd197c5fd6a6fd6ac19fd6b6fd6ba032232fd6bbfd620fd198d2fd69ffd6a7178b0fd0b1b4b40e02210e0f220e010,0xe0f220e0fd0f6040fd1990fd6210e02202e10fd6bccf0e122fd6bdfd6be1030fd52afd6222323fd52b3030fd6230fd6bffd6bdfd6c021003fd52cfd624fd6be3,0x32fd6c1fd52dfd6250e0b43b436360e0b80b80202b4b401010100b81b800cf0b00fd6c22002002e030cf3b03810b8fd626b4b8b4fd16a3b43b41b41b4b81b4,0xb8b413b43b43b83b81b81b8b4e03b83b8110b81b81b81cf3b03fd6c311b8b81e4b81b8fd627fd16b113e063611413e02321fd6c40b00fd6c51e12121e1212113,0x66332230b08021121221e0fd628f1911337133fd6c611fd6c71e430e110010e210fd5431fd6c6b8b8220e010b81b80fd6c80e31cf02b4221012320010010cf0e,0x1221fd6c41fd6c72e0012001fd6c981fd6c205b3b32ef510e12e20e22fd6ca2e1b9fd6cbb9fd6cc2e311b0252e70e03242e0b0b022d62282e2fd6292e5fd6cab,0x42b42f0212e112e4401fd6cd0e42202212f07121fd6ce1fd6cffd6d0242ef6100fd6d10e02e20e22f0721fd6d21fd6d32e1fd6d42fd62afd6cbb6b0fd6d52fd6,0xce1b61fd6d6b0f09232fd6d822b0322b02fd6d9fd62bfd6ccd2b0fd6cf818b022fd62c2e06262e482e2820e120e01f0913fd6d02fd6d682e4662e20e11b0312e,0xc0e042fd6d422b0b030fd6300e0336360e22020e03fd6da0e2cffd6db00220e02e030b23b038fd6dc03b4b431103302e3343fd6dd33fd631331221122943e212,0x3663e0033f6e33003f093fa7fd5663833fd6323e0fa73783e2f22fa74338fd633321fd62dfd16cb0b03e063644331212b0fd6deb0fd6df0b00fd6e044b0b0121,0x2b0f1bb02f1b233b0fd6dd33fd63423213f19fd62efd635f19f19368238fd6e16f8ff19331281812773838fd6e2fd6e30fd6e408f8ffd6e5fd6e681212fd6e7f,0x8ffd6e88b222f8f338f8f224288fd6e92e4fd6ea2200204212e23231e03e01331352e1343e083b03e344b0b0fd6da00202b2fd63613211fd6eb0fd6ec2331003,0xe0220230fd55d3fd6e230fd6370e1b8b83220e13010b8fd0c2b80fd6ed0e03310e030b23fd6e322101030fd6380e430e430b2322310030cf0e1223fd6de3fd6,0xe52e11030fd639002212200300fd6db04b0fd6e63b03fd6eefd63a33fd6ef38fd55ffd6df823fd63b3f22b4b4fd19c110fd6dcf2202e3f2244fd6e7fd19cfd62,0xffd63cfd19cfd19c12211221144fd6f01fd6f111fd6eb122fd6f214b0fd6e83232fd63db032fd6f2fd6f3232324b08232fd6f4fd63eb0fd0c12ef40b62e912e5,0xe12e20e2212e11e12ea626212e80e612fd6f5221e52e2b082ef5112e50e12e20e2212fd6f62e21e12fd6f72e46262ed0e11e12e242d62e00e2121e12ef910e1,0x1e12e2fd6f80e12e20212ec02e212e3fd6f5fd6f62efc012e20010e41e13bb3bb33fd6443e0f2f330e03fd6f93fd6fa3f2ffd6fbbbbb37bb83bb3e0bbfd6fcf2,268267480]) c l6 n6
 have l7_12:=lSF2 rd7_12 1586 rx6 (dH rP 2071 115 [0x30fd6450e0bb3bb36360e0bb0bb02020e030fd6fe0fd6ff00bbf2fbb00cf0fd6a9081fd70031002e030cf2002fd7010bbfd19dfd63ffd646bbbbfd19dbbfd16d,0x3bb3bb3bb3bbbbf2fbbe0f2f3bb3bb3bb3bb3bb3bbbb883bb3bb3fd7023fd7033bbf2fbbcfcf3fd6a90bbf2ffd704bbbbf2ff2f8fd705fd70688bbf2fbb03f2f,0xe33e20fd6470e1303fd7073fd70830fd7090e330fd70a0fd70b8fd648b0fd6f9fd707331fd70cfd70d8fd70e2da2fd19efd640fd649fd19efd16e3e0636f09f,0x93e023255b0b00fd7000fd70ff09fd71033fd711f09fd712f09f0988fd713f09fd5b62f0922f092112f09fd7142da2fd64afd6fafd708134fd71582e0327233,0xfd714fd716323233fd64b3e1033fd6fb330fd7093fd70c342e143233fd71782e1fd7182280b0842e082fd19f2042e232fd64cfd6fe0133fd7003fd719fd5b932,0xf5dfd71afd71bfd71c2fd71d81fd71e13fd71f2fd7208fd64dfd6ff0134fd721fd7220e23cf02e1fd71f0323230fd64e0030030cf0e11fd710312e203200fd72,0x3fd724fd64ffd6a9040383e00fd6500e130030e03b530fd5ba00bbbb00220e08fd7250fd71dfd72602e00022380fd72783e00fd6510e1300300b3b330fd5bb0e,0x1fd7280fd1a0b4fd1a0b4fd1a0fd641fd652fd1a0fd028440fd6fcfd701fd704fd0f6fd70a0b11fd70efd729fd5b6f22fd7141e0fd70dfd711fd712f22fd7151,0x12e4442fd72afd72bfd72cfd72dfd71ffd71afd721fd725fd72822fd72efd72ffd730fd731fd732fd733fd734fd653fd705a4fd735b0fd7318f132fd1a1e0fd6,0x42fd654fd1a1fd029dadab0b0fd6fdfd70b11fd717dafd5bcfd736fd7375522dafd723fd71dfd738fd730dafd732dada88fd739dafd73adafd655fd706c44fd7,0x3312e018228fd73b88da8e0fd0b4fd0b4fd643fd656fd0b4fd0b4f44fd0b48b08818818f44fd5bd77fd71bfd722f44fd724fd734f442efe0fd6ea2e2fd7182e1,0xe12e20e22fd73c2e1b0e12e7fd73cb42b42f022e042e042242e104fd73d0e22202212b44e012e34422662e20e12e442b21b0312e9002042e1b0b0220e033636,0xe22020e03fd73e0e2cfb001fd73f31002e03080220fd7400fd657fd1703e0636b0b03e023244fd741b00fd73f0b0b0fd742334b0fd7434b0e04b0fd5d424228,0x1221fd73e0fd74113fd73f3fd74453b0fd745fd746fd7472b0fd7480e2308322330030cf0e11fd742312e340e022033220e0fd749fd74a3e0003003b530fd5d6,0x22020e1bbbb03003220e1b040b0b0073b0003e00e0b3b330822b00fd74bfd7480e230e1fd74c04b4b4fd1a24df0fd74040144fd5d4441e044fd743441122fd6,0x58fd02424d64224424224fd74d4fd74e44fd74544fd74c224e1fd74f44b0fd1a3b0da1b0b011b0b0fd5d712212fd659fd025b0e144b022b0b0fd749b0fd7504b,0xfd74f4b0e5fd1a488118e1282b0fd748b0b044fd65afd0b2b0e144fd746b0b0fd74a442ef510e12e20e22fd7512e18fd752fd75382e3fd65b2e06262ecb00e3,0x2022fd7542fd7552288fd7562b22e281132e1b4f02b422fd7512e0020b4fd7572122fd754fd75522112df22fd65c2e840fd758fd7590e122fd75afd75bb6fd75,0x2dafd73afd65db0fd75a8fd75c2fd735c5fd753fd65efd75bfd1721b80025fd69b303fd14afd75dfd5eb036360030fd172003023010b82200230fd5e63b038b8,0xb8030030e0fd75e0fd6da02fd5e7fd65f30fa6fd75fcf0fd660fd1731d7fd1731fd173b4fd0b1b4fd69cb10010fd6eb0fd75e2f222b11f11110101e20e41fd,0x7601fd761fd76244fd763fd173fd66100d7fd1730d7b101d7fd1731fd173d7fd0d2d7fd173d7fd173d700fd69d00b110fd6eb0fd75d02fd75f02fd71a0fd7450,0xb1f110b11e10b10b10e01fd7641fd765fd766fd767fd768fd769fd76afd76bfd662fd1741131fd76c11fd69ec01131fd76d51001e3c0e01c41e0c2fd76e1fd7,0x6fb0b0fd77010fd771fd7601c2fd7721fd773b00a08fd7740b000a800fd77511fd761c21fd77618b03e10b0b000b0b000c2c2fd777c2fd77811fd663fd175c2c,0x2fd1a5fd1a5fd69fbf5c2fd71bfd74611c21c21bffd779c2fd77ab0fd77bb0c2c2fd664fd176fd1a6e0f0dfd0d7f0dfd6a0b1fd6c8fd6ed00fd5eb0cf00101b1,0xf11f111e2b1b10e1fd76efd779002fd77cfd77dfd77efd77ffd1a6fd66500f0dfd1760f0db101f0dfd1a61fd1a6f0dfd1a6f0dfd1a6f0dfd1a6f0d00fd6a100b,0x110fd6ec0fd5eb02cf06fd71c0fd74700b1010b1b1f11f1101e00b10b111b10201fd7721fd776fd780fd781fd782fd783f0410fd766fd77ab0fd77cf04fd7848,0xfd666f193636f04f043232770101f04c0c081010fd762f04fd7738822f0488fd1a7d7fd7850b0fd771fd767fd76fbffd77dafd784b08fd7860fd667fd178aafd,0x1a8b03b0fd191636b02fd6a2a4afd71db03b0f13232b02ae0b04afd768aab5b0b5b0e0ae0b0f132a2a2b0b0018b0fd769fd77bfd77eb0b0fd787366332230110,0x1b00e0b01f1b22b0b0afd668fd179b0b0fd6a3c444b0c4b0c44b0fd76a4b0e3aa0fd788ccfd76bfd770fd77fcc8fd787366332238b08a882e08ccfd78988fd66,0x9f19cccc8f19778fd748ccbffd763ccb3b38cc363630fd66a0e1102002022030b23b0380010e1300101e202061e0b1f110e01e1fd1a9fd66b009fd1a909b101e,0x1fd1a99490e11010fd71f0400101040b11e1fd66cfd17a11fd1aab0363641fd720b032321ae00a0a11fd78a1e2b0010101b01e0b0f132121211fd66df1936361,0x18b03232718b00b0081bfb080110112e041fd78b1ea02021e0b11e002011fd78a1e0fd1abfd66e009fd1ab09b101e1fd1ab9490e11010fd721040011011040b1,0x1e1b013e1001141fd78c1e0c211b01fd66ffd17b11fd1acb041fd722b01bf11b291e00d5011fd670fd17c121c731fd78d2fd6a4c0121031fd78e20c001c01c0c,0x1e0bf1fd78f11a61e1d5fd790cf0d50a0fd671fd17dfd1adfd1ad3232fd6a5afd723fd74932320a0a0afd791fd7921fd78f1fd793bffd79311]) c l6 n6
 have l7_13:=lSF2 rd7_13 1586 rx6 (dH rP 2396 46 [0x100d5122312230c4101e0ab291e1fd672fd17efd6a6c4e01e0fd0dcd540e04d5cf322332230bfbf0fd793a11871e1fd673fd17ffd1aefd1aefd6a7bffd724fd7,0x4abfbf1fd7931fd0dcfd674fd6a9bb4002fd6a8303363630fd6750e130230f2f0bb21fd7943130fd5ef2002bb00bb30e1300fd7950bbbb0e12fd676f19b0b08b,0x778b0448b08b000fd677fd1affd1b04fd194b44b4fd6aab10e1fd7254fd795242b14fd79644b140404b1400b5b51414b54b54fd797144fd768141400fd678fd,0x1803b53b5fd798b5b5fd6abc03b53b5fd7994b500c0b5b5c0b38b5e2b0b5e0b0b5b53e10b5b50b5e10b5b500fd679fd181b5b5fd6acc44b5b5c4b3b0b5b5fd79,0x7b5e2b0366332230b080b0ab042e04b0fd79a1b00e0b51fd67afd182b0b0fd1b1b0fd6adbf44fd726b0bfb0b0bf44b5b0b5b0e0230f19700336360030fd18300,0x3020021fd79b313080220e130030e0fd79c0881fd79d8fd79e00b3fd67bfd1843636aafd1b2fd1b232325afd727fd74baa0a0ae088fd79fafd7a0aab38b38fd7,0xa1afd7a22a22aa001b310ae0180b3fd7a3b3fd0b1b4b4fd194fd0f622fd79c441fd7a4fd7a511fd79dfd79ffd7a0fd763fd7a31100fd67cfd186fd1b3fd1b30e,0x1fd728fd74cb1fd7a6fd7a7b1e1040400b3e0fd7a8b3fd7a9fd7aa8b50b30b308b3e0fd67df19b3b33b3fd7abb3e13b3fd7ac7b30b30b3c0b3b3c0b3e3c4fd7a,0x88fd7ad0b3ab0fd7a9b3b3ab33b3300b3e1b0b5b3b3fd67efd187b3b35b3b3c4b3b3fd7aab3b322fd67f2e062622fd1b4b42b42f0221126b4612e1b4b424001f,0xd7ae0e422022121fd7af182e31fd7b01fd7b1242fd680fd0e6b1b4f56b41b4f6fb4fd194b4fd0b1b4b1fd6b2fd6bcb110fd6f0b400fd75e2f22201101b11e1b1,0x1f111e3b144fd7a60e11fd7b21fd7b311b1b12020fd7b41fd7b544fd7a5f6ffd681b40b4fd0e60b1b4b4f56f56b4b41b4f6fb4f6fb4f56b4f6fb4f6fb40b10fd,0x6b30cf0b110fd6f00fd7b602cf02fd72a0fd74d001b1f110b11e20b1b1fd7960b1b1fd7a711b10201fd7b71fd7b8fd7b9fd7bafd7bbfd7bcf6ffd682b4f6fb4f,0xd0e611b4b41f6fb4b41b41b4f6fb4f56b4f6fb44b41e0fd7ae1fd6f1b4b411fd6d11e0fd7bdfd7befd7bffd7c0fd72b44fd7581e2b11e0fd7c11e0fd7c211f11,0x1e2fd7c31e0fd7c444fd7c5f6ffd683b4f6fb4fd0e61b4f6fb4f6fb4f56b4f6fb4f6fb41fd6cdfd6f11fd7c6fd7c7cffd7c8fd72cfd73dfd74efd7591f111b11,0xfd7c91fd7cafd7cbfd7ccfd7cdfd7ce090b10e11b11f1101b101104b10b1b1fd1b6fd684009fd1b61e5fd1b6949100100100100fd72d040e11e3fd7cf1e0fd68,0x5fd1b7fd1b84fd1b8b44b4fd7af1fd6d21fd72e4fd7d0242fd7b21fd7c111fd7641040fd7d11e2414141e24cd2121e0fd1bab4b44f2222404fd7a5041241cd1e,0x3fd686fd1bafd1ba481fd6d31fd72f4fd7b31fd7c211fd7651e141e041e0fd687fd0e71c6fd1bb1fd1bb4fd1bbb44b4b661fd6cefd6f21fd7304fd7d0242fd7b,0x71fd7c91e0fd760a1040fd7d21e24d91e341411fd1bbfd688c6fd1bbc6fd0e7ac6fd0bca1c6fd1bb1fd1bbfd1bb44fd1bbc6fd1bb44c6afd6b5fd6bda1fd7b0f,0xd6f21fd731fd73244fd74ffd75afd7d3424fd7d421fd7b4fd7c3afd7cf1a4afd7a8a4fd768afd7d5fd7d61141144d9fd7d71e62121e0fd7d81e421e0cdfd1bdf,0xd6899fd1bd9fd1bdc49fd0bd91e1fd1bd949c4fd6b6fd6bec41e1fd73344fd75b1e3c44fd7974fd7a9fd7aa1e3fd1beb4b44f2222404fd763041f1341cd11fd6,0x8afd1befd1be481fd6cf1fd7344fd7b81fd7ca11fd7611e34113fd68b3e0fd7d93e11e73c5383e11e2b213b03811fd76c1e5fd78d3b0fd79838fd7ab1ed2ef60,0xe12e60e22e212e11e12e262e533fd68b63623110330122131b2322833fd68c3e1fd188113e11e1313b0383113e01e13fd7da33fd1883e21e2b213b0383e11e7,0x3fd0623811fd76d1e5fd78e3b0fd79938fd7ac1edfd68dfd189363611fd6b7c03232b21e6c08810101e02218008fd68ef191e371b081fd78fb08b0fd7db1e081,0xb0fd1bf11b01e0fd68ffd7dca4da12b0b03fd7d3f13fd14f363633fd6903e0fd14f33033f6e33002f09323fd14ffd5ff211233fd6d5366b03e0fd7d0fd14fb6f,0xd7dd611da3fd691b02b0fd7d4fd7de2fd79010fd791b0afd7d5fd7dffd7e0ab336633223b0a0a80fd7e1acf2a22a0110fd692fd18bafd1c0aafd1c0fd1c0afd6,0xbfc1afd738fd750fd771ae2fd792b0afd7d2afd7d6aab3fd7dbb3fd7dfaa844b0fd7e21e12fd693f19b0b08b0778b0b0fd793b0fd7df8b0e011fd694fd18cfd1,0xc1b0fd1c16b06b66fd739b0f13b0f1bfd7deb0fd790ab0afd7e01b0cd1b01b01b0e11e0211fd1c1fd6956fd1c16fd18ca6fd0be616fd1c16fd1c16b06fd1c16b,0x6afd6b8fd6c0a1fd6d8fd6f31f13b02f1b66f13b0f1bfd75c1fd774a1ab0fd7e3afd7e4cfab0afd7ad11b012b01b01b0e011363633fd696331e10330122131b,0x22b0321131b0313e01e1fd697fd18d363611fd6b9c4323251e6c4b0b0100112210ab0011fd7d81e0fd1bf36363e0b03303302b0323881221b0334383e144fd69,0x8fd18e3636b0b0fd1c2b0fd6babf323244fd73bb088b0e0bf880ab00b042e04b0cf100144b5b5b0b084848484848411244fd7e211fd699f19848784fd7e54fd7,0x7741e041414fd18ffd69ad2fd18fd2fd0fcbfd2fd0bfd24d2fd18f41d2fd18f18448bffd6bbfd6c1bf4fd7e628461fd6d9fd6f4184484fd7e7fd7e8bf4cf1fd7,0x75fd778bf1fd78c8448114412114414fd7e21fd1bf45e21fd7e9115e01e0fd05f1fd7ea11001e1c05151e0c25445e1f10044004400c2c2115e4c255c2c25f101,0xe15454c2c24e0a446464644fd7ebaa54fd06d4fd1c364646a4aab54b54e0ae04fd19f2a2a244644646650110140e04142254a4e0b0b0fd06f45454e414464641,0x1f294f29646aa0a0a1e2401060141e0212114144c34001e1411c2414e014411c34114e0b5fd7ecb5b54b54b5e0d1b5fd7edb5b500c0b5b37b5e24b54b5b54b5b,0x5f6d0b5b50b5e10b5b5004e0b5e0b34b5e246446566404704a5224140e0b514e2b044b0fd0735454b54b54545e0a65655a55f1c656aa5f1caa0a0a77aab37b37,0xa22aa006b310aab3a5b3b3500b3e14b5b3b35e2b3e2f579f1791e199b29b291e3794911fd7e91e09b2b291e174fd7ec4781ef2097971e199b29b29f589fd1c49,0x1e779499b29b21e2b21979711fd7ea1e474fd7ed4781eb]) c l6 n6
 have l7_14:=lSF2 rd7_14 1586 rx6 (dH rP 1376 34 [0xb2e216b26b2b21f2d6f2d61e57710101221700704ac3b36c1c16c166c14a0a70a22a0110c1e0ac1ac1c1ac1aac1c15ae04ae0b3c3b3c3aa5e1656551fd079656,0x1e544100112210a401e05446464e1b044f2a646b0f2a847744770a40b02241001b5b584457767456633b0b745334574478b04746647626484778822443367b0d,0x348447723fd3b730131431b74fd3b8443e04f3563646fd4dfb73e04ce6364fd5b04c14fd095fd09533454e0f0cf0c242246a46366336630330343224330e0393,0x3fd3b93e0b73433fd1c5330fd3ba0036360e06060020382bb00bbbb0153130200240fd7ee03141fd3bb513e20fd3bc0e130e234340e330e230e244393930fd3b,0xd0e13014310eb30440e041040fd3be4433c3fd3bffd4e0b0242144fd5b1fd7ef042fd3c0c1400fd3c144336633663440530f0322f0c0110c1c1fd3c2c1c133fd,0x4e1c133fd5b2c155fd7f0fd7f1c3c3fd3c3040fd7f2fd7f32f03040fd3c4fd4e2fd5b3f554fd3c54433f09f55334f09fd5b44e4fd7f04e057722113e22252447,0x7b75fd3c655f09b7f095e1fd7f1525211fd3c7fd4e3fd5b5fd7f4fd7f543524466fd3c86e4f09fd4e46e4f09fd5b66e0b00f0cfd7f6f0c0fd7f70f03fd7f3f09,0xb45235544211244366336630f0c404e066116b74fd3c944f09b7f094e055363613113636131e600112210a401e053e10033b5b50b5b5004433b5b533b5b5b34b,0x5e24ab3e04b5b3e03b3300b3e155b33b3e03b3e1fd3ca4002023630040fd3cbfd7f82fd5b7fd1c60fd3cc0036360e0fd1616060600fd5b80e04fd7f90e015510,0x2200220b74fd3cd443636fa7b73463646fa74e0540504e15422392270fd7f9051454fd7fafd3cefd7fb2fd5b9fd7fc483340e2b5b530e0d30fd3cf0e3fd5ba0e,0x4e10e1840fd7fd833fd1c70e2b3b330bd0fd3d00e3fd5bb004f244e1114594f244fd3d144daf244dafd5bc4e0fd7ff4da4e1114e084e0f334e11177f334fd3d,0x244f44f334f44fd5bd44fd7fc430fd3d30036360e06060e030e11631022060063e00fd3d40e130e0110e3660067366336630110140e031422564a44664433fd4,0xe5b733fd5be4fd03bfd03b45454e13e2b733ce3e05343e1533fd7fb003355fd3d533430547fd3d61344fd5bf05451554e15b7b75fd3d755fd4e6b75e04455fd7,0xfc55fd5c0544fd03dfd03dfd3d8b734345036fd5c1b44754b74fd3d944fd4e7b74e1b5b554e0fd5c2446646c14454e130fd3da0036360e06060e51431022060e,0x260e1443e20fd3db0e130e2343b50e5660044f294fd3dc44363633fd4e8f29363633fd5c34e004c104006330fd80122461164fd8024fd80344fd3dd3114f294f,0x294fd3de44fd4e9f294e0fd09f11fd5ac499fd5c44664c14fd8044674c17fd80230fd805fd3dfb331fd8031fd804fd3e044114e25c34f3d4fd3e144fd4eaf3d4,0x4c34fd5c5430fd3e20036360e0606002020bbbb1431022060063e00fd3e30e130e03b50e3660044fd3e44fd806fd807247fd3e554fd3e6fd4ebfd5c6fd8082fd,0x3e7fd4ecfd5c7fd3e82020040b53fbeb55]) c l6 n6
 have l7_15:=lSF2 rd7_15 1586 rx6 (dH rP 1335 20 [0x40e0b566474454b74fd3ea44fd4edb744b544b554fd5c8454fd3eb0043e20fd3ec0e130e234340e330e230e044393930fd3ed0e130e214310e730e0445b7b75f,0xd3ee55fd4eeb755b3b356955fd7fd66fd5c955fd8054c177fd8095b4fd80a7fd809fd3efb3e0fd5cafd80b0fd0654fd3f0443636f09fd06536364f094e1040fd,0x80c262362246116fd3f104fd1560343436fd5cb4fd80b47b4e3fd3f2b4b4f5db44b41441fd80d4fd1564f5db8b8f5db4b4fd80eb4b4f5dfd5ccb4e14b44e0fd8,0xf0e5393930fbf0e13014310e73044fd0654fd0654fd3f444dafd0654411da499da4664fd81067f554f554fd3f544daf554411da4994dafd5cd4e2fd8114544f,0xd3f6fd7ee031141144755b7b75fd3f755dab75e0da55da55fd812550a9004fd3f84aba44c3fd3f9fd4ef212914f134fd3fac1fd3fbd444c349664457c1e1fd3f,0xcc1e1fd4f0c1bac144b3b3fd5adfd7ffc1c1fd5cec155fd807fd808fd811fd812fd3fdfd4f1594fd5cf47584f2a4fd3fe44fd4f2f2a4400b5b58466fd5d04774,0xe1fd3ff4002023640031713ba71336633663033037322fd81303963003e0b735330036360e06060020021531300220e0fd5d1fd814017315533fd4f4b73e1fd5,0xd250404e0b0b040030fd81551c2443345334e133b0f3d33b04004c31136633663770430422b0100144b0f2a33b04e0775407044070fd4f5fd5d3443636b0b036,0x364b0fd5d4440f0c04fd8154b44327712214e1779b29e0b239391e7393939391e9393911fd8161e434fd8173781ebb2b236361e0336361e60101221700755113,0x1fd8161e131fc53311001e1fd8185131e2c254ba45443b53b5fd817b5b53b53b5fc63b53b5e04400fd818b5b3733b5e24b54bab5b59b29e0b2fd1c89fd1c891e,0x9d3949b29b291e949491e5ba4ba4bafd8191e5fa81e10e13636bbbb00fd5d50e0b06060650e170715150202200200330e0b0080e1fd5d600b00e17b5b55530e0,0x55b0b73636b053563656050fd81ab057e1623226925e0fd048b0fd0485e4b0fd5d75e2fd81b17117b057744110e13e000110e1630030e644fd8183803547513f,0xd5d805455f105e2fd1035e04e155fd4f6f10fd5d9544b0b0373705f0dfd5dab4473e01e03e013313b0003b063343997334473b3c1703fd81c3994c34e0c34e45,0x44b0f3db04124fd81dfd81e475412fd4f7fd5dbfd81ffd4f8fd5dc94474544b5b5454646474e1b0fd07344b0454f1c5e0b377b38b30050fd1855e0fd4f9f1c55,0x66fd5dd55fd81c4c177fd8205b3b3fd8217fd82003fd5defd822031e03e0113b0b4b4633439973b03e1440fd814403737fd5df4fd82247b4e14b414414fd8234,0xfd8244b8b8b0b4e1b0b4b44b4b0fd5e0b4b44b4e04e0fd8250e139933014310ec30030e04e0f5544177114b01144b0f554e0b0fd5e14e4fd826454471e07b05e,0xb0511554475e0b0e05e1fd8275500c1c1bac144b3c3c3b3fd819bafd81b664457c1e1fd4fac1e1fd580fd5e3c155fd81efd81ffd826fd82748447797b5b5484,0x4b0f2a4664e0b04774e1]) c l6 n6
 have l7_16:=lSF2 rd7_16 1586 rx6 (dH rP 1148 4 [0x363630fd4000e130e21631022060060e03366336630aa0106410122101104411fd1c941144a1e541144363611fd1ca436361144040711061012211001e2413e1,0x1e2c2414411c34114411fd1cb003fd5e40fd1ccf0d00260503fd5e5b2366350606606006600630744700fd1cd0fd1cd0e2500fd5e60050fd1ce3e041733035,0x4303fd82805b2fd1cf48fd401b7ce00fd5e7b2b8fa600500260590fd402fd5e80250fd403b730fd5e9b2510c2f2040a07a0e1c341010f207110c3aab34154e00,0x41e2c21144115411445411fd404133439330fd829fd82ab5b5c455b5b3fd82bfd82c55bf4e01fd405fd1d13fd1d23fd82dfd82ec0c03fd82f3fd830fd831c0c0,0xb50b5e255fd832c4c0c0fd833bf54b55c0c005b5b30c0c0441c05441b2b2131e0311001e2c41e0c2440c014e03e10440044065bfc255155bfb75b7bf5e044b0,0xb054545bfc054578833c0bd33c080077b5b5558c08bfc08054511017807b2b236361136361e5771010122170075533aa5b733aa550a05a5ae00670ae00050aa5,0x757aa55131e0311001511001e1775536361136361e544100112210a401e055c0050505e33535fd834c0b73535fd835c050505b3e15e0c05a3e100b355b3c4544,0x5e1c4b7c45c4510c2f2040a0751e00021551e10044fd760afd8361c2fd83740a4a0fd761c2bf1fd762f04c01010f20701fd837aafd763ccbfb3b33310e43530f,0xd4060e130e1301b8b8551131fd8381e131fd83911010101e1c05151e0c25445fd764a1c24a0a0fd765c2bf143e10e04400c2c21155c2c25b7c2c2551e15454fd,0x83ac2c2fd766c01054fd83bfd1d3d7fd767fd83c0afd8365bffd83b4fd83d044aafd1d44e1afd768aa4e2aa44ab54b54e0aa422a24401fd769c4541140e04224,0xa44b0b04b0fd76a4e2c4454e1fd83a4aafd76bbf51fd03851e0510020651515e01e152051130e110e4150e01b8b8503e10550055005c21155c2e11e15c25e111,0x31fd83e1e131fd83f11001e1c051e051e0c2515e111551101015e1f111e000554a5b5b55522a255aa5b755aa5e1a5aa522a5e011511225a445e1b0b7b05b05e0,0x153139391e053139391e131e4fd8295131e35fd840115fd8411e1754fd842457855153139391e053139391e131e4fd82a5131e35fd843115fd8441e1754fd845,17784]) c l6 n6
 have l7_17:=lSF2 rd7_17 1586 rx6 (dH rP 1387 87 [0x36633663011015001e022105a4500551e251e1c451e25e011b71fd8401e151fd843991e355fd8465fd847151e05115e074fd848fd84954c2145545511b71fd84,0x11e151fd8441e451144b5b5b7b5fd842b5b544b5b54b5fd8454b5e0445b5b34b5e24fd84ab5e044b555b71e151fd84b31fd84c1e1fd84d31e2fd82d5151e25fd,0x84154453fd4073e0fd84e3e253b73fd4fb11b7fd84f3b7353e25353fd76c115fd7ea35351e031e1f583fd82bfd82e35fd834fd850115e0fd85155fd85251fd85,0x31e0b71fd84b5511001e1fd82f515fc5151e0511544533fd40733110035353533fd4083e1fc53fd05f3e2535311535351e1335e21e1b71fc531fd84c1e1fd854,0x31e2fd8305151e25fd84454453fd85533fc53e35353fd76d115fd85635353e253b73fd4fc11b7fc53b7351e031e1f573fd82cfd83135fd835fd857115e0fd858,0x55fd85951fd85a1fd84dfd854150fd85b1c0511515445e01e5fd85b1e0fd83251e053e10011c450550055c4b7c451e1c45c45e213fd4fb1e03fd76d110110c41,0xe0c21fd409fd1d51e7c0e0fd85c1fd85db0b0fd85e513e1044004400c2c21155c2c25b7c2c2551e15454c2c2fd850b7fd857fd76e1e1c4c4fd85cfd85f5fd860,0x5e1b75fd851fd4fdb75e3fd85844fd76f5e0b5e1fd8465fd8475e0fd85d55fd861fd8605e3fd848fd8495505e3b75fd852fd4feb75e1fd859fd7705b3e15e0fd,0x85efd862c0c2fd853fd85ac24a00a7aafd846fd863ba15a014a06b8b855b75b75fd4ffb75b75e1fd7715e0aafd8365b35fd847b35fd864554545fd865b7fd772,0x10fd864151540a0cc5fd86605e0b7fd500b755fd77355fd86311fd8375775fd86755fa814fd8680fd865c2a8fd501fd774b0010c250a07fd8661551131f3e1e1,0x31fc511001e1c05151e0c25445e036361136361e10101e0c0510101e0221750e0574505a70fd84884e15b0b754e0b04e104140671b8b84545b54fd849b545747,0x54fd775cc010c205a050a7050b7fd7761c274544fd84a4544144145454e1b0b7b04545414fd86b4a813e2f10330e13515353534b035404fd8484154e25454e0f,0xd84944b0b754b04e0c21e05454e0004e1b0b754b04e151154543453300304504a5004e2b0b754b04e0c214e154e15fd777fd86cbf1c25fd40afd1d733c2c233f,0xd5eac2fd778c2c20fd86d0bf01e1005c21c2445c20e05b7fd779c21c25fd1035e0c215e2b7fd502b755fd77a5c35fd042fd0425e0fd86e55fd861b75e2fd1035,0x4e155fd503b7fd77b544b0b05b05e1c21c25e1b7c2c255c2c21155115e1fd86f5c25c21fd870bf04511fd087fd087fd103fd871fd103bffd103fd8725c24e1fd,0x40bfd087c2e11e1002600fd40c30fa6fd873b7fd8740fd85f05fd87540a275b7fd77cf04f047042fd87570fd876b7fd1d8f0dfd77dfd87704fd864a5fd86054c,0xc5f0c00402705b7fd77e44545aa50b7fd77fcccc7fd1045fd1d9f0d1b86503fd5ebfd14a650fd40df0d30fd5ecfa636633020b42200b40660343730fd40e0e5b,0x7fd78010f044fd876fd8787fd1dafd879f0dfd781fd87a04fd87847fd87bf0c0100175fd1dbfd78244fd104a0a50b7fd783cc7fd1045e0fd038fd03855f111b1,0x5e0b15e2f0c5dd45fd87b445001001420f04fd86efd876f04fd87d85e0b7fd504b75e1fd7845e0fd8635b5b5fd83b5e1fd87d55fd87e5536633663011010017e,0x22788f04bdf048c08fd867877553e053b7fd505b73e0434fd78553434e0b0b033fd83c5e0fd8775b055445]) c l6 n6
 have l7_18:=lSF2 rd7_18 1586 rx6 (dH rP 1696 88 [0xfd87f4fd8800fd865bf8fd13fb7fd506b7fd7850fd7865b0b8b0b005fd83d50a27f0caa5e0b75b7f4f5f4ffd882b75e0f4f5f4ffd8835a4a4e0b0b0aafd83d5e,0xf0c5a55445366336634a0a70a22a0110c1c1ac1aac1c1ac1aac1c15ae04ae0b3c3b3c3aa3663366304704a5224140e0b5144b0b754b04e054b54b54545e0b7a,0xa5e1aa55a5b55b55aa554a5e022a255fd87eb75e0b355b3fd1045445e1fd507b7fd7875363633fd4103e0b73309301001322464363443e044b7fd788ccb8cc0a,0x505a255fd1dcfd104fd8844aa443636b0f2a843636b04e07744770a40b02241001b5b584553636aa5b73636aa55aa0a0a77aab37b37a22aa006b310aa883636c,0xcb7b7bdbd36368ccfd789882cc24ccf03b452a557e0227e0f048bdbd88b3b377448a2288ccbdcc855b75b0b755bbbbb0500b051b015e1b05518117e0b8b855aa,0x35f3563656aa35ce63656a5aa5e1a5dd2a2a2a42366336630110150e051422525a452255b0b7b05b05b05e2fd86ffd41113343432fd87148fc0fd1ddfd1dee0f,0xd133b1b1fd554fd581fd828fd157b1b1fd8851fd8861dd1141b8b800b1b1fd862fd870b1f03445533b75c2c23355c2c204041e140040c2c21c2e044b2b21131f,0xd887fd1dffd1df1e131fd888b2b2110101e2c0c01c41e2c211fd87f44fd1dc55b753636ccb7553636cc544a5cc5822772270110fd87240fd880fd884fd413fd1,0xe0fd1e1fd1e13636f04f04fd555fd5823636f04f040101c0c01010f04f04fd868fd86b72287f042e0fd884755363630fd4140e130e21431022060e2630e230e0,0x4e13b7b5f463b5fd889b5e030b503b5fd88a0b5b50c00b55b5b5b3b5e000b5b54b54b5b53453300304504a5004e2b0b754b04e011543e20fd4150e130e2343b5,0xe330e230e0443453300304504a5004b5b544b0b754b04e054b54b54545e0b7aa353b755aa3030aa0a0a1717aa77aa55a0a05e0b7353b7aa553030ae10a0ab37,0xb37e0aab3b3ae000a3939331139931131f3e1e1334fd88933781e031e133113939331139931131fc51e1334fd88a33781e031e13311a4ab7a5a5ae04baaa0e15,0x5aa5b7aa55aab3b3aa54547457844b0b754b04e00e1b5b554399303fd4163e0fd4173939031171075a0b3363633fd4183e0f293303300630322461163e0443e0,0xfd1e2fd1e2fd09ffd88b4a11aac4bafd419fd1e3aa33aa3300aa0a00c3aa4411fd1e4441fd78a114411ae11e241e0411221e1c31e0c30010fd41afd1e511fd1e,0x6b011fd804b0ae1112211fd41bfd1e7fd1e8b011fd5acb011ae11e0c31e2c341e02211a0104433b0b0bd433b04e000770084e011b04366336630cc4001107112,0x21441141fd78b114811714bd44bf41e171441e1481122b5c00b50b50b54b5b5443b53b5fd88cb5b53b53b5fd88db5b50b50b5b34b5e044a3e100b0414b51454e,0x1b0b0fd1e94b04e0b0414a0c3171303fd88b7fd1ea1337e010bf50b3b305abffd88eaa77fd41cfd1eb33aafd1ecfd1ec33aafd805fd81c00ae000b30aa1707a0,0xb3c3b3e050b30b304b50b30b30d4d4c0fd1edb3b33b3fd88fb3b3d4d4b3b33b3fd890b3b30b30b30b3e141e03e1001e2c2414411c34114411c313e10041e1c2c,0x31c3c31e59b29e0b239391e339391e3f3e1e739391e339391e134fd88c3c3fd88f1e59b299b2939391e339391e3fc51e739391e339391e134fd88d3c3fd8901e,0x34c3c34114c34144b0b0c34b04e0c34141a1e043e10011004411fd1ee4114411434343e3f3d33003c3113434]) c l6 n6
 have l7_19:=lSF2 rd7_19 1586 rx6 (dH rP 1497 122 [0x1c21e1414433113341fd78c110041e041c31e141c2c31c3e0b011c3c31141e04fd08a4e01411c2441e1fd41dfd1ef113636113636110a0ae011010101c31c312,0x122112366336630540011012211221441fd1f01e041e14bf1e0fd1f1141c21411414433113311001e2030fd41e23233030fd41f0fd891fd89221003fd4203003,0xfd42136360030fd1f2003020026006022034370e030030551131fd8931e131fd89411001e1c05151e0c254453e10e04400c2c21155c2c25b7c2c255c21e05454,0xc2c2413e1001e1c21414411fd1f34114411363630fd4220e13020021431022060060030e13443b53b5fd895b5b53b53b5fd896b5b500c0b5b5b3b5e24b54b5b5,0x3663366304704a5224140e0b5144b0b754b04e054b54b5454553636aa5b73636aa55aa0a0a77aab37b37a22aa006b310aab3ab33b3300b3e1b5b3e055b3e33e0,0x9391139391e231fd8931e131334fd895337831e13e0113e09391139391e231fd8941e131334fd896337831e13e011fd423fd1f43636113636112121e1c010101,0x2217007474fd897fd898fd1f50fd899b3366336632aa20a70a22a0110fd424fd1f6aafd1f7fd1f7aafd806fd81daab3fd897b3fd899aa04afd89afd89bab3b0a,0xfd89c2a2fd425fd1f8afd1f9aafd1f9fd1f9afd891aafd807fd81e5ae04ae0b3fd898b3fd89aaa24fd899fd89a44aafd89b2fd426fd1faafd1fbafd892115aab,0xddaa4aab0aa553636113636112112100112210a401e25443636b0b0fd1fc43636b04e024270a40b02241001b5b5b04553636aa3636ae10a0a77aa77a22a0610,0x3939fd427fd89d31fd5081139931e331744731fd78d11f58131e0f58f58113009fd4272323993fd428fd1fd3313939fd89efd1fd31fd78e1139931e331744731,0xfd50911f57131e0f57f571e00e0113fd5081e03fd78e1101101e177fd429fd1fec01c0c01fd89f1174fd50afd78ffd8a0fd89ffd1ff0fd50bfd790304063fd42,0xa331a40fd50cfd791fd8a1b32a242fd150afd154aa5ae04a22fd8a2fd42bfd200fd201afd50daafd201fd201fd5edafd792aafd808fd81faab3fd8a0b3fd8a1a,0xa2fd50efd793fd8a13090fd42c3e00703e06360e130e26006022036170300366336630aa00a70a22aa06b31055aa5b7aa55a4ae1b37b37aa553636c4b73636c4,0x50101441001c42250610c4577b3ab33b3300b3e14b5b3b355b3e3fd42d003fd42e00260403b74fd42f443e04f3763646fd50fb7343434ce6364fd5ee4e0646c1,0x33454e0fd8a3fd8a4242246a463663406066060061441306006d30fd4300e340e0fd5ef0e04314103fd4315148f2050b50a101070f2017b30b344b0b0fd2024f,0xd202b44b44b0fd7964e2b44b4b5b51414fd8a574714141cc7b04b04b84b84100443b53b5fd8a7b5b53b53b5fd8a8b5b50b50b50c0b5b37b5e24b54b5b5366336,0x63400447024a44225224140e0b5144b0b0fd2034b04e0bf4e0b54b54fd8a9b04b5e544b5b54b5fd797b5e1b34b5e24fd8a94b54e1b14e0b14004b0dd4e2b04e1,0x883b53b5fd8aab5b53b53b5fd8abb5b5c0b500b37b5e2b0b5e2b0b5b53663366308705a44150e0b5155b0b7b055b04455b5e5b0b5fd432fd204b5e1b35]) c l6 n6
 have l7_20:=lSF2 rd7_20 1586 rx6 (dH rP 1513 6 [0x44b0b034383939b0434343939fd82b437387877b54b5414148b54b5b01413344b0434343939b0b034383939fd82c437387877b54b5414148b54b5b01413e0663,0x3663047004a4400b02241400b5144b0b084b04e0bf47487b54b5484e0d1b5e034b5fd8ac3b5fd8adb5e03fd8ae3b5fd82db5b37b5e44fd8afb54b5b53fd4333e,0xfd8b03e2d13b53fd510b53bdfd8b1343bd3e243b53fd798b534fd7ed34343fd829fd82e3b5fd88c3b53f588e0b5e24fd842b54fd8b2b0b54b5e0d1b5fd8ac44,0xb5b500fd82fb5b37b5e04fc6b5e04b54b5e133fd4333e1003b5343433fd4343e1fc63d13e243b53b53434343e074e2b5e03d1b5fc63b5fd8adb5e03fd8b33b5f,0xd830b5b37b5e44fd8b4b54b5b53fd8b533fc63e343b53fd799b534fd8b634343e2d13b53fd511b53d1fc6343d13fd82afd8313b5fd88d3b53f578e0b5e24fd84,0x5b54fd8b7b0b54b5fd8aefd8b3b5b30fd8b8c0b5b3b53fd510b53b53fd799b5300b5e1b0b5fd435fd205b5e1c0b5b5c0b38b5e0b0b5b5b0b5b5b34b54b5e044b,0x5b5bdb5fd8afb5e14b5fd8b4b5b5fd8b8b5fd833b5e23e10e04400b04b5b544b0b0fd2064b04e0bf484b54b54b04b5b34b504b544b5b5b7b5fd8b2b5e14b5fd8,0xb7b5b55b5e23e1fd4363e0f6d33003b534003b53434e23b53b5f38b5b53b53b5fc6b5b500c0b5b37b5e24b54b5b5fd437fd20833b5b533b5b500b35b5e500b54,0xfd84ab55b54b5e2b34b544b5e15b5e0443636b0b03636b040101c0477140e041422b010014436363e0fd073330330643632251001433433443636b0b036364b0,0xfd79a440cc40404bf4b44a24510014e1875a40e0b5225e0b7b0b755b055b0b55b55fd8ba441b5414fd08c4e1b5b545484a2244b0fd08cb04bf43e00e03b50e63,0x3007553e100b5e10b5b50044b5e1b34b5e24fd8ba3e00fd4380e130e03b50e44e23b53b5fd8bbb5fd209b5b53b53b5fd8bcb54b5b500c0b5b34b5e44b5e04b,0x5b54b5fd439f0cbb640336633020021531066020020e54055aa35f3763656aa35f1a636562a2a4ae05e1a5dd2a2a2a4236360e130e260e26022014310030e030,0xe0443b74f2534fd8bd4b0b7304034fd8be0b040c00411454e000b04e33e10e130e834340030e030e03e20e8343430fd43a0e130e330039933993e0134fd8bd33,0x11311b034f383e0b0343e274439933993e0134fd8be3311311b034fc63e043b03e2744fd20b173103fd5f0fd8bf05fd8c012a0a8fd8c1005771fd79dfd8c27b3,0xa21afd8c1fd512fd79eb000b3fd8c3b3088363633fd43b3e0f1c33033065363225061033533533a7054aab3fd79ffd8c4accb3b35b3b30fd43cfd20caafd20d,0xfd20dfd5f1afd7a0aafd809fd820afd8c5fd8c6ae1ccfd8c75ab37b3722a1b31ae1722a25a7b3b3755aa5b7aa55aa52a2a1b31aa55b3b3b7b3fd8c8b3e15b3fd,0x8c97b3e05b3b5b3e15fa8b3e07b3b3fd513fd7a1b0aa752ab3a5afd43dfd20e3636fd20fafd514aa3636fd5f2afd7a2ae10ab00a0ae0b4a27a55a01103663366,0x30aa05e0a0b311a0055ae35e0b7aa55ae35a77b37b37ae01b31225a5f20101088015f8ef8efd185fd8cab3fd185fd185b3b300a05afd43ef8eae588aa22102a0,0x551aba00b3a17fd7a30b3fd8cbb3b30b3a051027b7fd8cc0fd8cd07fd8c01ab3a5fd21067036fd43f30366330200215310660022030fd4400e5af0c05fd8ce1f,14208593]) c l6 n6
 have l7_21:=lSF2 rd7_21 1586 rx6 (dH rP 1525 101 [0x55b753636ccb7553636cc52524a5cc5822772271fd8c1b305fd8cfbdfd8d00fd8d15081fd8cf1c421085fd2110102a05b341400b3fd7a4fd8d2a07b3b3a2b30f,0xd441fd2123636aafd213fd2133636aafd80afd821aa0a40a0a4a2a27b3b3a22aa001b310ae12fd7a5ccbfb3e03939d47b43fd44231fd8d2cc1fd8c511fd7a60b,0x3e0f56b4b4fd214fd156b4b4fd8bf1fd8c2fd8c4fd8c6ccfd8cb1144ccba11f03b8b8b100fd443fd215b1b1fd216fd216fd5f3b1fd7a7b1b1fd80bfd822b3b3f,0xd8d44fd8d54b1b1c4fd7a87b3a0fd7a94b3b3ab3e14b5b3b3d4d4b3b3d4b3fd7aab3e34b5b3e1ab355b3b33b3e03b300b3e4ab3b35b555b3e13b737383e083e1,0xb353b33fd515b3b3b7bd377388f38b35fd8c878b37b3b383e1b373b33fd7abb3b378b35fd8343b3fd88f3b3b3f58b3e13737383383e2b373b33fd7acb3b3783b,0x77388fc6b35fd8c978b37b3b383e1b353b33fd516b3b3b7bdb35fd8353b3fd8903b3b3f57b3e100b33fd515b3e03fd7acb3b300b3e18b58b3e07b388b3e1c0b3,0xb3c0b3b3012c41fd211fd517fd7adb000b3fd130b3ab35b355b3e2b5b3e055b3e55b75e0ab3b3aa3e10e1aa55ae3535343553e1fd4443e0b7b3b300b3b33d4b3,0xb3355b5b3e0ab35e03b3e03b3e000b3e4ab3e03b3300b3e14b5b3b355b3e31070f201b7fd8d60fd8d74b30bab30e0340fd8ca83e00fd4450e130e0b3b30e14b5,0xb30b30fd8c3b3e0d4d4b3b33b3fd8d8b3fd217b3e13b3fd8d9b3d4b3b300c0b3e4fd7b2040fd8dafd8db40a0704cc0e0a70fd7b3c21c274fd7b4a4fd8dc1c2f,0xd8dd4accfd7b5f04c011010fd8db701fd8ddfd218b4b41b46b4fd156b43fd5f496fd4463b4fd5f5fd7b7a040fd8de11540a0cc04cc00a70fd7b8c21c274fd7b9,0x101fd8a5fd8d44fd8df7fd214b4fd7bafd8e0b4fd8dafd8df47f0c00110017fd7bb4fd8d54fd8e14a0afd7bc7fd8e14411fd2194fd219b44b441fd7c1114e0b,0x44b41e3b81fd8e24b140cc1e0b81b811fd21ab4b444b4b44b841e204cc41b8b81e04411fd21a441fd7c21144c21e1411fd8e3411441fd21b11fd21b41441fd7c,0x311441a1e3414c2fd8e544cc11b8b811fd7c41b110c0fd8e2fd8e3b11fd8e5fd8d2fd8c51fd7c5bfb3e0b4e5fd218fd14ab4fd156b41b20b8b4b4fd14ab8b8fd,0x14afd80d44fd8e7b4b2b4b4fd156b4b4fd14afd5f7b4b4fd80eb4e2fd156b4b80b21b4b4f03b8b8fa6fd15644fd8e8b4b4fd447b4b4fa6b4fd156b4e1fa6fd5f,0x8b4b4441fd21b11fd21b4fd21bb44b41441fd7c9114e0b44b41a1e3414fd8e94b140cc1e0b81b811fd21cb4b444b4b444104cc41b8b81e04411fd21c441fd7ca,0x1144c21e1411fd8eb411fd448fd21dfd21db4fd21db4f04f04fd80db4fd8ecb4fd5f9f04fd7cbf04f041b110fd8e9fd8eb44f04b8b8f04fd8edccfd8ee44fd8e,0xd44b0b0fd21e4fd2144fd214b44b44b44b0fd7cc4e3fd8efb44b44b4b5b514b84fd8ee4e0cc4b04b04f0cb84b8414e0b4b4fd21f4b4b44144b104114f044b8b8,0xb04e1b0b04b0fd7cd4e3fd8f14f56b4b4fd214fd156b4b4fd8f2b8fd8f3fd8c4fd8c6cccc1144f03b8b8ccfd8edf04fd449fd220ccccfd221fd221fd5faccfd7,0xceccccfd80ffd825b3b3fd8ed4fd8f14cccca1aa0a0a4411fd2224393911443030110101e101011040bfbf14bf39933003041e0001001e04411fd22341144141,0xe2a1ae14411fd224441fd7cf11441e2414110011a1aa0a0a4411fd22443939114430301e24141e001011040bfbf14bf39933003411001e04411fd22541144141,0xe141e2214454e0114fd8f41e04119b29e0b239391e7393939391e7393911fd8381e434fd8a73781eb9b299b2939391e7393939391e7393911fd8391e434fd8a8,0x3781ebb2b2bd9bd9363611b29b2936361e974471010122170079b29e0b21e1bd9bd91e379491e1b29b291e379791ed74471e1]) c l6 n6
 have l7_22:=lSF2 rd7_22 1586 rx6 (dH rP 1853 78 [0xa70a0fd7d1fd8daab3e0363633fd44a3e0fd06533033026326224611633433443366336634a0a70a22a0110fd44bfd226aafd227baaafd810ba4ab3b3aa4436,0x36b0b0843636b04e07e10a40b02241001b5b5840acc00afd7d2fd8deafd836ab3b3fd8f4b3b3fd7d54afd8f5b34aacc2211fd44cfd228afd229aafd229fd229a,0xfd53afd5fbafd7d6aafd811fd826fd8dcae04afd8f4ab3c3b3c3aa74741e144b0b0fd22a4fd22a44b0fd7d74e4fd8f5b04b0411b2b211b21fd7d81e5440022a4,0x1e05052060fd44d5204121671e071e04451141241883636b0b0773636b087755b0f03770a50b02241001363633fd44e331e103301221122164361e143e011366,0x336631e0001122104a0551e54411a5a070b3b35505151a1e026641e0415e01152151383e083e11e73b7373e11e7373711fd83e1e438fd8aa3781eb383383e21e,0x737373e11e73b73711fd83f1e438fd8ab3781eb8836361136361e3771010122170071170a0a5b3b30a5afd8f4b3b3c3a5afd8f6b300a5fd8f4ac3b3b3c35a221,0x1fd44ffd22bafd22caafd22cfd22cafd53baafd812fd827aab0ae01e35e0b75e0fd8f651e851551e55522a5bd9bd91e19b29e0b21e3794911fd84b1e0b299b21,0xe174fd8ac4781e881e779791e19b29e0b239391e7393939391e7393911fd84c1e434fd8ad3781ebb2b29939391139391e0fd84d1e47fd8ae87811fd84df3e1e1,0x81e37fd8ae4f383878393933991139931e031f3e1e5334f3833781e031e13e071179499b29e0b2bd9bd91e7799774fd8f7784181e2b29b291e9fd8411e89e139,0x39199131193939e3bd3939e2393939399399393939339e0bdb293939e2bdca9c5fd8f894973939e23fd5fc939b2393995fd84e39b23ca3fd89d34fd8b03789ca,0x9ca94b297b27ca4ca3e099399135f3e3311311f58334f3833783393393bd3f583e1fd8fabd113993e21e19134373e51e491bd3fd06237113113e011f589fd53c,0x91e19bd99fd8fb91e3b79f8c911fd84f1e09bdbd91e1b7b0fd8b1b0b7bd1ecbd19b79b71e14451e05949393971e049493939515445343fd8fc1e378171e79b29,0xe0b2fd8fa9fd22d91e7b7949b29b2911b21e6494911fd8401e4fd8fd4fd8424fd8fefd8ff1e581e1399339933fd900431e171e0441e1fd8531481171e0b2b2f2,0xd6f2d61e1b2b21e1771010b26b261e02217007b2b29939391139391e0fd8541e47fd8b387811fd854fc51e181e37fd8b34fc63878393933991139931e031fc51,0xe5334fc633781e031e13e071179799b299b29b29b291e7799474fd901784181e2bd9bd91e9fd8441e89bdb23939e23fd519939fd902393939b23fd9039e0b29b,0x293fd904939b238939b295fd85539b23b93fd89e34fd8b53789b99b994b297b27b94b93e099399135fd5263311311f57334fd52833783393393b23f573e1b2b2,0x3e0993991531311fd905343733fd9033e09933b23fd22e3e1b2b21133fd519939bd3e21e191343733fd9043e0fd1883e21e491b23b23b2113113e01e1f579fd2,0x2f91e199b29b291e3794911fd8561e09b2b291e174fd8b64781ecb2197971e14471e0494939391159493939515445343fd9061e378171e79b299b29b29b2911b,0x21e64949fd2309fd23091e7b794911fd8431e4fd9074fd8454fd908fd9091e581e1399339933fd90a431e171e0441e1fd85a1481171e06b2396fd4513b2c0fd9,0xb15c0a0fa81e021f03fd452fd23136361136361121e021e2f031010f031700712f031fd90cc00cc0f04808551ebba4ba451154451e051e4711b01881e1b2b21,0xfd89fb08b0fd90d17811b01e044b5b5bdb5fd8f7b5e14b5fd901b5b5b37b5b5fd848b5fd849b5e14b5e41afa8017b31c1fd8fcc1fd906fd90ba54b3c3fd8fdfd,0x90751b35fd23217fd8fefd90854fd233c34b5b3e1c3b3d4d4fd234fd234b3b3fd234b3fd8ffb3b3d4d4b3b3d4b3fd909d4b3e2fd846b3fd847b3e744c3e01b31,0xc3c3fd234fd234c3c3fd51bfd234c3e1fd7dbc3d4d4c3c3fd898fd8a0ba4ba4c3c3fd90dc3e0ba]) c l6 n6
 have l7_23:=lSF2 rd7_23 1586 rx6 (dH rP 1151 103 [0xf36fd9000fd90afd90c0fd86240cc01b3ba366063fd4534ac1b3fd529bafd454fd51d66261463fd5fe366343646630f0c406446366116d34fd45544fd14fd3fd,0x1534e03fd14ffd5ff34e03660fd45630066a3c1021afd211a71004ab3175c34144c3fd90ec3c34e01c3c3fd235fd235fd51efd235c3bac3c3fd7dfc3e0fd89af,0xd8a144c3ba5ac3b3a1201fd211fd51ffd7e0b0afd89bac3fd8f6ab3bab3e0fd236b3d4b3e34b5b3b3d4d4fd236fd236b3b3d4d4b3e564c13fd457fd15463c1a4,0xfd15404fd8637c32b0af03fd520fd7e1fd89c2f03aa4fd8a2fd458fd2373636aa3636aa2aa205a0f03a0110aa011001b0ab0ac3e1ba5aa71122fd459fd092afd,0x92e0ae0fd53dfd5adfd90faa5ab0ae0b3c3b3c3aabaa00fd08ffd08fbafd910a4b3babab3baa4aa822fd45afd08fafd08fae0fd53eaafd865ae244b0b0844b0,0xfd7e24e2fd90e77114714878474411fd0485e017711451155b0fd04855b05e1fd90fb0577f244f244fd45b44daf2444115449da44fd9104da4e1fd45cfd521fd,0x911a6463f136e1360330273b436e02932663636fd45dfd238fd239afd522aa3b0f35636b06f15f15fd600afd7e3aa3b0ce636b06b0ae3f03ab02a25ab0dd2a2a,0x2a420fd211fd523fd7e4f03a112115fd45efd23a36361136361121e221001510a401e0f0351fd45ffd23b3636b0b03636b0b02827b0f030a50441001448e0b0e,0x88b087755a50022b5b54e0fd0904e111b5b54844b0fd090b0484e0a422440271fd7e5fd86c713663e00330243b43664322933fd4603e0fa73443e0fd7e744fd,0x86d0fd461fd23cbffd23d3636ccccbffd53f3636fd601ccfd7e8cce0bf44ccf0344252a82277227400170fd8701e04e0844f334f334fd46244f44f33441174f4,0x44fd8714fd4638bb68033663366308705a5224150e0b5155b0b7b055b055011010b0ac3e0363633fd4643e0fd0683303306536622426123353355305ac336633,0x6635a0a70a22a0110fd465fd23eae15ae0c3c35536361136361e600112210a401e05b74fd466443636f09b73e0636f094e0040fd16f3346646646116fd23f046,0xfd1570346fd46730dd0afd885fd91214fd91251041b30fd8865fd913366336630aa055a22a0b311a0055ae3f36fd2400fd914fd24150bf1fd91336363e0fd06a,0x3303306436322712214334343e066336634504a0422b010014e0fd242b0b044b04e3b09b29e0b239391e7393939391e7393911fd8871e434fd8bb3fd8d6fd8d8,0x1eb9b299b2939391e7393939391e7393911fd8881e434fd8bc3fd8d7fd8d91ebb2b21fd24336361e0b236361e60101e02217007]) c l6 n6
 have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa l7_9 (LNa l7_10 l7_11)))) (LNa (LNa (LNa l7_12 (LNa l7_13 l7_14)) (LNa l7_15 (LNa l7_16 l7_17))) (LNa (LNa l7_18 (LNa l7_19 l7_20)) (LNa l7_21 (LNa l7_22 l7_23)))))
 have n7:1531=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 1531 rx7 (dH rP 5649 85 [0x2c7c702f352fd2e32f9122b6b6f412f70202be0f472be2bebef4822f0b2e0f0bbef302be2be0f4e0f9202f0b20f710f730f39f0b22f0bf31f88f50f51f0b2f0b,0x2f000b6e000b6b6f000fa1f00ce00ce0e0fa2f00ce0f000f3c0b6b6f000b6beb6beb6bef4700b6bebeb6beb60f320fa30e2f890f6cf5e00f8afa4f74fd2fef42,0xf520f4a0f3bb6e1b2f3bb2f4bf3bceb2b6e0f3bf53b2f0ab2f5ff3bf8bb2f3bb2fd306beb6beb6b2b6b6f3bb6b6bef48b6f0ab6bebeb6beb6b2f75f54f76b2f6,0xf93f0af0afd30cfc9f4cf94fcab2f0ab2f61b2fbdb2f95f62f0af78f0a2f0b2b622b6fd0af02be2be2be22f0b2b622b6f0bbebe2be202f790ce2faa2fabf96f,0x5322b6b6facf632fad2f7a0f430f7b02f0b20f7c0f7d0f7ef0bf7f22f0bf0bf80f64f65faef0b2f0b28b6b6beb6b6beb6beb6beb6beb6bef30b6f23b6be8b6b6,0xbeb6b68f66fd3298cefd32a8fd32bfaf8f8bfd32d8f63f238fb0f97b6e0fd330f67f81f98f82f23f23f688f69f83fb18fb2f84f23f23fb38f99fb4f9a8fd33f8,0xf23fcb80fd2440e160fd245060e19e10e339390e060b60e0fb5060e7b20e5fd3300e6b20e02020e2fd3420e0800b20ed94940e1f10dcdc0f10c80b2c855c8b2c,0x8c8565f35f106c8f4e00f10c85f10c8500c80f3205c80c85c8f75f5405c806c8b65cefccce060f430e0c85f67050c800b200b2e200f2e0f2e00fd344050e0b2f,0xd345005f855fd3475e0fb6fd349fcd02025f9b585f865fd34d5850f9c0e16060f5a0e16b6060e0fd34f0e2c80e02020e3fcefd3510e18fd3520f5a0e2353b20e,0x33f5a350e7f760e5f810e7b20eb5e10e19b296969f169b20b26b6069b2b2f9db2b2c80e09b20202b9fd3549b24fd3559b2489f8db209f1609b299f169f16f920,0x9f16f1694900b20fa309b20b29b2b2f6000f7b0e0b24f98040b200b2b200b20e240fd3569b200b9f6a9b2494f6bf9e0402c70e0260fc22602023232202e0032,0x3200260b60e0fcf26020e020200f932202e000f8220202e00e0fd35b0e0b20e3fd35c0e080e1202e00e4220fd35df9ff87fb702020f3526260e2ce26206b6002,0xe00b20e0f9b0e380e0dd002c700202f5c2f5c22f5c0f7122020f5c2f5c2020e020200fd30c2200f7c220200f682020e42e0020e2220fb8fb9fbafd36402020bd,0xe160fd11c060e1353fd11c0e338370e060b60e0fd365060e7fc90e580e7fd3660e0b20e02020e180e780e575570e1d1f0ff0f0d1c904d1c94c9f7300d1c98c9,0x44c98d3c9464f35d1600c90f89040c94f4c00f7d0e0c94c9f69f8304c90c94c9fd367fa0064ce06c9b60fd344040e38008e2400fd3694fd36a44fd36b44b24f8,0x64b24fd36c8fd36d04fd36e0fd36ffd370024dd020e36060fd2460e16b6060e0fd3710e4fd372fd3730e1b2fd3740e02020e1c90f250e23d3340e334380e7f94,0xe5fb10ef0080e14e10e17886768f27788ce06086b678e0c97b25fd375785b27802028fd3760e08f1880f1cf270f2755f1cf27f3900f1cf2778e0f2770080f6c,0x5085fca00f7e0e08788fb207808050fd3560e388008fd3770057855fd37877808fd3790b4f18b20b4f02b49b2b469f02b469b49b42f0bb42b4f02f02b44b40b,0x4b20f5eb49b2b46b2b69b2b2fd37ab469b4b29b2b42b2f0bf7fb42b2b4b24f84b44b4b200b2fd37bb2fd37c00b2fd37d9b20b2fd34509b20220040fd3772e0b9,0xb2d89b24fd37e9b2482b22e0b9b294fd37f9b24f0b2425d82626b9d85fd380d8f53262d86b6b9d800b9fd3815f9b002e0b9b2b258b9fd3825ddb982d8d802d82,0xb92522f0b2e0d852d8202d80f8a2b92d85f6122f0b2e0d85fb3252d805f850b9f6a02200fd36905b9b22e0b22b95fd383b9fd384552f0b29bdb2f179f1799b29,0x6b2b69f17b2fd385969e1f17f319b99f177949b29b2b2fa499b296b2b69b2b2fd3869699b29b29b2f809b99b278979b290b2fd387b209b295fd34759b2fd35db,0x9b9fb874fd36a4789b2b29b2b9292b9fd3887b289b99b94b289b27b27b94b96b6e06b664656b6f886b66b65b664b66b6b6664b666b66b6b6f74646b64fbd6b6f,0x646b66b64b6f99fb464b66b64b6fd389fd38a664b666b6b64554f9ff01f01fb95445fd38b04f8640fd38cfd38d4fd37f545fd3834b284b2484885fd38e44fd38,0xf5fd390fd391424ddf0124b2b29b296969f089b29b26b6969b2b2fd392905fd3939b2509b2b29b2b9292b9fd3944b2b69f08b2f089f089e2f08f509b99f08594,0x9b29b2b2fd2fe9e0b29b29b2f659b99b24f9a949b29559f87b9b9fba54fd36b45fd3789b2b99b9fd3849b24b24b285b94b97846764f05788f8b76786b678704f,0xd395784048b67842724fd3967b2b2f06bd8f05f06f05f064554f05f51f06f1df06f057844f0578788f4274784f9578fae7878788fd33f7787845fb654f6bfb7f,0x1df1dfd364744745457b2484b287844fd39772f2b802f452f4525278268f45262f0b2e0f4572820280f5225285f622788f632678268b62f0b2e08782728050f9,0xe008fd3980078022008fd36d0787b25fd3995b278f0b22575fd38e578e0d62e28e0224d62626d3d64d62d66b6264ddd6fd39a00ddfd39b4dd004b24fd39c4dd4,0xb28e02e1dcdc02d6242d622f0b2e0d6824202d60f4a242d64f7822f0b2e0d64fcb242d60f9c04022004fd36e08fd379422f0b44fd38f44fd397882e1fbc2e402,0xe0f0e2e012e0f372e2b62fd39d2e0f5b2e7c7202e0f352e0fd39e2e0fd39f2e3fd3a02e0fd3a12e3fd3a22e2fd3a32e5fd3a42e10fd3a50fd3a62e2fd3a70fd3,0xa80fd3a92e1fd3aafd3abfd3acfd3ad2e2c7f0b2c7202c72c72b62e0c72c72c70202be2be22c72e0c7be2be20fd3ae0fd3af02c720fd3b00fd3b10fd3b2c722c,0x7fd3b3fd3b4fd3b5fd3b6c72c7211c7112e11fd3b71011f0ef0e1e10b12e01e0fd2471e0fd3b81e0fd3b92fd39e2e0c73232e01e02e0f181323232321212212e,0x1323211fd3ba1e12121fd3bb3b03fd3bc1221e32121e03f372e13fd3bd303f0e3f0e302e0c5f37c7fd2483f37c5fd3be3f37c5fd3bf2fd39f2e0c73232112e1,0x12d8d832c73fd3c02323212322c72e0c732321fd3c1fd3c231fd3c332c72c7fd3c43fd3c53fd3c612211fd3c71fd3c8c72c723f5bc73fd39d2e13fd3c9303f0e,0x3f0e3031fd3cafd3cb3f37fd3cc1c7fd3cdc7fd2492e1fd3a02e0c7323232322f2bf2b22c73f5b22323232322c72e0c732323fd3ce3fd3cf32c72c7fd3d03fd3,0xd1fd3d237fd3d3c722c77fd3d4fd3d5fd3d67fd3d772c723f5bc73f5b2e13fd3d8303f0e3f0e3031b0fd3d93f37b01b0f5bc7fd24a2e1fd3a12e0c7323232c73,0xfd3c022dcdc3f5b2e1c7323232322c72e0c732323fd3da3b032c72c7fd3db3b0fd3dc3fd3ddfd3deb022b0e0fd3dfb0b0fd3e0b02fd08120f0e2e10e22e0010e,0xfd14c0e12e10e0fd14c0e0fd14c002fd3a20f4722020020232322b603232002e100202202e0002020e22020e4220fd3e1fd3e2fd3e3fd3e4020211221fd3e52,0xe0be2e0be023212122b61323211be001fd3e611002e0112e11e2fd3e71e0fd3e80202e01e02e012e01323201fbe01102120fd3ea0b00fd3eb1221e32123f372e,0x13fd3ec1e0003fd3ed3fd14c002e03f072e1dbf073fd3eedbfd3ef3fd3f0dbfd3f12fd3a3bef4822be2be023212322b6b632320202112e112f072e0be32be3fd,0x3f220fbffd3f401fd3f502f0720fd3f60fd3f70fd3f812211fd3f91fd3faf072f0723fd39d223fd3fb2e0fd3a4bef3022be2be023232322b6b632323fd3fcbe0,0x3fd3fd3fd14c0031fd3fefd3ff3fd3eefd40013df2e1dfdf2e0020232322df2e0df22be3fd3fc220fd4010fd40202df20fd4030fd404fd40507fd406df22df7,0xfd407fd408fd4097fd40a72df23f5b2e13fd40b3fd3fcdf003fd40c3fd14c00317fd40d3fd3f0713f5b2e17f3f2e1be2e0be023232322b6b63232020232be3fd,0x3f222f3f2e0be3fd3fc2e1be0fd40e0b002f3f20fd40f0b0fd41007fd411b022b07b0fc0b07fd41372b02fd3a5f4e00d7fd3ae0d7d7b10d71fd3bad7fd3c1fd3,0xc21fd414f0ed72fd13ff0ed72d7dcdcfd3ced7fd3dad70e11fbe0fbffd3f40fd415fd41602fd417fd14c020b10e0b1fd4010fd40e0e01001e200b11f11010b10,0xb10b10e01b1001b11fd418fd4191fd41afd41bb1b10202b1b1fd41cfd41dfd41efd41ffd420fd421fd422fd423b10b101e02121f0e1102021fd42411b10e0110,0x2021e2fd4251e0fd426fd3a6f9200c5fd3af0c5b101e1fd3c311f8d1fd3cfc5b0c50e11101fd3f50010e01fd4020b00e01100100100b10b00b111001e4fd4271,0x10f340b1f34b60e3b1b1f340f340f340f340fd3a7f7100c7fd3b00b1c7f340b1fd3bbc7fd3c4c7fd3d0c7fd3dbc70e1fd3ea0fd3f60fd4030fd40f00b10b10b,0x10b1fd428fd429fd42afd42bfd3a8f7300f59fd3b10b1b10b0f59fd3c5b0f0fe0fd3d1fd3d2b0b0fd3dcf59fd42cf0eb02b0f0ef5920e1b00fd3f700b10e0b1f,0xd404fd4050b0fd4100fd42dfd42e02b0fd14c020b10b000b100b100b100b1fd42fb1b1fd42fb000b0b0fd430b0b0fd431b0b01b0fd41fb01b0fd432b0b10b0b1,0xb0b102b0b1020e07f0ef36272fd433f0e7fd14c02027fd434b1fd42fb171fd435fd4367fd423fd43717b10202b1b10e0fd3a9f3900f36fd3b20b1b10fd3bcf3,0x6fd3c6f36f18e07fd3d3f36fd3ddfd3de70e1fd3eb0fd3f800b10e0b17fd40607fd41100b10b100b100b100b1fd42f00b1b100b17fd438fd439fd43afd43b77b,0x10b1b10fd3aaf3177c5fd3b3c0c5fd166c51e021c71fd43c1fd43d121e2bd17c5b07c07fd3e171e021be1fd43e1fd43f121e77e1101fd440101e1fd4181e5fd4,0x287b0fd430b07fd4381e32121e1d91e3fd4411e5fd3abf88b6b6c6fd3b4ac6fd167a1c6fd3c71b6e0fd3d4fd3d5c6b0fd3dfc6fd442fd443c62b0f37c62ab6fd,0x3e2a1b6fd3f91cdcd11b6cdfd407fd408b6b0fc0b6fd444fd445b62b0fd3f0b621fd419a1a1cd1afd429ab0afd439a0b0fd41fa0fd446fd4471cd1e0cd11fd44,0x111b0fd448b0d9fd448b0cd1b0cd1b0cdfd449fd44a12b0f5b12cdb11e32121fd44b1e02121fd44c101fd44d1e001e32121e1cdfd3acf50dbdbc5fd3b5c4c5fd,0x168c51e2f081fd3d6c5b0c5c4dbfd3e3db1e7fd409dbb0db1e6fd42ac4b0fd431b0fd43afd43b1e9fd14d1e17f37d2272b0fd44e7fd3ee72727fd44f70b0fd45,0x7fd423b00b0fd448cd7d91212b0d91e0fd3adf5177d2fd3b6bfd2fd169d21d2fd3c81d2bdbd7fd3d7d2b0fd3e07bf7fd3e4717fd3fa1d9d9117d97fd40a77fd,0x41371fd41afd41bbf1fd427bf1d91bffd42b7b0b071e3b0fd44811fd14d7d91b0d91f10c800b7c80b7b10b7c855c8b7b7c8565c8b76b1b100b7b15b7b750e15c,0x805c805c8065ce060b10e0b15050e0500b2005dc06b210e2b1050e0b2b1005b15fd4515e0fd452b1b102025b1585ba5ba5850b101e06161f161106061b2061dc,0x110e21102021e2ba1e089b2009b209b101e1f161e00011f169490e11101b20010e014040e010010e240b111001e4fd4531010d1c900d1c90d1b104d1c94b1b10,0xd1b18c944c98d3c9464c9d160e140400b10e0b14c904c904c9064ce060b1040e34008004f0f0688400b04fd45444ba4414ba414fd4558b104b10b0b1024b102,0xe078b7676b7bd78060678068f0f7800715fd45678517802028b10e08800b780b7bd0b755b7bdb100b7bd78b7b7bd70e150500b10e08780780050b10e38007b1,0x57855fd45777808b10f179f179b2b236b2b63b2fd4586c0f17c0b299010c0b2fd4590b20b21e0c05fd4515b211c011c07c04fd45448789b2c0936b203b2fd4,0x5a6c0b20c00b2c0b2c08b2e022c0b28b28b2b2a6b66b6b6aab6b63636ab66615a1a11aa4a50a0a4ba0a0afd45bfd45c6aa6aab6b63fd45dfd45e636b600a0a0a,0xfd45ffd460aab28b28e0ae02a2b2b236631005c4fd4611b2150036630c4b20b2e022c4b2ac49f089b2b2c4e0b2991551c411c45c44ba4c45fd4579b2c49c4b2c,0x4c4b2c4b2e0836637004bffd46278840036630bf808a822bfb2b2bfb7f05b788bfbf8f05bf8771bf5fd4525bf1fd453bf11bf744778bf7bf8e0bfbfb28b288bf,0xf5a0fa10e6b755b70f5a060e060e35b7b750ea60e060ef1060eace0e25e10e02020e080e0ba0ef1060fd245061e10e3fd2459490e460e060ef5060ed10e0202,0xe2ba0e080e11e10e12fc20fa222020020200260fc226fc22fc22202e00fc22fc22002020e12600260b60202200fd4632202002020e12e060e22020e6fd4640e,0x10e3ba0e080220fd465fd466fd467fd46802020e74d3fd24640e384480fd246060e060ef5060e060ee60e54e1010e2fd4690e420e020ce00bd0f3c0e960bd06,0xb755b70e37b7b770e460e060ef5060eefd46a0e010e02020e180e175570e2fd1912e10e1202b1220e02e0010e0f6e0e1202e00e0fd4630f6e0e0f6e002be0f47,0x2202002023232202e00323200220220020220e02020e22020e4fd46b2200fd46cfd46dfd46efd46f0202c80b70e210e050e11160605ce0e450fd1650c80f3200,0x3e06360e6fd165ce6060e4b20b20e3fd470fd47102208fd472fd47380110e1b2ce606f16090e210e0b20e4fd16f040366300606b20ceb20e1220b2fd474b28f1,0x60fa300330e8b20e0fd47500b2fd476c90d10e240fd15f0e280e040e18860604ce0e0c90f890e13e06360e6fd15fce6060e2808fd477fd478b2fd472b2fd4790,0xe02020e0780e18ce606f270b70e2fd159050e270e080e036630060680ce80b2fd47a8b20220e0f270f6c0e1330e6fd4750e08008fd47b00f02b4b40e0b4b4011,0xe1b2ce0e010b200220fd24c040f020f5e0036360e0b4b40060600fd46b0e1b2fd47c0e322b20b2fd47db28022b2fd47eb250ce0e310136630660e222b208fd4,0x7ffd1558d8220e0221050022050b00d80f8a0e2220e2b2202fd480fd481f1799f17c0b2993110b203b2ce0101551fd24d11fd4657447f17b2fa4b2b236b2b63b,0x2fd4826fd3e1f17c099b236b203b2fd4836fd46cb20fd4840b2fd470b2fd4778b2e022fd485b28b28b2b2]) c l7 n7
 have l8_1:=lSF2 rd8_1 1531 rx7 (dH rP 4981 37 [0xb666b6aa661551fd18a11fd46654453fd18ace04034ce0fd4860b6b6f74b6b6fd3e2b6e03636a66afd46db6e036360fd4870fd4720fd488fd489fd48afd47efd,0x480b28b28e0fd48bfd48cfd48d2fd1552b2b213150010053ce366336630fd48eb20b2e022fd48fb2b6f0899f08c4b2991551fd24e11fd4675445f08b2fd2feb2,0xb2fd3e3f08c499b2fd46eb2fd478fd47bb2fd481b2e0873840070043ce366336630fd490808b6822fd491b2b2f05b7b7f05bf8771551fd24f11fd4687447f058,0xf4288fd3e4f058f05bf778fd46f8e0fd471fd476b28b288fd492f45220e02210500780e18ce0e12207080f450f520036360e022006060e5b2fd493b28fd48b88,0x2e008240ce0e3fd1550ce366306600fd1550fd4940e1b2fd495fd155b28022d6220e02210fd250002208040d60f4a0e2220e2fd48cfd49282209e11b61b6393,0x91b61e439391e1be139391e739391ecfd4961e2fd4971e434351ea3313e06361e03101e10e3100115153e063601101e231e331c80066122134353c8003c80330,0x3c8363f353615313fd3e600f10c83f10350c800ce03c8063ce0610300fd4980e0c830301e00150110010100fd49905115dc0e063fd49a02025f0c385ba3ba581,0x1151550fd49b0066301c80660e0601c800110220e04fd49c005fd49d13310e110e21010e315150e110e3110011b461f02b46b4b2b4e0b20b43b41b41b421b4,0x2b413b43b411b20011f14f1411010b12e01e3ba1e080b40b41b41e0b421b42b413b43b401fd49e0110220040fd49f1221e32121d826261e1d826216b611001e0,0xf0c0026221e581e0dd112d82e0d802d821212212e0152b020202121e022d81fd4a022121525201fd4a101102200b00511221e42121e061b61bd1fd4a2169b29e,0xb239391e7393911b2f90101f141e001e32121e1839391e7393911fd4a41e434fd4a53781ec65644113e063614fd4961515661e741486116113e063651040fd4,0xa61e161e1212116b66e0b6b66b661656b6fd3e7616b65b664b66b6b6664b666b66b6616b64fd4966b6fd4a7616b64b664b664b6664b6661551fd4a811fd4a954,0x45ba04ba40bafd4aa1e34114114b666485fd4ab14ba1b0f1f124dd121e36161f0811b2101f141e001e32121e1b69b29e0b239391e7393939391e939391e534ba,0x35fd4ac1eb366341b63663045061e1221e15514411331415151e641e071e23351e27846764bd78767678704fd4ad7840164b678117812124fd4ae1e0f06877b7,0x8bdb7bdb71551bdfd3e811b7bd7844bd7878717418fd4af117878778715fd4b051fd4b1fd4b211fd4b374471e341177814fd4b41e0221be2e0fd4b52e0be0232,0x1212212e01323211212b12211f07001fd49811002e011212e01e0fd4a01e0fd4a71e0fd4af02021221e02e0b61323201fd4b601102120fd4b70b00fd4b811221,0xe4212155155153136361e050510e3100115150131fd49703636110101e40010011515122154451c833c813c8003c80330353f103fbe00f10c83f10353fd497c8,0x310e21fd49e001fd4a11fd4a4515fd4b00e13063060fd4b60e0c830301e00010100fd4b905fd4ba005e30fd4bb0066301c80660e11c80220e04fd4bc005fd4,0xbd13310e110e815150010e31001e5b606001016061e1c81001e6f1619b2009b20930110011393911b2001e001011001e4fd4b10e210e013030e340fd4be10101,0x2320e06360010e110fd4bf1010e42202201fd4a81fd4b2060620120022001fd4c000110e04050e022036600110e11f0c0e1660221010e0504012f5c20030fd3e,0xa0010e22202201fd4a91fd4b3201200fd4b70e22023e10e06360030e130fd4c11010ea353706060030e45fd4c200110220050e04004d1c94e0b0b03e0636440f,0xd49940e0400b034fd4a5434ba414144ba14144fd4c30440b043e04fd4c46364b6fd4b94040454b5b51414b04b02420e06630e13fd4c50e1110660e24fd4c6001,0x10220043e10e130e834340030e54366371155fd4c77585113663441551522fd4c800f2755b755fd3ebf27335505fd1590e0fd49f005b3785b35fd4ac70550fd4,0xb85335fd4be0404b3b35fd4c91656441154363614151a661e441e0414861161144363651040fd4ca1e24141e021211366341b636630450411221e15514411541,0x415151e641e0771e24451e141e22525536361e050510221e15fd4cb1e1781221e05fd4ab11782112363611510b005b051e3412e014236631e041fd4cc41dd1e0,0x36630fd4cd40141fd4ce1e1412212d62441e040fd49b10221221e04ba114fd4b4211211fd4bb14fd4c91142219f16b2f4b00b29b209309f16969b2969e13fd3e,0xd009f1639390b200b209b206910690900fd4cf0e0b230303ceb20b2b20b290e240fd4d00e069b6913fd4d102029b2389b23ba9b2900b29494fd4d20403d82626,0x3d81e0003f143ce002e0b2e0385ba3dd582d8d8f5322d82d8023212322f072e0d8323202021123212f072e0d832d83fd4d3205fd4d401fd4d502200fd4d6051b,0x222b21151552f072b4f02b2f5fb4b4b2b4b20b4f02b41b49b49b2b469f02b462f07b42b4f02f02b44b40b40b411b49b41e1b469b2b46b2b62b2f07fd4d7b42b2,0xb4b24b4b24fd4d8b40b2fd4d901b200b2fd4da009b20220040fd4db119b622b4612b221b21414b2b2d89b24ba9b248f072423836363bd388303f14383048b638,0x42324fd4dc7b2b23bd8f8b338383e25343fd3eeb73b7bd34373e27373fd4dd737837838735fd4de34fd4df3fa73fd4e034374545744774479b29e0b2f089f089,0xe2f08fd3ef9b09f0859499f08969b296b29b29e2b2fd4e19b29b24b294b299b29691969559fd4e2b0b0fd4e354ba45fd4e4509b2905fd4e5959594b294b29196,0x919b654455f1f929b2524b6b23b66e13b63bab6303f143ce304883ddb0232b0f1f4b2b26b66e0b6363636363fd3f0636b63636363636363fd4e6636b63636353,0x43b03fd4e7343545454e154459bdb2fd30699b29b2bd9bd9e3b296b2b69bdb2fd4e896bdfd3f19bd9bd7949b29b29e3196b29b2b2f9096b2fd4e99b29b27b29b,0x27b28995fd4ea59b290b2fd4ebb209b2fd4ecf8ff8ffd4ed74fd4ee478919b69196959594b297b29b2b2292b2fd4ef7b2874473be2e13be3f072b22b1221e000,0x3fd4cf3f6e002e03f072b22b122b2b2f07fd4d73fd4ddb2fd4e13fd4e6b2fd4e92befd4f0f4822be2be023212322f072e0be32320202112232212b6b632fd4f1,0x3fd25320fd4f2fd4f301fd4f402f0720fd4f50fd4f60fd4f71b222b211fd4f81fd4f9f072f072338b2f9031383be3e0be3e214834813fd253535fd4fa4b6b63e,0x54b6b63fd4d3434fd4d8384b234b283e25343fd3f2b73b7be343535fd4fb34fd4fc3b03fd4fd34fd4fe35fd4ff454544fd50044fd50154455b75b71109b2b259,0xb20e260635ce95b6500b25e1b75f7555353b73636fbfb731fd49700135f1a6365b6fd4f25e0010b21b21e100b2005e2fd50222554453c83e0c83fd497c8003b,0x230b20e1635b6b1b63fd4d400b2fd4d93fd4de535fd4ea3c8c8f5400c83c80330353b73fd3f400b7c83b7350e13fd50306306c80fd4f30e0c830c83fd4fb0b2e,0xfd0c20fd0c200fd50405fd505005e30fd5060e190b630ce6063e110090b20e735350663006b6600f1a0e05c80220e04fd507005fd50830f760e110e330e01,0xe29f169e0b21e00093003fd4d5009b23fd4df939b21919106069b2b2c8100114149f16b2f6000b29b209303fd3f5009f1639390e2fd4f40e0b230b23fd4fc0e,0x340fd509fd50a040322310e190b230f1a0e42202203fd4e23fd4ec30f930e06360e06061220e1322005fd50b001b20e04050e022030ce0e390b2f5c22f5c10e2,0x220220fd4e0fd4e3fd4e7fd4ed36600660221050e05040f5c0fd30c0030fd3f6001220e0fd4f50e0fd4fd0e02023e20e190b230f1a0ea353730fc90e06360e06,0xb600fd50c630e330e15fd50d001b20220050e0400c94d14e004fd15f0e0fd4d6004e1ba4e0fd4ee34f1a94b234ce94b2c94f4c44fd3f7c93e06364004fd4f64,0x3434fd4fe3636fd5044040454e01414fd50e4fd50f2420e39b20e13f1a06630660e24fd510001b20220043e20e8343430f940e130e330e2437895b235f1a97b2,0x5b75b7550fd4d050e0500fd4db755fd4e455783663356b6653fd511441551522fd51200b75fca55fd3f8b7335005fd4f753535fd4ff5fd50904045e0fd51331d,0x81e02e0626522b7110b250221121291b25e13661316161e0015022115141b75f61551e0221e05e01121251566411a45a665114494b2494b23486e034b694b6b7,0x4fbd44fd3f9b75436361661fd4f84e2fd50034f1a6364b654040fd514451414e054fd5152421137894b634b66765454115454775114794b2497b23663346b664,0x3f1a045044522411b74f9544fd3fab7541771fd4f94e2fd5015454141454522b7110fd4d2502237895b235f1a97b2522f077557b75f62553636f07b71221365b,0x635fd5166f075e1fd50a0fd51705fd50e51515e0442e044243dd49b249b243f1a366343fd253646b630fd51840144fd519441b24522d62241104fd250022f072,0x24e2d64f7844f07d61221f074e0fd50644fd5134e02242e0b62e0c72e8b62e502e002e0fd51a2e0fd51b2e3fd51c2e0fd51d2e002e002e0fd4b52e0fd4f02e7b,0xe2fd51e2e0fd51f220e12e20e22fd5202e1fd521fd522fd523fd5242e4f792ebf0e262e062b62ed02e5b1262e062ed0200fd5250e02e300fd5260e0212e0fd52,0x72e66282e0ba2e3fd528fd529fd52afd52b2e262622fd51ab42b42fd0af22faa2e1fd0af2212d812f07010fd52c0e12212d81fd52d18220202e112e0b4b43232,0x2021212b422b42b23232002012e1fab2ef00fd254262e062b62ed12e5b1262e062e8fd52e20e1202e202e10e12d822b22e315152e0b62e36282e0ba2e466212,0x11210e12232b23fd52f3822fd51b2e1d822f962e1fd1902e1020212e5323202021232e3d832320020b22e26b6262e0fd5302e16262e0b12e002e00221262e7ba,0xfd5312e18fd5322ef2112e80e12e10e12e31e12e262622fd51c2e1bd22fac2e1fd0b32232d632f3f030fd5330e11fd5343132d62e102023232e332e002023232,0xe38323220e0fd5352fd536838263bd262bd8f6322828023232322df2e0bd32323880038f14f1438080b1315fd537385188d62e0020232322df2e08328382050f,0xd538022008fd539078df22575fd53a5787282]) c l7 n7
 have l8_2:=lSF2 rd8_2 1531 rx7 (dH rP 5625 99 [0x2efb0fd53b262e062b62e5fd4f12e6ba2e5b1262e0620e12e10e1202e202e14e1212e2fd53c2e862e0d62266232832df0e11fd53d313282e1fd51d2e1fd0b022,0xfad2e1fd0b02e102023232e032e302023232e3d6323220e042fd53efd53f2e16b6262e0fd5402e16262e0b12e002e002e0fd5412e01262e582e0f7a2efb1820e,0x12e10e12e175572e4befd51ef3022be2be3be223be22023232322df2e0df32323df22dfb13f13ba22020232322b6b6322ba3ba22003fd5423f6e0031fd543fd5,0x443fd4ddfd54513df2df2e0dffd546dffd5472e00fd5480fd54902df20fd54a0fd54bfd54c08fd54ddffd54e22dfdf8fd54ffd550fd5518fd55282f1323be2e1,0x3be3f13282b12238df003fd5533f6e00318fd5543fd4e6813f13282e088f3ffd5552e1fd51f2e0be023232322f3f2e0be3232020232fd52e3fd4d322b6b63822,0x32280fd5560b002f3f20fd5570b0fd55808fd559b0fd55a22f3fb08b0fd55bb08fd55c82b02c80f4e00b70dcc80f4300d70fd2553e06360e2b80fd5250b80b10,0x1fd49e005fd4d400fd55dfd55e20205ce2020050fd2410e31fd4b600fd4f2fd4f300fd55ffd5606020fd561f6e6020e2c8fd5480fd5560e11010b8f11b80e0b2,0xfd56200fd563fd564fd5650fd566202208fd567fd5688166310102202210fd56910106206210fd56a10e010b2202201fd56b18f160f920090f8df160f7b00c5,0xfd256130e611001fd4d50e0fd538040e311001fd4f40e3b2fd5490b00010e110b2001fd56c02200202b6260e1206206b6002e00b20e52f5c0f71220202f5c0f,0x7c20202c70fd25702023232323220e1220220020202020020e0200fd4b7200fd4f5200fd54a200fd55720e6fd56dfd56efd56ffd570c90f7300d10f0fc90f7d0,0xf590fd258003e06360e0bb0fd5260bb0b140fd4d60e18fd539004ba00fd571fd57220204ce2020e1b00fd4f60e3c90fd54bfd54c00b0fd55800fd573fd57460,0x20b0f6e6020e280840fd575fd5761fd5671fd5770e020200366370802202280fd57880f6e06206280fd579801fd57a810220e0f270f3900b70f18f270f7e00f1,0x90fd25900330e3fd49f050e178008fd25a0e2fd4b80fd4f70e3808fd54d008fd5590e1800fd57b08fd57c002fd520b42b4f02b4f02b2f7fb4b2b4b2b4f02b2fd,0x1b40b4f02b41b49b41b49b4f02b44b42110202122b2b6b2b2b46122b2e022fd5352420b1b4b20fd46bb4b211b46b29b2b461b611b4b29b2b414fd54eb4b24fd5,0x5ab4b20b2fd57db2fd57e0b21b20b2fd56201b2040fd57b2e0141414fd57f1b24f17fd521f319f179f17bdf17b2f80b2b2c5b2fd25b161231fd58061e1c0fd52,0x8fd24dc01e021231fd5812121e1917447c0b2fd46cb21e061231fd5826121e491b28b28b20fd58301fd56311fd56dfd57581e0221181e0811b6fd522f886b66b,0x6e1f64b6e1fd25ccdb6e0363611afd529fd18aa155166fd5365fd53a4fd53e4ba53fd584fd58524234dd2fd5862ab6fd46da1b6fd4f816116b6e0fd54ffd550b,0x6b6b0fd55bb63fd587fd5886b623b0fd4e66b62cdfd56e0fd5670fd5894cdfd57f4cd1818e0cde0fd58afd58b2f132cd21e06631e12212213fd58c1e16216213,0xfd58d0fd58e101e02211b6f08fd523f509f089f08e0b2f65b2b2c5b2fd25d1e1c4fd52afd24ec41e1915445c4b2fd46eb21e491b2fd551b2b0b21fd56ffd576f,0xd57c11b21e28366373842272243fd58f83fd4dd86286283fd5900fd591808b6842e04d9fd59211f05fd524f51b7f05b7f05bdf058fae88d28fd25ed9f058f051,0x1bffd52bfd24fbf1551778784fd53f4fd25f7bf8fd46f818fd4f9171178e1fd5528e0fd55c8fd564fd56cd9fd5704418188d92fd0affd0af02fd1912fd5932fd,0x59422bef0bbefd5952fd596202fd5970fd5982fd5992fd59afd59bfd59c22bef0bfd59dfd59e2fd59f2fd5a00fd5a10fd5a202f0b20fd5a30fd5a40fd5a5f0bf,0xd5a622f0bf0bfd5a7fd5a8fd5a9fd5aaf0b2f0b2e1fd5972ebfd2602e4c72ed02ef100200fd5ab0e02e302fd5ac00fd5ad0e0212e0fd5ae2e4b12e2b62fd5af2,0xe0fd5b02e0fd5b12e1fd5b2fd5b3fd5b4fd5b52e10fd1912e10e22e0010e0f6e0e2fd4630f6e0e0f13002fd2610fd5982202002023232202e003232002e10020,0x220e02020e22020e4fd5b62200fd5b7fd5b8fd5b9fd5ba020211221fd2622e0fd5992e0fd0af02321212212e01323211f070011fd5bbfd5bc11010b12e01e0fd,0x4a01e0fd5bd1e0fd5be0202e01e02e0b21323201fd5bf01102120fd5c00b00fd5c111221e4212e1fd59a2ef00fd5c22e4c72ed12ebfd5c320e1202e202e20e22,0xf0722fd5c42fd5c52e21fd5c61fd5c72e0be2e2b12e0fd5c82e0fd5c92e33fd2632e13fd2631e0003fd5ca3f6e002e0f07fd5cbf07fd4d73fd5ccfd5cdfd5ce3,0xf13fd5cffd5d02fd263fd59bfd59c22fd2632fd190023212322f072e0f0732320202112e112d8d832fd5d13fd5d220fd5d3fd5d401fd5d502f0720fd5d60fd5d,0x70fd5d81fd5d922f0711fd5da1fd5dbf072f072e3c72e2fd5dc2e302e002212e0b62e2b12e3fd5ddfd5de2e1fd5dffd5e02ef2112e40e12e20e2212fd5e12e21,0xe12e13fd264223fd2642e0fd264fd59dfd59e22fd2642fd0b3023232322df2e0df32323f13f13003fd5e2fd5e3fd5e43f6e0fd5e50b131fd5e6fd5e73fd5ccfd,0x5e81dffd5e9dffd5472e00202323228822fd5ea3f13220fd5eb0fd5ec02df20fd5ed0fd5eefd5ef08fd5f0dffd5f122dfdf8fd5f2fd5f3fd5f48fd5f582f132e,0xfc0fd5f62e4c72e5fd5d12e3fd5ea2e40e12e20e2202e202fd5f72e1b0e1212e2fd5f82ecf1323f132e13fd2653f13df003fd5f93f130031b0fd5fa3f13b01b0,0xf13f3ffd5552e1fd59f2e0fd0b0023232322f3f2e0f3f3232020232fd5c33fd5d222d6d63f132e1fd19f0fd5fb0b002f3f20fd5fc0b0fd5fd0fd5fefd5ffb0fd,0x60022f3fb0e0fd601b0b0fd602b02f1b2e3c72e2fd6032e302e002e0fd6042e012e7df2e0fd5a02ef81fd19f0e12e20e22fd6052e18fd606fd60782e3fd266fd,0x5a100d7fd2550d7b101fd266d7fd266fd2661fd266fd260d72fd1a7fd191d72d7b100d7b1fd266d7fd266d700fd5ab00b11fd5bf0fd5d3fd5d40fd608fd60902,0xfd60af6e020c8b1fd5eb0fd5fb0e01001e200b11f11010b10b10b10e01fd60bb1fd60c00b11b11fd60dfd60e1fd60ffd610b1fd611b1fd612020b12b1e0fd613,0xfd614fd615fd616fd617fd618fd619fd61ab10b101e02121fd2601102021fd61b11b10e01e0fd61c02012b11e2fd61d1e0fd61efd267fd5a200c5fd2560c5b10,0x1e1fd2671e00011fd267c5b0c50e11101fd5d500b21fd5ec0b00e01100100100b10b00b11e0fd61f001e5fd6201010cf0cf0e0b10b600b1b1cffd61c0cf0b1cf,0xcf0fd268fd5a300c7fd2570b1b10fd268c7fd268c7fd268c7fd268c700fd5ac00b1fd5c00fd5d60fd5ed0fd5fc00b10b10b10b1fd621fd622fd623fd624fd26,0x9fd5a400f59fd2580b1b10b0f59fd269b0b1b100b1b1fd269fd269b0b0fd269f59fd269fd260b02b0fd191f59200fd5ad00b1b00fd5d700c9b1fd5eefd5ef0b0,0xfd5fd0fd625fd62602b0f13020b10b000b100b100b100b1fd627b1b1fd627b0fd62800b1b0b0fd629b0b0fd62ab0b01b0fd616b01b0fd62bb0b10b0b10b0b102,0xb0b1020e08fd191f19282f19fd2608f6e0202fd62cfd62db1fd627b181fd62efd62f8fd61afd63018b10202b1b10e0fd26afd5a500f19fd2590b1b10fd26af19,0xfd26af19b1b100b1b18fd26af19f19fd26a80e1fd5c10fd5d8008e0fd5f00fd5fefd5ff00b10b100b100b100b1fd62700b1b1fd63100b1b18fd632fd633fd634,0xfd63588b10b1b10fd26bfd5a6f02fd26bf02fd1b4b1f02fd194b11f02fd26b11f02fd26b1fd26bf02fd26bf02b1fd5b1fd5b6b11fd636befd5d91b61fd5c4fd5,0xc5fd5d91fd5e1fd5f1fd5f7fd600fd6051fd637fd638fd639fd63ab1fd63b1fd61c1fd60bfd60cb11fd61fb1fd628b1fd6311b1b11fd63c1fd63d1fd63efd63f,0x1fd640fd641fd26cfd5a7c5fd26cc5fd25bc0c5fd195c51e021c71fd26c1fd642121e78c5b08c0fd5b2fd5b7c01e021fd6431fd6441fd645121e2b218b0b0810,0x1fd646101e1fd60d1e5fd6218b0fd629b08fd6321e32121e1d91e5fd6471e5fd26dfd5a8b6fd26db6fd25cab6fd196a1b6fd26d1c6cd11b6cdfd26dfd26db6b0,0xfd26db6fd26dfd26db62b0fd26db62afd5b3fd5b8a1fd5c6fd5da1b6e0fd5f2fd5f3b0b0fd601fd606fd648fd649b02b0f13fd64a21fd60ea1a1cd1afd622ab0,0xafd633a0b0fd616a0fd64bfd64c1fd63ecdfd63f11cd1cd11fd64711b0fd64db0d9fd64db0cd1b0cd1b0cdfd64efd64f12b0f1312cdb11e32121fd26e1e02121,0xfd650101fd6511e001e32121e1cdfd26efd5a9c5fd26ec5fd25dc4c5fd197c51e7fd26ec5b0c5c4fd5b4fd5b9c41e2b21fd5f4b0b0fd6071e6fd623c4b0fd62a,0xb0fd634fd6351e0fd6401e8fd1bf1e18fd26fd2282b0fd26f8fd5ccb0282b0fd65280b0fd6538fd61ab00b0fd64dcd8d91d92b112b0fd654d9fd6551e0fd26ff,0xd5aad2fd26fd2fd25ebfd2fd198d21d2fd26f1d2d911d2d98fd26fd2b0fd26f8bffd5b5fd5babf1fd5c7fd5db18e1fd5f5b0b0fd60281fd60ffd610bf1fd620b,0xf1d91bffd6248b0b081fd64111d91e0b0fd64d11fd1bf8d91b0d910f10c80f10c800c800b105c801c8065c8065c80c8b105050f10b101c855c81c8c8565c8f10,0x6d7b100f10b15f10c85001001e20010100b1050e01b1001b11fd656515fd657b1b102025b1585fd6585fd6595850b10061b211061e06161f1611b10e01102021,0xe2fd65a1e0809b209b20e21b20110b21040409b101e1f161e00011f1694900110010e240b111001e4fd65b10100d1c90d1c90e24040c9b104c904c9064c9064c,0x90d1b104d1c94b1b100d1b18c944c98d3c9464c9d160b1040e38008e2400b04fd65c44fd65d4414fd658414fd65e8b104b10b0b1024b1020e167878067886768,0xf2788b1715fd65f78517802028b10e188088008008050508b10780780f1cb10f2755f1cb1b100f1cb178e0f277050b10e388008b10057855fd66077808b1099b,0x299b29b29b2161b21fd661161b61e1b21e1b219797f179f1791e061b61f171fd662161e77949101fd663101e1fd6561e474fd65c4781e32121e181e381e566b6,0x66b66b66a6461b6b6cd64b664b6664b6664b6a6b661656b6cd616b65b664b66b6b6664b66615a1a11aa4a5a04fd658a0fd664fd6651cd1e0cd11811484885cd1,0x4cd1b0cd124fd19f121e161b21e061e06161f08101fd6661e001e32121e1b699b299b29b29b21e2b219494c49f0891e759491e554fd65d45fd6601e981e17678,0x78767846764f05704fd667784048b67812124d91e07f0687f0687878148718e0d9778778bff06f05f061551d2d911f06f057844f05715fd65751fd65bbf11bf7,0x4471e3481187814d913bd3e083b6e03e27373ba73787b6b63e65343fd3fcb73b7bd34373e24fd66838438434fd6697b6b635343b03fd66a34ba378454574ba47,0x874473e3f663e06363d33e0083380e134343004003e063634043033f2f3e17834343224334c90066443c9c9fd32900c93c903303c9363f35363d1343fd3fd00d,0x1c934380c900ce03c9063ce0630300fd5420e0c930303880fd66b0400f2f0f2f0084088314fd66c3fd66d413fd66e02024f0c3b64f0f0e06400fd66f4e180400,0x66303c90660e24fd670004fd6710220604c9007b63e20fd32a0e130e230834340e930e378445646b74fd32b443e0636fd3feb744fd66854543483484e0154546,0x63e0636fd54346446040fd67245334574478fd673224744b646e1b6b6faf66b66b6b66b664b665b66b7b6664b666b6fd3ff6b66b65646b66b664b664b664b666,0x4b666b6fd5446b66b646b64fd66864554fd67404fd66c40fd675fd676fd677f09f09fd67854454884fd679545fd67a484e08fd67bfd67c42f0924fd67d4b64b6,0x41665445366344b636630540334225644b6447b65949b74fd32d4433fd400b7445454311434851149933fd545494494545744781e06161f081e06161b2101fd6,0x7e1e001e32121e0611b61e1b6b69b29e0b2f089f0891e1f081e45949b29b291e1b21e449491e554fd67f45fd6801ea81e136632e043ba646b630fd681404e133,0x62478242d34fb044dfd344fd66904804e13882328223dffd5463424424844774d62626d3d64fd19fd6262d66b64d600fd682fd6834f0c00414fd6844fd67d418,0xe026224dc4b62d6d6f9722d62d602d6242d622df2e0d68242020242422d6dffd54722d62d642d64fd66920fd68504022004fd68608fd687422df44fd68844fd6,0x89882428393930fd3300e06360030e130fd68a3080e414310e46060e130e140220e04fd68b0078040e1445b7b75b75f67553e0636fd401b7550fd66b5031fd4a,0x4535fd4de135845fd66c35845fd68c500fd685003e05fd68d6365b6fd548505500404e0f5df5dfd68e500fd68f5e2fd690fd691225754fd692457806630e13fd,0x6930e1380660e150220e04fd69400783e20f810e130e215310e730e140e155366313144fd69514143836634500422fd696744fd6974478f16949f164f984433f,0xd402f164404fd16f0311434fd4df1fd5380040033fd5494044004044fd6984fd6994e1fd69a323230f820e06360030e130fd69b3080e41fd6773102202206060,0x2032e005040e14fd69c00780220e0fd69dfd69e36600380e14f0c0e1660224050e07040f5c2f5c2f5c0f680030fd40300fd66a0e21fd678fd4e0102202200fd,0x54a0020fd66a2020200fd69ffd6a08448d34f6944fd404d3343836364404804e180040e2fd54b40434ba03636070878774e58040fd6a1242003c933c933c9c9f,0x8300c93c903303d1343fd40500d1c9343d13bac90033003fd4a5434fd67f3fd539004fd6860e430300fd54c0e0c93063060fd68e040e18e0400fd6a244fd6924,0x4fd6a3fd6a4040066303c90660e24fd6a5004fd6a6022004c93e20fb10e130e234340e730e17443b773378b6b6060030860638e0c975fd6a778570083833bd33,0xbd8fb2008380330353b73fd40600b7bd3880038308038535fd68038008fd6870e130300fd54d0e08050fd6980e1fd6a8005]) c l7 n7
 have l8_3:=lSF2 rd8_3 1531 rx7 (dH rP 5496 84 [0xf02b44b4f024f84443636dff024404fd24c031144fd6a934841e044fd6794411df224b4b436364dffd54e44b444b40fd6aa4fd6ab04fd6ac4fd68f44fd6a8224,0x5744fd6ad44784224e0fd6ae44366353814154fd67d13136630fd6af502244744752b72b75fb355dfb7550fd66f50155fd67a5511522df22df525525fd699fd6,0xa25424255fd6b05e0646b74f9944fd407b75646363644a45a144151146644b2fd54f464e0ba636365445040fd6b145474478775445fd6b2242445b664b666b6b,0x6fb466b66b6b66b664656b6fd4086b66b6b76464bab65454414e015fd53a454fd6884b2b2b66b664646b6fd5506b66b64664664554fd69ddadafd69ffd6b34fd,0x6924fd6b4fd6b54fd6ae545fd6b0488fd6b644da366344b63663054077422544b65949b74f9a44fd409b74454541441511499fd55149449454574477474778b6,0xb676717786767874fd6b778448b674747844bd7f06bd8fd33f778b78bdb7bdb74554bdfd40ab7bdb7bd78874747148748178474fd689878747478fd552787845,0xfd69054fd69afd69ef44f44fd6a0454536632e043ba646b630fd6b8404e177228242d34fcb44dfd34404801441822422f13424424844722738003803303f2736,0x3836353f1c3fd40c00f1cf2738370800803806380630300fd5530e0830303ce8050fd6b90e28808731783fd6ba713fd6bb0202780e063b678fd6bc0057557708,0xf06877b78f05b7f05b745544f05767846f05fd40db7b0b7f0574478787487487787678768fd55478787e145fd6bd54fd6be4078704fd6bffd6c0b0b0fd6c174,0x474b6845457484874fd6c272427871767b67874479b29e0b2f179f1791e061b61f171fd6c3161e77949b29b291e0611b21f90161e2b21e57979101fd6c4101e1,0xfd6c51e474fd6c64781e32121e3b6b6161181e48fd6c71e5282e0802f452b025278268f45262f3f2e0f45728202025285fd4fa27882678268b628f3ffd555228,0x28782728050b0008fd6c80078022008fd6c9078715fd6ca5178b022575fd6cb578e0d6787b62622728e02399330e130830ba0e414310e66360e060b600fd6cc6,0x30030e340220e04ba0078040e144c85b75e005fd1650155fd6bd551fd6c535ba75835ce758fd24100500553e0636fd40ec83535fd4fb3636fd556550050404e,0xb0b0fd6cd500fd6ce5e2fd6cffd6d0225754ba45780e030830ba0e03e20e215310e46630660e150220e04ba00780e230030e340e15531174834ba711499f164,0x40fd6b940144fd6be4411400b0003663346b6643fd6d14500422b0744ba44784433b0b03434fd4fcb04400404044fd6d24b04e1fd6d3322330e130830ba0e41f,0xd6c0310220220e06360e0606030032202205040e14ba00780220e0fd6d4fd6d530ce0e3708f5c22f5cfd66a0e21fd6c1fd4e7102202236600660224050e07040,0xe030fd40f0e0fd4fd00fd55700fd66a220020200fd6d6fd6d73c93e0c93bac9003830803ba434fd6c63ba008fd6c90e0634b6b1b63c9003c903303d1343fd410,0xd1c9343d10e130c93fd4fe00fd5580e0c93ba06306c90fd6cd040e18e0400b044ba44fd6d8b0040e13f273e083880033003fd4ac73783fd25a007838733060,0x6388c975fd6d978570083800380330353f1c3fd41100f1cf270e13083fd4ff00fd5590e08050fd6d20e1fd6da0054b4b4f02440fd6bc4031174834ba71e04414,0x22b0b4b4443636b0b0364b634fd6db64e0b0fd55a4e0b4b440fd6dc4fd6dd04fd6de4fd6ce44fd6da2245744ba44784224e0fd6df4435dd711311758b0225e00,0x5b001551b022522366353fd4d3656b630b0502244744755b0b055b0552255b0b05424255fd6e0554b6665b64bab6454541484481fd6c74ba545fd6cb416644b6,0xe06b66e0b6b66b664656b6fc06b66b6b6646b66b6646b64fd5006b6fd55b6b66b64ba66466b64554fd6d4b0b0fd6d6ba4ba4bafd6e14fd6df545fd6e0488b044,0xb07b2b24f05747878847474174714fd25f747874747876786774fd6e278448b67474f06877f068f05f06f05f064554f05fd413f06b0f06f0587874784fd50178,0xfd55c787845fd6cf54fd6d3fd6d5b0b0fd6d745450fd24506060e560e21060b60e22020e080e0ba0e0fd2450fb50e619910e339390e410ebfd6cc0ef1014140e,0x1d3fd34200d3fd2700d3b101d3fd2701b1b100d3b1d3fd27044bad3d3fd270464bad360e110400b10e0b14fd68b04ba04fd6e3064ba060b1010e3400b1004f0f,0xb181001e04114114b61148b0b104b10b0b1024b1020e07846764bd78060678004f0f7800114b678117802024b10e08800b780b7bd01551bdb100b7bd7844bd,0x70e110400b10e0878078005b101b10e340071001e041177804b109b2009b201101e1b795911001159490e110105050010e0140401e2fd271fd27100101001010,0xe01001e3001544510104416fd272611fd272439391646114430301a1e441414fd6e4a1e00a0a1e24141e0010113993300341fd6e504bf0411001e0441b7fd273,0x1e0fd27341741e0441511f401e2417bf1e141e1c855b755b75fd2753e053f10fd415c855051031c850e36fd55d005e3fd1653535fd50305c835ce0fd55f5e005,0x5b25fd14afd14a00fd6e75e0fd6e8005e23c8363c8363c80c803c8c8fd2750330353b23fd41600f10c83f10353cece003c83106315b10e063fd55e02025fd6e,0x9385ba3ba5800c80ce030c83f1a00fd5600e0c83fd68d030c8050b20e2fd6ea05b2005e30fd6eb05b75b75e0b2b20e26500fd6ec5e1b75fcc553e053b7fd417b,0x73e05ce005c8fd56150505b25fa6fa600fd6ed5e0fd6ee005e21b71fd276100b20e010011fd6ef15b2b2b19fd27791fd277fd2779fd1e2911b29b291b2b20b20,0x1101101b11e154450e01e0fd6f01001fd6f144fd6f21eadcb61e79b29e0b21e1fd2771b79591e359491e1b2159591e3494911b11e8fd6f31e154451e1fd344fd,0x278fd279e0d1fd139d1b1b1fd279fd279fd276b7fd13fb7fd4b9fd504fd6ea0fd15f0b1b1fd68efd6cdfd6f40fd16500404e0b0b00505e000b1b1fd6f5fd6f6f,0xd6f7fd6f8fd6f91fd6fafd6fb515fd6fcfd6fdb100b1fd6fe8fd6ff4fd7004ba8fd701fd702fd27a54ba141588b1e00b10e05b75b750055b1155fd704551fd70,0x571155ba75855fd27b500b10055b75b755b7b1b75b75e0050b15e00505b15b1b1050500b15e0fd70755b10055785e0fd70875b1b2b21b7fc411d7fc41fc4b4f3,0x7b41e00b2010b20b2b4b2b4b21fd60b110b11f1101b110101e40e21e0fd709150010011fd70a1fd70b1fd70c1221fd70d44fd70efc4fd34500d7fc40d7b101fc,0x4d7fc4fc41fc4d7fc4d7d7b100d7b1fc4d7fc4d70e11fd49e0b2fd70f0fd6e70fd6ed00fd562b1fd60c00b10b1fd68f0fd6ce0e0b1f1100b1b11e10010100b10,0xb10e01fd70ab11fd710fd7111fd712fd713b10202b1fd714fd715fd716fd717fd718fd719b10b105151500101e051010e220215b11e25151551551b72521e005,0x5252110101e40011fd70a010151551fd71a212115e2fd138151fd1385fd4d4001fd71b00115010e12511b1b11fd70ab15fd71c151fd71dfd138f8500b7fd138,0xb7b10b755b7d7b100b7b15b7b750e150500b10e0b150501e00010100b105b1fd71e020b125e0fd71f5fd720550b10551b71dcb71fd72111551b79591e001c85,0x1fd722015515959110fd70101e051e4fd6f551e05fd723100115151e25fd724115fd7251e1754fd7264578fd05ffd34755b7f3ec0b7f3eb71f3eb7f3eb7f3efd,0x727fd7281b755b7f3efd41811b7f3e5b7b75c05fd47051fd4a45fd7295fd72afd72bfd72c15e1fd563fd60d115fd6565e110fd72dc001e1c01e1c05fd6f6fd6f,0x7c05fd7075fd72efd72f1fd7101e0fd7305fd725fd27cfd732115e0fd733ba5ba5fd73451fd735155b75b7656fd419b75b7b755b75e0656fd60e5e1050a1a1e2,0x5b150fd7365fd737aafd70b515fd72415e0fd27cfd738115e0fd739454ba5e0b154ba0a05585fd73afd73b0501e05151005051011f3e15fd73d100115e015b7,0x9591e0559591e151e2fd6f85151e251e1554ba455fa85b75b7500504fd73efd73f540b15570045ba75845b1500fd7401155b755b7b755b7fd41ab75b75e2757f,0xd60f5e0bf15fd6f01fd6f31e155fd70cc2c2515fd725515fd741115578454fd74275fd7435fd27cb75b7fd27c5fd4de5e0fd74450fd745fd7465bffd7470505b,0xa55fd748b1b15fd71cc2c2fd749fd74a5fd725f3ef10fb655b7fd27cbfb7fd27cb7b755b7fd27cfd41bc2c2b7fd27c5fd27cb7b7fd27c5bf5fd4715e2fd564fd,0x610c2c25fd6575fd69055fd6cf5fd6f0f40fd6f3bfc2e1bf5fd6f9bf5fd74bc2c255fd74c5ba5fd74dba55fd74ec2fd74ffd750c2fd349fd27dfd27ee0b7fd27,0xeb7fd27ef0dfd1d8f0db1b7b7b1fd27efd4bafd505fd55d0fd7510fd6e80fd6ee0fd565b1fd611b1b101010b1f11f1101e2b11f111b11b1b150e3b155b1fd71e,0xfd732fd74b0025e0fd752fd241550b105b1f0cfd753fd754fd755fd75655f0dfcd00f0dfd27d0f0db101f0dfd27e1fd27ef0ef0d6fd27efd27ef0d6d7b10f0d0,0xf0df0db1fd27efd27ef0dfd27ef0d0e110fd5020fd757fd55e06fd758fd759060fd566b1fd61200b10b1fd6910fd6d000b10100b1b1f11f11021e000b11010b1,0xb10b111b1b1020010b101fd71a1fd7381fd741b1f0cb1fd75a8fd75bbafd75cddfd75d8b1fd75e0b10b15b75b750051e00e225b15e3b75b755b7b1b75e0050b,0x150101e200b15e1b1f0c050b15e2f35b7656b7f0e5ce06065f141e00e0b1f0cb1585ba5dd58fd27ff9b00b7fd27f0b7b101551d7b100b7b15b7b750e110500b1,0xe0b1505005010010100b1051001151550b1055b755b7b75b755b7fd41cb75e00505757fd6135c05e00fd70101fd6f15f04f04fd6fe515f3e5105055fd7145e2,0xfd74c55ba500fd75f55fd7535f045e0fd7605578e077b78bdb7bdb7b755b778b76b7bd76bdfd41db7bdb7bd7b7b7787875757787678768fd61478787e1c055fd,0x6f1708fd27a8071c0f04f04c078fd6ff878715b15170fd70d5f04575fd7395787882728fd761788788755b75b755b7fd41eb75b7b75fd27655b75dc5e0454fd6,0x155e2fd7620505c8a4a4e0b0b0fd7365fd737aafd7155e0fd7335e1fd6fdfd754aa5e0fd76054ba5e085fd763fd7645fd7650505b155fd06df8644b7fd280ab7,0xfd280a4554fd280fd41faab7fd2805fd28044ba5b7f0ebaf0e464f35b76bab6a4fd472a4e1fd567fd616aa4fd6584fd69244ba44f14baf14464ce46bab6a5a4a,0xe24a5baf2cba4fd716aa5fd71f4fd726ba44ba4ba4fc7ba5fd768a4baab0f1fbaf1fa24dda2bab14babab75b7550050510155b1051f3e558fd241005e2b75b75,0x5b7fd420b75e0454fd6175c4454e0b0b0fd7005e0fd7175e2fd74dfd7555b05e04ba55fd7694ba56465fd2834ba46464fd76a405fd27b4150414bab1b1404ba1,0x4dd52425f1f4babafd06ffd34d44b7fd283c4b7fd283b74554fd283fd421b7b0b7fd2835445c44fd4734e2fd568fd6184b04fd6594e2554c4b0b0c454ba45fd7,0x84fd718545fd7204ba4ba44fd742ba54455b75b750055fd73efd73f55fd70455ba500fd76b5e1b75b755b7fd422b75b75e0757fd6195e0bf5e0fd6f25cccc55,0xfd7195e0fd73455fd7565cc55785e0fd7695fd76c78b7676b7bd78767678e0fd28458fd2857882728fd76f78e177b78bdb7bdb7b755b7bdfd423b7bdb7bd78b7,0xb7bd7878757578fd61a7878787787bf55fd6f2bfccccbf7887fd70e5cc57855fa8778e0fd770755b75b72525b7b75b1b75e02525050b150101e00b15fd77105b,0x1511b150015fd7105155fd71cb15e2fd74e57855fd77255fd7735785b1fd75e252b15755fd76855785dc0e0550dcb7b7dcfd24100fd7740fd241b1fd775b1b10,0xb11fd2415fd7765fd2411fd7774fd241ddfd2415fd77845ddfd241fd779fd77a5500f9cdce12dc2b1dcfd4bbfd506fd6eb2fd2502b1b10101e2b1b100b1b1fd7,0x35fd73afd743fd74ffd750b122b18fd7634ba4fd76c8fd77050050f5a060e060f5a0fd34f0e6353b20e33f5a350e360e210e0ce060e02020e080e0ba0e9f1a0e,0xfb05e10e1d3fce00b7f460b7b104554b1b100b7b15f464f464f465f465f46464f46560e140400b10e0b14fd694004ba004fd77b064ba0605040e34b1005b1004,0xf0f005840054fd77c4ba4ba4fd77d414ba414fc75b1004b1005b1024b1020e0f46fd35100f46f460b1b10f46e1b1b100b1b1f46e10e1fd4bc0fd50700b10e0b1,0xfd77e0ba00b10b10e2b10b1b100b1fd77cbabafd77fb10b108800b780b7bd0b755b778b76b7bd76bdb100b7bd78b7bdb7bd780e15050780678060b10e0878007,0x80e05b10b1b1008f0f00780e38b10078715fd2855178b1005785fd7805f20787802028b10e078008b100]) c l7 n7
 have l8_4:=lSF2 rd8_4 1531 rx7 (dH rP 5238 108 [0xfd286fd35200bdfd2860bdb10fd286bdfd286bd8bdbd8b1b100bdb10e1fd4bd0fd508080800b10e0b10b1b10b1b10b1080e18fd781f208b100b1800b1599b759,0x951151fd73d51f3e1e1754fd77c4578551b71f5a31fd7821e101031fd7830110c001151e1c051e0001151511a66b7a66511a5a11ae04baaa5fd7800a0a4ba0a0,0xa5fd28555aa5b7353b7aa5530301aa1e00a0a0a5fd784aa1515e0ae00a01e05fd7231513100305101e00011a599b759951151e2554ba455f20551e251e1c451e,0x2507054fc70405785b75b757751155fd27c511bf754fd77d45783b753300304bffd78554005a500bf1155bfb75b7bf5e015bf1e15155bf9f16969b2969f16b2f,0x9d00b29b2093019913fd424009f1639391e0009b23ce060e069b6113fd56902029b2389b23ba9b200b20ce01109010fd56a0e0b230b23fd6d100b2010e240fd7,0x8610011414fd7870401e06161f0e1106061b211b1f110e01e3ba1e089b2009b209b101e30011fd2879490e110100b21fd61c00101404001010e240b11001e301,0xfd288fd35400c5fd2880c5b101f0e161e061e30011fd288c5b0c50e11fd5690611061010010e01fd6960b00e011021b1010100100b10b00b10e021e581e0dd1,0xe1001e40101e16b61611bdf0e1e16b61611b2f1411fd27a1e32121e189b29e0b2bd9bd91e77949b29b291e779791e574471eaf291fd28914141fd6ef1e941484,0x41fd28911fd2894fd28994914114e004011a14fd788040fd7891e341e1014f401e001011f29fd35544f29fd289af29fd1e2a1f29fd2891fd289fd42511f29fd2,0x89d3fd28944baf29d3fd289464baf296a4fd474a1441fd56bfd61d114fd65a4fd69744ba44fd78a464ba461fd6efa1a11aa4baabafd78ba04baa0baf2c1fd78c,0x1e0fd78d11ba4114ba11bab14b61048bab0fd78e14ba1b0f1f124dd121e36161f0e1e06161b211fd27b1e32121e1ba9b29e0b2c49fd28a91e7d3949b29b291e7,0x49491e5c444ba1e8fa81e2b71fd28b17141514ba1e641e044fd28b9491fd28b11fd28b44040141144040fd6f211bf14fd78f100141f4011001e64118877b78bd,0xb7bdb778464bd761551bdfd42611b7bd7844bd787877876787617418fd61e1178787787704fd28440781551bf11bf74fd790478104b678117812124fd7911e64,0x1177814fd79214d14fd28c40044b100400b04e0ba4e0fd79014144ba14144fd2844e0fd28db0b0fd28d4fd28d94944b04e104004040404b144b0b54fd793b541,0x414144fd794b04b0040e0171fd789fd795f2c1ba1fd6f278fd136b7b7fd28efd15900fd7865500b100b17fd788bafd78bbafd78f78fd1e299fd28ffd16f00fd7,0x96441fd797fd798fd799fd6f2fd79a11b100b100fd356fd290b1fd291fd292fd292b1b1fd292fd292b1fd475fd4befd509b1b1fd698fd6d20505b1b10404b1b1,0xb3c3fd79bb3c3b1b11e2001e0b11e1b102001012021e1fd78c1e09b2009b209b101e1fd13b1e00011fd13b9490e11101b200b21fd61f001014040e01100110e2,0x40b11e5fd79c1010e11fd2931e2fd4d500110011001e1fd79d1e6001e0b1102021e0fd78d1e0fd293f6a00c5fd2930c5b10110011fd293c5b0c50e210e01fd69,0x90b00e3b00b110101e7f3e1e1b11e001e4ba1e19b29e0b2c09fd29491e2fd2941fd79e1e4c3949b29b291e2b21fd79f1e44949101e001e3c34fd7934c3fd79b1,0xe5f401e266fd2951664151e441414fd6e5441fd29611fd2964fd29694914114e004011a1040fd7891e3414f401e00101141fd6e4f40994400404fd6f20411001,0xe1b71f401714151e4417441f3df401e0f4041441e0441fd6f01fd6f3bf1e541e14fd7a0fd7a1c3f404c34f404fd4df4e0fd7a2c304c340c3fd79d114fd7a31e1,0xf3d1f401414fd6f0fd6f3fd27c1e24ba1fa84f3df6b44f3df40bff3df40f3df40fd42711f3df40c3f4044f40c3bf4fd4764fd56cfd620114fd65b4fd69a44fd6,0xd34bf11bfc344c3c3fd7a414fd7a51122fd297122fd78715001e1b0fd7a61e1781221e0b0fd78e1178f9efd2981fd299fd2999b091e0fd50afd5380b00110101,0xb00b1b0b11e3c3fd79d1e2c3fd7a4410e01401e041fd7a741dd1e0499f8d40040b140141fd7a81e14100122f8d12241dc001221e04ba114fd792441f8d1e041,0x101014b11e24fd7a540010fc226260e22e060e210e0f1a0e126220e080e0ba002fc20fcf2202002023232202e0032320020200202202e0002020e22020e4220f,0xd7a9fd7aafd7abfd7ac0202fd29afd35b00b7fd29a0b7b101fd29a55fd29a1b7fd254565f37b76d7b100b7b15b7b750e11fd4c005fd50b05fd7ad065f1a060b1,0xe0b15050e05001005dc02110010100b1050e01b1001b11fd7ae515fd7afb1b102025b1585ba5ba5850b101e06161fd29b1106061b2021dc110e21102021e2ba,0x1e089b2009b209b101e1fd29b1e00011fd29b9490e11101b20010e014040e010010e240b111001e4fd7b01010d3fd35c00d3fd29c0d3b104d3fd29c4b1b100d3,0xb1d3fd29c44bad3d3fd29c464bad360e140400b10e0b14fd69c04ba04fd7b1064ba060b1040e3400b1004f0f02b18400b04fd7b244ba4414ba414fd7b3b0b104,0xb10b0b1024b1020e078b7676b7bd78060678028f0f7800715fd7b478517802028b10e08800b780b7bd0b755b7bdb100b7bd78b7b7bd70e150500b10e08780780,0x50b10e38007b10057855fd7b577808b10fd35dfd29dc09fd29e9121c731fd7b6211c09fd7a99121031fd7b721e1010c01fd7b80101e1c01fd7ae1e1c017c04f,0xd7b24c0780c001c01e1c0e01e02211bf1fd7b911f9ffd29fa6fd2a06aafd2a0fd2a03232a6fd7aa6aafd69dfd6d432321e05a1ae04a50a0a4ba0a0afd7bafd7b,0xba11a0a0a0afd7bcfd7bdaa1fd7b91fd7bebffd7beae0fd7bffd7c02a2a01e022312231001c4fd7c11e10e0c4101e02211af87fd2a1c49fd2a2911c49fd7ab91,0xe5c415c44ba4c45fd7b51e0c4e01e2fd1f5322332237004bffd7c27bf840e0bfbf0fd7beabf22bf11fb7fd2a3bfb7fd2a4b7bfbffd2a4fd2a4bf7fd7ac7bfbff,0xd69efd6d51e0bf5fd7af5bf1fd7b0bfbf7447bfe011bf1fd7be1fd1f5bfbf78b7676b7bd78060678e0b1715fd7c3785188b10e08800b780b7bd0b755b7bdb100,0xb7bd7b7b770e150500b10e087070050b10e2807b100575577080fd16699c0fd24d99c01e2010f031f0c0101e1c017447fb8fd2a5121c7fd2a61fd7c42fd2a61f,0xd4281e0210fd7c51fd7c62fd56d1fd621110c001c01c01e0c0c01e120211fd7c71bf1fd7c811fd16766afd18a66a1e0a51aa5a4aafd7c9f0c0a0a4dd0a0fb9fd,0x2a7fd2a8afd429aafd2a8e02fd2a82fd56eafd622aafd69ffd6d6fd7ca2fd4e72a1a10a0a0afd7cbfd7ccaa1fd7c81fd7cdbffd7cdae02a21e3001001f03f0c1,0x22fd2a9122fd7ce0c4101e02211afd16899c4fd24e99c41e3c415445fbafd2a9fd2a91fd42a11fd56f1fd62311c41e0c4c41e2fd1ff7f0384007004f03f0cfd2,0xaa22fd2aafd4e022fd7cf0bfbf0fd7cdabf22bf11fd169b7b7bffd24f77bf1e0551bfbf7447fd364fd2aafd2aabffd42bbfbffd2aafd2aafd570bffd624bfbff,0xd6a0fd6d7bfe01bf11fd7cd1fd1ffbfbf0fd11c06060e560e210e0f1a0e22020e08060b60e0fd11c0fd3650e6353bd0e338370e7fd50c0e580ef4075570e1fd2,0xabfd36600b7fd2ab0b7b10b7fd2ab55fd2abb7b7fd254565f37b76b1b100b7b15b7b750e15fd4c205fd50d05fd7d0065f1a060b10e0b15050e0500b1005dc00b,0x110e2b1050e0b1b1005b1585e08b1b102025b1585b6515850b101e06161fd2ac1106061b2001dc110e21102021e2b61e089b2009b209b101e1fd2ac1e0001159,0x490e11101b20010e014040e010010e24b105b111001e4810108800b780b7b704554bdb100b7bd7447d344b70e140400b10e087070404005040e178e1bafd2ad4,0x574474e17040b0040e155a6b76aa5b7353b7a656aa553030aa15a1a11aa5a5fd7d1a4aa0a0ae05757e0ae00a05535b73300355fd7d205c4077c40055a5e09b,0x79c4b75959c45441551511c455fc8c4445c457557d344d1d34fd36744fd42dd33e043d14404804e1fd57100434c940e364fd15f44fd57343434ba04c934ce004,0x484e4fd7d44fd7d5040e03c9363c9363c9c9fa000c93c903303d1343fd42e00d1c934383cece003c93806314fd7d63f1a413fd57202024fd7d73b64b10e0600,0xc90ce03fd4c4030c90fd5740e0c930c93ba00fd6f4040e2408400fd7d84e180408d18bd80084fd7d984800b10e088bdb7bdb7b1bd8bdbdb7bdb78787b18e1080,0x4554b1b0b0b107804b18bafd7da5ba58b1b10b10e17b77b77e2574787878e1f0fb68877b784554bdfd42fb7b0b7bd7844bd7d344b747478fd627787878778747,0x4745457844ba74e17844ba7b044b048b14e0d1fd13c4b0b0fd13c4fd13cb44b440404b0fd6284e2b44b40b14fd7db04b14b140404f184004b0b54fd7dc4b54ba,0x414144ba14144fd7dd4004b54b54fd7de144fd7161414b04b04fd7df2424100fd2afd1d1b0fd4d600b00b0b10e0448b54ba4b58fd7e05b0fd7e114154dd1b01f,0xd369fd2afb0b0fd2afb0fd2af2b02b0b0fd6a2b0fd7d82b02b1b00505e04040b5b0b5b0fd7e215b0fd71f1b015b0e02b02004e0d14f0fbd4fd7e34b0b08448bd,0x949404c944fd7e40b04e39490fd70204fd6f64874878774e000b04e1fd7e544bab54ba4144ba14148b54b5b014144d1fd36a44d1f38c0d1f38d1b5f38d1f38bd,0xf38fd7e6fd7e7b5b5d1f38b5f38fd430b5b5d1f38f3844d1c04fd4774b5fd4a54fd7e84fd7e9fd7eafd7ebb5b544b5fd575fd629b5b54fd65c4e1b50fd7ecc00,0xb5b5fd6f5fd6f7c0b5fd793c0b5b5c08e0b5babab5fd7dcb5e0fd7ed4fd7eefd7efb5e24fd726bab5ba4fd7f0b0b54b5b5baf6db5d3fd2b0b5ba4b54fd7f1b50,0xbabab5c4ba0b5baf38b5bab5e0fd7f3b504bab54bab1b1f6dfd36b44f6dfd2b0c4f6dfd2b0f6db5f6dfd2b0b5fd2b0fd431b5b5f6dfd2b0d344f6dc44fd4784b,0x544b5fd576fd62ab5b54fd65d4e1b5fd6f8c4b5c4b5b5c4bafc8bab5fd7deb5e0fd7e2b5ba4bab54fd7f4bab0b54b5848440040480448004e0f3844fd7f544b0,0xb084bd44b7b04e1747fd6f948747e04e1144ba14fa8484b01414e2d1fd2b14b0b0fd2b14fd2b19494040b04e19490fd70204fd6fa4c04e0fd7da4e100b0b54f3,0x84b5004e0fc7b54b54ba44ba1414b04b0141449b29e0b2c09fd2b191e061fd2b1161e7fd2b1949b29b291e061b2161e74949101fd27a101e1fd6fb1e4c044fd7,0xda1e32121e2b110181e3ba1e4fc74d144004048044b0004e1b1044f3844144b0b0fc74fc744b7b04e4fd6fc4bf4e054e2ba4e0ba44bab04b044b0445f3746564,0xfd2544f1a46464fd7f6504fd28458404baba5fd7e142524fd7f7484fd77fb1b1404fd7f01fd073fd36c44b7fc7bfb7fc7b74554fc7fd432b7b0b7fc75fc744fc,0x75bf4fd4794e2fd577fd62b4b04fd65e4fd6a344fd6d8445fd6fd54fd794bfb0b0bf544545454fd7f04ba4fd7f4ba45fd7f844fd7f958e0d1b08b0b08b0b08bd,0x2b028080b08808082820b008070878774b0488b0b081515440e34b04ba0b02b0200fd145fd36d00bdfd1450bdb10b0bdfd145b08fd145b0b0fd1458b1b100bdb,0x1fd145b0b0bd0e1b00fd50e08fd53908fd7fa00b10e0b1fd7d40b000b10b000b00080e18e1fd7dcb0b0fd7fb8b000b0e0fd768b0b0fd7f8b0baf0f0e0b002b00,0x24f0fd34d3f0f4ba004fd7fc00b1ba40b104ba4e0fd7fdb0bab10e0244b1e0d3fd36e00d3f0f0d3f0f04d3f0f4f0fb100d3f0fd344d30e140400b10e0b140400,0xb1040e1b1b1ba400b044ba44fd7f9b0ba02402b1fd36ffd2b2fd2b3d1b0d1b0b0fd2b3b0fd2b3f28b0f28fd5710b00b0b0fd6a4b0fd7d50b000b008b0b10b00b,0xb1b04b04b044b0e344b08b140e32b04b04ba04b1b04dd0e0f28fd37000f28fd2b20f28b10b0f28fd2b3f28fd2b3f0ef286b0fd2b3f286b1b100f28b1fd2b3f2,0x8b0f280e1b00fd50f0fd7fefd57206b0fd7ff060b10e0b1fd6a10b000b10b000b0b102b1800b100b10b00b1b01b0fd800b01b0fd7e1b0fd7df00b1b0e3ddb1b0,0x8b0b10e02b00b1b0dd00fd246060e060fd2460fd3710e63d3340e334380e360e210e0f1a0e22020e0b60e0ce060ef20ba0ef104e10e1]) c l7 n7
 have l8_5:=lSF2 rd8_5 1531 rx7 (dH rP 5098 66 [0xf25fd37200b7f250b7b104f255f255f254f254f25565f2546b1b100b7b154450e14fd4c6004fd510004fd801064f1a060b10e0b14040e05b1004b1005dc00410,0xe24050e04b10e15b14fd8024ba4ba4fd7484b102025b1414ba4ba485040f25fd37300f25f250b1b10f25e1b1b100b1b1f25e10e1fd8030fd80400b10e0b1fd6a,0x50ba00b10b10e2b10b1b100b1fd802babafd748b10b109b2009b209b101e061fc3161e0fc31fc31e10011fc39490e111061b20611001b20e010e014040e01dc0,0x11001b100110e24b10b1b10e01102021e2ba1e08110e11e2ba1e0f201010fc3fd37400fc3fc30b1b101fc3fc31b1b100b1b1fc3e10e110b200b10e0b1fd6a60,0xba00b1010e2b1b10b1b110011ba1f20b10b10499bd49947744fd7f5144fd8024411411b044f38443d34f2534fd8054b0b0304034fd8060b040c004c0474874e0,0xb04e5fd7e54b74bd477477144fd748441f20411b0443483300304804a8004e2b0b084b04e0bf474874e1843f27363836380803bd8fd2b40330353f1c3fd434,0xf1cf27383738800383ce0631783f1a713fd5780202780e063b6780080ce03083fd51100fd5790e08380308050fd7960e2807fd807005755770805b75b75e2f,0xd7d97587585e015aafd808aa55b755b7fd435b75b75050fd62e5e1fd797050fd795a5a577fd809557857fd80a0055785e0fc805fd80bf1cfd37555b7fd285ab7,0xfd285ab755b7b7fd254565f37b76fd285fd436aab7fd2855fd285b7b7fd2855a5fd47aa5e2fd80c565f1a56fd57afd62faa5fd65f5fd6a755fd6d95a5fd704af,0xd798fd799a05baa0fd80df2cae2fd7d9a5588fd80efd80faa5fd8105fd811855f2058fd812fd813a2a25fd8145fd7818b15b65f201a05fd815afd816fd817a59,0x9b75995e0fd285447115758511fd8185e1b755b7fd437b75b75050fd6305e005ba077fd819005b3005b35fc875fd79a54c44fd81a5b378b375fd81b9b29e0b21,0xe061fd2b516c49fd2b691e759491e061b216b29b291e74949101fd27b1e001e32121e001b61e0811fd7051e454451e881e18bd8bd80080028b18fd8088fd8187,0x8807080088bdb7bdb7b1bd8bd8080b18e00b1b10fd81955fd81c770e1b18b17b1b108088fd81d878b17fd2b7fd37600bdfd2b7fd2b7f0ebd6fd2b7fd2b7bd60b,0xdb10fd2b7bdfd2b7bdb1b100bdb18bdbd8fd81efd57806fd81ffd820060e1fd4c80fd51200b10e0b18080e0b1e102fd8211fd822fd823fd824fd814fd82518e0,0xe02b1dc880b10b100b100b10b108b100b18fd826fd8278e00b108f18b4b4f18fd24cb4b4fd80744711fd828fd829fd82a7fd82b8fd8191e0fd809fd80efd80f,0xfd70efd81a11b122b100fd377f18f18b7f18b7b1f18e0fd49f0fd82c0fd57bb1fd631b1b1fd6a8fd6da0b1fd82dfd82e0b1e204040055b378bab3bafd25a7500,0x5b3fd82fb3fd830fd831b1b157815155fd8141715b75b750050b150e05f187b35fd8325b378522b752255b0155fd8105511522b10055b1b75b7b15e1b1050550,0x50b35b35fd8335b17b77b77e188f38b3788b178b30b358fd81178b387b3b38e077b78bdb7bdb7b38b78b7bd8fd834b3b355b3bdfd438b3b3b7bd8787b3878788,0xfd835b3b375b38fd632b3b378b308e008b3b35fd7075b3fd79bc0b3b3c0b38fc8b38b3e0fd836b3e1566b75665441551511fd826aa55fd7d255fd439b75b7b75,0x5b7fd6335e1050a4a4050fd795fd82f557857e05bafd83705055fc855fd7d1b75b75500505ba077ba005e199b75995441551511fd8275e1fd43ab75b7b75fd63,0x45e3ba4bac44fd8305b3785575b3bab35fd838fd839b3fc85b35fc8b3fd4ac5b35fd83ab305b350b388b3fd25ab3e0fd83b5b75b75e1bae0b35f205fa8b35b3b,0x3fd81dfd075fd37855b7fc8c4b7fc8b7b355b3fc8fd43bb3b3b7fc8c45fd47b5b355b3fd57cfd635b3b35fd660b355b3c4b3b3c4b3fd831b3e0fd8337b77b770,0x788b175fd8157857788b102007082028e100b780b7bd0b755b778b7b7bd7bdb100b7bd0e150507807800b10e08050b1008800870e17855fd83c7b100588b10e,0xbdb7b7bd80080b1b10ba55fd83d7700822bd8228441fd81681822b10088b1bd8f8ebd8b1880800b14ba048baba88780070e0fd130fd142f8ef8efd142fd142f,0xd130fd25a00fd25afd83e00b1b100fd130fd25afd25afd130fd25afd83f8e1f8e8bd8008b1baf0f8fd80bfd8178fd770fd81b80202b1fd142fd37900f8efd142,0xf8eb10fd142f8efd142f8eb1b100f8eb10e1fd4c90fd51300b10e0b10b10b10e1b100b19f02b46b469b21e0009b23ce0022b469b6113d8b46229b2389b23ba9,0xb2b4f02b2fd37ab4b4b2b4b20b43b41b49b42f07b42b4f023b43b40b40b411b49b412f07b42b4b23b4b23fd6dbb40b2fd70f01b20220040fd82c12211414f072,0x42b2b2b1b4fd214b41b4fa9b4fa9b4fd194b411b2b4b2b41b4b2b4b2b4b2b4b21fd6371101101b11e1b11f111e7b144fd82d0e21e0fd8401fd84111b1b120201,0x1fd84211221fd84344fd82bb4fd37bb4e0fa90b1b4b4b1fd214b4b41b4fa9b4fa9f0eb46fd214f35b46d7b1b40b4b1fa9b4fa9b40b1b4b40fd47cb4b41b4b2,0xb4fd844f14b46fd845ceb460fd57db1fd638b40b1b4b1fd6aab4fd6dcb401b1f110b11e20b101010b10b1b1fd7db0b1b1fd82e11b1dc020010011fd8461fd847,0xb1b10202b1b1fd8488fd849bafd84abafd84b8b10b10b4b2b4e0b211b4b41fa9b4b41b41b4fa9b4fd214b411b41b41fa9b44b411b4b41b2b4b41b41b4b2b4b2b,0x41b21fd639b411b414b44b41e2b1b11e3fd84c1e0fd84d11f111e9fd84e1e4fd84f44fd8501e1b4fd37cb4e0fa91b4fa9b4fa9b4fd214b4d7f11b41b4f11fa9b,0x4fa9b41b4b2b4fd851b4fd852b4f11fd57ef11fd63ab41f11b4f11fd6abb4fd6ddb41f111b11e2fd8531fd854f1111f0cfd855fd856fd857fd858f111f111090,0xb10e11b11f1101b10110e24b10b1b19b2009b21e0fd1311fd1311e50011fd13194911001b20010100b21fd63b001014040e11e3fd8591e0fd85a010e01e1fd85,0xb1e10100b10b10e2b1b101b10e2b1b10b1b1fd131fd37d00fd131fd1311fd131fd1311b1b100b1b1fd131e110b200b10e0b1fd6ac0fd6de010011fd85c1fd85d,0xb10b101e2b21e8b61e49b29e0b2b19fd2b991e55949b29b291e549491e5fd70a1e054451e6fd85e1e09b29e0b2bd9bd91e061b61bd1fd85f161e77949b29b291,0xe061b61b21fd860161e77979101fd8611fd862101b11e1fd7101e474fd7dc4781e581e481e5441c6fd2ba1e0fd2ba4fd2bab44b4144141fd63c114e0b44b41fd,0x8401fd84ca1fd8591fd7111040fd8631e741481e241e24f4d2121e121211fd065fd37e44c6fd2baac6fd2baa1c6fd2ba1c6cd11c6cdd3fd2ba44bac6d3fd2ba4,0x64bac66a4fd47da1441cdcd114cd4fd6ad44ba44fd864464ba461fd709a1a11aa4abaa04baa0bafd8651e34114114b61248b0cd14dd1b0cd124dd121e0fd2bbb,0x4b444b4b4404fd82b041ba241f4d1e2221e0441b7fd2bb1e0fd2bb4174141fd63d11441fd8411fd84dbf1fd85a1fd7121e541e541e27846764bd78767678704f,0xd86678401248b678181b17812124d91e08877b78bdb7bdb71551d2d911b7bd7844bd7878717418d9117878778715fd71351fd79cbf11bf74471e34811877814d,0x914416f4d61c6f4d1e0f4d4f4db44b41646144141fd63e114e0b44b41fd8461fd853a1fd85c11fd70ba1040fd8671e441e0414d91e2fd85e1e34141e021211f5,0x5fd37f44c6f4dac6f4da1c6f4d1c6cd11c6f4de044f4dc6f4d44c6a4fd47ea1441cdfd57fcdfd63f11cd4cd4fd6ae44fd6df4e21fd842fd84eafd85b1a11aa4a,0xfd82fa4fd716afd868fd8691fd85ecd118411484d9fd86ab0cd14cd1b0124121eafd86b1e4b1121e22121e1f4d9b29e0b2c49fd2bc91e7fd2bc949b29b291e2b,0x21fd6401e249491e7c44fd7de4fd830fd8311e781e1f37b4b444b4b4404fd70e041cd41f4d1221e0441b7fd13e1e0fd13e4174141fd64111441fd8471fd854bf,0x1fd85d1fd70c1e541e071e241e1226522b7110fd86c502e051b25e1322112121e001502211b25151b75fd380551e35e01121251e0261d8262d82e0d802321212,0x212e01323211d8001f1411001e12e061126221e2ba1e080202121e02212e01323201fd71b01102200b00511221e4212fd2bdfd38100c5fd2bd0c5b101f0e161e,0x61e30011fd2bdc5b0c50e11f140611061010010e01fd6af0b001b11011011010e010b00b10e021e302021e081e0ba1e0001e3010e1522b75225110e051fd71a,0x5e2151500101e10100115151551e151e10105151dd522b752250b05051cd51fd86d11515151715151e551e0551e151e25178b7676b7bd78767678708fd86e788,0x58cd88d91e08877b78bdb7bdb71551d2d911b7bd7b7b77878717518d911787e115fd71c51fd79dbf11bf78871e2581877181fd066fd38244b7fd2bec4b7fd2b,0xeb71e754451fd2be161e06c44fd47f41e74e11fd86f161e061e554ba45fd832101e001fd8701ea21ea21e021dd1518522b752250fd8715051d951fd872115151,0x5141a151e251e3551e151e2518877b78bdb7bdb71e461b61bd1fd873161e37b7b7787871e461b6181fd874161e37e111fd71d1e101fd875101e378fd7e08781e,0x2b11e121e481e42121e181e356615661a151e251e041e15821214dd1e0551551e05b7b72521551e05e025215a1050fd87611fd85e1e65151e05fd8722121e151,0x515151a1511fd85ef4d581151185812511cdb1fd132fd38355b7fd2bfab7fd2bfac6cd11b7cd5fd2bfb7b7fd2bf5b755b7a5fd480acdcd115cd5fd6b055fd6e0,0x5e2a11aab0a5a5fd71fafd877fd8785cd1b0cd1b0fd87912512cd1edfd87a1e22121e0cd1ed81e1fd2c0fd38455b7fd2c0c4b7fd2c0b71e35b7b75c45fd48151,0xe35e11e15b0fd7e2b05fd8331e2781e14dd212515151715151e271e041e0522b752250b05051cd1121241fd86d1155115b7115e01e351e19b29e0b2bd9bd91bd,0x1b61e77949b29b291e0b21fd87b1b21fd87c1e979791e0fd87d1fd87e1e1fd7271e474fd7e64781ea8fd87f1e381e5fd880fd385b2b2bdfd881fd882bdfd2c1b,0xd1bdfd2c21fd883fd43d11bdfd8848bdbd8fd458b2fd482b21b2b21fd580fd64211b2fd6628b28b21fd721fd728fd7821fd79efd7b611fd7c48fd7e3fd7e7fd8,0x58fd8341e2fd885fd88618fd87f81fd8871bd9bd91e061b61bd1fd87b161e19b29e0b21e37949101fd888101e1fd7291e0b299b21e174fd7e84781e2b2f901e,0x2121e181e781e779791e19b2f17fd385969b26b69b21e0309b23ce9011969b6113fd58112129b238963b69b29f17b2fd3869b29b29bdb2f90393919913fd43e,0x119f1739393fd45a9b23fd4839b2119b29b2113fd5821e19b2389b2389b215fd72a31b2311fd7c534fd7e93781e24b217b271419b299b29b29b291b21b61e779,0x79bd9bd91e0bd1f901bd1fd87c1e979491e0fd8891fd88a1e1fd72b1e474fd7ea4781ea8fd88b1e381e5f90fd88cb2bdf90b2fd88db2fd88eb21b2b21fd88ffd,0x64511b2fd8908b28b2f90bdf90bd1bdf901f90fd43f11bdf908bdbd81fd722fd72cfd7831fd79ffd7b711fd7c68fd7e4fd7ebfd8068fd8351e2fd891fd89218f,0xd88b81fd8931b2b21f2d1fd27abd1fd87d1bd9bd91e0b21fd888b21fd8891b29b291e2c01e1fd72d1e47fd7ec8781e0c001e2811fd72df3e1e281e37fd7ec4f3,0x84878f2dfd387b2b2f2dfd27ac0f2dfd27af2d1f2dfd27a1fd27af0ef2d6fd27af35f2d6fd27afd44011f2dfd27a8f2dbd8c0b2fd484b21b2b21fd894f14b26f,0xd895ceb26fd583fd64611b2fd6638b28b211fd701c01e2c01e1c088fd702c08811fd701dc11c001e2fd89618fd897fd8981212fd899f0c88fd702f0fc008e01f,0xd89a1bd99bdb299b211c01fd27a1c01f3e1e57c04f384878b2b21bd1fd2c331fd87e1e101031fd88a011010c01e1c01e27c08781e000118181e9fd89b1e3b61e,0x389b29e0b2bd9bd91e97949b29b291e979791e574ba4781e581e3fd2c4fd43d16116b61e1fd581fd64516116b61e001e0f0c101e021e58121dc11fd062fd388b,0x2b2fd062fd2c4c0fd062fd2c4fd0621e78fd062b08c0b2fd485b21e78b28b211fd7301e5fd7c78b0fd7edb08fd8361e6fd89c1e281e17994799774fd89d78418,0x1b6181e29b29e0b2bd9bd91e2bd1fd87f1e8b29b291e2b21fd88b1eefd7251ef20]) c l7 n7
 have l8_6:=lSF2 rd8_6 1531 rx7 (dH rP 3738 121 [0x44161b6b71fd88561551e05949b7949161b641fd89161741e0494949491fd896a115515445c044fd89e1e4414f201e578171e79b29e0b2fd2c59fd2c591e2fd2,0xc51fd8861e8b7949b29b291e2b21fd8921e0b21e649491e3fd7241e4fd89f4fd7264fd8a0fd8a11e8f20f201e581e18877b78bdb7bdb71b78b781bdfd44111b7,0xbd7447b744b787871787818fd647117877b277b247471881fd7b911fd7c874ba478ba4ba4bafd8a2181e0fd89c78848baf207814ba1b0141e1499bd49944fd8a,0x34c041d91e171e044121dcbd1fd88721e021d641fd8932110fd89a01fd7351481e022114fd14414ba1171e0b6646b64fd38944fd444b654363644a4fd18aa144,0x6fd584114e0b644116e1fd45d4e0fd5874e2ba64b634ba6343fd8a4454e354fd8a544fd14f443b6663b66e0b6b6fd38a66b66b6363636363fd445636b636363b,0xab6303f143ce30314b638663fd58542324fd8a63b64b631663fd45e636b636b63f1a63fd588636b636b63ba635343fd14f3fd7ca343545454e15445fd38bfd2c,0x6a6fd2c76afd2c7aafd2c7ba3ba3fd2c7a6fd8a76afd487aafd6b3ba3030aa15a1a11aa415abaf2c5ae04aa4ba0a0ae0fd89fbae0bfbaae00a0c4bafd16766f2,0xcfd18a66fd8a8441551fd7c911fd8a9541ae00fd38cf2ce0fd446f2cf2cbaf2cc1bac1fd45ffd489fd64bfd664fd6b4bafd8a4c1bac155fd7bcfd7cb44aba4ba,0xa4bafd868fd877fd8a0bae0fd8aabafd8abfd8acbafd8adabaababafd8aef2cf35c16c16f2cf0efd8afcec16c16fd8b0f14bae0fd7891fd80dfd285fd8b18a0f,0xd8b2f0ca2a2fd8b3fd8b4fd7958bae01a0c1fd38dc1e0f2caf2cc1f2cf2caf2cc1f2cc1f2cfd447aac1f2ce0c1baf2cc1afd460c1fd488fd48aafd4cac1fd514,0xc1fd589fd64caac1fd665fd6b1fd6b5c1bafd6e1c1afd736fd737afd784fd789afd7bdae0fd7ccababaabafd795fd867fd869aafd876fd878fd89efd8a1fd8a2,0xbabafd8aefd8aafd8abfd8b5fd8b6abafd8b7a1e2fd2c81e2b21ecb6b69b29e0b2fd2c89fd2c891e7b7949b29b291e749491e5ba4ba4bafd8ae1e5fa81e15664,0x4664a45a51141e04e0554b0b754b744b74747b04e17474554bf44fd8aa454517814fa854b0141e174747e247478474fd8b878848b6b68877b78bdb7bdb7bdfd4,0x48b7b0b7bd7844bd7b744b787878fd64d78787877874747fd7beb0b0fd7cd7447ba4ba4bafd8ab7844ba7b044b048fa85e06b76b0b75b7b75b72525656b05e32,0x52ab0a5ab0a5050fd8b517851578b05178157877441e34b04ba1b025211fd048fd38e55b7f2bab7f2ba15515f2bb7b7f2b5c6cd11b7f2bb755b7a5fd48ba1551,0x5fd53a55fd8b95cdcd115cd5e115a1ab0a5a11aa5fd768afd8acfd8b6118511581cd1e0cd588b0bafd08e1e0b0125124fd08ef244d3fd08e4ba4e0fd8baaba4a,0x114ba41ba1b0baf2b1e0244b1bab1f24fd38f44f24fd08eaf24fd08ea1f24fd08e1c6cd11f24fd08ed344f24a4fd48ca1441cdcd114cd4e11fd73aa1a11aa4ba,0xabafd8b71cd1e0cd4fd144bab0ba12412bafd390fd2c9fd2ca6b06fd2cab0fd449b0b0fd2cab0fd2ca6b06fd5846b06fd58ab0fd64eb0b0fd6b6b0fd8a56b06a,0xb0afd7c9fd7bfb0ab0afd8ad1b0f4d515b08b055b0fd8791b01b0e044b05f2b41e32b04b04ba14bab04dd1e06fd3916e0fd2c9a6fd2ca616fd2ca6fd2cafd2ca,0x66b0fd2ca66c6fd2cacdfd44a61cd6cdfd2ca6b06a6fd48d616fd5156fd8bbfd58566b0fd8bc66cdfd58bcdfd64f61cd6cdfd6b26b061fd73ba1a0b0fd8bda0f,0xd8bef0cafd7c011cdaab0afd83711b0cd12b0811cd11fd8721b01b0b0ddddb08b0ba1e02b01bab0dd19f08969b2969f08b2fd39299b29b2393919913fd44c119,0xf0839391e0309b23ce9011969b6113fd58c12129b23b69b23b69639391199113fd58d119b239b23ba91531311fd7ce34fd7f135fd83a1e24b214b25141151515,0x151e3515011fd89b1e25e0b79591159591e5ba4ba451e5554ba455fc81e25fd079fd39355b7fd27bc4b7fd27bb7b7f0e565f35b761551fd27bfd44d11b7fd27b,0x5b7b75c45fd48e55f14565ce561551fd58efd651115fd6665e11e25511c41e1c45babac4ba5115dc5011fd8bffd8c012125f0c505ba5ba581fd86b1e0fd87a1f,0xd89b515f2051ba11513100315fd27b10051e30011a5e09b791159591e9554ba455fc81e1c44ba451e25fd2cbfd39455b7fd2cbc4b7fd2cbb71e2fd2cb161e061,0xe35b7b75c45fd48f51e2fd58c161e061e35e11e201e001f0c1e15b0fd7f3b05fd83b1e021ef2081e0dd121e1dd11225122505101e05cd122115f2b5e09b79115,0x959115b0b05b051e3781e2741e2413f05363836383e083e25343fd44ff063f06f05343738830383ce3031783b6763fd58f72327831763b6783e2783f1a73fd59,0x737838737835fd74434fd7a23b03fd7cf34374545744774478484e27887884e00448484e0fd89d44bd44b7b0b0844747b04e077fd7454fd7464477144ba441f,0x40b011474414e184f2afd39544f2afd284bff2afd284f2afd284f0e464f35f2a64f2afd2844fd284fd450f2ab0f2afd2848fd28444fd2848bf4fd49044f14464,0xce464e1fd591fd6534b04fd6674fd6b744fd6e248e04fd73efd73fbffd7854bfb0b0bf884488404ba4fc741b0fd8c142b024f0c484f0f40414b04b04fd89d44f,0x2048fd8c244fd8c383483300344fd28470047884a8004e3b7bd4b0b0844747b04e077144fd748441f40411b01447bf4fd74744774e1848484e2848411244fd8b,0x87881718114e0b7bd4b0b08447474b0fd6544e2fd8c4bf4fd74941441771e144fd144744141487847fd2ccfd39644d2fd2ccbfd2fd2ccd24fd2ccd26fd2ccfd2,0xcc461d2fd2cc1d2d911d2d98448bf4fd49144fd58f464fd8c5461441d9fd592d9fd65511d94d94e20fd8c6fd8c7bf04f0c1fd740fd74abf1fd7a3bf11bf84481,0x14d94dd128e01e024dc4811d911fd86d14fd8b81f2048814187b77b77e28fd8c278858f2b7788b1121171821288f06877b78bdb7bdb7155178b7b7bd7d2d911b,0x7bd878717517877878d9117815fd74e51fd7a47887bf11bf115811871e188fd1441e04b74bd47744fd8c84bf144177118224422404804482241144b0b08448b0,0x4e2fd74f48448144ba148781171e04fd144f334fd144fd1444fd25f4e0fd8c94fd25f4bf1144118e1484e284fd8c38fd77044bafd08e812124f33fd39744f33f,0xd144bff33fd144f331f33fd1441d2d911f33fd144bf4fd49241441d9d9114d91fd743fd750bf1fd7a5bf11bf1e13f4526263838800383ce0031783f1a713d626,0x22782e063b678282e08023232322f3f2e0f45323202023283fd51622f3f2e08382328050b0022008fd7fa078b022575fd8b957872828e0fa5b08b0b0bd2b0277,0x8080b088282550780878b0b07e0b08788b0b081515b088b00e2b02b0208807b08b10022fa5fd39800fa5fd2cd0fa5b10b0fa5fd2cdfa5b1b100fa5b1fd2cdf0e,0xfa56b0f35fa568fa5b08008008b00fd51700b10e0b1fd8caf1406b0ce0680800b1fd7710b1b00b10e0b18e008b0088b000b0b01b0fd772b01b0fd8cb8b0b08b0,0xb102b0b10280b0088b0f0f0e025e0b7b75b0b7b72525e1b055252ab0a5050fd8ccb051781578b057e055785b01e2b02521551755f2b1122fd068fd39955b7fd2,0xceab7fd2cea1551c6cd11b7cdb7fd254565f37b765b7b75a5fd493a1551cdcd115cd5fd8cd565f1a565e115a1a11aa05fd772a0fd8cefd8cfab0a51cd1e0cd58,0x8185158b0cd125dd1251b01585b61e021225122505101e05cd1221215f2b11785e09b79115959115b0b05b051e2781e27841e241e16161fd2cf1e06161b2101f,0xd8d01e001e32121e0211b61e18b19b29e0b2c49fd2cf91e75949b29b291e749491e554fd7fb45fd83c1ea81e13d6263d6262d6d6fd39a22d62d6023232322df2,0xe0d632323ddd6003f143ce00314fd8d13f1a413826224d63b64b12e06020232322df2e0d632d63ba20fd77404022004fd7fc08fd83e422df44fd8ba44fd8c982,0x42fd2d0fd39b00f36fd2d00b1e0fd2400fd2d0f0ef366fd240f35f366fd2d0f36fd2d0f36b1b100b1b1fd2d0f36baf360b100fd4940fd8d2f1406fd8d3ce06fd,0x4cd0fd51800b10e0b1fd6b80ba0b1b1dd0b1fd7750b1b10b10e0b10b1ba0b1b1fd8d41fd8d5fd778fd8d6fd8d7fd8d81b1b10202b180e02b1e08b100b1fd8a3b,0xabafd8c8b10b10fd06afd39c44b7fd2d1bfb7fd1f1b71fd2d155fd2d114fd254565f3746d2d911b7d95445bf4fd49541fd4ce44fd51914fd8d9464f1a46d9d91,0x14d94e115fd77651fd7a8405fd778504fd8dabf11bf54454dddd1d91e0d914ba1ba44d91212581e024b14851419b29e0b2c09fd1df91e061b61fd2d21fd8db16,0x1e1fd2d21e4fd2d2949b29b291e061b61b21fd8dc161e1b21e44949101fd8dd101e1fd7771e4c04fd7fd4fd83dfd83f1e32121e3b1b1121181e6ba1e5]) c l7 n7
 have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa (LNa l8_3 l8_4) (LNa l8_5 l8_6)))
 have l9:=lSF2 rd9 427 rx8 (dH rP 2982 103 [0xb6bee0b6beb6beb6beb6befd2e3b6f0bb6bebeb6beb6beb6bebef91b6beb6bebef41b6bef70b6f0bb6bebef47b6beb6bef48f30f4ef92f71f0bf0bf73f39f31f,0x88f50f51f0bf0bfa1fa2f3cf32fa3f89f0bf6cf0bf5efd2e3c7bec7f8ab1c7f0eb1fa4c7f74c7c7bebefd2fec7f42c7b1bef52b1f4abef4bbededeb1b1bedef5,0x3bef5fbeb1f8bb1fd306b1b1deb1b1f75b1f54b1f76deb1b1def60f93fd30cfc9deb1deb10b1b6b6b1be0b6b6be00b6be0b6b10beb6beb6b1b100b6b1beb6beb,0x60b1be0b6b60b1b1f4c0b1b1f940b10b10b10b10b1b1fca0b1b1f610b6b10b10b6be0be00b10e0b1be0be00b10b10e2b10b1b100b1fbdf95f62f78b10b10cef0,0xe0b6e00be0b1b10b6b6cef140f79cef140faa0f140b10b10fabcef140f96cef140facb6bebef9100beb6be0b6be0beb6beb6bef5200b6bebeb6beb60b10b60b6,0xb1be0be00f630e0bebe0be00fad0f7a0e2f430f7bf7c00f7df7ef7ff80f64f650fae01beb6b6bebe1b6b6beb6e0bebeb6beb61b6be1bef4a11b6bebeb6beb6b2,0xf66be1b1fd329fd32a1f14fd32bb11b6b61faf1b11b11fd32d1fb0f97fd3301f67f81f98beb6beb6e0beb2f661b6bef8211b6bebeb6beb61f68f69f831fb1fb2,0x11f84fb3f99fb4f9a1e2fd33f1fcbfb51fd3421bebeb6e1b2beb2f66bef1ab1b2fccf1af14b2b1b6e0f1afd344b2b1f07b1b2fd345f1af85b2fd347f1afb6b2f,0xd349b6bebef41b6b6beb6bebeb6beb6b2b6beb6bef4bb6beb6bebeb6beb6beb6beb6b2f66b6e1bebefcdb6beb6bebeb6bebef9bb6b2f86fd34df9cb2fd34ffce,0xf07f07fd351fd352f9dfd354fd355b2f07b2fd356b2f6ab2f6bf9ef07fcff072befd35bfd2e32b62be2b6bebe2bebef702c72be2c7befd2d402be2be2be22de2,0xe0bebe2be22b1b10b12fd35c0f142b1fd35dfaf2f9ff87fd3442fb72b6b6fb8fb92fbafd364f1f2fd3650b12be0f632b1bef822bebefcd2be2b6b12b12b6bee0,0xfd3662bebefd3672be0fa00fd36902de20fd36a0fd36b0fd36cdefd36d22dedefd36efd36ffd370fd371de2de2fd2d5fd372c7fd2d5c7fd2d4b1c7fd260b1fd2,0xd5c7fd2d5c7c7deb1b1c7defd2d5c7fd2d5c7b1fd373fd374b1fd375fd376fd377fd378bee0fd379fd37afd37bfd37cb1fd37db1fd37eb1b1deb1b1fd37fb1fd,0x380b1fd381defd382b1b1dedefd383fd384fd385fd386deb1deb1b6b6beb6b6beb6beb6b1b6beb6bee0deb6beb6beb1b6beb6beb6beb6c7deb6b1b6bebeb6beb,0x6b1fd387b1fd388b1e2fd389b1fd38adeb1b1defd38bfd38cfd38dfd38edeb1deb18beb6b6bdbeb6e0bebef47b6b6beb6bebeb6beb6beb6beb6bef53b6dfb6be,0x8b6bdb68fd38fbe8b1fd390fd3918f14fd392b18fb0fd393fd3948f85fd395fd3968fb9dfb18b1fd397fd398b6e0beb6beb6beb6beb6befd366b6dfb6beb6b6b,0xe8fd38fb6b6fd399fd39afd39bfd39cfd39ddfdffd39e8fd39ffd3a0fd3a18fd3a2fd3a3dfdffd3a48fd3a5fd3a6fd3a78fd3a88dffd3a98babeb6e18be8fd38,0xfbebab18fd3aabaf148b1baf678fd3abbafb68fd3acbaf1f8b1bab18fd3adb6e1beb6e0bebeb6beb6beb6beb6bef5fb6beb6be8b6bab6beb6beb6beb6bebef9b,0xb6befd367b6beb6be8fd38fb6e1befd3aefd3affd3b0fd3b1fd3b2f3ff3ffd3b38bafd3b4ba8fd3b5fd3b6f3ff3ffd3b78bafd3b8ba8fd3b98baba8fd244f480,0xfd244fd2440b1b1b6b1fd2440b60b1b101fd244fd2441b1b100b1b1fd244e10b10b60fd3ba0b60e110b200b10e0b1fd3990fd3ae00b1b11b1fd2d60b10b10b1,0xb10b1b1fd3bb0b1b1fd3bcb1b1fd3bd0b11b10e2b10b110011fd3be1fd3bfb10b10c8f30dcc8dcfd2d7b1dcfd276dcfd2d7fd2d7dcfd2d7fd2d7dcfd2d7fd2d,0x7dcb6fd276f0edcb6fd2d7f8bdcb1dcfd2d7fd2d7dcfd2d7dcb1c8fadb1f68f69c8f86fd34dc8fd3c0fd3c1c8b6fd3c2f14c8b6fa0fd37db1b1c8fd387fd39ac,0x8fd3afc8b1b1fd3bdb1b1fd3c3fd3c4fd3c3fd2d6fd3c4b1b1f11b1f11b1b1fd3c5b1fd3c6b1e0fd3c7fd3c8b1b1fd3c9fd3cafd3cbfd3ccfd3cdfd3cefd3cff,0xd3d0fd3d1fd3d2b1e1fd3d3fd3d4fd3d5fd3d6fd3d7fd3d8fd3d9fd3dafd3dbfd3dcfd3ddb1fd3deb10b1b1b60b6b1fd2d80b10b60b60fd3df0b1e1fd2d70b10,0xb10b10b10b1e0fd3e0fd3e10b1e0fd3e2fd3e3f5af4e00f5afd2d80b1b10fd2d8f5afd2d8f5ab1b100b1b1fd2d8f5afd2d8f5a0e1f830f9c00b10e0b1fd39b0f,0xd3b000b1e2fd27100b10b100b10b1b100b1fd3e4fd3e5fd3e6fd3e7b10b101f0ef8db61b6fd2d6fd2d61f14b2b61b6b2fd3e8fd3c3fd3c4fd2d71b1b11fbe1b1,0x1b11fd3ea1fd3ebfd3ecfd3ed1fd3eefd3effd3f0f16f92b2b2f8dfd2d6b1f8dfd28ff8d1fd2d6f8dfd2d6fd2d61fd2d6fd30611f8dfd2d6fd2d6f8dfd2d6f8d,0xb1b2f7ab21fb1b2b2fd34f1fd369fd37e11b2fd388fd39cb2fd3b1b21b1fd3c3fd3c4b1b1fd271b111b1b1fd3f1b1fd3f21fbf1e0fd3f41fd3f5fd3f61fd3f7f,0xd3f8fd3f91fd3fa1fc2f7100c7fd2d90b1b1b6b1fd2d90b60b1b10fd2d9c7fd2d9c7b1b100b1b1fd2d9c7fd2d9c70b10b60fd3fb0b60e1fb20fce00b10e0b1fd,0x39d0fd3b200b1b10b1b1fd3fc0b1b1fd3fd0b1b10b1b1fd3fe0b1b1fd3ff0b10b10b1b10b10b10b10b1b100b1fd400fd401fd402fd403b10b10b1f0e0b6b1b60,0xb10f140b60b60b10b1e0fbe0b1b1fd3d40b10b1e0fd4040b1b1f1f0b1f5cf7300c7fd2da0b1b10fd2dac7fd2dac7b1fd2dab1f7500b1e0fd2dac7fd2dac70e1f,0x840fd35100fd36ab1fd37f00b10b1fd39e0fd3b300b10b10b10b10b1b10b10b1b100b1fd405fd406fd407fd408b10b10fd11cf3900bdfd2db0b1bdb6bdfd2db0,0xb60bdb10fd2dbbdfd2dbbdb1b100bdb18bdbd80b10b60fd4090b60e1fb30fd35200b10e0b180800b1b10b1b1fd40a0b1b1fd40b0b10b10b10b18b1fd2dc0b10b,0x10e1b1b1fd40c0b18b1b100b18fd40dfd40e880b10c9f31f0fc9f0ffd2ddb1f0ffd28cf0ffd2ddf0ffd2ddf0ffd2ddf54f0fb1f0ffd2dde0f0fbafd2ddf0ffd2,0xddfd2ddf0fb6baf0ef0fb6b1c9f43b1f99c9f9dc9fd36bfd380b1b1c9fd389fd39ffd3a0c9bafd3b4c9fd40ffd410c9b6baf14c9b6b1fd3c5b1fd3f1b1e3fd40,0xcb1b1fd411fc0fd411fd2dcfc0fd413b1b1fd414fd415fd416babafd417fd418fd419fd41abafd3d8bafd3eefd41bfd41cfd41dfd41eb1bafd41fb1fd420fd42,0x1b1b1baf1fb1e20b1b1b60b6b1fd2de0b10b60b60fd4220b1b10b1e0fd423fd4240b1e0fd425fd4260b10b10b10b1e0fd2ddfd246f8800f25fd2de0b1b10fd2d,0xef25fd2def25b1b100b1b1fd2def25baf250e1fb40fd35400b10e0b1fd3a10ba00b10b10e2b1e2fd2adb100b1fd427babafd428b10b108f0ef18b68b6bdfd2dc,0x8f148b68b68fd429fd411fc0fd2dd8fd3ebfd42afd42b8fd3dcfd42cfd42d8fd404b1b18b1fd42efd42f8b1b1f27f5088f18fd2dcb1f18fd28ef18fd2dcf18fd,0x2dcf18fd2dcf76f18b1f18fd2dc8fd2dcf18bdfd2dc8b18f7b8f9a8fd3558fd36cfd3818b18fd38a8fd3a288fd3b58b1fd3c6b1fd3f2b1e18b1fd411fc0b1b1f,0xd2adfd430b1b1fd4318fd432fd433fd434fd43588fd436b1fd437fd4388f02f51b2b2f18fd248b1f18fd248f181fd248f18b6fd248fd2481b61f18fd2481c7de,0x11f18fd248fd248f18fd248f18b1b2f7cb21fafb2b6b2fd4391b61b2b21defd36ddefd38211deb2defd3a3b2fd3b6b21b1fd43afd43bfd43cfd43db1b1fd43ef,0xd43f1fbe1fd3c7fd3c8b11fbfb111b1b1fd413b1fd4301b1b11fd440fd2471fd441fd442fd4431f1ffd444fd4451deb11b11fd4401fd446fd4471fd448fd449d,0xe1de1fd247fd2471b6d8b61fd247fd44afd3441b6d8b61fd44bb1b11fd44cfd44dfd3d41b11b1b11fd440fd248fd44efd44f1fd450fd451f1f1fd452d8fa1d8e,0xfd247b1d8fd247b11d8fd2471c7de11d8fd247fd247d8fd247d8b1d8f7db11d8fd3561dede11d8defd3a4d8fd3b7d81fd3c9fd3cab11fd3f4b111b1b1fd414b,0x1fd4311fd4401b11deb11fd453fd4541fd455fd456de1de1f17fa2b2b2bdfd2c2fd2c2bdfd2c2bd1fd2c2bdb6fd2c2bebdfd2c2fd457fd4581b61bdfd2c21fd2,0xc2f6011bdfd2c28bdbd8fbdb2f7eb21fb0b2b6fd459beb2fd45afd45bfd45c1b61b2b21fd36efd38311b2fd38b8b28b21b1fd45dfd45efd45fb11fd3eb1fd3cb,0xfd3ccfd3e41fd3f5fd40011fd4058fd415fd416fd4278fd4321fd460fd2df1fd4411b11b11fd4618fd462fd2e01e1fd463fd464fd4651fd4608fd46281fd4661,0xb6f3cb6e0fd2e1fd2e1b6fd295b6fd2e1b6fd2e1b6fd2e1f93b6cdb6fd2e1e0b6bafd2e1b6fd2e1fd2e1b6b6bafd254b6b6f95b6f7fb6fd33fb6f6ab6fd36ffd,0x384b6cdb6fd38cfd3a5fd3a6b6bafd3b8b6fd467fd468b6b6bafb6b6b6fd3befd3cdfd3e5fd3f6fd401cdcdfd406fd40dbabafd433fd469b1bafd3d8bab1fd46,0xafd46bfd446fd447cdcdfd453fd454fd463fd464fd465bafd46cfd46dfd46efd46dfd2e0fd46efd46ffd470babafd471cdfd472fd473bab1baf1fcdb1bafd2df,0xfd46c1fd2dff08b61b6fd2dffd2df1f67b2b61b6b2fd4741b1fd475fd4761fd3eefd477b11fd460fd2c21f1f1b11b11fd478bafd46cfd2e1f08f32b2b2f08fd2,0xdffd2dff08fd2dff081f08fd2df1fd2dffd30c11f08fd2dffd2dff08baf08f62b2f80b21b2b21fd370fd38511b2fd38dfd3a7b2bab21fd3cefd3e61fd40211fd,0x407fd40ebafd417bafd434fd4351fd4481e0fd4551fd460bafd46cf20e0fd4791ba18fd254bdb68b6bdfd2e08f858b68b68fd47a8b1fd47bfd47c8fd3dcfd47d,0xb1fd46dfd46efd2e18fd44fd9b18b1fd47efd47f8fd462fd2c2f05fa388bdfd2e0fd2e0bdfd2e0bdfd2e0bdfd2e0bdfd2e0fc9bdd9bdfd2e08fd2e0bdbdfd2e0,0x8f788f648fcb8f6b8fd371fd3868d98fd38e8fd3a888fd3b98fd3bffd3cffd3d0fd3e7fd3f7fd3f8fd403d9d9fd4088fd418fd4288fd449d9d9fd4568fd462fd,0x46dfd46ef20e08fd480d9fd481fd4828f45f8988f2bfd24ab1f2bfd24af2bfd24af2bfd24af2b8fd24af2bb6bdfd24a8b6c7def2bb1f2bfd24a8f2bbd8b18f65,0x8fb58f9e88fb98b68fd4838b6dede8b18de8e1b1fd3ddb1fd3f98b1fd484fd485b1b18fd404b1e18fd41dfd41eb18fd4368fd441fd486fd487fd488fd4898fd4,0x4fdeb1b1de8fd46ffd470fd4798fd480f1ff1ffd2498b1e1def1ff1f8b1ddfd249dcb6dcb6fd249fd249ddf1fd6b6d6b6f1ffd48ab1b1f1ffd48bddf1fb1b1dd,0xf1ff1ffd48cddf1ff1ffd48df1ff1ffd24ab1e0d6f6cdcd6dcfd249b1dcfd249dcfd249dcfd249dcc7dedcb1dcfd249fd249dcbadcb1d6faeb1fd342d6fcfd6d,0xedeb1b1d6defd3a9d6bad6b1fd3deb1fd3fab1e2bafd41fb1fd437fd438deb1b1defd466bafd471bafd481fd482f1ff1fb1e1dd]) c l8
 have l10:=lSF2 rd10 29 rx9 (dH rP 65 62 [0xbefd2e3bee0fd2e2fd2e2befd2e2befd2e2befd2e2befd2e2f91bedebefd2e2fd2e2befd2e2bef41bef70bef47bef48bef30f4ebedebef92f71bef73bef39f31,0xf88f50f51dedefa1fa2f3cf32fa3f89dedef6cf5ef8afa4f74fd2fedef42de]) c l9
 exact lSr2 rB l10
def T_raw:=39141581151801088
def wit:Circuit:=⟨[⟨.or,[1,3]⟩,⟨.and,[6,4]⟩,⟨.or,[2,7]⟩,⟨.or,[3,5]⟩,⟨.and,[0,1]⟩,⟨.and,[10,4]⟩,⟨.not,[11]⟩,⟨.or,[2,9]⟩,⟨.and,[3,5]⟩,⟨.or,[12,14]⟩,⟨.and,[15,8]⟩,⟨.not,[16]⟩,⟨.and,[17,13]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=32) (p1:=50) (p2:=51) (p3:=59) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_128042__k13
theorem PEqualNP.Outside.V_meta_128042__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (39141581151801088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (39141581151801088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128042__k13.upper, PEqualNP.Outside.V_meta_128042__k13.lower⟩
