import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128084__k13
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


def WD:=[[0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xf000f000f000f00,0xffaaffaaffaaffaa,3435973836,0xaa00aa00aa00aa,0xffccffccffccffcc,0xcc00cc00cc00cc,4289396650,0xffffffffcccccccc,0xeeeeeeeeeeeeeeee,0x3322332233223322],[4291624908,0xfffff0f0fffff0f0,0xffaa0000ffaa0000,0x4444444444444444,0xee00ee00ee00ee,0xff000000ff0000,0xfcfcfcfcfcfcfcfc,0xcccc0000cccc0000,0xcc00cc00cc00cc00,0xffffff00ffffff00,4294901760,4278255360,0x3333303033333030,0x3030303030303030,0x8888888888888888,0xffffccccffffcccc],[0xff000000ff00,0x3300330033003300,0xafaaafaaafaaafaa,0xcc44cc44cc44cc44,0xfff0fff0fff0fff0,0xcceecceecceeccee,0xf0f0f0f0fcfcfcfc,0xff000000ff000000,0xfafafafafafafafa,0xfaa0faa0faa0faa,0x2222222222222222,0xa0aaa0aaa0aaa0aa,0xaaaa0000aaaa0000,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0,0xff00ff00ffccffcc],[0xff44ff44ff44ff44,0xffaaffaa33223322,0xffffffffffff0000,0xffcc0000ffcc0000,0xffffaaaaffffaaaa,0xcc88cc88cc88cc88,0xffcc0000ffcc,0xf000f000f000f0,0xffff0000ffffff00,0xffff0000cccc,0x5050505050505050,0xffffffffff00ff00,0xa0a0a0a0a0a0a0a0,0xc0c0c0c0c0c0c0c,0xffffffff00aa00aa,0xf000f00cfcccfcc],[0xffffffff00cc00cc,0xf0f0f0f0f000f00,0xaa00aa00aa00aa00,2947198890,0xffff0000cccc0000,0xff00f000ff00f0,0xffaa0000ffaa,0xaaaa0000aaaa,0x5544554455445544,0x44cccc0044cccc,0xf0f0f000f0f0f00,3431517320,0x4444cccc4444cccc,0xff00cc00ff00cc,0x5555505055555050,0xffff000033330000],[0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a,0x5500550055005500,0xffffffff0044cccc,0xff00ff0033003300,0xf0a0f0a0f0a0f0a,0x3333330033333300,0xf0f00000f0f0000,0xcccc0000cccc,0xff88ff88ff88ff88,0xf0fcf0fcf0fcf0fc,0x5555000055550000,3486306252,2863311530,3435921408,0xf000f000f000f000],[4291624704,0x33cc33cc33cc33cc,0xfcc0fcc0fcc0fcc,0xf0f0c0c0f0f0c0c,0xaaaaaa00aaaaaa00,0xcccccc00cccccc,0xffff000000ff0000,4289396480,0x3333222233332222,0xbbbbaaaabbbbaaaa,2290649224,0xffffffff44444444,0xcccccccc00cc00cc,0xff00ff00cc00cc,0xff000000ffcc0000,262803370],[0xffaaff00ffaaff00,4289331200,0xafaa0000afaa0000,0xcfcccfcccfcccfcc,0xffff000000aa0000,0x3322ffaa3322ffaa,0xff550000ff550000,0xcccccccc44444444,0xcccccccc00440044,0xf000f0003000300,0xffffffffaaaa0000,0xc0ccc0ccc0ccc0cc,0x5550555055505550,0xff22ff22ff22ff22,0xaaaa8888aaaa8888,0xff00aa00ff00aa],[0xaaaaa0a0aaaaa0a0,251662080,0xeceeeceeeceeecee,0xffff000000550000,13369548,0xaaeeaaeeaaeeaaee,0xffffffffaaaaaaaa,0xffccff00ffccff00,0xffff000000cc0000,4287168392,0xaaaaaaaa22222222,0x3330333033303330,0xbbaabbaabbaabbaa,0xeeaaeeaaeeaaeeaa,0xffffffff88888888,0x2322232223222322],[0xff330000ff330000,0x22aa22aa22aa22aa,0xdcdcdcdcdcdcdcdc,0x3333000033330000,0xf000f000f0c0f0c,0xffffffff33223322,0xffff000000330000,0x5454545454545454,0xfafa0000fafa,0xfaa00000faa0000,4008636142,0xaa00aacceeccee,4294967040,0x5555550055555500,0xaaaaaa00aaaaaa,0xff00f000ff00f000],[0xf0f00000f0f00000,0xf0f0fafaf0f0fafa,0xf0f05050f0f05050,0xffff000055550000,0xffaaffaacc88cc88,0xccccccccffeeffee,0xffffffffcc44cc44,3427060804,0xff00ff00ffaaffaa,857879330,0x4c4c4c4c4c4c4c4c,0xff55ff55cc44cc44,0x4c444c444c444c44,0xff000000ffaa0000,0xaaffaa00aaffaa,3438202094],[4291559424,0xaaaaaaaaeeeeeeee,0x7070707070707070,0xfc00fc00fc00fc,0xaa88aa88aa88aa88,0x88aa88aa88aa88aa,0xaaaafafaaaaafafa,0xffffffffa0aaa0aa,0xffff0000ffff0f00,0xf000000cfcc0000,0x3232323232323232,0xa8a8a8a8a8a8a8a8,0x7700770077007700,0xff003300ff003300,0xbabababababababa,0x3300300033003000],[0xfcfcdcdcfcfcdcdc,0xffff000088880000,0x55ffff0044cccc,0xffaa0000ffaaff00,0x7777000077770000,0xf040f040f040f04,0xffaaffaa00aa00aa,0xffeeccccffeecccc,0xffffffffffaa0000,0xffffffff22222222,0x33aa33aa33aa33aa,0xffccffcc00000000,0xffffffffcccc0000,0xf0faf0faf0faf0fa,0xf0f0f000f0f0f000,0xf0000000f00],[0xcc880000cc880000,0xccccccccffccffcc,1145324612,0xfaaafaaafaaafaaa,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0xffff8888ffff8888,0xfff00000fff0,0x5555444455554444,0xffa0ffa0ffa0ffa0,0xf0fff0f0f0fff0f0,65450,0xffffffff00ee00ee,0xf0fef0fef0fef0fe,0xf000f000f0a0f0a,0xffff000000cc],[0xff880000ff880000,0xaaaaaaaaffaaffaa,0xffaaffaa00000000,0xcfcc0000cfcc0000,0xecececececececec,0xf0c0f0c0f0c0f0c0,0xffffaa00ffffaa00,0xffffffccffffffcc,0xccccffccccccffcc,0xeecceecceecceecc,0xccccc0c0ccccc0c0,0xf0f0a0a0f0f0a0a,0xf5f0f5f0f5f0f5f0,0xdddddcdcdddddcdc,0xff00ff00ff88ff88,0x44ffcc0044ffcc],[0xf0f4fcfcf0f4fcfc,0xf0f00000f0f0f0a,0xfaa0faa03220322,0xcccccccc0044cccc,0xffff0000ffffffaa,0xff00ff00ffccff00,0xccaaccaaccaaccaa,0xf0a0f000f0a0f00,3435986892,0xcc00cc00cc88cc88,4280483618,0xffffffffcc88cc88,0xffff0000aaaa,0xaa22aa22aa22aa22,0x5555555544444444,0xffffffffffccffcc],[0xeaeaeaeaeaeaeaea,0xe0e0e0e0e0e0e0e0,0xfcccfcccfcccfccc,0xf2f2f2f2f2f2f2f2,0xcececececececece,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xff30ff30ff30ff30,0xf0a0f0a0f0a0f0a0,0xffffcc00ffffcc00,0xcccccc00cccccc00,0x3300ff003300ff00,0xf0f0c0c0f0f0c0c0,0x88008800880088,0xff0fff00ff0fff00,0xcccc8888cccc8888],[0x55ff50f055ff50f0,0x88888a8a88888a8a,0xddccddccddccddcc,0x88cc88cc88cc88cc,0x3333202033332020,0x3033303030333030,0xf0ff0f00f0ff0f0,0xf0f0a0a0f0f0a0a0,0x44ff444444ff4444,0x88888c8c88888c8c,0xffff0000a0aa0000,0xccccffeeccccffee,0x5f5500005f550000,0xffaaffaaff22ff22,0xffaaffaaffaa0000,0xffaa3322ffaa3322],[0x322032203220322,0xf0c0f000f0c0f00,0xff000000ffcc,0xafaaafaa23222322,0xcccccccc40444044,0xcc88cc00cc88cc00,4282711876,0xcccccccceeeeeeee,0xf0aaf0aaf0aaf0aa,11141290,0x8c888c888c888c88,0xaaaaffaaaaaaffaa,0xaaaaffeeaaaaffee,0xffffffffc0ccc0cc,0x44cc44cc44cc44cc,0xcc000000cc0000],[16711680,0xccc0ccc0ccc0ccc,0xaaa0aaa0aaa0aaa,0xff00ff00ff00ff0,0xe0e0e0e0e0e0e0e,0xfa00fa00fa00fa,0xccfcccfcccfcccfc,0xf8f8f8f8f8f8f8f8,0xffff0c0cffff0c0c,0xffff0000ffff00,0xf050f050f050f050,0xff0cff0cff0cff0c,0xee00ee00ee00ee00,0x55005f0055005f00,0x2222202022222020,0xccffc0f0ccffc0f0],[0xcc00cf00cc00cf00,0xf5f5f0f0f5f5f0f0,0x50f050f050f050f0,0x33003000330030,0xffffa0a0ffffa0a0,0xffff0a0affff0a0a,0xffccccccffcccccc,0x8b8b8a8a8b8b8a8a,0xf3f3f0f0f3f3f0f0,0xffff5050ffff5050,0xe0eee0eee0eee0ee,0x4f444f444f444f44,0xffff4444ffff4444,0x4455444444554444,0xcc00cccccc00cccc,0xffff000000ee],[4289344290,0xffaa0000ffaa3322,0xffaaffaa00220022,0xfceefceefceefcee,0xf0f0f0f03020302,0xff000000ffaa,0xf0a0f0a03020302,0xffffffffcceeccee,0xc880c880c880c88,0x2322afaa2322afaa,0xccccccccefeeefee,0xf0ff0000f0ff0000,0xf080f080f080f08,0xeeeeeeee00ee00ee,0x44004400440044,0xff44ffccff44ffcc],[0x3322330033223300,0xf0fff0fff0fcf0fc,2357759112,0xffffffffcc00cc00,0xaaaaaaaa00aa00aa,0xff00ff00cc00cc00,0xb0b0b0b0b0b0b0b0,0xc8c8c8c8c8c8c8c8,0xfffcfffcfffcfffc,0x5500770055007700,0xff0fff0cff0fff0c,0xf000f300f000f300,0xff00cc00ff00cc00,0xffff0f00ffff0f00,0x5500ff005500ff00,0xfcfc0000fcfc],[0xccffccccccffcccc,0xcc0ccc0ccc0ccc0c,0xf030f030f030f030,0x30b030b030b030b0,0xc8c0c8c0c8c0c8c,0xccccfcfcccccfcfc,0x30f030f030f030f0,0xcf00cf00cf00cf00,0xc0f0c0f0c0f0c0f0,0xa0f0a0f0a0f0a0f0,0xddccdfccddccdfcc,0x3333220033332200,0xdcfcdcfcdcfcdcfc,0xfcfcccccfcfccccc,0xa0a00000a0a,0xaaaa0a0aaaaa0a0a],[0x4040505040405050,0x50ff505050ff5050,0xbbbbbababbbbbaba,0xff00fff0ff00fff0,0xafafaaaaafafaaaa,0xddddccccddddcccc,0xf3f0f3f0f3f0f3f0,0xbbbbb0b0bbbbb0b0,0x4444404044444040,0xf000f008f888f88,0x3366ffee3366ffee,3435974604,0xffff000000ee0000,0xcceeccee00ee00ee,9570299526447018,0xf0f03020f0f0302],[0xf0a0f0a0fca8fca8,0xff223322ff223322,0xffbb333300000000,0xffffcccc0000,0xf0f0f0f0fcf8fcf8,0xfaa00000faa,0xfaa0faa00000000,0xf0f00000f0f0f00,0xffff000050550000,3486256896,0xffff000030330000,0xafaaafaa8c888c88,0xf000f000fc00fc00,0xa0aaa0aaeceeecee,0x4044cccc4044cccc,0x22ee22ee22ee22ee],[0xff110000ff110000,0x22222222ff22ff22,0x44444444ff44ff44,0xffffffff4444cccc,1145359564,0x5555ffff4444cccc,0xaaaa0000eeeecccc,0xffff3322ffff3322,0xccdd0000ccdd0000,0xcccccccccc00cccc,0xaa00aaffaaffaa,0xffffffff00440044,0x5544ffcc5544ffcc,0x3300330033223322,0xffccffcc00cc00cc,0xccffcc00ccffcc],[589439778,0xf0fff0ffc0ccc0cc,0xffaaffaabbaabbaa,2947153920,0xcfcc0000cfcc,0x3f3300003f330000,0xffff0000c0cc0000,0x300030003000300,0xcccccccccc00cc00,0x3333333333330000,0xffaaaaaaffaaaaaa,0x2a2a2a2a2a2a2a2a,0xfaf0faf0faf0faf0,0xfc00fc00fc00fc00,0x55ff44cc55ff44cc,0xffaaff88ffaaff88],[0xf0ffc0ccf0ffc0cc,0xf0f0f0c0f0f0f0c,0xffff7700ffff7700,0x7777770077777700,0xf300f300f300f300,0xff00ffccff00ffcc,0xfffffff0fffffff0,0xf080f080f080f080,0xcc80cc80cc80cc80,0xff80ff80ff80ff80,0x8080808080808080,0xffc0ffc0ffc0ffc0,0xc000c000c000c0,0x3300770033007700,0xff00aa00ff00aa00,0xfcf0fcf0fcf0fcf0],[0xaafaaafaaafaaafa,0x8a8a8a8a8a8a8a8a,0xfa00fa00fa00fa00,0xffff3300ffff3300,0xbbb0bbb0bbb0bbb0,0xff00a000ff00a0,0xfff0ff50fff0ff50,0xcccccececccccece,0x3333300033333000,0xfffff000fffff000,0xfafaf0f0fafaf0f0,0x5050f0f05050f0f0,0xf0f0f000f0f0f0,0xc0c0d0d0c0c0d0d0,0x3131303031313030,0xfbfbfafafbfbfafa],[0xfefefefefefefefe,0xffff2222ffff2222,0xfffffafafffffafa,0xfafa0000fafa0000,0xffff3030ffff3030,0x2323222223232222,0xf5f4f5f4f5f4f5f4,0xaeaeaeaeaeaeaeae,0xeeeee0e0eeeee0e0,0x1111101011111010,0xbbbb0000bbbb0000,0xf000ff00f000fc00,0xcc00cc0ccc0ccc,0xee00ee0fee0fee,0xffeeffee33663366,0xcccccccc0044ffee],[0xf0f5fffff0f4fcfc,0xaa00aa0faa0faa,0xff00ff00f000f000,0xeeeeeeee66666666,0xffff0000ffffff44,0xffff000000bb0000,0xffffffff33770000,0xffff0000cc880000,4294914850,0xffffff0000550000,0x33223322ff22ff22,0xffaa000000aa0000,0xcc44cccccc44cccc,0xcccccccccc44cc44,0xffaaffaa3322ffaa,0xffaa0000cc880000],[0xffff0055cccc0044,0xfae0fae0fae0fae,2947157760,0xffcc000000cc0000,0xefeeccccefeecccc,0xffffffff4044cccc,0xff880000ff88,0x7744774477447744,2408091528,0x88888888ff88ff88,0xaaaa0000ffaaff00,0xffff00eeffff00ee,0xeeeeee00eeeeee,0xeeee00eeeeee00ee,0xf020f020f020f02,0xff440000ff440000],[0xff444444ff444444,0x4444ff444444ff44,0xffccffcc00440044,0xf0a0f0acfcecfce,0xffff0000ffff3322,0x3377000033770000,0xaa000000aa0000,857931690,0xccccff00ccccff00,0xffaa0000ffeecccc,4508876,3435986926,0xcccccc88cccc,0xffff000000aa,0xffaaff0000000000,0xcc00cc00cc44cc44],[0xaaaa0022aaaa0022,0xf000f000fcc0fcc,0xf000f00cfcc0f00,0x8c8800008c880000,0x5f555f554c444c44,0xffffff00cccccc,0xffaaffaaeeaaeeaa,0xff00ff00ff44ff44,0xf000000cfcc,1279544388,0xffffffff8c888c88,0xffffffff23222322,3975081198,0xffffffff4c444c44,0xcfcccfcc00000000,0xaaeeeeeeaaeeeeee],[0xf0fcfcfcf0fcfcfc,0xee22ee22ee22ee22,0xbb00bb00bb00bb00,0xffaacc88ffaacc88,0x55005500ddccddcc,0x3333333333003300,0xcccccccc88888888,0x3333333322222222,0xff00ff00aa00aa,0xffccffccff44ff44,0xffff00ccffff00cc,0xcfcc0f00cfcc0f00,0xaaaaaaaa88888888,3234644172,0xffffffffff000000,0xffffffff00ff0000],[0xff00ff00ff000000,0xafaa0000afaa,0xffffffffffaaffaa,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0xff0eff0eff0eff0e,0xfffafffafffafffa,0xff0aff0aff0aff0a,0xf5f0f7f0f5f0f7f0,0x5550777055507770,0xaaa08aa0aaa08aa,0xaaaa0808aaaa0808,0xf0f0a000f0f0a00,0xfc000000fc,0xff00fffcff00fffc,0xfcfcfc00fcfcfc00],[0xfffff300fffff300,0xf3f3f300f3f3f300,0x5555440055554400,0xf0f0c000f0f0c000,0xfff0ccc0fff0ccc0,0xffaabbaaffaabbaa,0xf0c0f000f0c0f0,0xaaaa0a00aaaa0a00,0xff33ff00ff33ff00,0xcccc00cccccc00cc,0xff70ff70ff70ff70,0x70007000700070,0x7474747474747474,0x7770777077707770,0xff4cff4cff4cff4c,0x4c004c004c004c],[0x5c5c5c5c5c5c5c5c,0x5f4c5f4c5f4c5f4c,0xc040c040c040c040,0xfcf4fcf4fcf4fcf4,0xfcdcfcdcfcdcfcdc,0xfc54fc54fc54fc54,0xcae0cae0cae0cae,0x30ba30ba30ba30ba,0xa000a000a000a0,0x88ff88aa88ff88aa,0x7f0f77007f0f7700,0x5f0f55005f0f5500,0x33ff22aa33ff22aa,0xcf0fcc00cf0fcc00,0xcc0ccc00cc0ccc00,0xffff5500ffff5500],[0xa888a888a888a888,0x5570557055705570,0xffeeffeeffeeffee,0xaf00af00af00af00,0x7777202077772020,0xccffccfcccffccfc,0x888888aa888888aa,0xff55ff00ff55ff00,56075093029632,0x5554555455545554,0x33002000330020,0xfffcffdcfffcffdc,0x303303003033030,0xf8f8fafaf8f8fafa,0x7700750077007500,0xf3f0f0f0f3f0f0f0],[0x3000300030003000,0xffff50f0ffff50f0,52982716575792,0xa0aaaaa0a0aaaaa,0xf00ff000f00ff00,0xa0a0aaaaa0a0aaaa,0xd1d1d0d0d1d1d0d0,0x7373727273737272,0xf2f22222f2f22222,0xddddd0d0ddddd0d0,0x2222f2f22222f2f2,0x2f2f22222f2f2222,0x5f5f50505f5f5050,0xafafa0a0afafa0a0,0xfafac8c8fafac8c8,0xc8c8fafac8c8fafa],[0xa0afafa0a0afafa,0xfafa0a0afafa0a0a,0x3333323233333232,0xff00fffaff00fffa,0xafaf8c8cafaf8c8c,0x7373505073735050,0xcfcf8a8acfcf8a8a,0xf3f3f2f2f3f3f2f2,0x7575303075753030,0x5555545455555454,0xaaaafefeaaaafefe,0x5555101055551010,0xcfcfc0c0cfcfc0c0,0x30ff303030ff3030,0xafafaeaeafafaeae,0xb0b0a0a0b0b0a0a0],[0xb0b0a0a0b0b0a0a,0x5151505051515050,0x8c8c88888c8c8888,0x4545444445454444,0x2233222222332222,0xa0f0a0a0a0f0a0a0,0xa0f0a0a0a0f0a0a,0xfaf0fafafaf0fafa,0x50f0505050f05050,0x5055505050555050,0xfaaafafafaaafafa,0xffffeeeeffffeeee,0xa0a0f0f0a0a0f0f0,0xfffffcfcfffffcfc,0x8888aaaa8888aaaa,0xc0c0f0f0c0c0f0f0],[0xfafaaaaafafaaaaa,0xcfcfcccccfcfcccc,0xaaffaaaaaaffaaaa,0xaa00aaaaaa00aaaa,0xf000f0f0f000f0f0,0xeee0eee0eee0eee,0xeee0eee0eee0eee0,0xee0eee0eee0eee0e,0xf444f444f444f444,0x44f444f444f444f4,0x32fa32fa32fa32fa,0xfac8fac8fac8fac8,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa,0xdc50dc50dc50dc50,0xaf8caf8caf8caf8c],[0x50dc50dc50dc50dc,0x7350735073507350,0x3f2a3f2a3f2a3f2a,0xfca8fca8fca8fca8,0xf3a2f3a2f3a2f3a2,0xcf8acf8acf8acf8a,0xd5c0d5c0d5c0d5c0,0xa8fca8fca8fca8fc,0x5d0c5d0c5d0c5d0c,0x7530753075307530,0xba00ba00ba00ba00,0xba00ba00ba00ba,0xe0a0e0a0e0a0e0a,0xa0b0a0b0a0b0a0b0,0xa0e0a0e0a0e0a0e,0xb0a0b0a0b0a0b0a],[0xc888c888c888c888,0x3222322232223222,0xdddcdddcdddcdddc,0x888c888c888c888c,0xfbfbf0f0fbfbf0f0,0x3333cccc3333cccc,0xeeeeeaeaeeeeeaea,0x8888cccc8888cccc,0xeeeeaaaaeeeeaaaa,0xfcfcf0f0fcfcf0f0,0xaaaaeeeeaaaaeeee,0xf0f0fffff0f0fcfc,0xf000000cfcc0300,0xf000000cfcc0f00,0xf000000cfcccf00,0xefeeefee63666366],[0xffeeffeeff66ff66,0xee00ee00660066,0xee0fee00ee0fee,0x55ffff004400cc,0xffff005500cc0044,0xffaaff22ffaa,0xffff000000dd0000,4289344256,0xffff332200550000,0x3322ff223322ff22,0xffffcc88cccc,0xff00ffaaff00,0xffff000000440000,0xffff000033773322,0x33aa33aa33223322,0xffaa332233223322],[0xf050f050fc54fc54,0x3220faa03220faa,210242696,0xfcc00000fcc0000,0xfcc00000fcc,265031628,0xff000000ffcc3300,0xafaa00008c880000,0x5055ffff4044cccc,0xaaaaaaaa66666666,0xf000f0003cc03cc,0xff000000ffccff00,0xffffffff73770000,0xffff00008c880000,0x7777777744444444,0x8f8800008f880000],[0x888888888f888f88,0xffffffffe0eee0ee,0xeeeee0eeeeeee0ee,0xeeeeeeeee0eee0ee,0xff22ff2233223322,0x22222222eeeeeeee,790769442,0x222222222f222f22,0xff44ff4477447744,1329876804,0x44444f4444444f44,0x444444444f444f44,0xbbaa3322bbaa3322,866792362,0x440044ffccffcc,0xffaa3300ffaa3300],[3433745578,0x33223322ffaaffaa,0xffffffff3322ffaa,3431464960,4289383560,0xffaacc88ffaa,0xc440c440c440c44,0xcc440044cc440044,11206570,4289331370,0x440044cc44cc44,4293840076,0xffff000033770000,0x33330000ffbb0000,0xffff0000ff550000,0x4400440044cccc],[0xf0f0f0f0fcfefcfe,0xcc44cc44ff44ff44,0xcc44cc4400440044,0xfaf0faf0faa0faa,0xf040f0c0f040f0c,0xffffffff004400cc,0xffaaff0033223300,0x8c880c008c880c00,0xffcc0000ffcc5544,0xc000c004c444c44,0xf0c0f0c0f040f04,0xc000c008c888c88,0xf000000afaa0000,0x8822882288228822,869020620,0x3300330033cc33cc],[0xffccffcc77447744,0xffccffccbb88bb88,0xf0fff0fff0ccf0cc,2947461038,0xffcc0000ffccff00,0xffff0000ffff5544,0xf0f00000f0f0f0c,0xaaaaaaaaaaaaffee,0xfcc0f000fcc0f00,0xaaeeaaee22ee22ee,0xfcf0fcf0fcc0fcc,0xcccc0f00cccc0f00,0xffffffffeceeecee,0xfff0fff0fcc0fcc,0xf000f004f444f44,0xffff0000fcfc],[0xf000f000f0ccf0cc,0x7377000073770000,0xffffffffafaa0000,0xec00ec00ec00ec00,3486253056,0xfcccfcc0fcccfcc,0xf0f0f0f0fcc0fcc,0xff88ff8800000000,0xffffffffff88ff88,0xbb88bb88bb88bb88,0x8f888f888f888f88,15597806,0xff00ff00ffeeffee,0xeeeeee00eeeeee00,0xffffffffff22ff22,0x2f222f222f222f22],[0xff440000ff44,0xffffffffff44ff44,0xff00ff00440044,0xbbbbbb00bbbbbb00,4006407884,0xffffffff44cc44cc,1154237644,0x55cc55cc55cc55cc,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xcccc0044cccc0044,3721190860,0xffffffff88cc88cc,2295105740,0xddcc5500ddcc5500,0xaaffaaff88cc88cc],[0x4400cc004400cc,0xbb003300bb003300,0xffffffffffaaff00,0x88cc00cc88cc00cc,0xeeaacc00eeaacc00,0xaaee00ccaaee00cc,0xbbaa3300bbaa3300,0xafaa0f00afaa0f00,0xff33ff22ff33ff22,0xf0fff0faf0fff0fa,0xffccffccff88ff88,0xff33ff33ff22ff22,0xf0fff0ffa0aaa0aa,0xcc00cc44cc44cc,0xf0fff0fff0faf0fa,0xcc00cc00ee00ee],[0xcc00cc00440044,0x33003300bb00bb00,0xcc00cc88cc88cc,0xcc00cc00eeaaeeaa,0xffccffcc55445544,0xcc00ccaaeeaaee,0x33003300bbaabbaa,0xf000f00afaaafaa,0xafaeafaeafaeafae,0xa0a2a0a2a0a2a0a2,0xf0f0f0f0f0c0f0c,2861083272,0xaaaaaaaaffeeffee,1430541636,0xaaaaaaaa00220022,0xffff0000ffffffcc],[65484,0xf0f0f0f0f0fcf0fc,0xf0f0f0f03000300,0xffccff0000000000,0xffffffffffccff00,0xbbaaffaabbaaffaa,0xc0cc0000c0cc0000,0xcccc0000ffccff00,0xf0fff0fcf0fff0fc,0xffffffffcfcccfcc,0xaa00aa22aa22aa,0xfffffffffcfcfcfc,0xaaaaaaaaeeaaeeaa,0xaaaaaaaa22aa22aa,0xffff000033ff0000,0xaa00aa88aa88aa],[0xffffff00ff33ff00,0xff000000ffcccccc,13421772,0xafaaafaa00000000,0xcdcccdcccdcccdcc,0xabaaabaaabaaabaa,0x3333030033330300,4294905600,0xaaaaafaaaaaaafaa,0xcccccfcccccccfcc,0xaaaaaaaaafaaafaa,0xcccccccccfcccfcc,0xffffffff00cccccc,0xffffffffcc00cccc,0xafafafafafaaafaa,0xa0a0a0a0a0aaa0aa],[0xcfcfcfcfcfcccfcc,0xc0c0c0c0c0ccc0cc,0xcccc00cccccc,0xeeeeeeeeaaeeaaee,0x22222222aa22aa22,0xff33ff33ff33ff00,0xf0fff0fff0fff0f0,0xdd00dd00dd00dd00,0x55ff000055ff0000,0xffffffffaa00aa00,0xffff00aaffff00aa,0xffffffff55005500,0xff00ff00aa00aa00,0xff00ff0055005500,0xcc000000cc000000,0x33ff000033ff0000],[0xffffffff33003300,3422604288,0x500050005000500,0xffffffff0f000f00,0xffff0000ff000000,0xff00ff00ff0000]]
def WP:=[[17,16,20,19,0,18,21,22,6,5,23,24,4,7,25,3],[2,27,26,28,30,31,32,34,35,36,29,37,39,38,40,42],[43,33,44,45,41,48,49,46,51,50,55,54,52,53,58,47],[60,59,62,61,56,66,8,57,65,67,63,70,69,71,72,73],[74,76,77,75,82,83,81,68,64,85,86,87,88,89,90,91],[92,79,84,93,96,97,94,101,102,103,98,100,104,107,108,95],[109,110,80,106,111,78,112,113,115,116,117,118,119,122,124,125],[120,127,129,130,126,133,136,114,99,137,131,139,140,142,105,143],[144,121,132,145,148,149,128,135,147,134,146,152,153,154,155,159],[161,141,163,164,166,167,156,168,169,170,171,160,172,150,173,174],[175,176,177,178,157,180,181,183,185,151,162,186,187,188,190,191],[192,193,194,195,196,199,200,184,202,203,204,205,197,207,198,138],[210,211,201,212,213,214,215,189,216,218,219,221,222,208,179,165],[223,224,225,226,228,229,230,231,206,234,158,235,123,238,182,239],[240,241,242,243,244,245,246,232,248,233,249,250,252,253,209,255],[256,257,258,236,237,259,260,261,262,263,264,266,268,269,270,271],[272,273,227,274,275,276,277,278,279,280,247]]
def s0T:=0x1a1a1a1a1a1a1a1a
def s0E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s0C1:=t16 s0t.cuts
def s0P:=[[0,1,2,3]]
def s0d1:=mD WD WP 6 12 [52576679609652]
def s0x1:=t16 s0d1
def s0d2:=mD WD WP 13 21 [0x2b934bd2b42f19b4c82b4]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 4:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s0C1
 have l1:=lSF2 s0d1 0 [] (dH s0P 0 0 []) c (LN0 true s0T 0)
 have l2:=lSF2 s0d2 2 s0x1 (dH s0P 2 2 [1]) c l1
 have l3:=lSF2 s0d3 4 s0x2 (dH s0P 4 4 [291]) c l2
 exact lSr2 s0B l3
def s1T:=0x1e1e1e1e1e1e1e1e
def s1E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4],[0,5,6,7])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,1,2,3,4]]
def s1d1:=mD WD WP 3 4 [47412]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 13 20 [0x2b9340b5b5d30b5bd2b4]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 4:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s1C1
 have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
 have l2:=lSF2 s1d2 1 s1x1 (dH s1P 2 2 [0]) c l1
 have l3:=lSF2 s1d3 5 s1x2 (dH s1P 5 5 [4660]) c l2
 exact lSr2 s1B l3
def s2T:=0x2c2c2c2c2c2c2c2c
def s2E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s2C1:=t16 s2t.cuts
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 10 [67751604020]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 11 20 [0xb934d30b4f06b5f05b5]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 4:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s2C1
 have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
 have l2:=lSF2 s2d2 2 s2x1 (dH s2P 2 2 [1]) c l1
 have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2
 exact lSr2 s2B l3
def s3T:=0xbcbcbcbcbcbcbcbc
def s3E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s3B:bOK s3T R3 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,4,5,7],[0,1,6])
def s3C1:=t16 s3t.cuts
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 10 [0xf7704f7034]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 10 19 [0xcc034bdb5f06b5f05b5]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R3 s3T 4:=by
 have tp:TP true R3 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s3T s)
 have c:=mDC2 s3B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s3C1
 have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
 have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1
 have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2
 exact lSr2 s3B l3
def s4T:=0x2e2e2e2e2e2e2e2e
def s4E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s4C1:=t16 s4t.cuts
def s4P:F (F Nat):=[]
def s4d2:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 3:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s4C1
 have l2:=lSF2 s4d2 0 [] (dH s4P 0 0 []) c (LN0 true s4T 1)
 exact lSr2 s4B l2
def s5T:=0x8ac88ac88ac88ac8
def s5E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5B:bOK s5T R4 s5E=true:=by decide +kernel
def s5t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,15],[0,1,2,4,5,8,10,12,13,14])
def s5C1:=t16 s5t.cuts
def s5P:F (F Nat):=[]
def s5d4:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R4 s5T 5:=by
 have tp:TP true R4 s5T s5t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s5T s)
 have c:=mDC2 s5B tp 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,512,2048,32768] [1,2,4,16,32,256,1024,4096,8192,16384] s5C1
 have l4:=lSF2 s5d4 0 [] (dH s5P 0 0 []) c (LN0 true s5T 3)
 exact lSr2 s5B l4
def s6T:=0x6e6e6e6e6e6e6e6e
def s6E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s6B:bOK s6T R3 s6E=true:=by decide +kernel
def s6t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6],[0,4,7])
def s6C1:=t16 s6t.cuts
def s6P:=[[0,1,2,3]]
def s6d1:=mD WD WP 6 14 [0x2fd2534fd25404]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 12 23 [0xf06204f1ab52f19b4f072b4]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R3 s6T 4:=by
 have tp:TP true R3 s6T s6t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s6T s)
 have c:=mDC2 s6B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s6C1
 have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
 have l2:=lSF2 s6d2 2 s6x1 (dH s6P 2 2 [1]) c l1
 have l3:=lSF2 s6d3 4 s6x2 (dH s6P 4 4 [291]) c l2
 exact lSr2 s6B l3
def s7T:=0xbd00bd00bd00bd0
def s7E:=[(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
theorem s7B:bOK s7T R4 s7E=true:=by decide +kernel
def s7Z:=[(21845,4,[2,1,3],false),(43690,4,[1,3,2],false),(13107,4,[3,0,2],false),(52428,4,[0,2,3],false)]
def s7C:=uC [0,1,2,3]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[4,6,7,8,9,11],[0,1,2,3,5,10,12,13,14,15])
def s7C1:=t16 s7t.cuts
def s7P:=[[0,1,2,3,8,10,4,5,6,7,9,11,12,13,18,19],[14,15,16,20,21,22,23,24,17]]
def s7d3:=mD WD WP 52 116 [0x3fc7fc814fd1413fc7b1fd1423fc8b1fd142fd1413b1f027204fd1432034fd1432014f99f9a3b1f53f99b4f41f9ab4f53f41b4f02fd1432047b5]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 105 33 [0xf293fc714fd1420f29392f293fc89fd1412f2939f0220f299f022039720f293472031420f293d1420f2919f9903b1f41b52f9ab4f532b4f0220397201920f29,0x3142031d14f0272034f0272014f027204]
def s7x4:=t16 s7d4
def s7d5:=mD WD WP 20 26 [0x20f293142031d14f02203147b5]
def s7x5:=t16 s7d5
def s7d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7L:Lw true R4 s7T 7:=by
 have z:∀ s∈s7Z,SP true R4 s7T s:=zS 0 s7B s0B s0L (zS 1 s7B s2B s2L (zS 0 s7B s0B s0L (zS 2 s7B s2B s2L (zN))))
 have tp:TP true R4 s7T s7t:=mTP2 z
 have c:=mDC2 s7B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [16,64,128,256,512,2048] [1,2,4,8,32,1024,4096,8192,16384,32768] s7C1
 have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
 have l4:=lSF2 s7d4 13 s7x3 (dH s7P 48 58 [0x670189682379044044a51b0b10b2b5b0b232b1b5040410320123a5b6b7]) c l3
 have l5:=lSF2 s7d5 21 s7x4 (dH s7P 82 110 [0x1610701238329234a5b0b1b2450b50101b612b72323bd3b1b2b3b4b0b4ab3011023324b8b3b94b3babbbc01102332b4b95b85b4babbbc]) c l4
 have l6:=lSF2 s7d6 4 s7x5 (dH s7P 24 24 [0x10101010101232323236789]) c l5
 exact lSr2 s7B l6
def s8T:=0x3e3e3e3e3e3e3e3e
def s8E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s8B:bOK s8T R3 s8E=true:=by decide +kernel
def s8t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s8C1:=t16 s8t.cuts
def s8P:=[[0,1,2,3]]
def s8d1:=mD WD WP 6 10 [67801958964]
def s8x1:=t16 s8d1
def s8d2:=mD WD WP 15 21 [0xb934d30b403d94f1a034]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R3 s8T 4:=by
 have tp:TP true R3 s8T s8t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s8T s)
 have c:=mDC2 s8B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s8C1
 have l1:=lSF2 s8d1 0 [] (dH s8P 0 0 []) c (LN0 true s8T 0)
 have l2:=lSF2 s8d2 2 s8x1 (dH s8P 2 2 [1]) c l1
 have l3:=lSF2 s8d3 4 s8x2 (dH s8P 4 4 [291]) c l2
 exact lSr2 s8B l3
def s9T:=0xacacacacacacacac
def s9E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9B:bOK s9T R3 s9E=true:=by decide +kernel
def s9t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s9C1:=t16 s9t.cuts
def s9P:F (F Nat):=[]
def s9d2:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R3 s9T 3:=by
 have tp:TP true R3 s9T s9t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s9T s)
 have c:=mDC2 s9B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s9C1
 have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
 exact lSr2 s9B l2
def s10T:=0x1818181818181818
def s10E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s10B:bOK s10T R3 s10E=true:=by decide +kernel
def s10t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s10C1:=t16 s10t.cuts
def s10P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s10d2:=mD WD WP 52 97 [0xccb93420fc9420fcb420fcc42fd176042fa934f702b42fd177b4f7d2b4f1af05040fc534fd1cb0b4f7eb5f5ab5f07c824]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 44 68 [0xcc203420b9b1d320b1bdb5f06b5203d94f1a2034f05b52f19b4203c24f072034c8b5]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R3 s10T 5:=by
 have tp:TP true R3 s10T s10t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s10T s)
 have c:=mDC2 s10B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s10C1
 have l2:=lSF2 s10d2 0 [] (dH s10P 0 0 []) c (LN0 true s10T 1)
 have l3:=lSF2 s10d3 15 s10x2 (dH s10P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s10d4 12 s10x3 (dH s10P 12 13 [38780996754096]) c l3
 exact lSr2 s10B l4
def s11T:=0x3da03da03da03da
def s11E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s11B:bOK s11T R4 s11E=true:=by decide +kernel
def s11Z:=[(13107,4,[0,3,2],false),(43690,3,[3,2,1],true),(21845,4,[2,1,3],false),(255,4,[1,0,2],false),(42405,5,[0,1,3],false),(50115,4,[0,1,3],false),(3855,3,[0,3,1],false)]
def s11C:=uC [33344,33856,1,2626,69186,3,67139,2,4,0,2628,5,3652,6]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
def s11C1:=t16 s11t.cuts
def s11P:=[[0,2,5,3,7,9,1,6,11,13,17,4,14,15,16,8],[23,35,18,19,20,21,22,24,30,31,32,33,34,38,25,26],[27,28,29,10,36,37,12,39,40,41,42,43,44]]
def s11d3:=mD WD WP 18 30 [0xf7803a403fcdb1ba3f56b1f1cba314]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 143 92 [0xfd14420314beb520d9c29c820d99f7d2039fd145b5bab5ba2b1f1c20b403c21a4c803b1f01b4ba0b5bab40fceb5f1c0b4b303c214b3c803923c21b7420c21d14,0xf0220c2142031fd1784f78203142031fcd4c8201d14d8203142f9a31d14f5320314f53231d14f53231420fd146b4]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 51 62 [0x20b9314203d992031a4b5b30314203c2b1c820392031b742031d14f0220314]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11L:Lw true R4 s11T 7:=by
 have z:∀ s∈s11Z,SP true R4 s11T s:=zS 0 s11B s1B s1L (zS 1 s11B s9B s9L (zS 0 s11B s0B s0L (zS 0 s11B s3B s3L (zE 0 2 s11B s10B s10L (zE 1 2 s11B s8B s8L (zS 0 s11B s4B s4L (zN)))))))
 have tp:TP true R4 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,8,16,64,128,256,512] [1,4,32,1024,2048,4096,8192,16384,32768] s11C1
 have l3:=lSF2 s11d3 0 [] (dH s11P 1 1 [0]) c (LN0 true s11T 2)
 have l4:=lSF2 s11d4 4 s11x3 (dH s11P 49 62 [0x6130610e110b001b01b0102b1b220e31610e2b30e01ab011a207b1b2707077]) c l3
 have l5:=lSF2 s11d5 31 s11x4 (dH s11P 223 21 [0x1010e0141431b41b1121b2114141e24b3a010b73121b8101404141121241e00e01510b91bab411bb310b50bc0020020c310c4c52e1c611c7224643634342426b,0xd6be6262e233b3c83131b5bd050858bf500c0c12b6c92311385002ca82acbbcbe080577c29223131bf50202e09b68cc00223131c0c20cd5b60cecfd02292e193,0x1130d1802292e0c192922]) c l4
 have l6:=lSF2 s11d6 10 s11x5 (dH s11P 26 36 [0x4b1454b24b42b3a4b725b85b92ba522bbb52]) c l5
 exact lSr2 s11B l6
def s12T:=0xbfc0bfc0bfc0bfc
def s12E:=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s12B:bOK s12T R4 s12E=true:=by decide +kernel
def s12Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(52275,4,[0,2,1],false)]
def s12C:=uC [0,1,66113,2,3]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
def s12C1:=t16 s12t.cuts
def s12P:=[[0,3,1,4,2,5,6]]
def s12d4:=mD WD WP 12 14 [0x2c303142031b74]
def s12x4:=t16 s12d4
def s12d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R4 s12T 6:=by
 have z:∀ s∈s12Z,SP true R4 s12T s:=zS 0 s12B s1B s1L (zS 1 s12B s8B s8L (zS 0 s12B s3B s3L (zE 1 3 s12B s2B s2L (zN))))
 have tp:TP true R4 s12T s12t:=mTP2 z
 have c:=mDC2 s12B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,32,64,128,256,512,2048] [1,2,1024,4096,8192,16384,32768] s12C1
 have l4:=lSF2 s12d4 0 [] (dH s12P 5 5 [9218]) c (LN0 true s12T 3)
 have l5:=lSF2 s12d5 2 s12x4 (dH s12P 17 21 [0xe220020e521e356331e1]) c l4
 exact lSr2 s12B l5
def s13T:=0xbda0bda0bda0bda
def s13E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13Z:=[(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(255,4,[1,0,2],false),(42405,5,[0,1,3],false),(52428,3,[0,2,3],false)]
def s13C:=uC [0,1,2,3,4,104399491,34370,67138,33344]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,3,4,6,7,8,9,11],[0,2,5,10,12,13,14,15])
def s13C1:=t16 s13t.cuts
def s13P:=[[0,1,2,4,3,13,12,9,10,11,31,14,8,15,16,18],[24,5,6,7,17,19,20,21,22,23,25,26,27,28,29,30]]
def s13d3:=mD WD WP 25 42 [0x203fd2554ba3d914f02ba234f02f1c204f02f53234]
def s13x3:=t16 s13d3
def s13d4:=mD WD WP 111 40 [0xb93d914fd1442039beb503d91a42031fd2564fd145203142f0131a4ba2b4ba2314f02203a4f1c20314f5ab5f78b52031fcd4f1120314f02203b7420faa314d8,0x20b1f41b52f9a31d14f532b4f532314f02203d14]
def s13x4:=t16 s13d4
def s13d5:=mD WD WP 46 54 [0x20b9314203d992031a4203c214c820392031b742031d14f0220314]
def s13x5:=t16 s13d5
def s13d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 7:=by
 have z:∀ s∈s13Z,SP true R4 s13T s:=zS 0 s13B s1B s1L (zS 0 s13B s0B s0L (zS 0 s13B s3B s3L (zE 0 2 s13B s10B s10L (zS 2 s13B s4B s4L (zN)))))
 have tp:TP true R4 s13T s13t:=mTP2 z
 have c:=mDC2 s13B tp 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,64,128,256,512,2048] [1,4,32,1024,4096,8192,16384,32768] s13C1
 have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
 have l4:=lSF2 s13d4 5 s13x3 (dH s13P 36 40 [0x17284203303e18b6b79196164304120305b8505]) c l3
 have l5:=lSF2 s13d5 23 s13x4 (dH s13P 159 61 [0x10e0710103304384239271e14146103031125b021b161e12122b10b20303b3b92b4454ba1103131bb0e030330e023bc2144130e02bd3230030e0330131be30,0xe12022b5bf33c000151c10c20303c3c422a2e1a1441033022a2b42b522a22]) c l4
 have l6:=lSF2 s13d6 8 s13x5 (dH s13P 24 27 [0x7101814191206050b0022b2b32]) c l5
 exact lSr2 s13B l6
def s14T:=0x7fa07fa07fa07fa
def s14E:=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s14B:bOK s14T R4 s14E=true:=by decide +kernel
def s14Z:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
def s14C:=uC [0,1,66112,2,3]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
def s14C1:=t16 s14t.cuts
def s14P:=[[0,3,1,4,2,5,6]]
def s14d4:=mD WD WP 12 14 [0xf09203142031a4]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R4 s14T 6:=by
 have z:∀ s∈s14Z,SP true R4 s14T s:=zS 0 s14B s8B s8L (zS 2 s14B s1B s1L (zS 0 s14B s6B s6L (zE 0 3 s14B s0B s0L (zN))))
 have tp:TP true R4 s14T s14t:=mTP2 z
 have c:=mDC2 s14B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,32,64,128,256,512,1024] [1,4,2048,4096,8192,16384,32768] s14C1
 have l4:=lSF2 s14d4 0 [] (dH s14P 5 5 [9218]) c (LN0 true s14T 3)
 have l5:=lSF2 s14d5 2 s14x4 (dH s14P 18 22 [0xe1201e356330020e521e1]) c l4
 exact lSr2 s14B l5
def s15T:=0x7ac07ac07ac07ac
def s15E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s15B:bOK s15T R4 s15E=true:=by decide +kernel
def s15Z:=[(43690,4,[1,2,3],false),(52428,3,[3,2,0],true),(3855,4,[1,3,0],false),(13107,4,[0,3,2],false),(52275,5,[0,2,1],false),(42405,4,[1,0,3],false),(255,3,[0,1,2],false)]
def s15C:=uC [33344,1,33856,2,36930,33859,65603,4,3,5,6,0,66628]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
def s15C1:=t16 s15t.cuts
def s15P:=[[0,1,3,5,8,10,2,11,4,9,16,7,13,14,6,15],[18,19,20,21,17,22,23,24,25,26,27,12,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42]]
def s15d3:=mD WD WP 15 35 [0x2fd1ccc2142f90b4f7efd147b4f78f7e3b1]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 145 98 [0x203fc9142031f5642031fd2574b3f1a0314203fd1cc9f0923c29f07f09239f09203b74f09203d14203f9014b323c29b3f07239b3203b74b3203d14b372034f7e,0x20314f7eb4f782b5f7e23c29f7eb4f5ab523fd1cdb4f7823b1f792039d8b5f99b5f99031d14f990314f41031d14d620314]
def s15x4:=t16 s15d4
def s15d5:=mD WD WP 41 57 [0xd320314f1ab5f09b5b3b5203c292b4f0723b12031b742031d14720314]
def s15x5:=t16 s15d5
def s15d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15L:Lw true R4 s15T 7:=by
 have z:∀ s∈s15Z,SP true R4 s15T s:=zS 1 s15B s1B s1L (zS 2 s15B s9B s9L (zS 0 s15B s6B s6L (zS 0 s15B s2B s2L (zE 1 3 s15B s10B s10L (zE 0 2 s15B s8B s8L (zS 0 s15B s9B s9L (zN)))))))
 have tp:TP true R4 s15T s15t:=mTP2 z
 have c:=mDC2 s15B tp 13 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,128,256,512,1024] [1,2,16,64,2048,4096,8192,16384,32768] s15C1
 have l3:=lSF2 s15d3 0 [] (dH s15P 1 1 [0]) c (LN0 true s15T 2)
 have l4:=lSF2 s15d4 4 s15x3 (dH s15P 49 63 [0x1628b1b1200b2b220030e210b301b31b310e2b40e0b311a0e0100611a6108e0]) c l3
 have l5:=lSF2 s15d5 30 s15x4 (dH s15P 226 21 [0x13001b1121b21b010011414223113009b49520027a225731132b99200880550b5b6b75b85e031132ba9200337a5005bbbcbdc0bebf4010e0c11c201017121241,0xe0414121b01c31200200c4c5010c6b50bb02242e1c71c81366424234342626b66bc62e141b7bdc9010141b01e1211ca31b8becbcccd090ce72231312e0525229,0xcf311352e05bf2e0522]) c l4
 have l6:=lSF2 s15d6 10 s15x5 (dH s15P 26 37 [0x47b1427b22b47a72b9b54b624b7b0b02b82ba]) c l5
 exact lSr2 s15B l6
def s16T:=0xaff7cc00aff7cc
def s16E:=[(0,10,11),(1,0,2),(2,11,15),(3,0,8),(4,0,16)]
theorem s16B:bOK s16T R5 s16E=true:=by decide +kernel
def s16Z:=[(286331153,4,[3,2,4],false),(168430090,4,[1,4,3],false),(808464432,4,[0,3,4],false),(43690,4,[2,1,3],false),(5570645,3,[1,4,2],false),(3435973836,5,[3,4,2,0],true),(3855,4,[1,3,0],false),(3425946675,7,[0,2,1,4],false),(2694881440,4,[1,3,4],false),(2857740885,7,[1,2,0,4],false),(15728880,3,[0,1,4],false),(2863311530,6,[2,1,4,3],false),(84215045,4,[1,3,4],false),(2576980377,7,[0,2,3,4],false),(252645135,6,[1,0,4,3],false),(4042264335,7,[0,1,2,3],false)]
def s16C:=uC [67648,33345,0,2,3,4,69184,67138,5,6,106534023,136417927,34371,4166,135893639,66120,137986697,36934,66632,33857,3136,8,10,137990793,136417929,101963,12,102983,104007,100939,66124,102989,99918,98894,100427,98382,103495,102471,98889,98893,102985,1,9,11,13,15,14,7]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[2,3,6,7,8,9,10,12,13,14,15,16,17,18,19,21,23],[0,1,4,5,11,20,22,24,25,26,27,28,29,30,31])
def s16C1:=t16 s16t.cuts
def s16P:=[[2,3,4,0,1,8,9,5,15,27,22,21,36,43,28,46],[12,26,47,57,29,42,50,10,51,13,56,62,64,65,17,66],[67,68,33,71,72,113,6,49,52,53,58,59,60,23,37,81],[101,40,126,127,45,48,11,54,55,63,69,70,73,75,80,114],[41,131,61,30,31,74,76,38,78,83,84,95,99,100,103,104],[105,110,130,138,44,14,82,85,86,89,90,91,94,96,97,98],[102,106,107,109,111,112,117,118,119,120,121,122,123,124,125,128],[129,132,139,7,16,18,19,24,77,79,87,88,92,93,108,115],[116,133,134,136,137,20,25,32,34,35,39,135]]
def s16d4:=mD WD WP 122 121 [0xf00231f9b4f2dfd1ce2154f00231fd1484f18f423fd1cf54f42fd25815d44f18fd179f42354fd259315d44f9cf42319f423fd1d0154f13f4215d44f18f4235c9,0x4caf18f42354f18f2d2fd17a9fd25af2d15d44f18f2d2fd17b54f2dfd25b15d44f18f2d25c94caf18f2d254f13f2e15d44f21f13f2e154fd1d1f2e0b1]
def s16x4:=t16 s16d4
def s16d5_0:=mD WD WP 392 25 [0x20315fd1d24f7f2315d44231b75f9b4f00cc23154f18b5fd1d320b1fd25c2015fab4fd1ce2315d44f2df092b1fd25d2031542031fd25e8203fd25f1823fd1d41,0x5d4420315fd2604231b75fd1484f00f0723154f18b5203fd2619fd2620315fd119420fd263b1f002031c94f00c02031423f8015d44f21231d4c94f21ca231d44,0xf21f1823154f2d2015c94f182039caf1820354fd1792315d44f18f4223154f4231fd1cf5d44fd179f42319f4231d197f42319f42315d4c94caf42315d44f18f4,0x23154f9c231d44231fd2645923fd1d019231fd17a92fd17b319f18f2d23154f2d21fd17a5d44f2d2fd17b19f2d215fd1488f2d215d4c94caf2d215d44f18f2d2,0x154f2e315d4c94f132b4f13215d44ca231d4c94f182359ca23fd17c5d44caf18239203f805c94f2123fd1d59f213f801fd26554f21fd2662f8018f2123f805c9,0x4f21ca23f8054f21f2e315c94]
def s16d5_1:=mD WD WP 178 46 [0xf21f13215c94f21ca2318f9c20b1fd2670315fd17d4fd1492031c94fd14920314f13f2e20154f2e0315fcf4f1df2e03154f2e0f9115c94f2e0315fd1d64f13f2,0xe03154f13f2e015c94f13f2e0154f63fd11a03b1f630315fcf4f1df6303154f630f9115c94f13f630b1caf6303182fd11a0f9115420f9115fcf4f1320b1fd1d1,0x2015c94f1d20f91154f13f1d209f132015c94ca20f9118]
def s16d5:=(s16d5_0++s16d5_1)
def s16x5:=t16 s16d5
def s16d6_0:=mD WD WP 394 61 [0xf7f20315420315f9b4cc231b754cc2315d44cc20315c94f1a2315d44f1a20315c9420315fab4f092315d44f0920315c94f1523154fd17e20b4f78b5fd17fb520,0x3c215c94203fd1d415420315fd1484f07231b754f072315d44f0720315c9420315fd11942c3315d442c30315c94c02c303154f21231b7b2203cfb12031b75c94,0xca2031b754c0b5f002031b2f212b1fd11b20b4f212315d44f212318f2d2015420315d4c94ca20315d44f18203154f422315d44f42b4facb5231d1b1723192fd1,0x1cb1f2d23b4f2d2b12315d4c94ca2315d4423fd17cb1f1823b1203f80154f2120315c94f21ca203154f21231fd1d5b2f2123f80182315d44f212315c94f21ca2,0x31542031fd26882031d15c94f9c20315420315fd17d4720315c94f6403154]
def s16d6_1:=mD WD WP 124 54 [0xf2f23154ca20b4203cf1c94f2e203158f2eb4f63b52fd11ab520315c9fcf4f1d20315c9420f91920315c9fd1d64f1320315c94f13209f1320154ca20315c94ca,0x2031b2ca20fad3154ca2fd2690920315c94cac0203142fd1803154]
def s16d6:=(s16d6_0++s16d6_1)
def s16x6:=t16 s16d6
def s16d7:=mD WD WP 105 13 [0xcc203154f1ab5f09b5d5b5f10b5203c29f0720392c3b42031b782c1031820315d442b4f21203154f212b1f5720b42031d1872031820315c64203cf15420315c9,0x4ca203154c0b5]
def s16x7:=t16 s16d7
def s16d8:=mD WD WP 6 6 [2109780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16L:Lw true R5 s16T 9:=by
 have z:∀ s∈s16Z,SP true R5 s16T s:=zS 0 s16B s0B s0L (zS 1 s16B s1B s1L (zS 4 s16B s2B s2L (zS 1 s16B s3B s3L (zS 0 s16B s4B s4L (zS 2 s16B s5B s5L (zS 0 s16B s6B s6L (zE 1 3 s16B s7B s7L (zS 5 s16B s8B s8L (zE 0 3 s16B s11B s11L (zS 4 s16B s9B s9L (zS 1 s16B s12B s12L (zS 0 s16B s8B s8L (zE 0 1 s16B s13B s13L (zS 0 s16B s14B s14L (zE 2 4 s16B s15B s15L (zN))))))))))))))))
 have tp:TP true R5 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 48 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,64,128,256,512,1024,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608] [1,2,16,32,2048,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s16C1
 have l4:=lSF2 s16d4 0 [] (dH s16P 2 2 [52]) c (LN0 true s16T 3)
 have n4:21=s16d4.length:=by decide +kernel
 have l5_0:=lSF2 s16d5_0 21 s16x4 (dH s16P 218 39 [0x430142017dada24433cbf3840cc5cc4334334e101634017bbbb64343044f383434135bc40145253261353bc23bc1dbcbb5513bc014e1bd54cdbe52ce0dc2dd5b,0xf0f1abeb8cf5350d0245503bdcecfd030dd861044113bf4114014e0d154b5f0756c04deb5141dbf39b5c15151c2645511d1c0c1c24c3c44c481dbb88114264cf,0xc145d0c2bc313313f3af3b31f3bf4a31322c3c5]) c l4 n4
 have l5_1:=lSF2 s16d5_1 21 s16x4 (dH s16P 50 71 [0x6c5f3a32343b0726a726af1ac3c64d24d2c38c4c5348c384d24f3c41dbd2814c684d284]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have n5:92=s16d5.length:=by decide +kernel
 have l6_0:=lSF2 s16d6_0 92 s16x5 (dH s16P 1624 90 [0x3744030370e03041e1746332da720137300f4b3730cc044012030323004342bb03230030223404e0b66141e027797b33300100705bb0017045040b9335bd0041,0x4090cc02020201200204422515cd3e093ce3253b614e1040404e004e00404e224004041441413e0434234410220303230043422030304b66141dc1272242330,0x4104e00202050dd0242040202f08bf33232b6b03e203030303023003030303030301e52e13443300341143342e0332022344331434034112ab821e151e03443,0x130154340347cfb871e1511551e1f092085061d01b81003472300430730e03730d1041e0471e071f4c1332f07720044300434b0244c003630030623401661e04,0x6141e06a797b3330e010705c00e01a4145c71335de044001090d10602050e051661456415c13e093c2385361300434c42903930030923004c56141e07e027233,0x40405410405090205515b33e0f4db353f4e1953b37001007050530301e13325b12b905071c7b10b905c712c6053207d3503520b32df3443b130557341142032,0x55bd55deb15e1b15c6df3e20303030e023030303030301e52e1344330034114332e133202204404104090f00303030e030221e2561e22c8c92b155f013e20303,0x30e02303030303003051e251e15e11ef40cbb5cbb5cbb5cb61151e251e06f0aa6f09202c805056f0a619f0205370550357072c96a7f0b3443352e0b33411455,0x2032cd55c1b35e1f01f02f0b0041040f0c0f3d0204e00202020202024204225e0f0d330f080be0f3e0f030f4f02e1bed4bef1b2bebe25e32f0ef0f25e2f1c0e0,0x4e22424242e05484842424554552e15e12256101f0c40412d484641e166144122116f1d1f3f151e0044011441612151f4016f1b841466161e04e1f084f084646,0x4554545464646465656e15e26504401e0f1e1f1f1604e0611655616161614561455f201e0b5181f411f421f2116565bfb5f39b56b5b565e36f10f2265e2f231e,0xf0e20f24f0c404226f10466141f11f1222d529f252e0c82d595050440411422d52055922f0f2266f222d522f13f142c904045541415e12902b359f135e1b3b1,0x504404114552902b35f0d5f1c5e1f205f23f25f14b35e0f015347230043e00730e03730f00041e04761e0332572f1579f15353532c83535613537b173553c920,0x103003d30d3093e00301e333f26b125b120d33d3300f0030f27230e0331e2f4361e0332b152f28f164e104040404054042414141414514152e15e10e0f26f28,0xc82353b13f290232e06e0161f2a122ca2e1ca3b135b1f16c923223611622ca22ca2e034345535352241412e10223d62b68612f04214134433113411426421e06,0xf1d1e1f046163f440434b026131311661e046141e07e024211678613e2030303030303030303030230076672e5]) c l5 n5
 have l6_1:=lSF2 s16d6_1 92 s16x5 (dH s16P 293 78 [0x3e203030303023003030303030301e52e13443357341142272e172e172e26a272f45f2b224232b6f2c2e0f24f293f2d3f2ec3f2fb6f30c3f31f32f337272e077,0x2e0d6022d7d8f1af344f35f05848f17b022f062e1f063d7593f361f2dd8f09295f46f476f50f02c633f2ef345bcf48f49b6f2fb64f3c4f35f056e1f36f46dbf4,0x86f18166f376e1f37f308d6261f186f0444f318616e1f2cf32f338d28f17b0f11f2a1f471f49a6a6e0aa1ef20b08b0868b061e3f121e06f18a6272d5ca6a2e40,0x7f06f37a227735373d604342e13535466141f1812272e1772f2b2e277bc252ed5e72e1026e12e5]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s16d7 85 s16x6 (dH s16P 1396 5 [0x30030030013001300ba300da300cc3002300303030030130b230030030b2303030bb30030bd3001e52cd7230030303030401304f05304f05304f0530423e2040,0x401b234b03043043463034303030ce3004114b614214112dc723003030303030013006002300dd30023e20030b600ba30e030030b23030303030bf3007b0a72b,0xb622b87230030300f1930300cf30e01d930e06b4300ba300d0002303e0030230030030200230e03030303030230076672e53003030303030013002300230020,0x23e20030230230030e22303030303023007b0672e50e2101001f191100121b208080806001001e20150110150110e01e6b71e0d11e021e0f07116c0a6303030,0x3030e11300b7300de300c130023e2003003030303030e2130c230030c43001e1b411b41e16c5a6303030303e20303030303030030013001005300c630023030e,0xb730e030df3001e57f007c80bb0050010b90b90b9005200520b90b90150c2100b7005e20550c95c71c7156115511c71c710e0f01f0af02f0b525e0f3d523030,0x30303e203030303030300f0d30013001300b7300f3e00230303030e0230e01e52e10bd020502010202020202005f192200225b206150c4150df55095500200f0,0x3d42e261612161565d91155115f1b2f0ef0f25b75e2f1c0e062ce2bf2f0c2e2f1df3f252f406f1e6f1f26626f2055f41f422f21f102f2255f23f03f0dd430303,0x3030030013001300b7300f240053030303030303030303030013001300c9300b130e0f03d40021e52f11f1220e21010d50f25f03d4f13010202020202616121,0x612f14f152002e100225f13221e1262e0f262e0b70e510202020202010105050022002616121212e11e2b01e1b08b08101ba1e00121b268b061e801e001e1f1e,0x1e2b41e8b411616f27a6121e0f431e00121e00101e201e261e0f281e021e6b07e28761e7f1f1e6b41b41e17f16761e62b02b02e2101e00121e761e101e001e36,0x1e021e42662161e261612e602e0ba202f292e76e120252b7202f2a227f01d372e612d9262b42176672e3ca2e1f042e2cd2f09262dc2b82d62e2f440f45ba22d6,0x22f2bb26c0c56f00f0a992f0ef21f11f142f2c0f2d590f2e56f276f16266266f2fd9f30166f311f32f332f042d7d82e2d7cad8702e17070f34575f35076a171,0x662e0d7d8f17727272727272e26aa67f02b172f0ff10f12f1527a672662e0d7d82f062202e2020225f362e10b72e01212622f172ef106e1c8f0bb3b32e36e12e,454754]) c l6
 have l8:=lSF2 s16d8 22 s16x7 (dH s16P 42 86 [0xdab2f19b2b4b2ccb2bbb2bababdb2cdb2b4cedcb4ddbfb7b7b8cfd0d1f07c0b4deb4c1b4c2d9d9c4c5c6df]) c l7
 exact lSr2 s16B l8
def s17T:=0xac80ac80ac80ac8
def s17E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17B:bOK s17T R4 s17E=true:=by decide +kernel
def s17Z:=[(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
def s17C:=uC [0,1]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,2,1,3]]
def s17d3:=mD WD WP 8 12 [0xf1a0314b62b4]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R4 s17T 5:=by
 have z:∀ s∈s17Z,SP true R4 s17T s:=zS 1 s17B s4B s4L (zS 2 s17B s4B s4L (zN))
 have tp:TP true R4 s17T s17t:=mTP2 z
 have c:=mDC2 s17B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,64,128,512,2048] [1,2,4,16,32,256,1024,4096,8192,16384,32768] s17C1
 have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
 have l4:=lSF2 s17d4 2 s17x3 (dH s17P 4 4 [291]) c l3
 exact lSr2 s17B l4
def s18T:=0xeac8eac8eac8eac8
def s18E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s18B:bOK s18T R4 s18E=true:=by decide +kernel
def s18t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s18C1:=t16 s18t.cuts
def s18P:F (F Nat):=[]
def s18d3:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R4 s18T 4:=by
 have tp:TP true R4 s18T s18t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s18T s)
 have c:=mDC2 s18B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s18C1
 have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
 exact lSr2 s18B l3
def s19T:=0x606060606060606
def s19E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s19B:bOK s19T R3 s19E=true:=by decide +kernel
def s19t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2],[0,3,4,5,6,7])
def s19C1:=t16 s19t.cuts
def s19P:=[[0,1,2,3]]
def s19d1:=mD WD WP 6 12 [0xd9c24f1af074]
def s19x1:=t16 s19d1
def s19d2:=mD WD WP 16 22 [0x3d94f1a03423c24f07234]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R3 s19T 4:=by
 have tp:TP true R3 s19T s19t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s19T s)
 have c:=mDC2 s19B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s19C1
 have l1:=lSF2 s19d1 0 [] (dH s19P 0 0 []) c (LN0 true s19T 0)
 have l2:=lSF2 s19d2 2 s19x1 (dH s19P 4 4 [257]) c l1
 have l3:=lSF2 s19d3 4 s19x2 (dH s19P 4 4 [291]) c l2
 exact lSr2 s19B l3
def s20T:=0x1616161616161616
def s20E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s20B:bOK s20T R3 s20E=true:=by decide +kernel
def s20t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,4],[0,3,5,6,7])
def s20C1:=t16 s20t.cuts
def s20P:=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s20d1:=mD WD WP 9 20 [0xb9fd1474fa9d94fc5c24]
def s20x1:=t16 s20d1
def s20d2:=mD WD WP 33 60 [0x20fd1474f77204ccb9342fa9b4f702b4f060d940fc534fd1cb0b42f19c24]
def s20x2:=t16 s20d2
def s20d3:=mD WD WP 44 68 [0xcc203420b9b1d320b1bdb5f06b5203d94f1a2034f05b52f19b4203c24f072034c8b5]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R3 s20T 5:=by
 have tp:TP true R3 s20T s20t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s20T s)
 have c:=mDC2 s20B tp 0 31 3 5 32 1057 32767 [2,4,16] [1,8,32,64,128] s20C1
 have l1:=lSF2 s20d1 0 [] (dH s20P 0 0 []) c (LN0 true s20T 0)
 have l2:=lSF2 s20d2 3 s20x1 (dH s20P 6 6 [1122816]) c l1
 have l3:=lSF2 s20d3 9 s20x2 (dH s20P 12 12 [19792655513668]) c l2
 have l4:=lSF2 s20d4 12 s20x3 (dH s20P 12 13 [317029647424176]) c l3
 exact lSr2 s20B l4
def s21T:=0x37c037c037c037c
def s21E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s21B:bOK s21T R4 s21E=true:=by decide +kernel
def s21Z:=[(21845,4,[1,2,3],false),(43690,5,[1,2,3],false),(50115,4,[3,0,1],false),(255,4,[1,2,0],false)]
def s21C:=uC [33344,33856,1,34368,69186,34970566849,34369,4163,67650,33345,67137,33857,36931,69185,5699,38467,73957505,34111617,2,0,3,32833,66113,66625,68161,68673]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[2,3,4,5,6,8,9],[0,1,7,10,11,12,13,14,15])
def s21C1:=t16 s21t.cuts
def s21P:=[[0,2,7,18,19,20,1,3,4,6,8,28,29,30,9,11],[26,31,32,12,27,34,58,76,21,33,35,37,40,44,46,47],[54,55,71,78,17,36,39,42,43,48,49,52,57,60,61,62],[67,85,41,45,50,51,53,59,63,64,65,66,14,70,15,73],[74,77,79,22,23,24,25,38,56,68,69,72,75,5,10,13],[16,80,81,82,83,84,86,87,88]]
def s21d2:=mD WD WP 27 65 [0xf77fd18114c2f43d14fd1d7c214f70fd182b4c2faeb74fd1d8c214f19c2fd1d94]
def s21x2:=t16 s21d2
def s21d3:=mD WD WP 227 92 [0xf773c214031fd26a4fd26b0314f77f190b1f7701d14f02f770143c21f434f073b4b603b103f43d140fd1d7314ccf19c2b1fd26c3b4ccc21d14f02ccc214fd26d,0x3b1ccfd146b4ccfd181b4f700c2b1031fd26e4fd26f0314f70f19b4f7031b74b6f703140c21fae4c80b403faeb74fd1d80314f0203fae4f06f19c214fd2700b,0x4f06c21b74b6f06c214fd27103b1f060f28b1f060fd182b1fd27203b1cd0fd273b1fd183cd0b1fd18303b1fd1830b1fd14a3fd274b4fd18403b1fd184fd14ab4,0xfd184b4b3f19c2b403fd275b1fd27603b1fd277b5f1903fd1d94fd1daf19c2142c21fd1db4fd1dc2c214f7ef19b4]
def s21x3:=t16 s21d3
def s21d4:=mD WD WP 309 119 [0xf770314031f434ccf190314cc03c29ccb4f07cc03b1f07ccb1c8cc0b4cc031b74b6cc0314cc031d14f02cc0314f70b4031fae4f06f190314f0603c29f060b1f0,0x7f0603b1c8b5c8f0609f06031b74b6f060314f06031d14f02f060314cdb40fd14ab4b3f190b4b303c29b3f07039b3c8b4fd1daf19b42031fd1db4fd1dc203142,0xf190c292f193b12f19b1f7e03b423c21b74b623c21420c21d14f0220c2142031fd1784f78203142031fd14b4f07231b74b6f0723142031fcd4c8201d14f02c82,0x14f79031b74b6203920faa314d820b1fd11db6b4203f28920fd18239f99031d142f9a0314f532b4f02203d14fd278f02031420fd146b12fd1810b1]
def s21x4:=t16 s21d4
def s21d5:=mD WD WP 48 67 [0xcc0314f06b5b3b52f19b5203c29f072039c8b52031b74b6203142031d14f0220314]
def s21x5:=t16 s21d5
def s21d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21L:Lw true R4 s21T 7:=by
 have z:∀ s∈s21Z,SP true R4 s21T s:=zS 0 s21B s1B s1L (zS 1 s21B s20B s20L (zE 1 2 s21B s0B s0L (zS 0 s21B s6B s6L (zN))))
 have tp:TP true R4 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 26 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,16,32,64,256,512] [1,2,128,1024,2048,4096,8192,16384,32768] s21C1
 have l2:=lSF2 s21d2 0 [] (dH s21P 2 3 [227]) c (LN0 true s21T 1)
 have l3:=lSF2 s21d3 7 s21x2 (dH s21P 50 70 [0x61b5b9b0b90b00e0b9001b5011b1b2b6b200b600b200b1167070606767b78b7f120e0]) c l2
 have l4:=lSF2 s21d4 54 s21x3 (dH s21P 301 74 [0x1b591100b9b0b1b588b2b6b7be2ba11bf2cab00e01b16c009c0a0e1b50f0cb706acbc1108aa6166a06e08be6b307f1301bab2bf0d7cb0b0cccdb6c1001c2b411,0xd8c3c4c288cecfd9dad0b8dbc3b8c5110e01c47c60b4c6a0e1c20f0dd907ad1bbb306108a91e07a07e08da7ced00dcd10c3d2d3cfbbf1401c500d4dddedff001,0x1f01f01d4d5f0ef0ff020011f03f030d4c70e0f10c7f0406f05071c4b1f1167bcf1501f0601c80c0c980c6c980bc00c9f07c9c9c788f06c8001f07d103220c8b,0xbcb03220c8c10101106262107272100123101f01bad20110d32101231001f03c5cc0110cd2]) c l3
 have l5:=lSF2 s21d5 63 s21x4 (dH s21P 316 118 [0x1e004404b504b9042b0b1b2b6b7be2babf22cac0204404f0c1e004cb04b8c1d7cccdc2d8b8c3c4b8b8cecfb804404d904404da1e0d0dbc5c6255225520f0d410,0x1bd1b0bdc1bdbdd03b4392d1bb2dcd2d3330b1b20b30d7cc0b30d44101b31b3dbdcd2d33393dddeb43dff002d5f0e20b41e03043bd3b32f0f326b6b76b4cdb4b,0x4c53388f02c7091e03043b33bd2f1032be97c2d8799c63388f04f05baf08c3f08550f114101f081ddf0252bc2e0f06d53c85bcf07041f0911022bbf163f17bc5,0xbff09c4f0955dec72bc52caf0acef0a550f184101f0a1dff04f19d53f1a52d62e05d6f1b041f0b110bbf1c3f1d22d65c0f0bcff0b55f00f052d652]) c l4
 have l6:=lSF2 s21d6 11 s21x5 (dH s21P 21 34 [0x1b51e2b91e5b01b1b2b6b75beba55bfca5]) c l5
 exact lSr2 s21B l6
def s22T:=0x35a035a035a035a
def s22E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s22B:bOK s22T R4 s22E=true:=by decide +kernel
def s22Z:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(43605,4,[2,1,0],false),(3855,3,[0,3,1],false)]
def s22C:=uC [69796480,33345,66112,66624,2,68160,3,0,1,4]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
def s22C1:=t16 s22t.cuts
def s22P:=[[1,2,4,10,11,7,8,9,0,3,5,6,12]]
def s22d3:=mD WD WP 10 11 [252619195300]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 17 18 [0x31a42031d14720314]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R4 s22T 6:=by
 have z:∀ s∈s22Z,SP true R4 s22T s:=zS 2 s22B s19B s19L (zS 0 s22B s1B s1L (zS 0 s22B s0B s0L (zE 0 3 s22B s0B s0L (zS 0 s22B s4B s4L (zN)))))
 have tp:TP true R4 s22T s22t:=mTP2 z
 have c:=mDC2 s22B tp 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,16,64,256,512] [1,4,32,128,1024,2048,4096,8192,16384,32768] s22C1
 have l3:=lSF2 s22d3 0 [] (dH s22P 3 3 [2048]) c (LN0 true s22T 2)
 have l4:=lSF2 s22d4 2 s22x3 (dH s22P 19 21 [0x10e210134923a01b02014]) c l3
 have l5:=lSF2 s22d5 3 s22x4 (dH s22P 25 28 [0x1102e332e0015061061015747b1]) c l4
 exact lSr2 s22B l5
def s23T:=0xf77aa000f77aa
def s23E:=[(0,0,1),(1,9,11),(2,16,20),(3,0,8),(4,0,16)]
theorem s23B:bOK s23T R5 s23E=true:=by decide +kernel
def s23Z:=[(286331153,4,[3,2,4],false),(252645135,6,[0,1,4,3],false),(3342387,3,[0,4,2],false),(61680,4,[0,3,1],false),(1145324612,4,[3,2,4],false),(2863311530,4,[3,4,2,1],true),(3233857728,4,[0,3,4],false),(2779096485,7,[1,0,3,4],false),(3435973836,6,[0,2,3,4],false)]
def s23C:=uC [0,69184,103692140737,2,65603,36931,80096592577,4,68675,110657665,76054657,5,101220481,67666049,2624,69188,102826625,136381057,76122241,101953,6,3,136387201,32833,68167,98881,99905,98888,66113,66625,100417,68673,102984,72257,103496,8,1]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,3,5,7,8,9,10,12,13,14,16,17,18,19],[0,2,4,6,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
def s23C1:=t16 s23t.cuts
def s23P:=[[0,4,3,21,7,5,1,20,11,19,9,41,42,14,40,8],[38,39,13,15,37,43,44,47,2,45,49,16,54,6,10,46],[48,52,55,27,28,32,35,50,51,18,53,23,24,25,30,56],[33,36,12,17,22,26,29,57,31,58,59,34]]
def s23d3:=mD WD WP 28 57 [0xfd2793154f44f7f3b1fd27a21b1f0f31f9b4f0ff1ecc14f44fd1dd354]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 95 49 [0x2315fd1d24f7f315f0c4f1ef7f215431a5f9b4231f9bc94f1ecc1a54f0fcc319f44b5cc21fd11e9fd1d32319f0ff1e2014fd27b2015431f0cfd1194fd27c315f,0xc4fd1ddb5f44fd11f31542fd27db12c31fd11eb12fd27eb4]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 132 71 [0xf7f231542315f9b4cc31a54cc315f0c4cc21d154f1ecc219cc2315c94f1e201a54f0f2031820315fd27f4f1ef1f20154f442039c3315f0c4fd11fb503fd1deb4,0xf4403b12315fd11942c31d154f1e2c3192c3315c9423f80154201fd11e92fd11a315c94]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 62 80 [0xcc231542031a9f1f2031820315f0c4b5f10031542c3b4f212b4201d19f1e201920315c94ca203154]
def s23x6:=t16 s23d6
def s23d7:=mD WD WP 6 6 [2109780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23L:Lw true R5 s23T 8:=by
 have z:∀ s∈s23Z,SP true R5 s23T s:=zS 0 s23B s0B s0L (zS 0 s23B s14B s14L (zS 0 s23B s4B s4L (zS 4 s23B s6B s6L (zS 2 s23B s0B s0L (zS 1 s23B s18B s18L (zS 6 s23B s19B s19L (zE 0 2 s23B s21B s21L (zS 2 s23B s22B s22L (zN)))))))))
 have tp:TP true R5 s23T s23t:=mTP2 z
 have c:=mDC2 s23B tp 37 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,32,128,256,512,1024,4096,8192,16384,65536,131072,262144,524288] [1,4,16,64,2048,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s23C1
 have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
 have l4:=lSF2 s23d4 6 s23x3 (dH s23P 34 53 [0xb9b5b66bd2b301bd0b0b3b0b9b50b05c2c25c250e04b14b156b4]) c l3
 have l5:=lSF2 s23d5 19 s23x4 (dH s23P 268 91 [0x20e02200b920200b5022ab6b30010e11001c3bd1c3bd1c31b01220e0208b3022d7b1008ba0b510081b711818bb002b22e0112e01121121e0616be1e06e0b616,0xb1616b00c4801a1b16b81bc0041aba8bc8040a1c51b86140a1bb0e0405bf0e0cc5c055c050e0cd10041d811818c60e041b7840b71c605bf0e15ce55ce52e1002,0xb2b22552e0595225525e0656cf66c15e066566b456b45c05020e0b402e1b4b40042b42be733c17c77731e345d95]) c l4
 have l6:=lSF2 s23d6 23 s23x5 (dH s23P 451 46 [0xe9b900b50e6b60e2b30e021b0ad021d01e0b12ba2100b60e220280040e34e00d1d2a1a1d2bb0018be12002040e1221722a9002c4210e020080024022dabc00b,0x30e0c80010808080e21010440e4443c933a891a187282c50e01040bf404c80430310cc404c8b713b7c91131e03b7c918131331cd88c60ef3030e640040e03133,0xdb1131e0313310edbf0e8400cf0e025c1c0d325d35e0c72d4250eedc0040e730e02133dd2131e0323212b0b2b2722d1b22b2117133b2312c12e0727127727723,0x19e0233231131e076771676b8716717de1771996b166766bb6bc6336316c7b86b876b876311331baca330808d4ca330df0404ca4133d5133ad591a1372121e02,0x208202002e040221722a92e032f0033223212322332e01]) c l5
 have l7:=lSF2 s23d7 12 s23x6 (dH s23P 52 69 [0xb900cb007090b50b60b3b00b1304040ba404cb04cb0bb497be9d679d6797c43bcc53]) c l6
 exact lSr2 s23B l7
def s24T:=0xacf0acf0acf0acf0
def s24E:=[(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s24B:bOK s24T R4 s24E=true:=by decide +kernel
def s24Z:=[(21845,4,[1,2,3],false)]
def s24C:=uC [0]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
def s24C1:=t16 s24t.cuts
def s24P:=[[0]]
def s24d4:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s24L:Lw true R4 s24T 5:=by
 have z:∀ s∈s24Z,SP true R4 s24T s:=zS 0 s24B s2B s2L (zN)
 have tp:TP true R4 s24T s24t:=mTP2 z
 have c:=mDC2 s24B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [16,32,64,128,1024,2048,8192,32768] [1,2,4,8,256,512,4096,16384] s24C1
 have l4:=lSF2 s24d4 0 [] (dH s24P 2 3 [229]) c (LN0 true s24T 3)
 exact lSr2 s24B l4
def s25T:=0xbebebebebebebebe
def s25E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s25B:bOK s25T R3 s25E=true:=by decide +kernel
def s25t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,7],[0,6])
def s25C1:=t16 s25t.cuts
def s25P:=[[0,1,2,3]]
def s25d1:=mD WD WP 6 11 [0xf05b94bdd94]
def s25x1:=t16 s25d1
def s25d2:=mD WD WP 15 21 [0x2b934bd2b420d94f05204]
def s25x2:=t16 s25d2
def s25d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s25L:Lw true R3 s25T 4:=by
 have tp:TP true R3 s25T s25t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s25T s)
 have c:=mDC2 s25B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s25C1
 have l1:=lSF2 s25d1 0 [] (dH s25P 0 0 []) c (LN0 true s25T 0)
 have l2:=lSF2 s25d2 2 s25x1 (dH s25P 4 4 [272]) c l1
 have l3:=lSF2 s25d3 4 s25x2 (dH s25P 4 4 [291]) c l2
 exact lSr2 s25B l3
def s26T:=0x8af88af88af88af8
def s26E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s26B:bOK s26T R4 s26E=true:=by decide +kernel
def s26Z:=[(43690,4,[1,2,3],false)]
def s26C:=uC [0]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[3,4,5,6,7,9,11,15],[0,1,2,8,10,12,13,14])
def s26C1:=t16 s26t.cuts
def s26P:=[[0]]
def s26d4:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s26L:Lw true R4 s26T 5:=by
 have z:∀ s∈s26Z,SP true R4 s26T s:=zS 1 s26B s25B s25L (zN)
 have tp:TP true R4 s26T s26t:=mTP2 z
 have c:=mDC2 s26B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,64,128,512,2048,32768] [1,2,4,256,1024,4096,8192,16384] s26C1
 have l4:=lSF2 s26d4 0 [] (dH s26P 2 2 [0]) c (LN0 true s26T 3)
 exact lSr2 s26B l4
def s27T:=0x88aaf8a888aaf8a8
def s27E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
theorem s27B:bOK s27T R5 s27E=true:=by decide +kernel
def s27Z:=[(572662306,3,[2,4,3],false),(858993459,5,[0,2,3,4],false),(65535,4,[0,2,3,1],false),(808464432,3,[0,3,4],false),(3284386755,5,[0,1,3,4],false),(2863289685,5,[1,2,0,3],false),(4027576335,5,[0,1,2,4],false)]
def s27C:=uC [0,66625,100929,2,3,4,101441,68677,1,5,6]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[3,5,7,11,12,13,14,15,17,19,21,23,27,31],[0,1,2,4,6,8,9,10,16,18,20,22,24,25,26,28,29,30])
def s27C1:=t16 s27t.cuts
def s27P:=[[0,3,4,8,11,12,13,6,15,2,14,1,5,7,9,10],[16,17,18,19,20]]
def s27d4:=mD WD WP 30 43 [0xd3215c64d7d32154ca201c64d72fd185154d7201c94]
def s27x4:=t16 s27d4
def s27d5:=mD WD WP 49 66 [0xd323154f0620b4f09b5b3b520f29b12015c64d7203154d720920315c94ca203154]
def s27x5:=t16 s27d5
def s27d6:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s27L:Lw true R5 s27T 7:=by
 have z:∀ s∈s27Z,SP true R5 s27T s:=zS 1 s27B s4B s4L (zS 0 s27B s17B s17L (zS 0 s27B s18B s18L (zS 4 s27B s4B s4L (zE 1 2 s27B s5B s5L (zE 0 4 s27B s24B s24L (zE 2 3 s27B s26B s26L (zN)))))))
 have tp:TP true R5 s27T s27t:=mTP2 z
 have c:=mDC2 s27B tp 11 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,32,128,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648] [1,2,4,16,64,256,512,1024,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s27C1
 have l4:=lSF2 s27d4 0 [] (dH s27P 0 0 []) c (LN0 true s27T 3)
 have l5:=lSF2 s27d5 5 s27x4 (dH s27P 30 33 [0x45b094162212b102a729751b2718186]) c l4
 have l6:=lSF2 s27d6 10 s27x5 (dH s27P 44 51 [0x30040502060a010b3002020303030182b4212b5b6b711b8b91]) c l5
 exact lSr2 s27B l6
def s28T:=0x8bf08bf08bf08bf0
def s28E:=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s28B:bOK s28T R4 s28E=true:=by decide +kernel
def s28Z:=[(43690,4,[1,2,3],false),(21845,4,[2,1,3],false),(50115,4,[0,1,3],false),(52428,3,[0,2,3],false),(65280,3,[2,1,0],true)]
def s28C:=uC [41484416,6883457,32832,1,67649,65600,2,3,69185,67136,0,4]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
def s28C1:=t16 s28t.cuts
def s28P:=[[3,7,2,4,5,6,11,0,12,13,14,10,1,8,9,15],[16,17]]
def s28d3:=mD WD WP 13 29 [0xfd18620142c3fd1dfb1fd1862c3b1]
def s28x3:=t16 s28d3
def s28d4:=mD WD WP 23 35 [0x2f1903142c3b42c3b1cb2b420f29b4720b1]
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s28L:Lw true R4 s28T 6:=by
 have z:∀ s∈s28Z,SP true R4 s28T s:=zS 1 s28B s3B s3L (zS 0 s28B s0B s0L (zE 1 2 s28B s3B s3L (zS 2 s28B s9B s9L (zS 8 s28B s4B s4L (zN)))))
 have tp:TP true R4 s28T s28t:=mTP2 z
 have c:=mDC2 s28B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [16,32,64,128,256,512,2048,32768] [1,2,4,8,1024,4096,8192,16384] s28C1
 have l3:=lSF2 s28d3 0 [] (dH s28P 3 4 [31511]) c (LN0 true s28T 2)
 have l4:=lSF2 s28d4 3 s28x3 (dH s28P 19 22 [0x2023458134349a1e23b2b3]) c l3
 have l5:=lSF2 s28d5 6 s28x4 (dH s28P 30 35 [0x202b0020200202b081559a161b4b566b6]) c l4
 exact lSr2 s28B l5
def s29T:=0x9898989898989898
def s29E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s29B:bOK s29T R3 s29E=true:=by decide +kernel
def s29t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4,7],[0,1,2,5,6])
def s29C1:=t16 s29t.cuts
def s29P:=[[0,1,2,3]]
def s29d1:=mD WD WP 6 10 [0xf7d24f5a04]
def s29x1:=t16 s29d1
def s29d2:=mD WD WP 16 21 [0x20d94f0520420c24c8204]
def s29x2:=t16 s29d2
def s29d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s29L:Lw true R3 s29T 4:=by
 have tp:TP true R3 s29T s29t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s29T s)
 have c:=mDC2 s29B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s29C1
 have l1:=lSF2 s29d1 0 [] (dH s29P 0 0 []) c (LN0 true s29T 0)
 have l2:=lSF2 s29d2 2 s29x1 (dH s29P 2 2 [1]) c l1
 have l3:=lSF2 s29d3 4 s29x2 (dH s29P 4 4 [291]) c l2
 exact lSr2 s29B l3
def s30T:=0x8bda8bda8bda8bda
def s30E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s30B:bOK s30T R4 s30E=true:=by decide +kernel
def s30Z:=[(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(255,4,[1,0,2],false),(65280,3,[2,1,0],true),(61680,3,[3,0,1],true),(50115,4,[0,1,3],false),(42405,4,[0,1,3],false)]
def s30C:=uC [33344,1,2625,34370,69185,3,34368,67138,0,4,5,6,2]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,3,4,6,7,8,9,11,15],[0,2,5,10,12,13,14])
def s30C1:=t16 s30t.cuts
def s30P:=[[1,0,5,3,9,12,8,2,13,7,14,6,15,16,4,10],[19,20,11,17,18,21,22,23,24,25,31,32,34,36,37,26],[27,28,29,30,33,35,38,39,40,41,42,43,44]]
def s30d3:=mD WD WP 15 27 [0xf5a03a4f9db5baf5bb4ba2fce34]
def s30x3:=t16 s30d3
def s30d4:=mD WD WP 143 98 [0xc82b931420fc6b1c820d99f7d203920f6fb12b4f0520c2b1c8f05209ba2039ba2b120fceb4203c2a4c820392f01b1ba20b4ba2b120fceb4f1c20b1f1f203c24c,0x8f1f2034f5a20314f0220c292f9d039c8201d14f02c82014f11203920faab1f4120b1f53b5f532b12fd1e00b420fd146b1]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 60 72 [0x20b9314203d99f0520392031a42039f1f2034203c214c820392031b742031d14f0220314]
def s30x5:=t16 s30d5
def s30d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30L:Lw true R4 s30T 7:=by
 have z:∀ s∈s30Z,SP true R4 s30T s:=zS 0 s30B s1B s1L (zS 0 s30B s0B s0L (zS 0 s30B s3B s3L (zS 8 s30B s4B s4L (zS 4 s30B s4B s4L (zE 1 2 s30B s25B s25L (zE 0 2 s30B s29B s29L (zN)))))))
 have tp:TP true R4 s30T s30t:=mTP2 z
 have c:=mDC2 s30B tp 13 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,16,64,128,256,512,2048,32768] [1,4,32,1024,4096,8192,16384] s30C1
 have l3:=lSF2 s30d3 0 [] (dH s30P 1 1 [1]) c (LN0 true s30T 2)
 have l4:=lSF2 s30d4 4 s30x3 (dH s30P 53 65 [0x771e331b31b33320108a01e0b021e0b31e2b11e033b22b2278a1190202299220]) c l3
 have l5:=lSF2 s30d5 32 s30x4 (dH s30P 241 43 [0x101e00e168a44b432230e0404004b1141b2003223401b7b8b9b4b716003223040e1b5b6110e13503121512621ba2bb5225bc224001100110e351bd1be1c421c,0x5c6c722c8050353b035350e5b0bfb0c0774b5040c9bdbf161464114c132230cab404611322386b1b6bec0141699c2c325020cb1313e052cc2241125020cd4c21,0x2621ce2cf4323e0220d0201d121332e05c1c3253243]) c l4
 have l6:=lSF2 s30d6 11 s30x5 (dH s30P 26 35 [0x8060a0b10b2b805b96b56b66ba655bbbc5]) c l5
 exact lSr2 s30B l6
def s31T:=0x9bb89bb89bb89bb8
def s31E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s31B:bOK s31T R4 s31E=true:=by decide +kernel
def s31Z:=[(61680,4,[3,1,0],true),(3855,3,[0,3,1],false),(13107,4,[2,3,0],false),(255,3,[0,2,1],false),(43690,4,[1,2,3],false),(65280,4,[2,1,0],true)]
def s31C:=uC [104860288,0,1,2,36930,3,5184,4,2624,5,4162,33348,2629,34372,3653,66116,67140,3648]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[3,4,5,7,8,9,11,12,15],[0,1,2,6,10,13,14])
def s31C1:=t16 s31t.cuts
def s31P:=[[3,1,2,5,9,7,19,8,18,20,4,22,23,13,16,21],[11,24,25,14,26,27,17,0,6,10,12,15,28,29,30,31]]
def s31d3:=mD WD WP 14 25 [0xcb2fa934c82faf14fd28003b1]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 75 122 [0x20fa9314f06203b74cbf06203420faf314f0920c29c8f09209fd1e12039c8fd1e1209c820fd1879f812039cbf812034cb2fd188b1fd14220314203fc89]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 45 61 [0xd320314f06b5f09b520c29c8203b1c8209203b74cb20314cb203420f29314]
def s31x5:=t16 s31d5
def s31d6:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s31L:Lw true R4 s31T 7:=by
 have z:∀ s∈s31Z,SP true R4 s31T s:=zS 4 s31B s2B s2L (zS 0 s31B s9B s9L (zS 0 s31B s6B s6L (zS 0 s31B s9B s9L (zS 1 s31B s25B s25L (zS 8 s31B s2B s2L (zN))))))
 have tp:TP true R4 s31T s31t:=mTP2 z
 have c:=mDC2 s31B tp 18 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,128,256,512,2048,4096,32768] [1,2,4,64,1024,8192,16384] s31C1
 have l3:=lSF2 s31d3 0 [] (dH s31P 1 2 [188]) c (LN0 true s31T 2)
 have l4:=lSF2 s31d4 3 s31x3 (dH s31P 22 23 [0x128180a6306020bd9523170]) c l3
 have l5:=lSF2 s31d5 14 s31x4 (dH s31P 195 112 [0x5021123443050e3112820212423be51e02126912350b430211233aa53e0b0b143430e11e3b0b5bfb51010e31e1252b611212423211221e20021212b22b71e0,0x2b82b90e1b1b2b8b20e7677c04e30e544747353ba3021120034430e1340034433b33c10403bb3c20e19b3bbb30e325c322c402124321e321]) c l4
 have l6:=lSF2 s31d6 10 s31x5 (dH s31P 28 35 [0x5806115954501b41b0b104b60b7b9ba141]) c l5
 exact lSr2 s31B l6
def s32T:=0x9a9a9a9a9a9a9a9a
def s32E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s32B:bOK s32T R3 s32E=true:=by decide +kernel
def s32t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4,7],[0,2,5,6])
def s32C1:=t16 s32t.cuts
def s32P:=[[0,1,2,3,4]]
def s32d1:=mD WD WP 3 4 [51236]
def s32x1:=t16 s32d1
def s32d2:=mD WD WP 19 25 [0x2f193420c24c8204c8234c824]
def s32x2:=t16 s32d2
def s32d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s32L:Lw true R3 s32T 4:=by
 have tp:TP true R3 s32T s32t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s32T s)
 have c:=mDC2 s32B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s32C1
 have l1:=lSF2 s32d1 0 [] (dH s32P 0 0 []) c (LN0 true s32T 0)
 have l2:=lSF2 s32d2 1 s32x1 (dH s32P 2 2 [0]) c l1
 have l3:=lSF2 s32d3 5 s32x2 (dH s32P 5 5 [4660]) c l2
 exact lSr2 s32B l3
def s33T:=0x99bc99bc99bc99bc
def s33E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s33B:bOK s33T R4 s33E=true:=by decide +kernel
def s33Z:=[(21845,4,[2,3,1],false),(255,4,[0,1,2],false),(3855,4,[1,0,3],false),(61680,4,[3,1,0],true),(13107,3,[2,3,0],false)]
def s33C:=uC [33344,34369,68162,2627,0,4,1,3,2,33856]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[2,3,4,5,7,8,11,12,15],[0,1,6,9,10,13,14])
def s33C1:=t16 s33t.cuts
def s33P:=[[1,0,6,2,3,5,4,7,8,10,12,13,11,15,16,14],[17,19,24,9,18,20,21,22,23,25]]
def s33d2:=mD WD WP 4 9 [67956181876]
def s33x2:=t16 s33d2
def s33d3:=mD WD WP 15 27 [0xbe20d1420f0db1f790b7b1f11b5]
def s33x3:=t16 s33d3
def s33d4:=mD WD WP 93 128 [0x2031fd2824be2031420b91d14f0220b9142031f0d4bd201d14f02bd2014203ab74ba20314f0220a4f79031b74f1120314f11031b74f11031420b7d142f4a0314]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 38 46 [0x20b9314bd20b12031a42031b74b620314201d14f022014]
def s33x5:=t16 s33d5
def s33d6:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s33L:Lw true R4 s33T 7:=by
 have z:∀ s∈s33Z,SP true R4 s33T s:=zS 0 s33B s1B s1L (zS 0 s33B s3B s3L (zS 0 s33B s32B s32L (zS 4 s33B s2B s2L (zS 0 s33B s4B s4L (zN)))))
 have tp:TP true R4 s33T s33t:=mTP2 z
 have c:=mDC2 s33B tp 10 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,32,128,256,2048,4096,32768] [1,2,64,512,1024,8192,16384] s33C1
 have l2:=lSF2 s33d2 0 [] (dH s33P 0 0 []) c (LN0 true s33T 1)
 have l3:=lSF2 s33d3 1 s33x2 (dH s33P 2 2 [145]) c l2
 have l4:=lSF2 s33d4 4 s33x3 (dH s33P 32 39 [0x9090b1b101013e10e0a1b0001a11b044004e03]) c l3
 have l5:=lSF2 s33d5 16 s33x4 (dH s33P 158 54 [0x16156511344309b10ab0561134430b450151600b2b31010e0b52595b93232b6343411b521ba691bbbcbd5050e042b7243434551be51003443520550221a1b211,0x211017417702b7202744722738383838272b8b0b8b302b62020220]) c l4
 have l6:=lSF2 s33d6 7 s33x5 (dH s33P 26 31 [0x696b167686a6287782b0b4227b28b32]) c l5
 exact lSr2 s33B l6
def s34T:=0x8bd08bd08bd08bd0
def s34E:=[(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
theorem s34B:bOK s34T R4 s34E=true:=by decide +kernel
def s34Z:=[(52428,3,[0,2,3],false),(21845,4,[2,1,3],false),(43690,3,[1,3,2],false),(61680,3,[3,0,1],true),(13107,4,[3,0,2],false),(65280,3,[2,1,0],true)]
def s34C:=uC [0,33345,2,69185,3,4,33348,1,5]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[4,6,7,8,9,11,15],[0,1,2,3,5,10,12,13,14])
def s34C1:=t16 s34t.cuts
def s34P:=[[0,2,4,1,5,8,7,9,10,15,18,19,21,3,6,11],[12,13,14,16,17,20,24,25,31,22,23,26,27,28,29,30]]
def s34d3:=mD WD WP 10 20 [0x7fd189204f0220fd1874]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 106 48 [0x20fc631420fd14cb1203fd1e292f6f392fd2830b4ba2b17203a420fce314fd18920b1f1f203d147f1f2034f5a0314f0220c2b1203fd1cd920fd18739c8201d14,0xf02c8201420faa39f5b0b12fd188b5f41b4f532b420f29b4]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 68 85 [0x20b9314203d99f0520392031a4f1f20314203c29c820392031b74cb2031420f29b12031d14f02203147b5]
def s34x5:=t16 s34d5
def s34d6:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34L:Lw true R4 s34T 7:=by
 have z:∀ s∈s34Z,SP true R4 s34T s:=zS 2 s34B s9B s9L (zS 0 s34B s0B s0L (zS 1 s34B s9B s9L (zS 4 s34B s4B s4L (zS 0 s34B s0B s0L (zS 8 s34B s4B s4L (zN))))))
 have tp:TP true R4 s34T s34t:=mTP2 z
 have c:=mDC2 s34B tp 9 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,64,128,256,512,2048,32768] [1,2,4,8,32,1024,4096,8192,16384] s34C1
 have l3:=lSF2 s34d3 0 [] (dH s34P 0 0 []) c (LN0 true s34T 2)
 have l4:=lSF2 s34d4 2 s34x3 (dH s34P 28 30 [0x3100b21337337032024844810b30]) c l3
 have l5:=lSF2 s34d5 23 s34x4 (dH s34P 250 36 [0x30e010610040702080503231e0401033b4151e20b5014433151b661313261b313631e04140101b759b8112331e0004121b93316613136ab0303060010ba020e1,0x202b1be05001030e04050bf040e0240bbbc3001040e1c000240e01c100360e020c204b2040e1431314040552e05525a3261312c32bb4240202c4252e15231134,0x45bd22b1bc5225311320042e0bd9b02e05]) c l4
 have l6:=lSF2 s34d6 13 s34x5 (dH s34P 24 33 [0x4764686b46b56b64b7494b84b9ab0bab1]) c l5
 exact lSr2 s34B l6
def s35T:=0x88bbdff088bbdff0
def s35E:=[(0,12,13),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
theorem s35B:bOK s35T R5 s35E=true:=by decide +kernel
def s35Z:=[(84215045,4,[3,1,4],false),(168430090,4,[1,3,4],false),(572662306,4,[2,4,3],false),(4042322160,5,[3,4,1,0],true),(43690,4,[1,2,3],false),(4042260480,3,[3,1,0],true),(252645135,6,[0,1,3,4],false),(4026593280,3,[4,0,1],true),(286331153,4,[2,3,4],false),(13107,4,[2,3,0],false),(2779096485,7,[0,1,3,4],false),(13369548,3,[0,2,4],false),(3435934515,7,[0,1,2,3],false),(202116108,3,[0,3,4],false),(2857740885,7,[1,0,2,4],false),(858993459,6,[2,0,4,3],false),(4027576335,7,[0,1,2,4],false),(5570645,3,[2,4,1],false)]
def s35C:=uC [0,1,33346,5699,4,67140,69184,5,34372,104006,40515,7,8,9,66120,140083850,34369,2,2624,11,98890,101964,68678,101446,3,13,36937,102990,67654,98895,103494,101958,102470,14,10,6,15,16,68176,69200,102988,102982,17,12]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[4,5,6,7,8,9,10,11,12,14,15,16,17,19,20,21,23,27,31],[0,1,2,3,13,18,22,24,25,26,28,29,30])
def s35C1:=t16 s35t.cuts
def s35P:=[[0,4,1,7,11,2,13,3,12,5,19,24,17,25,8,35],[6,36,9,44,45,14,46,49,20,33,50,54,48,10,51,52],[58,47,53,55,57,16,18,21,65,30,34,56,60,66,71,37],[59,61,62,63,29,64,68,69,70,73,76,77,79,84,117,27],[67,72,31,75,78,80,81,82,83,85,86,87,88,89,90,91],[92,93,74,32,94,98,99,102,103,104,106,107,41,42,119,120],[15,22,23,26,28,38,39,40,95,96,97,100,101,105,108,109],[110,111,112,113,114,115,116,118,121,43]]
def s35d3:=mD WD WP 13 33 [0xc7f22fd12014c7fd2841c64f22fd18ab4]
def s35x3:=t16 s35d3
def s35d4:=mD WD WP 80 40 [0xf22fd12001c64c7f22f09b1c7fd1202154c7fd1211f0cc64f0ec721f0c4fd14df2201c64f0ef22f45014fd14ec7f221c64f0ec7f22214f450fd14f154c72b42f,0xd18a15c64f45b5f0efd14df45054f0ec72fd1509]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 266 92 [0xd321b75c64d323b75c94d3c7215c64fd18b23154201fabc64f22f09019fd12020159c7f092b1c721f0c820f65b4f0e20b1f22f45018c7f222b1f2220f65b1f0e,0xf22209f00f7903154cbf11b1f00f110b4f9c203b78f00201c64f9ccb2035420fd14f318f822015c6420fd14fb1cbf450b1cbf1bb4cbc72b1cbf2e035c94cbf63,0xb4cbf1d2b1fd14d2015c64f0ef4520154fd14df45015c64f0ef4501542fd150015c64f0ec720154fd14ec7215c64c7fd121b4f82c7b4c72fd150b1f0ec72154f,0x1d215c6420fd285b4d7f1d2154fd14920314f1df2e23154f1df2e0b1f1df2eb1f1df630b4f1df63b1f1dfd2862b4]
def s35x5:=t16 s35d5
def s35d6_0:=mD WD WP 356 3 [0xcb2b93154d3231b78d32015c64d320315c9420315fab4f22f0903154f092015c64f0920315c94fd17e203154f352b1201f0cc64f4420315420fd15192031fd28,0x79f22201c64f5a03154f782b5fd17fb5f79031b78f11b5f110318cb231b79203b7d18201b75c64d7201b754203b75c94ca203b75420315fcf4f002031b754f00,0x2031b2cb20315fd1e34b5fd288203154cb2031d18cb2038cb20315c64cb209d7cb20154cb20315c94cb2038cacb20354f5320318203cf1d18f9c2031b2f1bb4c,0x72b5c72b1f0e20b4f452015c64f45b4f1bb52fb0b4c720b4c72b12015c6c94ca2015c6420f65b1f0e20b1b5d72015c94d7ca201542031fd11e8ca20318203cf1,3220]
def s35d6_1:=mD WD WP 83 118 [0xf2e20315c94f2eb4f63b5f63031542fd11a315c94f1d20b4f1d203154f1d2315c94f1d23154ca2031c9420fad315420315c94cac02031420f9e154]
def s35d6:=(s35d6_0++s35d6_1)
def s35x6:=t16 s35d6
def s35d7:=mD WD WP 122 24 [0x20b93154d320b1203d99f0920392031a8d52031820315f0c4f10203154f22b5203c292031b78cb2031820315d442031d15420315c6420b1d720154f1e203b120,0x3cf920315c94ca203154c0b5]
def s35x7:=t16 s35d7
def s35d8:=mD WD WP 6 6 [2109780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35L:Lw true R5 s35T 9:=by
 have z:∀ s∈s35Z,SP true R5 s35T s:=zS 0 s35B s0B s0L (zS 1 s35B s3B s3L (zS 1 s35B s1B s1L (zS 4 s35B s17B s17L (zS 1 s35B s3B s3L (zS 20 s35B s4B s4L (zS 0 s35B s28B s28L (zS 12 s35B s4B s4L (zS 0 s35B s8B s8L (zS 0 s35B s6B s6L (zE 0 2 s35B s30B s30L (zS 2 s35B s9B s9L (zE 1 4 s35B s31B s31L (zS 2 s35B s9B s9L (zE 0 3 s35B s33B s33L (zS 0 s35B s14B s14L (zE 2 3 s35B s34B s34L (zS 0 s35B s4B s4L (zN))))))))))))))))))
 have tp:TP true R5 s35T s35t:=mTP2 z
 have c:=mDC2 s35B tp 44 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [16,32,64,128,256,512,1024,2048,4096,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648] [1,2,4,8,8192,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s35C1
 have l3:=lSF2 s35d3 0 [] (dH s35P 0 0 []) c (LN0 true s35T 2)
 have l4:=lSF2 s35d4 3 s35x3 (dH s35P 12 19 [0xb8e0b9bb22b95bbbb7]) c l3
 have l5:=lSF2 s35d5 15 s35x4 (dH s35P 190 127 [0x2251525e19b59e1010e01013e10020e050020b85b9200b80bb3b37bbb95c65e3353c1353c1b720e0500bc025c2c2bfc35e3b5b95c25c2c402c220bfc44995544,0x9e14422003e175757c75c057c77e0c0785650c852bc22b7bfd0ba71bcc91277004c9f25bf3375e0355c33b3c6c0776c565773b54c5c1c43e1993993e19339e1]) c l4
 have n5:51=s35d5.length:=by decide +kernel
 have l6_0:=lSF2 s35d6_0 51 s35x5 (dH s35P 1736 70 [0x98009800559e4499caca9e18e055b1822b12822b1286cbcbb8cb55b9a110e0205050055005505050e050e05505b85515bb0e050502b95a010e010e313153835,0x83c601c10e313212100202820420080e121001bc0e2ba0502001c10011070bf01010e21bc01bac3001028a0e158850e32112008810112e262e1b15b1515152e6,0x12e712e01e10520220202e10bd20225e12e35e2c42e1c733c02bd20e12205b14502202210012e11211020202202202020202e2545651512e310e01e142e00420,0x2e0465484564cc020212e01101102e80e1220520bc20220c820225e6d0c9c2c2c5220e02202e50220545b1515102020210221e10220500507507713314a774f2,0x6022050053007350343a7763363f2773b0378e04284e084e004044b24e0af284d54b1b18405454b14d14424244b2554a14d612ef405b145b1d151512e312e01e,0x18e048404994d14e0b24e0a99cbcbb24e1a7454540404e1b2400504d76b804f04202415544545464e055464e011343d81477464b2b20b20b2446cb0b20202b22,0x6e0b26b26e113316b94e1645454464e01414115164554466446ae06a66110302023263cc33070743e0651d5d6443402205635077014513e0633d83e046318b1a,0x9aa65030202329369593563cc3307076381513302203607703633993307f294a744a070b27cacab277a55d9b27e0b27da0770a77cd8b18a77b27702204455133,0x1d277f059955dbdc5454996dd66776b20b20b2b26b2e060220b26e01331996b266996e08b148aa44116699d3f06995685de66776a181515a6577a6a61a619e16,0x6022077077080051331caca7744d9ab0b270ace02205a353007370100177ce33ced7dace373b037342e102e002e40e0220545b1515102020210221e102207706,0x71750a44a1005b5b3b5b35b56757b5644ab333b3aa66b5b3b3b5b57b07b56a44ab33b5b3b577b5b5b3b5b3b53b5b3b57b0b5f077b57b0b5f077b333b302205a4,0x504717b70771001b744b7b77744b7330e0ba05040f17001bd00220201010101001bd001c8070011bab0b0f080e0ba0ba040df03bd01c81e0ba44db1331bab077,0xb0b0133147b074f000e025252121221221e0bd545dc51515b075b0b01e147742e05e1ba545655355bab0575b05465665356e0b06334477436b0022077d244f09,0x1305e06b3bbb355b0b0644ddb333b3566757b0f016b0f0ab3b3f0bf0c44f0db333b36e0c3b34b3b33c43b3d0b0b077b3b0b333b347b074f023f07b0113103f04,0x2021146335363563f0e1131331e03133707022056351131077311316613e0131133130202c7c944545d244771301443347b074f18402205f0f4577130144c0c5,0xf084f004e1f014f02334747b7b7020202020220220bd20215456515156756b01e147740e03e010303030202126e0363363f101131e130303e110220363611316,0x61311020246545677070711771101100220563507701131661e031141441e0314f1111]) c l5 n5
 have l6_1:=lSF2 s35d6_1 51 s35x5 (dH s35P 312 119 [0x21018f121124d383833f133f143303034131e0331e0304f0653b135f153f161123231131e132ef40545b151512e312e01e18385353b1364663cc3e343e043e06,0x15f13f154de63302203307708115133569a9633a644a933966de9638f123f149393f163e34939e033a99f19a33b2a4969339b2939a949e2434393f0e3f109933,0x91e10334a33116a0a0202a2336a6a330770145153316603020212465383563cc1107071131e13a1f111e231e2771e6677664461e1b77471711071e1]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s35d7 78 s35x6 (dH s35P 1329 121 [0x8002e20e22020120220e122058858b85151002e100282e082e012e012202020210221e10e220e8b10e0b10e0b10e010e380ea60e158b95885185110e3bb0e0,0x1c6a10efb020200545b151510e610e320e020e020e021e10e380e080e720e0c10e010e280e3be0e6bc0e18e118810e3bf0e01c3a102020e3be002e2020202205,0x45b1282e2b151510202002200220210220e01e1212e01220e380e080e2cf0e2b40e0be0e0c40020010eb10010e58e11e10e310e01e10620220e2202001002e20,0x2205b15b15151282b62e2b12c702020221c002e0002200221e12be2e2c80e610e010e810e010020e210eb10e18e11e10e310e01e12e362e08002e0d022020cf2,0xe0c92e0be0e122062020e020bc2022002200102205656515102020221c502e01e102020e3b0cf220022b0d502020202080780e2844a833678807b00b4707b00b,0x474d47b04d17b0317b03d67163348b688b98844b1844b180d7be4240b12d8da8b186844a88b648acdab6cd868644d244f2a404b0404b064f05b2db448864dcad,0xd4614d3f06de4180b12b1280acdb6a0b2b0ab0b208e061f17f08adf6188b888b68b18b18b18b18b1868a8a88acd88b68b6686ccaf00f09b2af2b6f01f0ab2f0b,0x66f0cf0daf026818181318181e28012301283368686181381e2a3b23136361303b030361331663d33df6638802020b400b00020200220022020207b070b4d94d,0x24f00f09b087b078b0f0ed933f2c00b4007b07b0b007b00b470e0f0f334317b03f107102020b4010bd01020202202200b0cf220022b0f11067b0760b4644f011,0x33168b0b67b078b0f12b0f130b47b00b47b000100b4b47171e03314d47b07b04f140e061bb1bf1f041e0c011c5f15f161bd1f196f056f0a16616f2db06f2ef2f,0x1f1af1b1f30b0b0f31b4e00e2b4060b40b4e0f1c0202020202026db6f0b16611f1df1e1002e1007116711871b0f1c711f32711d40e12020e2202022022077064,0x461e107070071001eb01210121e56e11e0618116e11e201b01d4101b411af0ff18a1e5f1f1e1f201e261c61f21131c3141e2f330f34be123012f35f36633f216,0x4dc4f0cf0d133168f37b63d338f38f39f3af3b434313f1a3f1d1303b0303b01f2013f031e23f1ff03301212f22038af3c3df68303b03b0301e03f03f2361a1ce,0x131a1f221e2633a6add6af021331a3ce313f1b3f1e1e03f031f241101212101e061e081011b0f3d1e10b411f231ef10b744b764461e1b74b741e8f241]) c l6
 have l8:=lSF2 s35d8 22 s35x7 (dH s35P 42 85 [0xb6b8b9b6b4bbcfcfc6c1bebebcbfc3c4b4c7b6b4b6c0b6c8b6d0b6f3eb4c9b4d4b4c5d5b4d1d6d7d8dacd]) c l7
 exact lSr2 s35B l8
def s36T:=0x8e8e8e8e8e8e8e8e
def s36E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s36B:bOK s36T R3 s36E=true:=by decide +kernel
def s36t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,7],[0,4,5,6])
def s36C1:=t16 s36t.cuts
def s36P:F (F Nat):=[]
def s36d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s36L:Lw true R3 s36T 4:=by
 have tp:TP true R3 s36T s36t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s36T s)
 have c:=mDC2 s36B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s36C1
 have l3:=lSF2 s36d3 0 [] (dH s36P 0 0 []) c (LN0 true s36T 2)
 exact lSr2 s36B l3
def s37T:=0xbbc0bbc0bbc0bbc
def s37E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s37B:bOK s37T R4 s37E=true:=by decide +kernel
def s37Z:=[(50115,4,[0,3,1],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(43690,4,[1,2,3],false),(52428,4,[2,3,0],true),(21845,5,[1,2,3],false)]
def s37C:=uC [67136,34369,34370,66627,4,65601,67137,5,3,0,33861,68165,1,2]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[2,3,4,5,7,8,9,11],[0,1,6,10,12,13,14,15])
def s37C1:=t16 s37t.cuts
def s37P:=[[4,1,7,2,3,0,14,15,16,12,8,9,17,18,11,13],[5,6,10,19,20,21]]
def s37d3:=mD WD WP 14 27 [0xbd31fd14b4bd3f2814fd1e403b1]
def s37x3:=t16 s37d3
def s37d4:=mD WD WP 42 63 [0xf07bd314b6b5bd031d142031fd14b4b6f072314203f289f41031d142f9a0314]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 16 23 [0xbd0314f072b5b6b52031d14]
def s37x5:=t16 s37d5
def s37d6:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s37L:Lw true R4 s37T 7:=by
 have z:∀ s∈s37Z,SP true R4 s37T s:=zE 1 2 s37B s2B s2L (zS 0 s37B s3B s3L (zS 0 s37B s3B s3L (zS 1 s37B s8B s8L (zS 2 s37B s36B s36L (zS 0 s37B s20B s20L (zN))))))
 have tp:TP true R4 s37T s37t:=mTP2 z
 have c:=mDC2 s37B tp 14 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,16,32,128,256,512,2048] [1,2,64,1024,4096,8192,16384,32768] s37C1
 have l3:=lSF2 s37d3 0 [] (dH s37P 1 1 [5]) c (LN0 true s37T 2)
 have l4:=lSF2 s37d4 3 s37x3 (dH s37P 28 30 [0x155165513475034348051617b5b624]) c l3
 have l5:=lSF2 s37d5 8 s37x4 (dH s37P 92 108 [0x201a413a4310e06130e0731813244211003b1b0300b70610550b22442331b8b010e044070b23003b382b32424b9aba0b0013913e011]) c l4
 have l6:=lSF2 s37d6 4 s37x5 (dH s37P 20 24 [0x2200262e59070b40809b19b4]) c l5
 exact lSr2 s37B l6
def s38T:=0x8aea8aea8aea8aea
def s38E:=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s38B:bOK s38T R4 s38E=true:=by decide +kernel
def s38Z:=[(61680,4,[0,1,3],false)]
def s38C:=uC [0]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
def s38C1:=t16 s38t.cuts
def s38P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,15,13,14]]
def s38d3:=mD WD WP 63 110 [0xf772014203f434f7f203420fc61420fd14c34be20b12d23142cdb420fd14ab12fd1223b1fd1232b4fd18920b1fd186b520faab1b6cb234]
def s38x3:=t16 s38d3
def s38d4:=mD WD WP 49 69 [0xcc2031420b9b1d320b1bdb5f09b52031a4b320314f1fb52c3b42031b74b620314cbb5]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s38L:Lw true R4 s38T 6:=by
 have z:∀ s∈s38Z,SP true R4 s38T s:=zS 4 s38B s36B s36L (zN)
 have tp:TP true R4 s38T s38t:=mTP2 z
 have c:=mDC2 s38B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,64,128,512,2048,32768] [1,4,16,256,1024,4096,8192,16384] s38C1
 have l3:=lSF2 s38d3 0 [] (dH s38P 0 0 []) c (LN0 true s38T 2)
 have l4:=lSF2 s38d4 15 s38x3 (dH s38P 22 28 [0x12340567809ab00b10b3b40b2b2]) c l3
 have l5:=lSF2 s38d5 12 s38x4 (dH s38P 18 23 [0x12340e156780e39ab0b10e3]) c l4
 exact lSr2 s38B l5
def s39T:=0x1bc01bc01bc01bc
def s39E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s39B:bOK s39T R4 s39E=true:=by decide +kernel
def s39Z:=[(50115,5,[0,1,3],false),(21845,5,[1,2,3],false),(13107,4,[2,0,3],false),(3855,4,[1,0,3],false),(255,4,[0,1,2],false)]
def s39C:=uC [0,1,102304384,33345,2,3,4,66113,68161]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[2,3,4,5,7,8],[0,1,6,9,10,11,12,13,14,15])
def s39C1:=t16 s39t.cuts
def s39P:=[[1,0,4,5,6,3,9,10,11,7,8,2,12,13,14,15],[16,17,18]]
def s39d3:=mD WD WP 12 23 [0xf113c214f410b4fd28903b1]
def s39x3:=t16 s39d3
def s39d4:=mD WD WP 52 77 [0x23c21b7420c21d142031fd1784f7820314f11031b74f110314d82b5f41031d14f410314f532b5]
def s39x4:=t16 s39d4
def s39d5:=mD WD WP 18 21 [0x203c2142031b742031d14]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s39L:Lw true R4 s39T 7:=by
 have z:∀ s∈s39Z,SP true R4 s39T s:=zE 1 2 s39B s10B s10L (zS 0 s39B s20B s20L (zS 0 s39B s0B s0L (zS 0 s39B s0B s0L (zS 0 s39B s3B s3L (zN)))))
 have tp:TP true R4 s39T s39t:=mTP2 z
 have c:=mDC2 s39B tp 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,16,32,128,256] [1,2,64,512,1024,2048,4096,8192,16384,32768] s39C1
 have l3:=lSF2 s39d3 0 [] (dH s39P 0 0 []) c (LN0 true s39T 2)
 have l4:=lSF2 s39d4 3 s39x3 (dH s39P 14 16 [0x6117110806b007b0]) c l3
 have l5:=lSF2 s39d5 10 s39x4 (dH s39P 63 74 [0x5e105051e462117348b1492090909b2b362e1424181b422a30a0a0ab5b673181b73e043433]) c l4
 have l6:=lSF2 s39d6 3 s39x5 (dH s39P 14 15 [0xe9261127243834]) c l5
 exact lSr2 s39B l6
def s40T:=0x8bdff0008bdff0
def s40E:=[(0,12,13),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
theorem s40B:bOK s40T R5 s40E=true:=by decide +kernel
def s40Z:=[(2863311530,7,[1,2,3,4],false),(858993459,7,[0,2,3,4],false),(16711680,3,[2,1,0],true),(84215045,4,[3,1,4],false),(4042322160,6,[4,3,0,1],true),(202116108,4,[0,3,4],false),(4027576335,7,[0,1,2,4],false),(16711935,6,[0,1,2,4],false),(43690,4,[1,2,3],false),(2857740885,7,[1,0,2,4],false)]
def s40C:=uC [102976,134320769,2,3,138414724,135893632,5,142084740,136417920,136417921,6,7,4,102471,8,9,102977,2628,104001,0,1]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[4,5,6,7,8,9,10,11,12,14,15,16,17,19,23],[0,1,2,3,13,18,20,21,22,24,25,26,27,28,29,30,31])
def s40C1:=t16 s40t.cuts
def s40P:=[[2,3,0,6,14,11,1,5,12,16,21,10,18,19,20,4],[13,15,22,23,24,7,8,9,17]]
def s40d5:=mD WD WP 6 10 [0xf1df2e3154]
def s40x5:=t16 s40d5
def s40d6:=mD WD WP 24 35 [0xf2e0315c94f1d2b4f1d2315420f91315c94]
def s40x6:=t16 s40d6
def s40d7:=mD WD WP 25 31 [0x20f663154d720b120315c94c0203154]
def s40x7:=t16 s40d7
def s40d8:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s40L:Lw true R5 s40T 9:=by
 have z:∀ s∈s40Z,SP true R5 s40T s:=zS 1 s40B s37B s37L (zS 0 s40B s21B s21L (zS 16 s40B s4B s4L (zS 0 s40B s0B s0L (zS 4 s40B s38B s38L (zS 2 s40B s2B s2L (zE 2 3 s40B s7B s7L (zS 0 s40B s28B s28L (zS 1 s40B s3B s3L (zE 0 3 s40B s39B s39L (zN))))))))))
 have tp:TP true R5 s40T s40t:=mTP2 z
 have c:=mDC2 s40B tp 21 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,64,128,256,512,1024,2048,4096,16384,32768,65536,131072,524288,8388608] [1,2,4,8,8192,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s40C1
 have l5:=lSF2 s40d5 0 [] (dH s40P 0 0 []) c (LN0 true s40T 4)
 have l6:=lSF2 s40d6 1 s40x5 (dH s40P 67 81 [0x2e06e30a100b40e56e070a00707300ba0e57e13e1033630067e107707007033030030e11bbbc3b400]) c l5
 have l7:=lSF2 s40d7 4 s40x6 (dH s40P 224 127 [0x1e421e021ea613161e33e51e3b01e051181e381e1b54b5401120211061301161e0010b001050181e501101001e031e0033030030181101101e080e12ef00ab62,0xe56969656060646699036693b7b805504004b910801bd805505040540554102420146034306410848010420554e505504004b1e105504004055040040504055]) c l6
 have l8:=lSF2 s40d8 4 s40x7 (dH s40P 40 54 [0x92b22b228252b62b22b22988b35b3959b39b358b0b0a8b785b85b9]) c l7
 exact lSr2 s40B l8
def s41T:=0xe8e8e8e8e8e8e8e8
def s41E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s41B:bOK s41T R3 s41E=true:=by decide +kernel
def s41t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s41C1:=t16 s41t.cuts
def s41P:F (F Nat):=[]
def s41d3:=mD WD WP 4 4 [8244]
set_option maxHeartbeats 0 in
theorem s41L:Lw true R3 s41T 4:=by
 have tp:TP true R3 s41T s41t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s41T s)
 have c:=mDC2 s41B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s41C1
 have l3:=lSF2 s41d3 0 [] (dH s41P 0 0 []) c (LN0 true s41T 2)
 exact lSr2 s41B l3
def s42T:=0x36e036e036e036e
def s42E:=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem s42B:bOK s42T R4 s42E=true:=by decide +kernel
def s42Z:=[(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(43690,4,[1,2,3],true),(21845,4,[1,2,3],false),(13107,3,[0,3,2],false)]
def s42C:=uC [0,1,66113,66112,2,3,4,66625,66624,68160,5,68672]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
def s42C1:=t16 s42t.cuts
def s42P:=[[4,5,6,0,1,2,3,10,7,8,9,12,13,11,14,15]]
def s42d4:=mD WD WP 10 15 [0x20faa1b74d820b1]
def s42x4:=t16 s42d4
def s42d5:=mD WD WP 22 25 [0x31a4b303142031b74b620314]
def s42x5:=t16 s42d5
def s42d6:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s42L:Lw true R4 s42T 7:=by
 have z:∀ s∈s42Z,SP true R4 s42T s:=zS 4 s42B s19B s19L (zS 0 s42B s8B s8L (zS 0 s42B s6B s6L (zS 1 s42B s41B s41L (zS 0 s42B s0B s0L (zS 0 s42B s4B s4L (zN))))))
 have tp:TP true R4 s42T s42t:=mTP2 z
 have c:=mDC2 s42B tp 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,4,8,32,64,256,512] [1,16,128,1024,2048,4096,8192,16384,32768] s42C1
 have l4:=lSF2 s42d4 0 [] (dH s42P 2 2 [52]) c (LN0 true s42T 3)
 have l5:=lSF2 s42d5 2 s42x4 (dH s42P 72 81 [0x56650e11e156565165610012e501089980e72121aa0070e04b04343b1307211200433470e0b270700]) c l4
 have l6:=lSF2 s42d6 4 s42x5 (dH s42P 26 30 [0x2121433401b02b1043340b3b404343]) c l5
 exact lSr2 s42B l6
def s43T:=0xaae8aae8aae8aae8
def s43E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s43B:bOK s43T R4 s43E=true:=by decide +kernel
def s43Z:=[(255,4,[0,1,2],false)]
def s43C:=uC [0]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
def s43C1:=t16 s43t.cuts
def s43P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s43d3:=mD WD WP 69 113 [0x20fd14714f7720b1203f43420fc614fd14420b1be20342fa9314f702b4203fae42fd177314f7d2b4fd14520342f19c214203fd14b4203fcd4]
def s43x3:=t16 s43d3
def s43d4:=mD WD WP 45 69 [0xcc2031420b9b1d320b1bdb5f06b5203d99f1a2039f05b52f19b4203c29f072039c8b5]
def s43x4:=t16 s43d4
def s43d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s43L:Lw true R4 s43T 6:=by
 have z:∀ s∈s43Z,SP true R4 s43T s:=zS 0 s43B s41B s41L (zN)
 have tp:TP true R4 s43T s43t:=mTP2 z
 have c:=mDC2 s43B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,64,128,512,2048,8192,32768] [1,2,4,16,256,1024,4096,16384] s43C1
 have l3:=lSF2 s43d3 0 [] (dH s43P 0 0 []) c (LN0 true s43T 2)
 have l4:=lSF2 s43d4 15 s43x3 (dH s43P 22 28 [0x123045067890ab00b1b2b2b30b40]) c l3
 have l5:=lSF2 s43d5 12 s43x4 (dH s43P 16 20 [0x123456780e19ab0b10e9]) c l4
 exact lSr2 s43B l5
def s44T:=0x3dafa0003dafa
def s44E:=[(0,0,1),(1,13,15),(2,0,4),(3,5,13),(4,0,16)]
theorem s44B:bOK s44T R5 s44E=true:=by decide +kernel
def s44Z:=[(858993459,7,[0,2,3,4],false),(5570645,4,[2,1,4],false),(2863311530,6,[4,2,3,1],true),(50529027,3,[0,4,3],false),(65280,4,[1,0,2],false),(4027576335,7,[0,1,2,4],false),(983055,3,[0,4,1],false),(572662306,4,[2,3,4],true),(855651072,4,[0,2,4],false),(13107,4,[0,2,3],false),(2857740885,7,[1,0,2,4],false)]
def s44C:=uC [140085888,69185,142084738,1,139987586,177813881024,109614722,2625,3,142086786,34372,137990789,98880,67140,176197042880,141035650,99392,80037381312,4,176197043392,6,7,138414722,138513024,68168,9,2626,109609088,3650,3138,109610112,66629,2114,38466,4674,109641856,102981,104005,69795968,106496128,5698,69304960,67650,98885,42566784,2,43615360,109643904,106498176,134318720,135367296,100928,8,137892482,32832,33856,65600,5,67648,68162,101440,103488,10,0]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[1,3,4,5,6,7,9,11,12,14,15,16,17],[0,2,8,10,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s44C1:=t16 s44t.cuts
def s44P:=[[3,1,18,10,8,0,25,2,13,21,12,16,45,20,11,26],[51,29,23,52,4,7,36,24,44,57,9,28,60,63,69,70],[74,68,71,72,75,83,86,88,66,67,15,73,76,77,78,79],[82,84,85,89,93,46,101,102,103,55,64,65,14,80,81,87],[91,92,94,27,32,34,108,54,56,22,90,30,35,40,95,96],[99,100,104,47,107,110,111,112,114,115,118,124,132,58,6,39],[41,42,43,97,98,105,106,48,109,113,116,119,120,121,122,123],[53,62,5,17,19,31,33,37,38,49,50,117,125,126,127,128],[129,130,131,133,134,59,61]]
def s44d4:=mD WD WP 157 79 [0xfd1e5fd1242354fd28ab52fd18c15c64c02fd18c354c7fd152219fd125f09239c73f655f0c4f82c73b1c72f671542f9215c64c72f681543f67f92b1f10c7f67b,0x1f103f92fd1e69f10f9215c64f10d7f92154f103f92fd28b9f10c7f6819f10c73f659f10d7c7314f10f82c7354fd126c72314fd28cfd126b4f0e2fd1e7354fd1,0x53fd14e2b1fd153fd121b4c72fd28d19c7fd28e239f82c72fd28f9f82c72fd1889fd290fd125239]
def s44x4:=t16 s44d4
def s44d5_0:=mD WD WP 383 19 [0xfd1242315fd1544fd12423154fd1e52035fd1544c7f0623154f0ef0620382031fd155c64f1e2031fd1554f1a23fd18d154f1ac7239f0ef1a2038d7f1af1e2014,0x2fd18c315420315fd2914fd1522015c64c0fd15220354fd18b2315fab4fd18b23154fd12020b4c7f092b1f09203f9e8c7315f0cc64c7315f0c4d7031f0cc6403,0xf655920f67158d720f6715423f92920f6815c64f10c7231540f683f679f100f6715c64f10d70f67154f10f683f929f10b4f100f683fd1e69f100f6815c64f10d,0x70f68154f10c7315c64f10c73154f10d7031c64f1003f6558fd1e82315fd1e94fd1e823154c72f29b4c72f6631c64fd12620b1fd12620314c7f4523154f0ef45,0x20382fd1e7315c64fd18ec723154fd18ef0e2038f82c7235c64fd153b5d7c72318c723f65154c723f655c64c723f6554f0ec7235c64f0ec72354d7c72319fd14,0xeb5c7fd121b4f82c7b4]
def s44d5_1:=mD WD WP 36 69 [0xf82c72354fd153b5c72fd150319fd292c72b1d7f0e203c64fd12523f9e154fd125239]
def s44d5:=(s44d5_0++s44d5_1)
def s44x5:=t16 s44d5
def s44d6:=mD WD WP 320 107 [0x20315fd1544f0620315c64f1ef0620315420315fd1554f1a20f663154f1a20315c64d7f1a203154f1af1eb4fd152b420315fab4f09203d154f0920315c64c0f0,0x920354203fd1ea18fd1eb20390f29315f0c40315f0cc64d70315f0c4203f6715420f6839f1020315c64f10d7203154f1003f678f100f6839f100315c64f10d70,0x315420315fd1e9420f29315c64c020f29354fd293031823fd18db1fd294203920f6631c64f45203158fd18eb5c72b1c723154d720315c64d72031b2203f65158,0x203f658f0e2039f0e20354d7fd18f20319d7f1e20314fd29503154f64b5231fd1569fd1ec20319fd1ec209f1d23b1f1320b4203f9e9]
def s44x6:=t16 s44d6
def s44d7:=mD WD WP 81 114 [0xf06203154f1ab5f09b5d5b50315f0c4f10203154f10b420f29b42031d1820f6631820315c64d7203154f1eb5203cf920315c94ca203154c0b5]
def s44x7:=t16 s44d7
def s44d8:=mD WD WP 6 6 [2109780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44L:Lw true R5 s44T 9:=by
 have z:∀ s∈s44Z,SP true R5 s44T s:=zS 0 s44B s42B s42L (zS 0 s44B s0B s0L (zS 1 s44B s43B s43L (zS 0 s44B s4B s4L (zS 8 s44B s3B s3L (zE 2 3 s44B s11B s11L (zS 0 s44B s4B s4L (zS 1 s44B s41B s41L (zS 8 s44B s19B s19L (zS 0 s44B s6B s6L (zE 0 3 s44B s39B s39L (zN)))))))))))
 have tp:TP true R5 s44T s44t:=mTP2 z
 have c:=mDC2 s44B tp 64 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,8,16,32,64,128,512,2048,4096,16384,32768,65536,131072] [1,4,256,1024,8192,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s44C1
 have l4:=lSF2 s44d4 0 [] (dH s44P 1 1 [5]) c (LN0 true s44T 3)
 have n4:31=s44d4.length:=by decide +kernel
 have l5_0:=lSF2 s44d5_0 31 s44x4 (dH s44P 213 77 [0x51711df711f00717110b9f37df51f23baf23ba4ba4bacd4bace15cdc61b90ce51bf13bf113bf1bf1311315b3c6b97c3ac48c787e1877f01c4b91c85114bacfba,0xd044bad0c531c8c57c91101d11e03c9b0d2bac9babacfd3d4f02bad2f381d3f03311d433b0d58cad1f0377d688ca1ca32f39d535181881b3118d74d7b224cbb2,0x244551f049c88b3f0ef04558f01b75e0b3b3f015b75c4d5b3e055b78e1caccd8f0f58f05b3bc8]) c l4 n4
 have l5_1:=lSF2 s44d5_1 31 s44x4 (dH s44P 35 54 [0x85f06d9b7818c7d68b788ccd85e08e0b76855b38f078c38e0b3e08]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have l6:=lSF2 s44d6 71 s44x5 (dH s44P 1387 68 [0xb401b410017b4a107f0805f085f085f08dff004e057310e010cd211c0914ce1c6b491c04b600b6001b610017b6a107f1005f105f10c3c44749101011b691c79f,0x3a1c321712199c81d0f0914c51917c4391c51477010544c944551e040e0104d1431410f3b04e001401d240d3f0a0e012100172a107205f115f115f11d4f02204,0xbb4f3c101210e01021100f3d0040220b207307202b2112e1bbd21bb1f03919d52122027970f242ca21100f2400d320f120201e07172066565620110033100135,0x47177154451e0001754311204e00e0430f25a020f25f26030e0203077f2620e12021166266b4a6a6a6d6d73323cb3b4b433b420f04f273032e0b42cbb4707a66,0xa330330cb2077b666266b63e0cb23b6e022b6c001001c0100717c000c00bdbd5bd5bdbd01e1ccd81001479317410071410f090544f0f5454e101e04020010497,0x311f054ccf051719b41919b0f06121917d841991b62bd01001d90d90e0c0bdbdb0bdb0bdbd01e1f07f13100139b130d91d9100f09b0daf14f28b0dab0dae101e,0xf290200103b19311f15f16f07f15b42191b16626b06b06b06dbdc3323dd3e01f1703132e0dd1b119f13f16b62b066b0331331dd26626623e0dd232e10171720,0x5f185f185f18f2af2b20e04e0543101210e0102114f193321220f2c220bbbb2110020f2c00320101010101e20a1004e110201042431001424310104cfc744cf6,0x4233cf3cf2e034e23424224234324264243e21e20210010101010101010101021004e224342434e4f0b4e2f2df1a43b227b41f3ef1b1f1cf2e5cc2bbc371b4f3,0xff1d1f1eb58f2ff405e0d6dbf1b7f1d78b3f0b8f1f8e0f30f31f328b38f33f34f20f1ff4177f42b5b585f43f4488f45f468b5f475ce7c87d578787d7f06dc7f1,0x98b3b38b5f208e23cbdd4f20423b224e0554e2f1f2442b2f21b7f30232b35212f04f171f0e1f0eb7e1f01b7e0f01b7f31f32bbb3b22b22e155b2b22255332b70,0x22f1cb9f1eb95e5f33f3423f213e02f213b92b9225e332323e15e1c6b9d0b93b92e0b95e5352371442f1a442e044c544101010101e20a1006e11020103223100,0x132231010101010101e20a100b266b210201032231001322310101010101101101010210010e021b26b2632231021001021003223177154451e0001454310102,0x4e201001424310014e11001424310101e202100102010424310101bfbf1b8bcb8bc1b8332132131bf1bf1e2bf212bf13231b3322312313217715b8b85331331,0x3014f35f352e0b833221717ca2e066565656f48f492633bb3b33e0bb132551054122]) c l5
 have l7:=lSF2 s44d7 53 s44x6 (dH s44P 1225 16 [0x100150f0c100500910101010100df10021010e0b110e01e20b11004e110f0c0104f0c4f0c10014f004cd1010100150de100500910101010100ce100210b11001,0xe2b1101e0010b11009de9de10de0109de9de1001c6c3c4c71010100150f0d1005100be100c8100100d01002101010b1100100101010b1100b2f0d9b210f0d01,0x2f0d9210c50102c9b2210010d1100b015061005100d2100d310101010e02101010101e100210e096961020103223100132231010aef10b1d422f272f02f032b,0x199b12e1b1b1292b1b1b0b1100150b01005100d5100ca10101010e0a100b0100b0100b1100b11010101010e0b1b1002b0e110b0010b0e110012d6d7210100b00,0xb00cb0f040e1b1b1ab0e10b0e00b0e202202ccd82020210101010101010101e20d4100150f2205104e110f220104f2242002100100f0f10020be0e0104f05421,0x10f060b80bc0f4a0b20c50020e0320029022023b2b8bcb203230b82532352b832230be0320e232e1332203202332323232466440292b1202d9424f09c64233,0x232e1345462f07452a424e232426424342c140322be42320f1332243422f14242323e15b4b55f00b4c3b4c922b42b4f02d6cc2f280b49f290b495b5b55b5b552,0xb55b5b5565255b5ab5b555b5b5f15f16f052e1bb2f142dbdc2e6dd0f17be22bb022f2af2bdbc1dc40b6949f190454c14c145422402242b20dbdcb54b6c144b6c,0x44b222b22b6f03d7d8244c144c142c14b2c1464242242b242dbdc2f0b2e230229b132e00f2d3526322522b5303232303226e1cdc0c7c0233232e136e12323263,0x223233232e1f0b23e11010101010100b1100f1a10101101102100b266b215060f1b050a101020103223100be0be0f1c0f2e1010e021322310e1200210e1f0a0b,0xc0f0a0f0a0e22202300320029bcb8bcb803230b83223252a32352b82f1d03230bb32232be32322f1e00200323220e010101010150210051002100210e1210101,0x101e202100b2f4b6b21020103223102010322310e2200229b132020f3635263225322f2f322be3220e160bc0f120f120d10020022023bc6bc603230632230f0,0x6332032230032002]) c l6
 have l8:=lSF2 s44d8 17 s44x7 (dH s44P 44 83 [0xab1c2adfb1f00b1cdb1f36b1ceb1c6c3c4b1ac2ac2ac2c2ac2c2ac2ac2c7c8bebed0c5c9d1d2d3d4f02]) c l7
 exact lSr2 s44B l8
def s45T:=0x88aafaaa88aafaaa
def s45E:=[(0,0,1),(1,25,27),(2,8,12),(3,4,12),(4,9,25)]
theorem s45B:bOK s45T R5 s45E=true:=by decide +kernel
def s45Z:=[(808464432,3,[0,3,4],false),(3284386755,6,[0,1,3,4],false)]
def s45C:=uC [0,1]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,19,21,23,27,31],[0,2,4,6,8,10,16,18,20,22,24,25,26,28,29,30])
def s45C1:=t16 s45t.cuts
def s45P:=[[1,0]]
def s45d5:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s45L:Lw true R5 s45T 6:=by
 have z:∀ s∈s45Z,SP true R5 s45T s:=zS 4 s45B s4B s4L (zE 1 2 s45B s38B s38L (zN))
 have tp:TP true R5 s45T s45t:=mTP2 z
 have c:=mDC2 s45B tp 2 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,8,32,128,512,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648] [1,4,16,64,256,1024,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s45C1
 have l5:=lSF2 s45d5 0 [] (dH s45P 13 14 [4521260801396960]) c (LN0 true s45T 4)
 exact lSr2 s45B l5
def s46T:=0x8ad18a008ad18a
def s46E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,8,24)]
theorem s46B:bOK s46T R5 s46E=true:=by decide +kernel
def s46Z:=[(65535,7,[1,2,3,0],false)]
def s46C:=uC [0]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[1,3,7,8,12,14,15,17,19,23],[0,2,4,5,6,9,10,11,13,16,18,20,21,22,24,25,26,27,28,29,30,31])
def s46C1:=t16 s46t.cuts
def s46P:=[[0]]
def s46d7:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s46L:Lw true R5 s46T 8:=by
 have z:∀ s∈s46Z,SP true R5 s46T s:=zS 0 s46B s34B s34L (zN)
 have tp:TP true R5 s46T s46t:=mTP2 z
 have c:=mDC2 s46B tp 1 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [2,8,128,256,4096,16384,32768,131072,524288,8388608] [1,4,16,32,64,512,1024,2048,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s46C1
 have l7:=lSF2 s46d7 0 [] (dH s46P 2 5 [61313]) c (LN0 true s46T 6)
 exact lSr2 s46B l7
def s47T:=0xaee0aee0aee0aee
def s47E:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s47B:bOK s47T R4 s47E=true:=by decide +kernel
def s47t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
def s47C1:=t16 s47t.cuts
def s47P:F (F Nat):=[]
def s47d3:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s47L:Lw true R4 s47T 4:=by
 have tp:TP true R4 s47T s47t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s47T s)
 have c:=mDC2 s47B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,4,8,32,64,128,512,2048] [1,16,256,1024,4096,8192,16384,32768] s47C1
 have l3:=lSF2 s47d3 0 [] (dH s47P 0 0 []) c (LN0 true s47T 2)
 exact lSr2 s47B l3
def s48T:=0x898089808980898
def s48E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s48B:bOK s48T R4 s48E=true:=by decide +kernel
def s48Z:=[(61680,4,[3,0,1],true),(43605,5,[0,1,2],false),(52275,5,[0,1,2],false)]
def s48C:=uC [0,1,32833,33345,2]
def s48t:Tb:=(s48C.map (mC true s48Z),[],[[]],[3,4,7,11],[0,1,2,5,6,8,9,10,12,13,14,15])
def s48C1:=t16 s48t.cuts
def s48P:=[[0,1,4,5,6,7,2,3,8]]
def s48d3:=mD WD WP 13 23 [0xccb931420fcbb12fd1760b1]
def s48x3:=t16 s48d3
def s48d4:=mD WD WP 16 23 [0xcc2031420b9b1d320b1bdb5]
def s48x4:=t16 s48d4
def s48d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s48L:Lw true R4 s48T 6:=by
 have z:∀ s∈s48Z,SP true R4 s48T s:=zS 4 s48B s25B s25L (zE 0 3 s48B s10B s10L (zE 1 3 s48B s10B s10L (zN)))
 have tp:TP true R4 s48T s48t:=mTP2 z
 have c:=mDC2 s48B tp 5 4095 4 12 4096 68736258049 0xffffffffffff [8,16,128,2048] [1,2,4,32,64,256,512,1024,4096,8192,16384,32768] s48C1
 have l3:=lSF2 s48d3 0 [] (dH s48P 0 0 []) c (LN0 true s48T 2)
 have l4:=lSF2 s48d4 3 s48x3 (dH s48P 10 10 [219111884145]) c l3
 have l5:=lSF2 s48d5 4 s48x4 (dH s48P 14 19 [0x34580e11e10e12e10e3]) c l4
 exact lSr2 s48B l5
def s49T:=0x6a606a606a606a6
def s49E:=[(0,0,1),(1,0,2),(2,2,6),(3,5,13)]
theorem s49B:bOK s49T R4 s49E=true:=by decide +kernel
def s49Z:=[(255,4,[0,2,1],false),(65280,4,[0,1,2],false),(52428,4,[3,0,2],true),(43690,3,[3,1,2],true)]
def s49C:=uC [37952,70321281,2,1,66625,68673,3,0]
def s49t:Tb:=(s49C.map (mC true s49Z),[],[[]],[1,2,5,7,9,10],[0,3,4,6,8,11,12,13,14,15])
def s49C1:=t16 s49t.cuts
def s49P:=[[0,2,3,9,10,5,8,6,7,1,4]]
def s49d3:=mD WD WP 12 24 [0xf702314f07f062b1f1af07b4]
def s49x3:=t16 s49d3
def s49d4:=mD WD WP 11 19 [0xf0620314f1ab5f072b1]
def s49x4:=t16 s49d4
def s49d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s49L:Lw true R4 s49T 6:=by
 have z:∀ s∈s49Z,SP true R4 s49T s:=zS 0 s49B s32B s32L (zS 8 s49B s19B s19L (zS 2 s49B s3B s3L (zS 1 s49B s9B s9L (zN))))
 have tp:TP true R4 s49T s49t:=mTP2 z
 have c:=mDC2 s49B tp 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,32,128,512,1024] [1,8,16,64,256,2048,4096,8192,16384,32768] s49C1
 have l3:=lSF2 s49d3 0 [] (dH s49P 3 3 [9]) c (LN0 true s49T 2)
 have l4:=lSF2 s49d4 3 s49x3 (dH s49P 21 22 [0x1602320a4115034050e050]) c l3
 have l5:=lSF2 s49d5 3 s49x4 (dH s49P 24 28 [0x1e16737082e001e1410110082e00]) c l4
 exact lSr2 s49B l5
def s50T:=0xbee0bee0bee0bee
def s50E:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s50B:bOK s50T R4 s50E=true:=by decide +kernel
def s50Z:=[(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(13107,3,[0,3,2],false)]
def s50C:=uC [0,1,69185,2]
def s50t:Tb:=(s50C.map (mC true s50Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
def s50C1:=t16 s50t.cuts
def s50P:=[[0,1,4,5,2,3,6]]
def s50d3:=mD WD WP 9 13 [0xd82014f5b03b1]
def s50x3:=t16 s50d3
def s50d4:=mD WD WP 16 18 [0x2031b74cb203147209]
def s50x4:=t16 s50d4
def s50d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s50L:Lw true R4 s50T 6:=by
 have z:∀ s∈s50Z,SP true R4 s50T s:=zS 0 s50B s25B s25L (zS 0 s50B s0B s0L (zS 0 s50B s4B s4L (zN)))
 have tp:TP true R4 s50T s50t:=mTP2 z
 have c:=mDC2 s50B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,32,64,128,256,512,2048] [1,16,1024,4096,8192,16384,32768] s50C1
 have l3:=lSF2 s50d3 0 [] (dH s50P 0 0 []) c (LN0 true s50T 2)
 have l4:=lSF2 s50d4 2 s50x3 (dH s50P 8 8 [36765764]) c l3
 have l5:=lSF2 s50d5 3 s50x4 (dH s50P 15 20 [0x1e30e11e10e152530e26]) c l4
 exact lSr2 s50B l5
def s51T:=0x8bdada008bdada
def s51E:=[(0,0,1),(1,5,7),(2,0,4),(3,16,24),(4,0,16)]
theorem s51B:bOK s51T R5 s51E=true:=by decide +kernel
def s51Z:=[(286331153,4,[2,3,4],false),(255,4,[1,0,2],false),(16711680,3,[2,1,0],true),(16711935,7,[0,1,2,4],false),(3435973836,4,[0,2,3,4],false),(2779096485,6,[0,1,4,3],false),(855651072,4,[0,2,4],false),(4027576335,7,[0,1,2,4],false),(858993459,6,[0,3,2,4],false),(3425946675,7,[0,1,2,4],false),(65280,4,[1,0,2],false),(15728880,3,[4,0,1],true),(3435934515,6,[0,2,1,3],false),(50529027,3,[0,4,3],false),(3284386755,6,[0,1,3,4],false),(2857740885,7,[1,0,2,4],false)]
def s51C:=uC [0,69184,1,2,3137,42534531,4,73285,6,42534023,42534019,32833,103658620611,66117,104732362435,137986695,9014919,102984,137990791,4678,173479133891,11345167043,137986697,11412275907,34378,141871907523,11,67137,105974403,67146,38476,105975427,105451139,70812291,137986691,5,13,77104259,109610115,69764227,109641859,101253763,102302339,66119,33358,70845059,137953923,135893635,109642883,66631,66115,98887,67141,101254787,102303363,69797507,70846083,102983,104008,98888,69829251,70877827,136413827,138510979,140083843,99395,77169795,98883,69830275,70878851,135858819,137990787,104014,8982147,100942,103495,135891587,67660,138513027,9,10,134320771,136417923,9016451,10065027,42570883,102979,9016968,33347,33859,65603,8,66627,7,67139,15,99907,14,68163,69187,100931,103491,3]
def s51t:Tb:=(s51C.map (mC true s51Z),[],[[]],[1,3,4,6,7,9,11,12,14,15,16,17,19,23],[0,2,5,8,10,13,18,20,21,22,24,25,26,27,28,29,30,31])
def s51C1:=t16 s51t.cuts
def s51P:=[[0,2,3,1,6,8,26,36,5,35,7,17,4,50,24,91],[10,27,34,31,80,103,104,59,97,67,105,106,19,115,37,71],[108,109,110,114,29,33,116,40,47,58,107,111,112,113,117,120],[134,222,94,102,118,28,119,121,122,123,133,136,186,65,72,86],[13,18,32,124,125,126,127,128,129,130,132,135,138,144,145,150],[151,152,153,154,155,156,157,158,161,162,165,166,167,57,172,182],[184,185,191,192,193,194,195,196,202,203,204,213,214,215,218,223],[232,90,93,101,9,131,43,44,137,139,140,141,142,143,149,159],[160,51,163,164,169,171,173,175,176,177,178,179,180,181,183,188],[189,63,190,199,200,201,208,210,211,216,217,220,221,78,224,226],[231,233,234,235,236,237,238,92,11,15,16,22,30,45,147,148],[52,56,168,170,174,62,187,197,198,205,207,209,212,75,219,76],[77,225,79,227,228,229,230,239,241,242,245,246,83,247,248,249],[87,89,146,95,99,100,12,14,20,21,23,25,38,39,41,42],[46,48,49,53,54,55,60,61,64,66,68,69,70,73,74,81],[82,240,243,244,84,85,250,251,252,253,254,255,256,257,258,259],[260,261,88,96,98,206]]
def s51d3:=mD WD WP 12 28 [0xf5cc8f4614f05fd157154fd190b5]
def s51x3:=t16 s51d3
def s51d4:=mD WD WP 96 70 [0xc8f83b9154d3f83c2b12fd2963b1f5cc020c24c8f46d9154f5cc8f57214f5cc0c8204f5cf460314f442f6f354f0eb5fd2972319fd19120c29c8f05f4619c8fd1,0x91209f46fd1ed319fd1eef052b1fd15723b1fd157f46b4c8f46fd1efb1c8fd190f46b1]
def s51x4:=t16 s51d4
def s51d5_0:=mD WD WP 374 103 [0xc82b915c64d7c82b9154c0c82b938c0203fd1f08f352318f830b9b4c0203fc98f572fcb318c020fcb38f1e2031fd1f14d32c215c64d7d32c2154c0d323c28d32,0x3fd15818203fd298920fd29939fd29a20b1d3f83b4fd29b2b4fd1242b1c0f0603d99fd29c20318c7f062b1f0ef0620382fd29d0318f3523d99f44203d98f5cf2,0x220314f5c20c2154c020d9c28c8f572d918c82015fd1f24f5cc820154c0c820d98c0f7d2038203fd29e18f18203d98f4603d9182fd29f039f5cf5720314fd2a0,0x203154203fd2a19c0203fd1f3d94f1b203154fd2a22b1203d9fd2a39f5cc0203d94f5cc020342fcaf663154d72fcab1c02fca38c020f6fb12f6f315f0c4f222f,0x6f31542f6f315c64f1e2f6f3154c02f6f38f222031fd159420c2158c820b1f35f0523154f44f052038c0f0520c28c8f57f05218]
def s51d5_1:=mD WD WP 318 69 [0xc0c8f0520542fd2a40318f18f052038fd2a520318f05f46b4c7f052b1f0ef052038fd191b4f5a0315f0c4f9db520fd2a63154fd0fb2fd11fb1f44f352038c0b5,0xf35f46315f0c4f352fd1273154fd0fbf352b1f44f35238f352f46319f35b4f3523fd2a7b1f352fd1ed39c0f35238f4420fd127b1c0b5f44fd0fb209c0b5c0203,0xf678c020f6838c820fd15118fd1ee239fd2a820b4f222031fd1f44c0f5a20354f1b20c218c020c25c642f830c2154d7c020c28fd2a920318c72b12fd2aa0b4c0,0x2f9d038fd2ab20318c82f46b1c8b420fd2ac15c64c8f1b20154c8c7215c64c0c8209f0eb5c82f830154d7c0c8208fd2ad2038f18facb5c0b5f1820fd11c9c0b5,0xf18f2d2092fd2ae0318c0f2d2038fd2aff460318f4603fd1ef9fd2b0f46039fd190b5]
def s51d5_2:=mD WD WP 155 42 [0xfd2b1203154fd12620314c7f4523154f0ef452038f1b2fb0318c7f1b2b1f0ef1b2038c0b5f0ec7b42fd1920318c0c72038f0ec729c72fd192319c7fd1212b1c0,0xc72382f8303fd1939c02f83038fd18f203fd1938c020fd18538fd2b22fd194318fd1f5b5fd1f52b1fd2b320b4c0fd2b4238c0fd2b520b1c0fd2b6b4c0203fd2b,0x78c0fd2b82038c0fd2b9b4c0fd12529c0203fd2ba9]
def s51d5:=(s51d5_0++(s51d5_1++s51d5_2))
def s51x5:=t16 s51d5
def s51d6_0:=mD WD WP 397 76 [0xc82b93154203fd1f0920315fd2bb420b9f66315420b9315c64d720b93154f1eb5c020b93b2203fc91820fcb3920315fd1f14d323c2154d3f57239d320f66b1d3,0x20315c64d7d3203154f1eb5c0d3203b220315fd1544f0603d9154f0620315c64f1ef06203154c0f06203b2203d915f0c4f22203d915420d9c28c8203d99c8209,0xf7d203b1f7d2038203d915d44f57203d915420f66b1d720b1203fd1f3920315fd1f24f5c203d9154f5c2038c0203d982fca31820315fd1554f1a20f663154d7f,0x1a209c0f1a203b220f6f3182b420315fd1594f0520315f0c4f05f22203154f0520c28c8f05209f0520315d44f57f05203154f0520315c64f1ef05203154c0f05,0x203b2203fd1ea18fd1eb2039203c215f0c4c820392fd11fb1f3520b4f35203154f352315f0c4]
def s51d6_1:=mD WD WP 369 46 [0xf352315420fd127315f0c420fd1273154fd0fb20315f0c4fd0fb203154c02035f0c4f44b5f4420354203f671920f6839f10c0203820fd195318203fd1519fd2b,0xc2039f22203c29c8f222038f5ab420c215c64d720c215420315fd2bd4fd17f203154c0203c282f9d031820315fd1f44c8f5723154c820315c64c8209d7c82015,0x4f1ec82039c0c8203b2fac20315d44fac20315420fd11c315d4420fd11c3154f2d20315d44f2d203154c02035d44f18b5f18203542f460319b5fd2beb5203fd1,0x58b12fd2bf039203fd2c09203fd18d920f6631c64f45203158f1bb5f1b2031542fb0315c64c720b4c7203154c72315c64c723154d72031c64c020358f0eb5f0e,0x20354d72f830319b5d7fd18f2b420fd1859d7203fd1938]
def s51d6_2:=mD WD WP 46 79 [0xd7f1e20314d7c0203542fd194031820fd2c1b1c02fd2c2038c0fd2c32b1c0203f9e8c020fd2c438]
def s51d6:=(s51d6_0++(s51d6_1++s51d6_2))
def s51x6:=t16 s51d6
def s51d7:=mD WD WP 92 127 [0x20b93154d320b1f06b5203d99f1a2039f05b5d5b520315f0c4f10203154f22b5203c29c8203920315d44f5720315420f66b120315c64d7203154f1eb5c02038]
def s51x7:=t16 s51d7
def s51d8:=mD WD WP 6 6 [2109780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s51L:Lw true R5 s51T 9:=by
 have z:∀ s∈s51Z,SP true R5 s51T s:=zS 0 s51B s0B s0L (zS 0 s51B s3B s3L (zS 16 s51B s4B s4L (zS 0 s51B s30B s30L (zS 2 s51B s47B s47L (zE 0 2 s51B s48B s48L (zS 8 s51B s19B s19L (zE 2 3 s51B s13B s13L (zS 0 s51B s22B s22L (zE 1 3 s51B s11B s11L (zS 8 s51B s3B s3L (zS 4 s51B s4B s4L (zE 1 4 s51B s49B s49L (zS 0 s51B s4B s4L (zE 1 2 s51B s50B s50L (zE 0 3 s51B s39B s39L (zN))))))))))))))))
 have tp:TP true R5 s51T s51t:=mTP2 z
 have c:=mDC2 s51B tp 103 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,16,64,128,512,2048,4096,16384,32768,65536,131072,524288,8388608] [1,4,32,256,1024,8192,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s51C1
 have l3:=lSF2 s51d3 0 [] (dH s51P 0 0 []) c (LN0 true s51T 2)
 have l4:=lSF2 s51d4 3 s51x3 (dH s51P 10 17 [0xbae00bbbb0bfba0bf]) c l3
 have n4:20=s51d4.length:=by decide +kernel
 have l5_0:=lSF2 s51d5_0 20 s51x4 (dH s51P 93 10 [0xba312b10220ba80bb8bf0bbb140e022a0415b12121c03c0cfc50c5c6c6121cf04c70c7c52e0122c0c6f39b5e033f6db1f9b8d0f05af9c048d18810d2b1f6e22,124617502914]) c l4 n4
 have l5_1:=lSF2 s51d5_1 20 s51x4 (dH s51P 145 90 [0xcb301525430010f6f1c2b04f06215d1511c8cbc11f9d14f9e00151c11c10f70f9fb1b3fa02e1b3c102f70004d3b1b3b1b1d322b1c12b306d96b6412180da3bb6,0x220dbcfc254d4004e1dcddb6c9b6e1f71b30f06f7101b83b35baf07312211220b11504dc041c10c74040f6f1dd]) c l4 n4
 have l5_2:=lSF2 s51d5_2 20 s51x4 (dH s51P 36 51 [0x2152e0c96b02e0b1f6d50b1b3b14b1b13322b1512e1552e012]) c l4 n4
 have l5:=(LNa l5_0 (LNa l5_1 l5_2))
 have n5:159=s51d5.length:=by decide +kernel
 have l6_0:=lSF2 s51d6_0 159 s51x5 (dH s51P 991 109 [0x40e040e2440e24004004babbcabf0e04040400145112216c00e0202b7922622121212250e0401ba040204ca5c5004205cabb40041032135ca3e6bf3c03a3231,0xeb155112216c60e7780e1700c300c70015511221c3d00e520e120e22b72d1722622fa122121212250e470e0480e2400d2c845b1b1fa2c20b1b70e2c70200b10,0xe0cbb1e000b1b10d3014021020d9d204c350db20d40405c3c80dc100b1d1132133b15c33e2c63d032313e1c233b10eb2dd72912122cc22121212250e0a0aa006,0x6766def080f09ccf0af0b673213cccc3e4a32313de330f0c96121221fa36f0d69121901f0efa40e060e060e06060e26f3a6f0f0f3b676040e060e0f3cf3c0e07,0x600f7200dfd5f10f72f000e0640e240e21541122100404004fa5f3d12f112266f3ef3f0161f40df041f417f42f12f3b6261f13cd26d50202042f7362e012121,0x225221f74626f43092004201001122522112e0f0ef3af102f41262e1f141212663de3ae0f0ff003c03f3d33f13112f432f1410efc0b5b5f39f39f156f166b5e2,0xf170e726121622fa6221212122500f157f12f42fa7b5f16763213b5b53e2f173e053b232313e0a0e640404080804040e1188112218f180407090808080f190f1,0xa74008e174748e17f1b7f1c8e2f442f45020cdf1df1e0204720101221212122522f190f4612112210f47af75fa88f481cd21f1a0b31f451f05afa960070e277f,0x1d70e27faaf1f0e3700707e00070077f1e700f7600f20f76f214051a22f778f491f781af4a04051f20f1bb0f221f0b0f238f4bf08f1cceb3112af791a1288ab2,0x3af18f44aa353312213a3af1ff210eb1eb0e717151e50e11e3bc0f4c04677224fab65f4d0f46121422f4ebc04d57facb850020e12020e02b7722f4f22f7a2e1f,0x7a2e1500100bcbc020b7b7f5004010e020464715410e3bc0e24040402020b1b7f51f52bc0e0220202b12f2422f5322b72e1b72e1f2500]) c l5 n5
 have l6_1:=lSF2 s51d6_1 159 s51x5 (dH s51P 1362 116 [0xf26f01b10bc4f7b4f542b342b120e0f0c0f470b302020b12b3f6e2b122b12b72e0f557f24622f56f56f5701019a0404221551100122f56f279f4ff5322fad6f,0x280110044022155110016f75226f291e1b712f02c1c13131e032523f512f55f2722f2933211221b71e0c1c13131e032523f502f25f5722f283e0213325352521,0x12531513e2f0d3f4832313535323112210eb22155112216f2a0eb1551122122faef2b31be3e4f2a3f2b3131e03e21120e4140100174641e10e1116f05020cd6f,0x2c0604046f7c1e7011011092004401e301109a771e340671417faf1f7d41b31f58104f2c7fb04007080e4175e071e02210e160f4c007fb1f59b0d26f5ab060b0,0x6b3b36161010016f2d66da6f2e7007e0da6b07c8b87b3b311daf2f020f7e42c462e012121225220f7f2004201001122522112e042622551212565c2f0ff1f3c,0x3f59353f035f0333f2df2f1221040e0af4d0e615511221fb2f5b2f58020f802e142022042c472010122121212252244c4240e14e02244f5cf5d4e06445400df,0xf20b6e1f221ce6047b856b0fb3b3f22f06f0711cef81bab0d5f30c9b0b0b60b000f31f07f32f07f5eb8710e01f5f707707b87b07da7b3f82b3b81771bb7c9c9b,0x6b6b8f33b004b0b3112f03f8315125e2b83f5ba3f035331221bf5f00f213f03355b6f32f33020f84f6020e2a66915510e320f84f61f85622f62d6090a010144f,0x6277f85221551100122f62f347226f630f86600110221551100144226f641e22f87323f613131e0f3422f643321e3323f603131e0d622f633e02533213525211,0x23113e2f3e3f4932313434323112210100bc0e2f3f0f4a010101010e0f260b70966a1e1b91510e2f5c110bc44f010f88f89f8af8b1e1b91e00e0bc404f5d0101,0x101ec0efa01ebb0cb060f65b04460b02046c41e7011011090a04201e30110441e3779a1e3040490201e2001e0740407741e370201e4001e0661216f351e06cd,0x200f66fb4f67022f68f69cdf6a2204400110155102206622f5af30cdf6b020f68b0e02c42262e062e2fb52e1522b0106f31b022c4f8c0fb64022011015410220,0xb044b0b04b0424b02b0224c4f8df316b020f6622f692262e062e2c42e1f8e224fb74fb8464b02c942422b0f0966f232c9c92b622b626f062b62262c42e0f8f11,0x22110672e111221e22f3b323f6bf2df3232523f8d2f8f1121e1221e3f6722f6a6f5e52522f8c2f8e6121e02252525252521e122115e1f0a66f4b12215e112211,0x221220f90f9122c5d49a220440100115510220f2ef5ff91f92902f93fb9740407227422100114510220fbaf942f902f9327251e22277211271e0]) c l5 n5
 have l6_2:=lSF2 s51d6_2 159 s51x5 (dH s51P 184 119 [0x71f351171127621f043f92233f94231121e32f2ff33121e1f95f956f051e1fbb004fbc4fbd002601e1b91511001e04ce040fbe11461e102601e141511001e331,0x3e011b7115511235225fbf3fc02fc12113113e013e021e03e4fc23fc331313e0112121e021211323fc4553252352fc51e62121e13fc6323532551e5]) c l5 n5
 have l6:=(LNa l6_0 (LNa l6_1 l6_2))
 have l7:=lSF2 s51d7 136 s51x6 (dH s51P 1059 30 [0xefc0ba0e8bb0e090e050e010e0bf0e01ca55cac0cfc5c6cafc75ca5c70e6d00e0d10e050e010e0d20e010ef30c80e2f960e5c2c355c3cbd3d9dbc3f965c35d4,0xea90e050e010e0dc0e010e3dd0ef607f367cc7de7f08ccf36f36ccf36f090e3dd009e20b2060f0a0f0b06f0c0f0df0e006bb00f3af0f0b2060df0d50e06e1f1,0x6f00661656561f3d16f11f3ef3f616b2b26b2f400e5f410e2b400b20e050e010e0f420e010e7a0ef20b566b5f126f136b5f6cf6cb5f6cf9799b20099f73f74a,0x9090b40e081995f37a5891b2a19f43a9910e39900a0d7080f140f1507f1607f170d7080f180f198d7787f1a7f1b8d7d78d7f1c0ebf440e0f450e010e010010eb,0x10ed1eb0bc0e0bc0f0a0f140bebe0be1001001e20f1d0f1e0be01020100f47b42bf00f48f1ff20f211bef4611221f77f492f1129f78f4a1b7bebe11b71f2311b,0xeb2251125f4bf790eef4c0e0f4d0e15f980e11b200be0e9f020e610e91f02f02112211f021e0f4e11be001f4f11001e0f501e0f511e50e5f0b0f150101001100,0x10f520f2401010101e9fc81e20b400c8006f0c07f16004bb007f5305060f1d0f5200b4004bd4b4bd040404040e0655676f257f2666145e041714f017f7b416fc,0x9565f5400bdf5549004bdb40e0415bd5f3745b8bd1b241bdf574bdbd100ba00b40f0df0e07f17050b80f1e0f24004bd00f3c04f990b440b4404f27b855b87f28,0xf297f2af2bb8f995b85f2c0e2df0f1805010201002bf00f7cf7d040404b90b91001001e35511221f58f592f012bdf5af2d1f9a1e0f2e11f9ab2251125f2ff7e0,0xe211fcaf7f11010f5b11b41e0f801e0f5c1e50e1b400c200d50f19010101010b4404f2701010011001ec7c0cb7101f5d10117f10f1271e601f8110117e11e7f3,0x81edf301e8b0cfd3b0de66f1a1b9b911221f3102f1120f32f5eb06f25b0f28f291b9b011221b00f5fb42f0120f33f83f60f6116b96f2211f3012d61e3f041e0f,0x3411f04b2251125f63f862f38d620f64f8829f890207f8a2bd701e22f8b5f37251f381b22d6f047c5d977f00f1371b9b91122177f2677f2a1b97112211b9b97f,0x821e02d61f6511f381e0f35101f661e00101f671e0011f041e8cec6dbcef0866f1b1e5ce66f2b1eef651e5f681f6915151f6a1f6b1b2b25c7d45f09f40f97f1c,0x1f23f4e15f545f2c1f2e511f34f351]) c l6
 have l8:=lSF2 s51d8 19 s51x7 (dH s51P 42 87 [0xb4babbb4bfc0cfc5b2d8f98b2c6c7d0d1b4d2b4c8b2d8f87b2b4c2b4cbb2d8f37b2d3d9dbd4b2d8d8b2d8dc]) c l7
 exact lSr2 s51B l8
def s52T:=0x6ef06e006ef06e
def s52E:=[(0,0,1),(1,0,2),(2,3,7),(3,1,9),(4,12,28)]
theorem s52B:bOK s52T R5 s52E=true:=by decide +kernel
def s52Z:=[(65535,7,[2,3,0,1],false)]
def s52C:=uC [0]
def s52t:Tb:=(s52C.map (mC true s52Z),[],[[]],[1,2,3,5,6,12,13,14,15,17,18,19,21,22],[0,4,7,8,9,10,11,16,20,23,24,25,26,27,28,29,30,31])
def s52C1:=t16 s52t.cuts
def s52P:=[[0]]
def s52d7:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s52L:Lw true R5 s52T 8:=by
 have z:∀ s∈s52Z,SP true R5 s52T s:=zS 0 s52B s31B s31L (zN)
 have tp:TP true R5 s52T s52t:=mTP2 z
 have c:=mDC2 s52B tp 1 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,4,8,32,64,4096,8192,16384,32768,131072,262144,524288,2097152,4194304] [1,16,128,256,512,1024,2048,65536,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s52C1
 have l7:=lSF2 s52d7 0 [] (dH s52P 2 5 [61409]) c (LN0 true s52T 6)
 exact lSr2 s52B l7
def s53T:=0x9bc09bc09bc09bc
def s53E:=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s53B:bOK s53T R4 s53E=true:=by decide +kernel
def s53Z:=[(65280,4,[2,0,1],true),(43690,3,[1,2,3],false),(52428,4,[2,3,0],true),(3855,4,[1,0,3],false),(255,4,[0,1,2],false),(13107,4,[2,0,3],false),(21845,5,[1,2,3],false)]
def s53C:=uC [4721792,3136,5184,1,2,69187,34372,4672,69189,67140,5,6,2624,2629,0,33350,3,4,68163,68166,68678,32838,33862,34374,65606,40435846,66118,66630,67142,67654,69190]
def s53t:Tb:=(s53C.map (mC true s53Z),[],[[]],[2,3,4,5,7,8,11],[0,1,6,9,10,12,13,14,15])
def s53C1:=t16 s53t.cuts
def s53P:=[[4,3,1,11,5,14,6,16,10,8,17,2,7,9,15,31],[12,18,19,39,40,22,35,36,37,38,47,33,34,41,42,43],[44,45,46,54,61,62,63,20,70,71,72,23,26,29,30,32],[13,48,49,50,51,52,53,55,56,58,59,60,64,65,66,67],[21,68,69,73,74,24,77,78,27,79,28,81,82,83,57,75],[25,76,80,84,0,85,86,87,88,89,90,91,92,93,94,95],[96,97,98,99,100,101,102]]
def s53d3:=mD WD WP 5 9 [50997608980]
def s53x3:=t16 s53d3
def s53d4:=mD WD WP 229 87 [0xfd2c52031420fd2c6b120fd2c7b120fd15ab120fcc1d14f0220fcc14bd3d9c29bd03fb19bdf1f3c29f02bdf1f034203fd2c8142fd1e4039fd2c92b4fd15bb5fd,0x2cab5203fd2cb920f28d99203fd2cc920fd196d992fd2cd03920fd2ceb12fd2cf0b1fd2d02b4f0520f289fd2d12039f0520fd1969fd2d22039203fd2d39203fd,0x2d4920fd2d539f4103fb1920fb1c29c820fb1920fd2d639fd2d720b1fd2d8b5fd2d9b52f4a3c29f410b4f07f11239f07f11b1f07f410b4fd2daf9db4fd2dbb5f,0xd2dc2b4203fd1f69f11b5f11fd2dd039fd2de2b4fd2dfb5fd2e003fc79fd2e1b5f410fd2e239f41fd2e30b1]
def s53x4:=t16 s53d4
def s53d5_0:=mD WD WP 322 104 [0xf072b9314fd14420b120b9f29b120b931d14f0220b93147b5203fcc8bd03d99bdf1f039bd23c29bd20f2939bd2031d14f02bd203147b503d91a4203d9c214f07,0x203d982fd177b4f7d2b42c3b4203d91b74b6203d914cbb5203d91d147203d914203fd1e29fd1452039f05f1f038f052c3b4f052031b74b6f0520314cbb52f190,0x31a4203c29f072039c8b520f2938f1c20314203fb19f1f2f19039f1f203c28f07f1f2038c8b5f02f1f203420fc5314f5a20b1b623c29203c21d147203c2142fd,0x1f7038f07231b74f072031d14f077203142f9db1b520f69b4203fd1df9f112039f11b4d82b52f4ab4203f2892f5b039203fd1969]
def s53d5_1:=mD WD WP 27 51 [0x203fc714b523fc8b1fd14123b1f4120b4f41b42fd1e0b52ceb4]
def s53d5:=(s53d5_0++s53d5_1)
def s53x5:=t16 s53d5
def s53d6:=mD WD WP 82 111 [0x20b9314bd20b1203d99f0520392031a4f1f203142f19b4203c29f072039c8b52c3b42031b74b620314cbb520f29b12031d14f02203147b5]
def s53x6:=t16 s53d6
def s53d7:=mD WD WP 5 5 [131860]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s53L:Lw true R4 s53T 8:=by
 have z:∀ s∈s53Z,SP true R4 s53T s:=zS 8 s53B s25B s25L (zS 1 s53B s4B s4L (zS 2 s53B s36B s36L (zS 0 s53B s32B s32L (zS 0 s53B s3B s3L (zS 0 s53B s0B s0L (zS 0 s53B s20B s20L (zN)))))))
 have tp:TP true R4 s53T s53t:=mTP2 z
 have c:=mDC2 s53B tp 31 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,16,32,128,256,2048] [1,2,64,512,1024,4096,8192,16384,32768] s53C1
 have l3:=lSF2 s53d3 0 [] (dH s53P 1 3 [3865]) c (LN0 true s53T 2)
 have l4:=lSF2 s53d4 1 s53x3 (dH s53P 61 69 [0x2b0211042b40660b1b402426021221020b00442b416129044b22002b2122462092421]) c l3
 have n4:54=s53d4.length:=by decide +kernel
 have l5_0:=lSF2 s53d5_0 54 s53x4 (dH s53P 833 112 [0x8380e09040b0b031140e1116226001100130841b4131d422108212c0611c11141319e009011bbbc6226131e041e10b51bdd511013161e002119141252110011b,0xe116b896b9004480b1b1bdb330e0b3b8901c21413609bb72a122c3312c4211309bc4b91c5616156d5121b6b541e161e171131bd31808101139110d59031101e0,0x391e13611c631c722131bf7212d613d77011d831a232211362136513b21211316121e052119141221141e0b2441d916082a122da312db2113c84091dc01dd456,0x13422f130b1a2de2202a922dfb0b013022f003a3a3b6b646aa22a55b6311490092265232b6411b6252b7be4114e0231c9522cacb90901146a46a6324261f0114,0x4108ca7101f02b831651f039113560991f040113cb44a2423442244ccb94491e0411f0591107801316221e101018141226101b3b31f06b144b10e0b0060b3f07,0x807a2822008620876511911baba191014101622100b0b08b0e0cdb0ce4b0e02a6220bacf906020560971101014171d01d010101413162210701014171f081f09,0x10e170e2474791e1f0a61912041f1410221f15f1531319e0020b1b16e102202210101f161412260101d11d1162210cd10101f0b1f0c12260e1ce002206226311,0x30e1226224002e191f0d122910141f0e16221f068bfc831319e00602e142261e001f0f61020141f1716221d7dd31310e0200b0b0006e0226]) c l4 n4
 have l5_1:=lSF2 s53d5_1 54 s53x4 (dH s53P 183 100 [0xd21d214171e061b519110412362214774f1011f116b5b5641174b54661b5147740e16b1b160e14b1460e19898b08946b0b0647746b0b064b0b062210191a1412,0x26b71b7141b71b2221441f121f181c914122b24f07cf4b222b244224b222cc14122910141316221e1d361910142516221ab6]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have l6:=lSF2 s53d6 72 s53x5 (dH s53P 850 69 [0x30e010180313131310e4b40e37100d4100a100510c0c1bbbc100988188bd18871885188a981003031be33133131b890b99809090c2c3c4c533131be3e217137,0x31c63317c7bf7d681018d70d8d9dadb3e07c87dcdda15f1351a173187010784331775157a313143173e2131de4774dff00c9ca4747313131c63313e02315135c,0xbf01f02f035225582028505f04225e0725255f0623315318a010a817af071aa763e1131b833131de63153e0cdcecff0865566a55f096488f14834890094774f0,0x5cbf05cd9880e04885488a0079800909047470e2b9b3c7b37030e2f16b3f01b3ce0070e8f0b00807f0c7f0e0a0e0500988f1798839880e09885988a90b40987b,0xfba7baf02bacf980e1790f109807f117f120e1f18f1a0e1330e280e050e0a0e14774d0f03d0f080e370e14747688f1b83689009f0ad8f0adf6556988688f1c68,0x870e09090e05980065560e1d1d9d1f005225030320200f1d0f1e0e1f100e0520e352250720200f1f280288f202883988288f2128872009009f0ddaf0dc952259,0xf0b9809820e0552250e0f220e030e3f230e070080e1f0fdbf0fca65560e756556d2c0d2c2437f247f25737347477465f0456a48707f26787f27404774655645,0x567a5754567b7c1b7c37c8b775225535325235f285f297f0cf11752255820285057525e1a5255235f2a255328502058457255ccbbccc4477452525f094774522,0x5452557563af2b6aa368a060a85e0677d3bcd3c57dcd3765567f0ef1276556675e075]) c l5
 have l7:=lSF2 s53d7 18 s53x6 (dH s53P 24 42 [0x3b43d43c03c13bb3bcbdbeb8b9c2c3c4c5c6c7bfd6]) c l6
 exact lSr2 s53B l7
def s54T:=0x88fa88fa88fa88fa
def s54E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s54B:bOK s54T R4 s54E=true:=by decide +kernel
def s54t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s54C1:=t16 s54t.cuts
def s54P:F (F Nat):=[]
def s54d3:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s54L:Lw true R4 s54T 4:=by
 have tp:TP true R4 s54T s54t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s54T s)
 have c:=mDC2 s54B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384] s54C1
 have l3:=lSF2 s54d3 0 [] (dH s54P 0 0 []) c (LN0 true s54T 2)
 exact lSr2 s54B l3
def s55T:=0x9aa09aa09aa09aa
def s55E:=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s55B:bOK s55T R4 s55E=true:=by decide +kernel
def s55Z:=[(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[2,0,1],true)]
def s55C:=uC [0,1,2]
def s55t:Tb:=(s55C.map (mC true s55Z),[],[[]],[1,3,5,7,8,11],[0,2,4,6,9,10,12,13,14,15])
def s55C1:=t16 s55t.cuts
def s55P:=[[0,1,2]]
def s55d5:=mD WD WP 5 5 [131860]
set_option maxHeartbeats 0 in
theorem s55L:Lw true R4 s55T 6:=by
 have z:∀ s∈s55Z,SP true R4 s55T s:=zS 0 s55B s0B s0L (zS 0 s55B s32B s32L (zS 8 s55B s25B s25L (zN)))
 have tp:TP true R4 s55T s55t:=mTP2 z
 have c:=mDC2 s55B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,128,256,2048] [1,4,16,64,512,1024,4096,8192,16384,32768] s55C1
 have l5:=lSF2 s55d5 0 [] (dH s55P 15 20 [0xe11e12e10010e521e22]) c (LN0 true s55T 4)
 exact lSr2 s55B l5
def s56T:=0x99bcbc0099bcbc
def s56E:=[(0,6,7),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem s56B:bOK s56T R5 s56E=true:=by decide +kernel
def s56Z:=[(4042322160,5,[4,3,1,0],true),(16711935,7,[0,1,2,4],false),(255,4,[0,1,2],false),(252641280,4,[3,0,1],true),(2863311530,4,[1,2,3,4],false),(3342387,3,[2,4,0],false),(65280,4,[0,1,2],false),(15728880,4,[4,1,0],true),(84215045,4,[1,3,4],false),(1431655765,6,[2,3,1,4],false),(286331153,3,[2,4,3],false),(1426085120,4,[1,2,4],false),(4027576335,8,[0,1,2,4],false),(3435973836,4,[4,3,2,0],true),(3425946675,7,[2,0,1,4],false),(4042260480,4,[3,0,1],true),(252645135,6,[1,0,3,4],false)]
def s56C:=uC [0,3648,105939585,105415297,2,3,4,5,6,108020664001,32834,34370,34374,67142,135893633,105940609,7,105416321,8,98889,10,11,76056204,33352,109610625,13,4686,104009,102985,15,9016969,104432265,137986697,102977,104432777,102990,9,33345,14,34369,16,104012,103489,1]
def s56t:Tb:=(s56C.map (mC true s56Z),[],[[]],[2,3,4,5,7,10,11,12,13,15,16,19,20,23],[0,1,6,8,9,14,17,18,21,22,24,25,26,27,28,29,30,31])
def s56C1:=t16 s56t.cuts
def s56P:=[[4,5,0,18,6,2,8,7,21,3,16,11,29,25,33,40],[1,20,13,19,36,14,44,45,46,12,49,47,17,50,52,54],[55,48,15,51,53,43,56,58,59,62,82,57,28,60,65,67],[35,10,22,27,61,64,66,70,73,75,78,80,38,39,63,68],[69,71,72,74,76,77,79,81,83,31,32,34,84,85,41,90],[92,9,23,24,26,30,37,86,87,88,89,91,42,93,94,95]]
def s56d4:=mD WD WP 65 11 [0xf1b0fd1f815420f0dfd15cc64f1bfd1970154bdfb215c64fd12820b1d7fd1282054fd15dfd128039c7fd129219fd198fb215c64c7f1bfb2154c7f1bfd129b1fd,1503189655609]
def s56x4:=t16 s56d4
def s56d5:=mD WD WP 232 35 [0xbd0b915c64d7bd0b9154c0bd0b938f1b0b915c6420fd1f8b1fd1f920b1c020b99f0eb5d7c020b954203f0d5fd15c4bd20f0d5c64d7bd20f0d54bd201fd15cc64,0xbd20fd2e4154bd2fd1fa01c64bdfd1953154bd20fd158b12fd197039fd1982015c642fd197b4bdf1bb4c0bd209f0eb5d7c0bd2054bdfd1282038b5fd2e520314,0xf1b0fb23154f1bfd1290b120fb215c64fd12920b1c7f1b20154fd198f1b015c64f1b0fb2b1fd1f9f1b0b1f1bfd129b4c7f1b015420fd2e615c64c72fb001542f,0xd192015c64c0fd15d0fd180354c0fd15d09]
def s56x5:=t16 s56d5
def s56d6:=mD WD WP 270 44 [0xbd0b9315420b9315c6420b99d720b9154f1e20b939c020b93b2bd203fcc18bd203f0db2bd20315fd15c4bd2fd1fa03154bdf22b1bd203c29bd20315d44f57bd2,0x3154bd20315c64bd209d7bd20154f1ebd2039c0bd203b22fd11f0318f352b4f44203820fd195319fd2e720b120fd1519f5a203b12fd1f7b420fd2e8b120fd2e,0x992c1031d44fac203154facb4f1820392fd2ea0319f21f57203142f460315420fd1589f1b203b1f1bb42fb0b5c72b4f45015c64f1b2b5f1bb42fb0b5c72b4c02,0x9f0eb5d7c02054c020fd18039c02fd15e09c020f9e8]
def s56x6:=t16 s56d6
def s56d7:=mD WD WP 85 111 [0x20b93154bd20b1203d9920315f0c4f22203154203c29f0720392c1b420315d44f21203154f57b520315c6420b1d720154f1e203b1c02038]
def s56x7:=t16 s56d7
def s56d8:=mD WD WP 6 6 [2109780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s56L:Lw true R5 s56T 9:=by
 have z:∀ s∈s56Z,SP true R5 s56T s:=zS 4 s56B s26B s26L (zS 0 s56B s33B s33L (zS 0 s56B s3B s3L (zS 16 s56B s25B s25L (zS 1 s56B s47B s47L (zS 0 s56B s4B s4L (zS 8 s56B s3B s3L (zS 4 s56B s2B s2L (zS 0 s56B s0B s0L (zS 0 s56B s22B s22L (zS 0 s56B s4B s4L (zS 8 s56B s19B s19L (zE 2 3 s56B s53B s53L (zS 2 s56B s54B s54L (zE 1 3 s56B s11B s11L (zS 20 s56B s25B s25L (zS 0 s56B s55B s55L (zN)))))))))))))))))
 have tp:TP true R5 s56T s56t:=mTP2 z
 have c:=mDC2 s56B tp 44 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,16,32,128,1024,2048,4096,8192,32768,65536,524288,1048576,8388608] [1,2,64,256,512,16384,131072,262144,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s56C1
 have l4:=lSF2 s56d4 0 [] (dH s56P 0 0 []) c (LN0 true s56T 3)
 have l5:=lSF2 s56d5 12 s56x4 (dH s56P 138 68 [0x22b52bb2bb59014bc7709bc65bcf160601604d644b0beb0e160225669102bd96012b7ba1b72bdc0c60c710a610c1bf00b0c255b0b0c6bf421bab721c029623c8,0x33c8b7ba1b7bdc3c3c9bab723bb2b8c4b832211c9c41e1229601c5d6c2b0b0c5b0e3]) c l4
 have l6:=lSF2 s56d6 42 s56x5 (dH s56P 1142 107 [0x47452447447b04bbbc7bd341221b62243583b83bbc1bbb8c0339e10110c622bf9c29c853e0131335393e0bcc7bc335e101105c3212190808e0558e0bd8bd881b,0x5b510110c2c3421d7a4e074d74f174754c9464e0747be4c4c578c9f184104b04cb7816004b044d0378cc41e044d6114e01144b2cd4e1b044b0e2123f19a360d8,0xb23478d1b04d236012216910422d934378bb9339c46e0c1990cb1e0cc00ce22f033bb3b8bebeb0b0b8dac1d3c1dbc731313e3c73c1bc5335c56e0c75501103bc,0x33bebeb0b0c7d42121c1601008f04f050808b0b08877bd8e01b5b5101108bd88b0b0d3d4703044771e272e01e0577501101e330071e022156650110441e36400,0x6e11e100110584841e101101e1011001e10b244b2cd7b2131b210e31221055060650e5711300122150050e1440e534342e30e52e10e52e5520e32241172e1564,0x5011043224a3423ab12274224a3415312e1546501102323ab1740e31513122150050e57b6b672e10e52e10e52e5520e311010e01dc0e01e04007122156450110,0xd14b241e1b04be41e54b24d11e14be4b01e5b0bebeb01ef206e3001e10011058e11e101101e1011001e1011741e105301221546501101e20dc0010010e14b20e,0x171141221055040650e5f1ab2b2d22e10e52e10e52e5520e3224b2472e2125645011034341212e1ba4b741e12121e04f064f072e214b74ba1e12e21bab7b7ba1,0xe12e5121e374342e412577501102e11e021e034432e412566501102112e01121e03b83b8ae11e12b82ae11e12e11e32e412e0ceddbff089669011032b8c0b8da,0xbab7b7ba1e132b82e1de112212f09f0adff0bbab7b7ba1e12b82bab7b7ba1e12e2f001e32e4123f0c3ce2e196690110cf2112e1cf1122123f0dbf32296690110,0xcf2e0de2f0011cf2e01122120e59e0001d7f0ec2f0ed30e111b5b5110e11b5b510016e5001199292f0fc8f0fdb01102e301102e212010b31e5010e65e0f10c3f,0x10d40e510080e0d50d50e18e3f11f120e11b5b510e0500800d50d50e38e1001b5b5150ee19e08e3b5b58b10e1b1b5b5b10e2b50e0b5]) c l5
 have l7:=lSF2 s56d7 52 s56x6 (dH s56P 904 59 [0x33b9334bb4b9bb3434543534343e1b2b6358b65b6b2b6b23142b62415546b6655b6041b614058353bcbd3c0c65f1b858bf4bbb973341c224231457c86f01467f,0x25b340c3141c90734bb33b9343474f023b943b9434c47c5737e2cb7d078373cccd3d2d97f02878ce3434232e312a4a431142e23232e23ae1b111b12e832252e,0x62e002e0122aa11ab134341e1046e00030110e21e1066001101f031e2da011001e101e021e02010e01051b31105161d31e00010e0db0e0d40e12f0402001b40,0x50e250e03b9434c41143110e6301b1b110ef603b23c52e2b4232e2f05ae1311b12b42e312ae1b111b22e8b12252e062e002e0122aa11ab12e0dc2e032212e362,0xe052e012e007b6372e17aa7311b12e2b427e211b12e5b127a11ab10e0f0603007b6b671b1b610e710e12f0702001b4050e250e01b1710e2dd0ef30d1b2b2cb1e,0x106600110131b91e2f081de1e106e100dd0110e311001e101e021e02010e01051b31105161f091e3f0a1e030e01e02121105116f0111015b31e07b6b671e1066,0x1101e1076760e0110df0011001e10010e010e0f0b0e030010e12f0002001b4050e250e0d8b2b2d01b1d810e51b2b110e6df0ee3bc3cc212e2196690110232b,0x92e2f0c2cf212e21966901102f0d2e2f11292e012e10221b42e2910901252b32e262f13212b8bdb8cd96690110b8f1222f1cf1d96690110f1e22f1f9b3090f14,0x9b3226f201b4b413131b41b456b415b41b4b33c03d256650110566501105f21050f152e012e012e012e012e0b32e002e052203c63d92e10e52e10e52e70e5808,0xf220f230b1f2401f130b3b38bf8ce1b18101101b1b11011001f141f150]) c l6
 have l8:=lSF2 s56d8 16 s56x7 (dH s56P 44 89 [0xb9bbb9bcb9bdb9b4b3cab9b3b9c0b9c6b4bfc2b4b3caf01b3c8c3c9c4b3cab4b3b4c5cbb4d0ccb3cacab3cacd]) c l7
 exact lSr2 s56B l8
def s57T:=0x88f0f00088f0f0
def s57E:=[(0,18,19),(1,17,19),(2,0,4),(3,19,27),(4,3,19)]
theorem s57B:bOK s57T R5 s57E=true:=by decide +kernel
def s57Z:=[(2290649224,3,[2,4,3],false)]
def s57C:=uC [0]
def s57t:Tb:=(s57C.map (mC true s57Z),[],[[]],[4,5,6,7,12,13,14,15,19,23],[0,1,2,3,8,9,10,11,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
def s57C1:=t16 s57t.cuts
def s57P:=[[0]]
def s57d4:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s57L:Lw true R5 s57T 5:=by
 have z:∀ s∈s57Z,SP true R5 s57T s:=zS 3 s57B s4B s4L (zN)
 have tp:TP true R5 s57T s57t:=mTP2 z
 have c:=mDC2 s57B tp 1 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [16,32,64,128,4096,8192,16384,32768,524288,8388608] [1,2,4,8,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s57C1
 have l4:=lSF2 s57d4 0 [] (dH s57P 2 3 [224]) c (LN0 true s57T 3)
 exact lSr2 s57B l4
def s58T:=0xaffcfc00affcfc
def s58E:=[(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem s58B:bOK s58T R5 s58E=true:=by decide +kernel
def s58Z:=[(2576980377,6,[0,2,3,4],false)]
def s58C:=uC [0]
def s58t:Tb:=(s58C.map (mC true s58Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,8,9,20,22,24,25,26,27,28,29,30,31])
def s58C1:=t16 s58t.cuts
def s58P:=[[0]]
def s58d5:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s58L:Lw true R5 s58T 6:=by
 have z:∀ s∈s58Z,SP true R5 s58T s:=zE 0 1 s58B s50B s50L (zN)
 have tp:TP true R5 s58T s58t:=mTP2 z
 have c:=mDC2 s58B tp 1 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608] [1,2,256,512,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s58C1
 have l5:=lSF2 s58d5 0 [] (dH s58P 2 3 [233]) c (LN0 true s58T 4)
 exact lSr2 s58B l5
def s59T:=0x8bf0f0008bf0f0
def s59E:=[(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
theorem s59B:bOK s59T R5 s59E=true:=by decide +kernel
def s59Z:=[(286331153,4,[2,3,4],false),(572662306,4,[2,3,4],false),(5570645,4,[2,1,4],false),(16711935,6,[0,1,2,4],false)]
def s59C:=uC [0,1,2,3]
def s59t:Tb:=(s59C.map (mC true s59Z),[],[[]],[4,5,6,7,12,13,14,15,16,17,19,23],[0,1,2,3,8,9,10,11,18,20,21,22,24,25,26,27,28,29,30,31])
def s59C1:=t16 s59t.cuts
def s59P:=[[0,2,3,1]]
def s59d6:=mD WD WP 6 6 [2109780]
set_option maxHeartbeats 0 in
theorem s59L:Lw true R5 s59T 7:=by
 have z:∀ s∈s59Z,SP true R5 s59T s:=zS 0 s59B s0B s0L (zS 1 s59B s0B s0L (zS 0 s59B s0B s0L (zS 0 s59B s28B s28L (zN))))
 have tp:TP true R5 s59T s59t:=mTP2 z
 have c:=mDC2 s59B tp 4 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [16,32,64,128,4096,8192,16384,32768,65536,131072,524288,8388608] [1,2,4,8,256,512,1024,2048,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s59C1
 have l6:=lSF2 s59d6 0 [] (dH s59P 19 26 [0xe930e530e310e521e12e11e22]) c (LN0 true s59T 5)
 exact lSr2 s59B l6
def rT:=0xfee00ee036603ee
def rE:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,3,19),(5,8,40)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0xc3c3c3c3c3c3c3c3,9,[4,0,5,1,3],false),(21845,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a,5,[1,3,5,4],true),(4294967295,8,[0,4,2,1,3],false),(0x3333000000000000,3,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,7,[3,2,1,4,5],true),(0x500050005000500,3,[1,5,4],true),(15728880,4,[0,1,4],false),(0xf0000000f00000,4,[5,0,1],false),(0x808080808080808,3,[3,4,5],true),(0xf0f0f0f0f0f0f0f,9,[4,5,0,1,3],false),(0xa5a5a5a5a5a5a5a5,9,[4,5,1,0,3],false),(0x5555000000000000,3,[1,3,2],false),(0x505000005050000,4,[5,1,3],false),(0xf0f00f0ff0f00f0f,9,[0,5,1,2,3],false),(0xa000a000a000a00,3,[1,5,4],true),(0xcccccccccccccccc,6,[3,2,0,4,5],true),(858980352,3,[0,3,2],false),(252645135,6,[0,4,3,1],false),(0x505050500000000,3,[4,1,3],false),(0x9999999999999999,8,[0,5,4,3,2],false),(0xaaaa5555aaaa5555,9,[0,5,1,2,3],false),(0x505050505050505,6,[4,5,1,3],false),(0xff00ff0000ff00ff,8,[0,1,4,3,2],false),(0xcccc3333cccc3333,9,[5,1,0,2,3],false),(2863311530,4,[1,3,2,4],true),(4294901760,6,[0,2,1,3],false),(1431633920,4,[1,2,3],false),(13107,3,[0,3,2],false),(0xcccc0000cccc0000,4,[3,2,0,5],true),(3311419785987,3,[0,3,5],false),(4042260480,4,[0,1,3],false),(0xcc33cc33cc33cc33,5,[4,5,0,2,1],false),(0xff0000ffff0000ff,6,[5,0,1,2,3],false),(983055,4,[0,1,4],false),(0x303030300000000,3,[4,0,3],false),(0xaa55aa55aa55aa55,7,[4,5,1,2,0],false)]
def rC:=uC [0x8f18a8a98900,1,67649,0x87a346298900,66114,66626,0x8b2322018303,2,0x85a2c2018303,33345,4,116636390597,6,179991352005,7,0xa79b62020303,3144,9,32840,3806341,141169797,0xac092b6062134a,0xcf82824a1b0b,0xcf82c24a1b0b,186403394245,5192,0xe70a8a7a0303,51338828454667,12,0x3460f8ac08a134a,0xc2e7028092134a,208952960709,69185,8,186335236810,10778448586,46211928778,35478704842,5197,185360488643,0x6e0b44aa1f0e,105908897984,15,145595402432,151500982464,3664,135402629,42928874558218,112854149,0xe00b2851930a,42482062693130,17,150894379715,43031818507018,42928739291914,149283766979,143378186947,8594232010,149384954563,143490384579,98898,3805829,141693573,145637870272,0xaf930271930a,44700805,19,145326723,111805573,145637835470,13,99410,144496496320,99922,145536648910,142184064,108116,145570268373,112853635,0xe00b2852130a,65607,110724244,102486,44663959,117608415939,179885441731,11953378008,186398671555,111707287,145260675,82153447125,25,3281560,38933141,48459547331,45224587,10623627,40022,169480853,46313112277,45224597,98906,67655,0xe00b2872130a,4165,10913188544,80706407104,45268734680,9908663751434,45272924867,11982738136,73285,180025426645,46344569557,47288302572298,0xa024a7a130a,47288839443210,113990304462,46344569550,173677195,102469,0xe7028a7a130a,136261,0x6f8aca7a130a,46344575691,186298538699,0x92b6062130a,0xa2b6062130a,186334184131,47465300628234,46175230667,0xce824062130a,47288670098186,10775829195,45239374552,11849571019,216934259403,51340975936266,213718794947,0xa2b6272130a,47465335231242,186333141707,150864007896,150900703939,39977603,10776353483,11850095307,0xaf8a4272130a,0xe8a4272130a,48459551946,211537763019,104432282,211000892107,82186476235,83260218059,14540741323,14540735189,0xf8ac08a130a,0xe7028092130a,0xe0ac092130a,104022,0xea032292130a,13466993365,116506362581,145331333,52440487564042,44668037,0xafb1c0a2130a,175768195,0xe00aa6aa150a,5200,110723220,69211,0xeda1a862150a,141169290,48459551434,145629517016,6427274,40505994,216399483594,35473986250,41030282,150973481155,143457288387,8702660810,218647527619,10908998336,80702216896,35473988810,116539921109,39983747,10812005056,11885746880,80605223616,0xaf8a42721b0a,28,0xe8a42721b0a,29,0xe2b62921b0a,44178051,103002,40508042,35473988298,150901759178,41032330,145266819,51862409154830,51759329939726,14036901592,47322898136,78220928,152046179541,30,14103911626,139038362,217574804696,140023939,47356450499,38935179,9014938,170005144,145328256,22,13030232266,26,206203097290,103385216,16,136939648,141133952,3653,140084867,142182528,185362647232,98386,98373,132165,137464448,137797,33653379,145592746702,136272,145851011,140083843,141658752,74549888,135749,149290586826,142183040,145853056,74023555,149291111114,99397,145637806808,138309,8491658,45227672,142148238,43130520,217978081994,66138,33367,186337301194,14538609354,145294485,145329280,136940672,142217880,142148757,131651,141659264,142183552,78257816,145266328,41484392138,145327747,145329792,42021263050,137465472,141135488,175772309,142120600,185362648768,185362613966,185360549571,11673237,142149262,9576085,185263560394,141694090,78251157,137497216,142214293,173671061,33686147,175772312,11670168,78776960,173671054,186300633802,46177325770,142119573,101978,31,142120085,43029653,12197525,175645333,45220501,45220494,175678101,99415,117619954378,14540739274,186434851530,42017100490,44171907,10621592,13026071242,14099813066,47385809610,14637208266,47923204810,174197376,175770240,137499288,41480753866,42017624778,10619520,186436424394,13059101386,174195331,48492581578,172104331,9301005002,172098197,9837875914,172098190,171578008,47957283530,9302577866,43127448,9839448778,10913190602,46346670794,150867153610,47787938506,48324809418,4332171,8596361930,9670103754,10743845578,45103583946,38410891,207809549002,14536544970,44064445130,132163,11852190410,34937639626,141169802,11672203,44178059,10879636184,45226635,34740875,137986714,213683147466,46179947210,48327430858,10746991306,46180471498,111280782,66631,117617857226,186337333962,13464900298,14538642122,213685244618,47792132810,12930126538,35444101834,212611502794,48329003722,116009341642,48866923224,206203131082,111807616,98388,112856192,144558920906,41480230090,42017101002,142218392,13026071754,27,47385810122,14637208778,145633711306,137499800,41480754378,42017625290,141693578,34738826,213683147978,185263592650,116544115914,117617857738,41987741386,112754819,145571283150,47389872330,141066371,140017795,142085272,8392842,175645336,98390,77693591,18,172624024,218647632074,32,170007168,171580032,78781056,141695616,104026,46177327818,40508554,42064,9440408,74586752,44064447178,137795,138307,10623616,10778450634,11852192458,46211930826,34937641674,79306392,11672192,77732480,45226634,177773194,186302733002,46179424970,175770264,11668120,78161048,45224590,78128280,101463,186337336010,14538644170,10780547786,46181522122,45107780298,46182570698,14540741322,44702848,111809685,45751424,145234058,33,206203133130,145267850,6429322,142216344,206198938826,207809551562,34740874,44702346,41954189002,9016986,48463616202,111284878,185362649294,82283434190,44703384,8394890,142215832,173450238666,45751960,100442,171976465098,173587077834,32852,146316426,111711381,146314389,34,39918211,111676568,145231000,13030169802,45227146,172067479,100951,38979,111810179,42563,13464804554,48396639950,48430064842,112764547,35,20,138827,5,100416,99907,98883,140612234,100928,6394506,40473226,40997514,145855114,145789592,45191818,142119576,138837,41980568,37464,42072,66126,43094666,34706058,135768,66645,101440,138840,145331850,138816,44668554,135765,38488,101952,136789,40474250,40998538,9301,67150,36,136266,137803,132181,131669,135253,133696,136277,174199434,175772298,4693,37461,37973,136771,131662,132170,41557,42069,11670154,45224586,6951562,135754,9048714,9573002,10097290,9048728,10621578,44176010,34214538,135755,136267,134208,37451,37963,136280,6427786,40506506,41030794,132174,34739338,111810186,112858762,136792,2112,32835,3160,142180494,8792,9304,175641226,134232,68160,174101130,175673994,177771146,169382538,98903,68672,172628106,141170826,133208,138314,137792,141695626,137802,133720,135758,10623626,11672202,44178058,138304,10624138,12197002,44702858,142220426,6208,72256,72768,41032842,136270,78257802,44570762,45095050,142184590,9443466,40934026,37454,10001034,34642570,167811722,169384586,72259,12098698,37966,43031690,34118794,78257806,137290,8266,138830,8778,9051800,175120522,175645322,45097610,78128266,111682698,45098634,78161034,111715466,112764042,11052170,12100746,175669898,102986,21,24,104010,3,11,136778,4682,37450,138826,23,0,6218,6730,39498,40010,8277,9290,14,41546,42058,33354,33866,10]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[1,2,3,5,6,7,8,9,17,18,21,22,24,25,33,34,35,37,38,39,49,50,51,53,54,55,56,57,58,59],[0,4,10,11,12,13,14,15,16,19,20,23,26,27,28,29,30,31,32,36,40,41,42,43,44,45,46,47,48,52,60,61,62,63])
def rC1:=t16 rt.cuts
def rP:=[[1,12,14,10,7,33,17,16,4,32,222,28,70,42,227,224],[25,510,101,66,230,45,197,5,122,51,9,91,174,195,76,2],[82,303,170,104,97,269,19,160,120,212,102,80,302,434,34,289],[200,435,61,236,663,254,111,508,181,204,168,246,151,235,65,238],[558,149,92,38,492,177,546,444,48,178,68,419,357,566,453,37],[513,46,252,525,20,199,501,530,609,137,256,296,512,606,669,331],[11,62,220,231,243,60,78,86,172,316,467,533,683,18,702,109],[242,564,684,686,661,688,689,696,710,59,560,690,695,711,713,49],[740,89,870,175,1887,509,595,687,694,697,704,703,727,736,738,871],[919,955,964,971,275,523,701,707,708,712,717,81,87,100,847,872],[914,916,934,961,913,403,549,692,698,700,705,706,714,715,732,735],[739,744,746,762,763,789,849,138,931,932,953,972,984,987,988,203],[208,977,978,500,535,691,716,718,728,737,742,755,757,760,761,764],[765,767,768,778,96,823,846,848,876,901,918,920,923,929,933,951],[956,959,960,962,963,205,214,216,255,260,261,267,272,975,976,360],[402,511,607,660,693,719,685,699,723,729,741,745,747,752,753,754],[756,759,770,777,783,795,809,810,815,826,834]]
def rd3:=mD WD WP 10 25 [0xfd1fbaf3d4f36b3fd1fcf5d4]
def rx3:=t16 rd3
def rd4:=mD WD WP 229 60 [0xb0be75f9f4be70fb364bef3ecc59b0be75f2a4be70f4764b0be75f844bed0fd0fe564f32bef3eb1b0befd199b1b0fd15fbe724b0be72f034b0be75f7a4b0fd1f,0xd7254b0be72f7b4be70fd12a64fb431dd9b871fd1fe54fd19afb51bc64fd19a31bcf3d4bafd1ff3154fa031fd1fe9b8fb6f3a0140fd2001af3d4f850fd1fba64,0x31f86dd4fd12b31bcf3d40fd2eb1a9f36dc01f474f36b3f5dc304b6dcf71564b3b6fb7b1f5dfb7019f36fb70154f36fd201f5d014f36b3f5d0fd2024f36b3fd,0x1fcdc54b0fd2ec2014b0fd2edb4b0fd2eeb4f0a7fd2ef154fd19bf872014]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 370 79 [0xb0be3f43564be7f8809b0be315f9f4b07b9b1be70568be031fb36470b9b1701a97ce019becc3f2058f3eccb919b0be7cc9be7cd09be70f4e9b0be315f2a4b07b,0x9b1be70568be031f476470b9b1b3be756bf4b0b3be7564be7f1509be3f4b56bf4b0be3f4b564b0be315f844b07b9b1be70568be7d556bf4b0be7d5564be7f4c0,0x9be70f939be7d656bf4c4be7258bef3e20564b031fd2f09b0fd2f1319b07fd203b1b9d01fd0fe9b0be3b1f32bed019f32f3eb9b1f32be3f209f32b0be79b0fd1,0x99b919be2d0df9b0bef3e29b0bef58b1b0be725fb84b0fd15fbe2314b0c5be7254b0bef162564b0be7d69f48b0be7254b0be725da4b0be231f034b07b915f7a4,0xb072b91f7b4b072b91f03420fb91fd19c64be7209fd15fbe7208be720f038be720f308be7f72058]
def rd5_1:=mD WD WP 429 65 [0xbe7fd12c0564be7056f7a4fd2f2720564fd1fdb5be720f7b8f5e7201f7b4f5e7201f03470b91fd12a64b0f04231f0d4b03f0dfd12d564b0231f0df034b0231f0,0xdfd2044f89201fd20564f3e2015fa147201f308b0f047bd214b07bd21f7b4b07bd21f034b870d2154ba031f4764b3b63dd58b370f6a9b80fd19d3154f1531dd5,0x64fd1602031fd16142031ddf034b02031f864b870f4f154f312031f864fb4ba31bc6431bcddb78b831ddb754b0fb431a64bb031bcfd1624fd19e031de4f14fd1,0x9e31b754fd2f3031a64031afd2f48b8031af504fd2f5031a64b8b631f6a54b631bcdd64b8b631dd54b8031afd2f64fd2f7031bca4701a5fd2064701afd20764f,0x14031f8a54f14031af0347f01fd1631564fd19fba01bc8b8fd19fba0154fd208ba031bc4fd160ba03154ba0315fd2f84ba0fd1a01564fd164ba01bc8b8fd164b,0xa0154031f8a5f944031af0387ba1bcf8b64f127ba1bc8b87baf6b154b87baf3b9]
def rd5_2:=mD WD WP 420 56 [0x31fd1a1bc64b8031fd1a154f2fba31bc64b8f2fba3154b8f13ba09ba0315fd2094b8fd2f903154f0bba01bc64b8f0bba0154b8fd20a039baf3331bc64b8baf3,0x33154ba031fd20b64ba031f868b8ba031f034b8ba031f304ba0315f3d4bafba31564fd160ba031bc4ba031bcf3d4f12fd19a31bc64f12bafb5b1f12ba31bcf3d,0x4f12ba31bcfd1a24bafd20c31bc64bafbab4f37baf6b3154fa0baf3bb1b8fa2ba09b8ba03f8c14b8fd165ba038b8bafd20d3154b8bafbab1b8fb6ba09f2b031a,0xf5947f3a01bc64b87f3a0154f73f3a03164b8f3a03cf14b8caf3a038b8f3a031fbb4b8f3a031f4d4b8031fd20e54b8f73c10314b8fb6c101a4701fd20fa64f85,0x7019701afd2108b8701f6a54031a5f3d4c4f85031a4031bcaf3d4f37f85031a4f850fd2001a64f85031af3d4fd2fa031a54fd160031fd161a40fd1a01dd5640d,0x1bcdd8b80d01dd540d0fbca564b003dfaf034701bcdd64b8701dd54]
def rd5_3:=mD WD WP 396 4 [0xfd16601bcdd64b8fd16601dd54031f8a9031ddaf034c5031bcdd4f1231dd564031bcddda431bcddf8b64f1231bcdd8031bcddf8d4031ddfd12e54b0fd1a3031a,0x4b0031f86870fd1631bc64b870fd163154701a5f3d4701bca870d21bc64f12f73031803cf1af3d4b8fd2fb031a4ca031af3d4f3b031f8a54f31031f86a4f3b03,0x1af034f0f031bcf3d4f12fd12b31bc640fb51a5f3d4031fd12f9031afd2fc8f04031a80fb51bc9031bcfd12f8b80fd1a41dd54031afd2fd8f14fb601a8fd1ff0,0x3b1b8fd2fe0318b8031fd2ff8f0a70d218fb7201564b67cdd29d231b7f478b6d2319b07d215f2a470d21f4764b3b6756fd1674f74b3b67564b0dcd2190d2fd30,0xb1f74dc0b1fd1687d2b17f5d0d218f3670d2154b3f2ccd35647cdfbd09fd211cd019b3b6756fa34dc01b1f6cb3b67564f6cdc019dccd156bf4b0dccd1564fd1,26805]
def rd5_4:=mD WD WP 372 36 [0xfd130dccd1564f5ddccd018fd1a5b5fd1a6dccd0154f36b5f36dc01f4e8b0b3b675f2a4b3b670f4764b0dc015f2a4f36b5dc01f4764b3f5ddcc309f36b3dcc30,0x54bbdc018b0b3b675f274b3b670f5064b0b3b675bf4b3b67f71564b3b6dc56bf4b3b6f3cb1c4b3b6758b3b67f1768f04b3b679b3f5fb67564b0b3b6f169b0b3b,0x6dc9b0b3b6f3c9fd301dc019f36dcc10154dc01f71564f34dc09c4dc015bf4b3f3470f1764f04b3f34708f5fdc0158b3fb7b4fd302dcb4fb7b5b0f5ddc018b0f,0xd1a5b4f36b0dc0154b3fd130f5d0164b3fd130fd1a60154f36b3f5d014f36fd201dc0154f36b3dc0fd2028f23dc018f36c4b5f317201f4d4f31fbeb4f31fd1a7,0x201f4b4f31fd1a72014fd2127201fd1a842d01b75fa14b0fd1a3231b74bb2031fd2134b0fa42f4a314b0f3c215f274f3c201f5064c4f3c215bf4b0fd303f3c21,0x64b0fd304b4fd305b0f3c2154f2b7201f594]
def rd5_5:=mD WD WP 275 6 [0xf2bfd131201f594f2bfd1a720147fd169f380164f0a7fd1690154fd1a97201fd1aa4b0203fd30614b0f04f162087fd307ce01647fd308b4f0a7fd1ab01547fd3,0x901564fd30a20df9fd13220fd1acdf8bb20d0f3914b0203fd30b8f16201f24da4b0fd1a372014b0f16201f7b4f48b0f872014b0f23b4b0f16201f034f23f872,0x154f23f872014d6fd13301564fd1adceb47f38fd133018f0a7fd1330154b07f4f15f7a4f0a70f4f1547ce015fd30c47ce01fd30d647f54f38fd214187f54fd1,0xaef389f0a7f54fd16a154f0a7f54fd13497ce015fd21547f380f4f1647f38ce01fd21547f380d216470f4f1fd12a8f2320fd16b1fd1aa4fd19bf1620154fbf20,4143380]
def rd5:=((rd5_0++(rd5_1++rd5_2))++(rd5_3++(rd5_4++rd5_5)))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 395 86 [0xb0b931f43564be0390b931fa58f510b93154031fa5a64f51031a58f51031a5472c30f435647201fa5b2f51720158f51720154fd16c201fa564f51fd16c20158f,0x51fd16c20154f512031fa54f51fd21620314f51fa603154bef880315647f880b997f8801a87f88ce018b0b9315f9f4be03156870b9b10b931fb364701a56f9f4,0x31afb364b072015f9f47ce0156b27201fb3647ccc3b9158ccb93f209b0becc39b07ccb99be7cc08cc031dd9b0fd21723187fd30e209f3eccb47fd30f201b2fd,0x218720158fd2187201547fd3102015647fd219b4becd0397cd0b99be031f4e870b9b1b0b9315f2a4be03156870b9b10b931f4764b37c30b958b3be3156bf4b37,0xb9b1b0b3be31564b0b37b99b3be708f5eb37019b30fd16d39bef150b17f150b99fd135b939b931f4b56bf4]
def rd6_1:=mD WD WP 378 83 [0xb0b931f4b564be039f310b93154b0b9315f844be03156870b9b1bed53156bf47d5b9b1b0bed531564b07d5b99be7d508f957d50b9187d50b9cf8ca7d50b98f0b,0xd50b915b2fd21a0b939d50fd16db1bef4c0b17f4c0b99fd109b939be03f7c90b93f8c18be031f935870b9b1f25be708f48f2570b9154f25c5b4b0fd1af231564,0xbe72c308be72c19be2fb9156bf4be72b1be729c4be231587d6b9156b272fd15ab1c472b915b2be203f20564f3e20b918b0be7208b0fd203318b0b931fd0fe9f3,0x2b9d018f32b93f20b1f32b0be39f32b07b992b9d01df8b0be2d018b0f3e2b99b0be23df8b0f582b918b0be23f208b0be2fb918b0be2315fb84b0be721564b0be,0x728b0c5be23154b0be2315da4b0f162b91564b07d6b1b072fd15a9f48b072b9154b0c5b4b072b915da4]
def rd6_2:=mD WD WP 403 122 [0xb02b931f03420fb91fd1b056420fb9156fb84be7205fd21b64be720fd1b05b2be72056fb84be2031fd19c64fd15fbe2031b2720156fb84be720cf564cabe7208,0xc5b5be7d69f95be72b1f48b5be72056da4c4be720564be2031f03b2be2031f30b2f5e7d6015b2f48f5e720154f5ec5b4f5e72015da4f5e2031f0347f720b9156,0x47fd12cb470b9156f7a4720156fd3114720fd3121564720fd3139720b91f7bb2fd21c72015b2720fd21d9720fd16d9720b91f03b2720b91f30b2fc0031a5b2b8,0x31f568b8031f5654203f20f565642031fd3148fc072018fc0fd21eb4701a56fd0d94c5031a5b27ce0156b2f4872015b2c5b5b87d301564b87d30154fd1b1031,0xa564b6d323f208f3ed320187fd315b4fd3167b4f0a7d3b1f0a7d301547fd3172015647fd1b1b4b3c303f0d8b331f0d56bf4b0b331f0d56472c309f89b5]
def rd6_3:=mD WD WP 395 127 [0xf892cd01564b0231f0d5bf4f042031f0d64721f0d56bf4f89b5c4231f0d5b2231f0df176b2f04231f0d8b0f5231f0d564b02d0b1b072b1b0f89b4b0c5231f0d5,0x4b0fd136b4b0231f0d5da4fd1367201564f89201fd21f8fd136f8920182031f0df03b22031f0df30b22031f0dfd204b22031f0dfd205b2b370156fa14b0231b7,0x5b2d820156b2203f2015b2b072097d60156b2f4872015b2c5b5c4b52031f30b2b37bdc30564b37bd156bf4f5fbd031564b0b37bd9b3fd1b2039b0d8bd29b07bd,0x215bf4b0f04bd2314f047bd201647fd15b2156bf47bdd6b1c47bd215b27bd21f176b2f047bd218f3ebd201564b0bd31fd12d8b07bdf5218bd2d01df8b0f3ebd2,0x18b0f58b4b0231fd3188b0f16bd218b07fd15bb1b07bdd69f48b07bd2154b0c5b4b07bd215da4b0bd231f034fd31972015647fd31ab47fd31bb47bd201f7bb2]
def rd6_4:=mD WD WP 417 89 [0x7201fd2205647fd22120187fd1b2b47bd201f03b27bd201f30b2bbb303154b3b670564b0d231a9f740b470d2b1b80d2318b80d23154f8ecd031564031a56fa34,0xf6c031a564cd31a56bf4b0cd31a5647cd0b1ba031f4e8ba03156f2a4b0031a5b2031af4764b0b33ab758b3d80a8bbb303a54b3b63a56bf4b0b3b63a564b3b6f1,0xc08b37f01019b37f0108b37ba019031f71a8b370a56bf4b3031f6a564f5f031a8b3031dd8b0b370a8b8b370154b3f0b0a564b3f3303b1b3f3b0318b8b30f6b31,0x54b8b3f3b09f15fd31c031564031a56fd1b34fd1b4031a564f1531a56bf4b0f1531a5647f150b1f1503cf1ab2caf15039ba03156f844b0031a5b2701a56b27ba,0xd501564bad503cf1b2fd1b5031a5b2fd1b6b5d5031dd870fd1371a87f4c0b1c5f4c031a54ba031f93564701a9]
def rd6_5:=mD WD WP 424 108 [0xf257ba01564f25c5ba03154f14231b7564231dd9b0b8231b754bbf1c201b2b8d8b4bbf0f20314f14b8231b7542031fd222b2b8f0020314bb2031fd16254b6231,0xdd564720156fd10b4f1472015647d6f01b1720156f9447bad601564f2fba239f0bba209ba2f3339ba2031f30b27f3a2015b2b872c10154b872015bf47201f6a5,0x64b8f04203142031fd16164f320d01a58f32031dd8f520d01a820d01dd8720b1fd166b5c52031dd542031dd5da4b0b8720154b0fd223201564b02031af03470f,0x4f1a5647f720b1b87d6015472f3b01564b8c4720154f14b8b4b8720f6b8f6db87208b872f3b9f37b8729b87201f4db2b8f13201b2b8f0bb42031f8664b82031f,0xd2244b8fa220154b8203f8c14b8fd1652038b8fb620154f8ef01031564f8e031bcb2b8f8e03154f2c03a564bac3031bc8b8bac303154]
def rd6_6:=mD WD WP 426 101 [0xfd31db8031a54b0b63ab7564f1431b131ab756f944ba31bcb7564ba31bcb7b2b8ba31b758b8ba31b754bbc1031a8c431ab75bf4b0bb031a5431ddab7564b031b,0xcab7b2b0f0f319b0b831ab754b031adeb764b0f0031a8b0bb31ab754bb701ab2bbf1cb4d801ade64bbd801a54d801bca64b8d801a54fb4031a564bb031bca54f,0xb4031bca64fb40318bb031bc9bb031bca4bbf0f031a64bbf0f031a4fd31e031a54b8bbb5f14b831ab7b2f51b8031ab2031afd222b2b8f00031a4bb031ade5403,0x1adef8f4bb031ade64bb031ade4bbf00031a64bbf00031a4fd19e031b754bb031a8bbc4b5f51bbb4bb031fd1628b5f75bb0319bb031af59b2b8031f60ab2b0b6,0x31a5f274b6031af5064b0031a5f274031bca6b2f0f0319b8031a5b2c4b5031af506b2031af5064fa4031a6f274b6f2c03a564]
def rd6_7:=mD WD WP 436 31 [0xb6baf0131564b631a56fd10b4f14b631a564b6ba031bcb2b8b6ba03154b631a56f944f6db631a564b6ba31bc8b6ba31bcb2b8b6ba3158b8b6ba3154b0b631a5b,0xf4b631bca6b2f0fb6319b8b631a5b2b631f6aa564c4b631a5bf4b631af176b2f04b631a8b0b63dfa564b631dd9b0b631bcab2b0f0fb6318b0b8b631a54f3c01a,0x564031f56bc8fc0b8031a54f14b8b6b1f6db5fbd031bc64b8fbd03154031bcfd31fa64fd320b8031a54baf96031564f14bab47baf0109f3af010397f9601a8ca,0xf96031ab2031a5fd20647fd22501a564701a56fd10b4c4031a5b2031afd20764f01031dd58f140fd1a41a8f14031dd8f14701a8f14c5031a54f14031a5da47f0,0x10fd1381564f2ff0131a8f73f010318f13f0101a8f61f01031a54f0bf0101a564f01f333b1f01031f8a8f01031af03b2f01031af30b2ba031f56bcb2b8ba031f,0x5654fd19fba01a564ba031bcfd1b7b2]
def rd6_8:=mD WD WP 455 48 [0xb8ba0315fd1b74fd208ba031a54ba0fd1b831bc64b8ba0fd1b83154fd164ba01a564ba031bc6f944b8ba0315b2701a56b2fd164b5c5031a5b2031a5f94da4f6d,0x701a564f6dc4031a54bac1031bc64b8bac103154b0ba031bc64b0b8ba031547ba0fd13815647ba01bc87ba01bcb2b87ba0158b87ba0154031fd1a1a564f2fba3,0x19f73ba0318ba03cf1bcb2b8ba03cf154f13ba01a564b8ba0315c94f61ba031a54caba031bc64b8caba03154c0ba031bc64b8c0ba03154f0bba01a564ba031bc,0x6f084b8ba0315b2fd20a031a564baf33b4ba031f8a8ba031af03b2ba031af30b2c5ba031bcb2c5b8ba03154ba31bcf8b564f12ba0318f12ba31bc8ba03156f8d,0x4f37ba031564ba031bc6da4c4ba031bc64ba031bcfd12fb2baf96031bcb2ba31bcf8bb2f12ba031bc8f12bab1fd226ba0b4ba031bc6f8d4f37ba031bc64baf3b,0x315b2ba031f4d8b8ba0315da4b8c4ba03154b8bafd321b1]
def rd6_9:=mD WD WP 436 11 [0xf14b8ba03154b8baf6b9b8baf3b0b1b8baf3b9b8ba031f7c8fd139b8ba031b2f37b5b8ba0315fbb4fa0b8ba03154b8ba031f4db2ba031fd12e564f2bc1031a54,0xf2b031a564f2b031a54b8f3ac10318031a56fd3224fd227031a5647f3a0b1f3a03cf1ab2caf3a039f3a031bcb2b8f3a03158b8f3a03154b0031a5fd0dc4701a5,0x6b2f1cb5b8031a5b203fbca564031fd20eb1f26031a5bf4f26701a564f26f1cb4f26b8031a547c101bca647c101fa7a54b87c1018f73c1031a64f73c1031b2b8,0xc103cf1a4c10fd22831a64b8cac1031a4fd323b8031a54fd227b5b8c1031afbb4b8c1031af4d4fd324b8031a54b00d01a5bf4031af248b0701a8b0f04031a470,0x1bca6bf4f0f7019b8701a5b2701f6aa564c4701a5bf4701af176b2f04701a8c4f1c01a5b2f34031af1764f04f34031ab2f1231a56bf4f37031a5b2f85031a564,0xc4031bcabf4]
def rd6_10:=mD WD WP 420 122 [0xf1231bca6bf4f37031bcab2031fd20fa64f85031bc9f850318031afd2108031af4d5bf4b8031f6a54b8f04031a4c4031f6aa54c4031af17bf4f26b5031fd161a,0x64f140d01a580d01dd9f260d0190d01af248b00fd1a01a8b00d01bcab2b0f0f0d018b0b80d01a54b0c503df8b003f391a64b5b0031bcdd8b0b8031dd54701dda,0x564fd166b5c5031dda54031bcdd564031bcddb2b8031dd54031dda5da4b003fbca564b0031af24da4701af24564f1cb5fd325031a8b8031af2454b0f1601a564,0xb5b0701bca8b0f0f7018b0b8701a54b0fd22301a564b0031f8aa54b0031af034b0c5031bca4031fd229a564fd22a0319b0f12b4b0031a5f8d4b0031bcada4031,0xbcfd229a64fd22a031bc8b031bcaf8bb2b0f1231bcab2b0031bcaf8d4b0031fd12ea54f23701870fd1631a564fd32670b170fd1381bcb2b870fd138154]
def rd6_11:=mD WD WP 449 36 [0xf12701a564701a56f8d4f37701a564c4701bcab27f96b4701bcaf8bb2f12701bcab2b3701bcb2701bca6f8d4f37701bca6470f6b1a5b27f3b0b1701af4d8b8c4,0x701a54f14b8b4b870f6b9f6db8709b87f3bb1f37b87b1b8701af4db2f2f031bca64b8f2f031a54fd327031a564f73031bcb2b8f7303154f1203cf1a64fd328b8,0x31a54f37b803cf1a4b8f1301a54b8031af4dc94031a5fd2094fbf031a54caf12031a64fd329b8031a54f37b8ca031a4fd1b9031a564b8c0031af4d4f0b01bca,0x64b8f0b01a54f33031bca64b8f33031a54fd32a031a564031fd20bab2b8031f8a54031f86a64b8031af034b8031af304031bcf86a64c5f37031bca4c5f3b031a,0x54f0f031bcf8b64031bca5f3d4f0ff12031bc64f120fb51a5b2f12031fd12f8f12031a5f3d4031a56b2031a5b2f12031afd1a254fba031a564fd32b031bcab2f,0x120fb5b1f12031bcfd12fb2f12031bcaf3d4]
def rd6_12:=mD WD WP 416 8 [0x31bca6f3d4031bcab2f12031bcafd1a24fd20c031bca64fbab5fd22b031a540fd12b31bc64fd22bf0f031a4b8031dd564c40f6b31a54b8031f6a564f3b031a5,0xda4fd22c031a564b8031fd12e54f14b80fd1a41a8f14b8031ddb2b8031afd32cb2f14031a5fbb4fa0f14031a54f370f6bb1b8031afd2244f6df37031a54f6d03,0x1af4db2fa0f3b031ab2b8fd32db4b8fd109b4b8fa209b803f8cb1b803f8c1a4b8fd165039b8fd20d031a54b8031afd32eb2b8fba031ab2b8fb609b8fd22c03b1,0xfd32f031a56470d2156f624b072d21564f7472097ce0d29f0b2b42f33d23920fd19db1231b756fa3472019f6c231b7564f6c72018d82cdb1bb2cd315472cd156,0xbf4b072cd15647cecd09b0231b75f2a42031b7f4764b072015f2a47201f4764b3f2c20358231f71b78f5f2319b3b67256bf4f5fb6231564b0b3b67287201f718,4126613528]
def rd6_13:=mD WD WP 369 79 [0xb0dc201564b37fd13ab1b37f54b1f0ab3701540d23156fa34f6c0d231564b6cdb4b0b57cd0d29d231f4eb78b6d231f4e870d2b1d231b756f2a4b6d2319b00d23,0x15b2b0b4f740b570d2156b20d2315f2af0840d231f4764b37c30d258f74b331b78bbb3d23154b3b670d2564b3b63156fd1674f74b3b631564b3b67d28b37d215,0x6bf4b0b37d21564b3be70d28b370156fd1674b30d2fd3301564f74b37097dc0d29b5b3f0bb5fd1ba0d239b3f33b4b30fd19db1b3c3cd3b78b37c3cd08b3f89cd,0x18b3cd0315fd1bb4fd16eb37cd0564b3b6cbcd38b331b756fa34b3b6319b370b1f5fcd031564f6cb331b78f6cb3b6318f6cb3709b3d8cdb1bbb3cd03154bbb3,0xcd9b3b67cd0564b3b67cd8b37cd156bf4b0b37cd15647dccd09b5b3f0bb5fd1bacd039b3fd331b4]
def rd6_14:=mD WD WP 419 11 [0xb3fd332031564b3cdf97b1b3cdf33b1bbb30f90154b3b670f4e564dc019b0b331b75f2a4b3031b7f4764b0b3b6315f2a4b3b67056b2b3b6031f4764b0b37015f,0x2a4b0fd22db30314dc0156f2a4b3701f4764b37fbd058b3f2c039b3dcc309b0b3b63b79b3b6d808bbb3c103154b331f71b7564c4b331b75bf4b3f5f31b7564b0,0xb331deb7b2b0f00b3318b0bbb331b754dc01b7564bbb370154b3d801de64bbb3d80154b3fd21101564bbb3031de54bbb3031de64bbb3031de4bbf00b30314b3b,0x670f60564b0b3b6315f274b3b67056b2b3b6031f5064b3b6f8e035b2b3b6f2cb1b3b67c108b0b3b6315bf4b3b67056b2b3b631f71564b3b6756bf4c4b3b63158,0xb3b631f176b2f04b3b6318b0b3b670564b3f5fb6318b0b3b63df8b0b3b678b6dc019b3f3cb4b3b6dc09b67b4b3b6f3cb1b37b4c4b3b67b1f2bb303154dcc1015,6920115189529]
def rd6_15:=mD WD WP 401 24 [0xb0b37015bf4b0f04b30314b3dc0156bf4b5b3f3470b1b3f3470564c4b37015bf4b3701f176b2f04b37018b3f34031f1764f04b3f34031b2b3f5f7015b2b0b3f1,0x6b1b5b0b3dcb4b0b4b0b3031f034b3fd168701564b3fd130b4b37f5d01b2f36b370154b3fd168dc01564b3fd130b4b3f5ddc01b2fd1a5b3b4b3fd1a6dc0154f3,0x6b3dc01564f36b3dc0154dc0f3f1564f23b370154dcf4001564c4dcb4fbfb303154b3fd33301564fd334f152b4231fd16f56bf4b0231fd16f56420315fd33547,0x20156fd1b34fd1b47201564d8f15b47f152156bf4b07f15215647f15ce09f957f15201b27f1520cf8ca7f15208fbe2fd135015b27b5fbefd1702b1fd1702031f,0xd22e54f31fd1702031b22031fd336564f3172018f31720154f31fbe201564f31fbe20154f31203cf14f31ca2038f312031f4bf034f312031f4bf4d4f31fa6031,0x54f312031f034f312031f4d4]
def rd6_16:=mD WD WP 392 3 [0xb0231b75f844b072018fd1bc23156bf4b0fd1bc2315647fd1b52097fd1b6b47fd337b4fd2127201547f54d501564bbfc1203142031fd3386470f4f156f624fd3,0x39720156472fd22fb17ce0fd1379fd33a2f4c09d8b57ceb4f4872f4c0154c5b5fa22fd109015647b5fa2fd1bd2b1fd1bd203f8c1b27209fa2b5c5203f8c14fd3,0x3b7201564fd33c7201b2f257f540158f2c0f6938bb0f693154f55f2c203564f55f2cb1bbf55031547f2c20564f2cfd33d2039f2c231deb2bbf2c23154fd33ebb,0x231b78fd33f203df564b0d8f11218b0f11231deb2b0f00f11231b2b0bbf1123154b0231b75f2742031b7f5064b0b672b75b2bb72c10154bb2c103cf14c4721b7,0x5bf4b0bb720154b0231fd340564f322d01b782f76b4b0231fd3418f982d01b78f52b5f26b52d01b7f248b02d01deb7b2b0f002d018b0bb2d01b754b0231b7f24,3492]
def rd6_17:=mD WD WP 430 43 [0xb0f1621b7564b0721deb7b2b0f007218b0bb721b754b0231fd1be8b0231b7f034b0c5231deb74bb7ce0154bb7d6b1bb7201de87201def8f4bb7201de64bb7201,0xde4bbf00720164bbf0072014bb72015420fd3421564bbc4720154f75bbb4bb7201f59b2f75d8201564c4d8201deb2f75b5d8201f595b2bbc4d820154f75bbb4b,0xbd8201f59b2fd343d8201b2bbf64039fd1bf2031de64bb203cf1de4f75bb203cf14bbf1320154bbfd13b039bbc02031f594bbf0b201542031fd213b764bb2031,0xfd1be542031fd34464bb2031b7f304c5bb2031de4bbc4b4f75bbb4bb2031def594fd13c031de64bbfd13c03154bbf00fd13c0314bbf00fd230b1bb2031fd3454,0xbbf5820154bb203f399bb203f3914bbfd1322038bbfd34620154bbfd3470392f4af28156bf4b02f4af281564b02f4a315f2742f4a031f5064fa42f4a031b220f,0x2815fd1bb4f2cfc220356420f281f50b2f2c20f2858]
def rd6_18:=mD WD WP 387 116 [0xfd348201564f3c201f609f612031f604b0b67215f274b0fa4b62314f3c20156f274b67201f5064b072015f274c4b57201f506b27201f5064fa472016f274fd23,0x1201564b67f2c209b67f819f3c2c1019b0b67215bf4b0f04b62314b6f3c2156bf4b5c4b672158b6721f176b2f04b67218b0f3c201564b62f76d09b6f522b1b6f,0x5223f208b02fd349318b62d0df8b0b672b1b0b6f58b1b0b6f16218b0b6f3cb1b0b4f3cce0b1f3cd6b4c4f3c2b4fd34ab4f26f5b03b1f5b031f248f2b72c10154,0xf2b7201564f2b720154f2bfd131201564f2bfd13120154f2b203cf14f2bca2038f2b203154f2b2031f6ef594f2b2031f034f2b2031f594b072015fd0dc4f2672,0x15bf4fd232201564f162c1b47fd1692b1f0a72c101547fd233ce015647fd169b47f38cec101b2f0a7cec10154fd1a972b1fd1a9729f2372c1b1]
def rd6_19:=mD WD WP 402 20 [0x72c1fd34b016472c10fd22887fc3201f17b2f047fc3201b220d01df5bf4b0f3e2018b0f0420d014b0f582015bf4b0f042031df47201f245bf4b0f162018b07ce,0xb1b07d6b1b072f409b0f0472014d6ce0156bf4f0a72015b272fd1ab015647f38ce016bf4f0a7ce015b27fd1abce01564fd1c07b47ce01f176bf47f7221587fd2,0x342015647d6f4f156bf47f72d6b17d60156fd34c47fd234d6015647d601f176bf472f40b1f23720154720fd1c11f1764f347209f04f347201b2fd34d2015b2c4,0x7201f17bf4f26b5c4fd23520314031fd236f176420fd1711920d01fd0fe58f327f76018f32f3e2b1b0fd199b4b072f4c9f3e2f760920d01fd237820d015fa14f,0x98f3e201564b0fd34eb4f987f52b120d01fd12d8f3ef522018203f20fd12d820fd1acdf820d0f391df820d0f391b2fd13220d01df8bb20d01df54bb20d01b220,0xd01fbc564b0f162018b5]
def rd6_20:=mD WD WP 413 46 [0xb0fd34f20d014b020d01f0342031dff24da4b0c5720df54b0720f39164b0c5f5820df54b0f5820f39164b0bbf5820154b02031dff034b0c5203f3914b0c5203f,0x39df4b0bb203f391420fd3501564720f3918f5820f39158f5820f391b2c5203f3914b0fd231201564f26031fd1c28031fd1c2f248b0fd2322018f26f16b4f162,0x1f248b07201f24da4b0f16ce01564b0f16d6b1b0f162f409f48b0f1620154b0f87720164b0f23720154b0f87f1620164b0fd238b4b0f23f1620154b0c5b4b0f,0x162015da4f16ce01564f16d6b4f8772018f87f1620158f87f16201b2fd238b5f23f1620154c5b5b072015fd13d4fd172720156472fd133b1b0d6ceb1f0ab0720,0x154fd1727ce015647fd133b4b07f38ce01b2f0ab07ce01547fd1ad201564fd2397b4b072f4f9b07f7229b072015f7a47d6fd1ad01564fd2397d6b1b07d6f4f9b,0x7f72d69b07d6015f7a4b02f40f3f1564b072fa8f3f1b2]
def rd6_21:=mD WD WP 427 117 [0xb0f2372f3f154b072f4015fd13d4b07201f7b4b07201f0347ce0f4f15647f72ce097fd13ad6b17f54b4f0a7d60154720156fd23a4720156fd23b472fd1340156,0x4fd172f0a720154f0a720fd16a8fd1c0f0a7208f0a72fd1349fd1c3f0a729f0a7201fd1a8b2f237ce01b27f54fd13a015647fd351ceb17ce0156fd23a47ce015,0x6fd23b47f54f38015647f54f3801b2f0a7f540158f0a7f5401547fd1aece015647d6f3801b27fd233f38ceb17f38ce0fd21487fd1aef38ce087f38ce016fd352,0x4fd1c37f38ce0164b37f3897ce0fd16a1587cefd13409fd172f0a7ce0154f0a7ce0fd16a8fd1c0f0a7ce08f0a7cefd1349fd1c3f0a7ce9f0a7ce01fd1a8b2fd2,0x3c7201564720156fd23d47201fd12a64f237d601547f720f4f15647fd12cb470f4f156f7a47d60fd353f4f564be7d609fd23c7d60187d60156fd23d47d601fd1,0x2a64f2320fd16b154f23720fa89720fa8fd23e14f23720fa8164f23720fa814f23fd1c47208fd354f23720154f237201fd1aab2fd1c520f3f1564]
def rd6_22:=mD WD WP 82 10 [0x72f4001fd1c6647201fd1c66fd13d47201fd1c664fd19b720154f2ffd355201564fbf72015472fd1b9015642fd23f0fd2409fbf2031df54fd356201564f0af0b,137796461493]
def rd6:=((((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))++(((rd6_11++(rd6_12++rd6_13))++(rd6_14++(rd6_15++rd6_16)))++((rd6_17++(rd6_18++rd6_19))++(rd6_20++(rd6_21++rd6_22)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 373 44 [0xb931f43564031f43a82c3031f4382c3038b62b4b0203197209fd16cb5c5203b12031fa5f43db2031fa5b2fd2162031f4382031fd357f4354203156fd3584f51,0x2031f43564f512031f4354f512031564f51203154b6f7f203564f880b9318f88031a87f8820180b93156f9f4031a9b020315b2720156b22031fb364ccc3b9315,0x8b0ccb4becc0b17cc0b99ccc3031a8b0ccb47cc09c5cc03b17cc2c301b2fd2172038b0cc231b78d8cc201b2bbcc2031542fd3590315647cbcc2097cc20156bf4,0xcc203f201564b07cc2087fd35ab17ccceb1fd1c77cc2b1f48b5c5b5f0bb4fd2192039cd0b9b10b931f4e80b93156f2a4b3c30b931564b3b93156bf4b0b30b931,0x564b0b3b1b3be0b1f5eb3b4b370b99c5b30b939f15b4]
def rd7_1:=mD WD WP 416 94 [0xb931f4b5640b93156f844d5b93156bf4b0d5b931564bed50b17d50b99d50b93cf1b2cad50b938d50b93156f084c5d50b931564f4cb40b931f7c80b931f938f2,0x5be0318f2570b99f25c50b93154f55c30b931564fd1af2c309fd1af2b120b93156fd17342c3c1b931564b02c3b1be2c30972c30b9820fd2413820b93156f274b,0xb62b931564be2c10972c10b98be23156bf472b9b1c42b9315b2b020b9d0156420b93f208b0be2038b0720b98b0c520b93154f32b0b931564b02b9d09b02b931,0xdf8b02b93f201b2b0be238b072b99b0c52b93154b02b9315da4720fd14c564be20fb919b5be20315fd21b8be2031fd1b05dbbe203156fb84b5fd35b2031564be,0x7209be7208be203cf19cabe2038c5b5be203156da4c4be20315642031fd35cb2f5e72018f5ec5203154f5e20315da4]
def rd7_2:=mD WD WP 362 41 [0x7d60b91564720fd15a9f95720b99f48b5720b9cf8ca720b98c5b5720b9156da4c4720b91564f2f20b938fd21c20920fd35db1f1320b99f6120b9315420fd21d3,0x15642fd15e0b9b12fd1c8b4f0b20b982f330b93920fd16d920b931f03b220b931f30b2c5c420b93154031f56a564031f5656f6242c3031f56564b02b47209fd2,0x1eb5c5203b1203156fd35e4fc02031f56564fc02031b2031a56fd0d9472019c520315b2d3c3031a564b0d3b47d309c5d303b1b8d3031b2b8d3031547d30156f6,0x242c30fd241315647d32c308b0b6d3238d3203f208b07d32087fd35fb17d3ceb1f487d32b1c5b5d32fd1c8038f0bd3208fd1b12039d32f33b4b3031f0db22c3b,0x52c3038b62b4cb203192cdb42c1b42031f0d5d4db]
def rd7_3:=mD WD WP 411 90 [0x2031f0d56bf42b4b02031f0d564b02b1720b1f89b5203cfb1ca2039c5b52031fd21f8fd36020318203156fd3614fd1362031f0d564fd1362031b22031f0d56da,0x4c42031f0d564b62fd24203b2b303156fa142031b79cb20318b020315db720156b2c520315b2fd3622031564c420315fa14b3bdc3031564b3cbbdb1b3bd03156,0xbf4b3bdb1b0b3bd031564b0b3bd9b37bd09c5b3bd0397bd2c308b0bd231b7b2d8bd201b2f00bd2031b2bbbd203154cbbd2c131564b0cbbd297cbbd208fd11bbd,0x20387bd2c1087bd2015d4dbb0bd2315bf47bd20156b2f04bd2031647bd2156bf4c4bd2315b2bd231f176b2f04bd2318bd203f201564b07bd208b0bdf5238b0bd,0x2d09b0bd231df8b0bd23f201b2b07bd28b0c5bd23154b0bd2315da47fd15b2015647bdd6b1fd1c77bd2b1f95b5]
def rd7_4:=mD WD WP 408 78 [0xf487bd2015647bd20cf8ca7bd208c5b57bd20156da4c47bd2015642031fd220b22fd3630318f1dbd2b1f13bd209f61bd203154fd2212031564f0bbd209fd1b22,0x39bd2031f03b2bd2031f30b20faf31a5b2b02faf318fd36420b1720faf9203156fd3654fd3662031564fd13e031a8fd13e23156bf4b0fd13e2315647fd13e20,0x9b3031b78fd36720318bbf09203154b3b6031564b67f09208fd36820318fd369b50d231a8cd0b4031f4e9031a56f2a4b3c303a564b303ab78b3b603a8b3cbb4b,0x3f010318b3bab4b3031a56bf4b0b3031a564b3709b3709b3f1c019b303a56f084c5b303a564f0fb3031b2b8b303158b8b303154b303a56bf4b0b303a564f1503,0x19031a56f844bad5031564d5031a56bf4b0d5031a5647d509d503cf1ab2cad50390fd13731a5b2]
def rd7_5:=mD WD WP 446 81 [0xf4c031a564031af938f25ba0318f25701a8f25c5031a54f8e2031564b82c3031542f0131b7564b0231a9f1c2018d8201a8f0f2031b7b2b82031b75b2b82031b7,0x54f002031a64bb2031a5b2bb2031a542031a56f274b62f0131564b6ba2b1b6231a56bf4b0b6231a564b6f1c201b2f0fb62031b2b8b6203154b8cbb4203156fd1,0xb4f14203156472f0109203156f9447ba201564ba203cf9c0ba2038ba203156f084c5ba2031564c4b5f3ab472c101a8f1c2c101b2ca2c1031ab2b82c10315420,0x31fd243564b820315d447201a56bf4f1c2018b820315b22031f6a564c42031a5bf4f042031a64f32b0031a5b2b0f52b4b020d09b02031ddb2b5b07201a8b0f1c,0x201b2b0c52031a54b0b82031dbb02031a5da47d601a564f0f7201b2b8720158b8720154c47201a564]
def rd7_6:=mD WD WP 414 60 [0xf2f2031a564b8203cf154f13201a564b820315c94f612031a54b8ca2031b2b8c0b4f0b201a564b820315f0842f33031a5642031af03db2031af30b22f3b0315b,0x2b820315da4b8c4203154f14b8b4b820f6b9f6db8209b82f3bb1b82031f7cb2f37b82031b2b820315fbb4fa0b8203154b82031f4db2b6031a564f8eb5f8e0318,0xc303ab79c3f01031a8bac3b4c3031bcadbb8c3031a54b603ab7564f0131b1bab5c10b531ab756bf4b0031ab7564b0b470b4f1cb5d8b5d801a8031bcab79031bc,0xab7dbf0f0319031fa7ab754b8031ab7564b8031ab754031adeb7564031adeb7dbf00031a8f00031ab2031af8fb754031a56fc44bb031ab7564bb031ab754bb03,0x1a564bb031a54c4031ab7564b60f281ab2031ab78fd13f031a8b6031f609]
def rd7_7:=mD WD WP 382 60 [0x31f60a564b6031a56f274b5f49031a564b6cb039b6f010319b6f01b1b6ba0b4b6bab1b6c10b4b6031a56bf4b6b4b0b6031a564b0b6b1b670b1b6f1cb4b6031b,0xc9b6031bcadbf0fb60318b6031fa7a54b8b6031a564b8b6031a54c4b6031a564fbdb4cb031bcab2b8cb031a54fd11df01031a564baf01031b2f96f01031a8f96,0xb4fd225b5031a56fd10b4f14f01031a564f14b4f01c1b5b0f01b47f0109f0103cfb1f01031a5c9dbcaf01031a5dbc0b5f01031a56f084c5f01031a564f01031a,0x56da4c4f01031a564ba031f568ba031a5fd1b7dbba0fd1b831a5dbba031a56f944b5f6d031a564bac1b5b0bab47ba09ba03cfb1ba031a5c9dbcaba031a5dbc0b,0x5ba031a56f084c5ba031a564ba031bcb2ba031bcb2b8ba03158b8ba03154]
def rd7_8:=mD WD WP 394 34 [0xba031a56da4c4ba031a564c1031af6eb2b5f3ac1031a8f3ab4031a56fd0dc4f26031a564c1031a56bf4b0c1031a5647c109f1cb5c103cf1ab2cac1039c1031a5,0x6f084c1031bca64f0fc10318c1031fa7a54b8c1031a564b8c1031a54031bcad464031fd243a5b2b8031a5d44b0031a5bf4701a56b2f1cb5c003b4f34b5f34031,0xa564031bca56bf4031bcab2f0f0319b8031a5b2031f6aa564c4031a5bf4031af1756b2031af17b2f04031a8f04031a64b00d01a58b0031df9b5f49b00319f14b,0x5b0031dd8b5f26b00319b0031af24b2b5b0701a8b0f1cb4b0c003b1b0c5031a54b0031bca564b0031bcadbb0f0f0318b0b8031a54b0031a5da470f3f1a5647f4,0xb170fd138b1701bc9701bcab2f0f7019]
def rd7_9:=mD WD WP 394 67 [0x701fa7a54b8701a564b8701a54c4701a564c4f1cb4f2f03b1f73b5f73031803cf1bca8b803cf1a54f1d031a564f130b1b8031a5c94f61031a540fad31a564ca0,0x31bcab2b8ca031a54fd140031a564c0031bcab2c0031fa7a54b8c0031a564b8c0031a54f0b01a564031bca56f084031bcab2f0f0319b8031a5b20f9731a564f3,0x30b4031f8a9031af03b2031af308c5031bca8c5b8031a54031bcaf8b564f12031bcab2f120318031a56f8d4f37031a564031bca6da4c4031bca64f96b5031bca,0xf8bb2f12031bcab2fd226b5031bca6f8d4f37031bca640fd12b31a5b2f0f0fd12b31ab2f0ffd36a0b1f14b8031a5b20f6bb1f6db80b4f3bb4fd139b8b5f37b50,0x31af4db2b8031a5da4b8c4031a54f14b8b4b80f6bb1f6db80b1b8f3bb4b8031f7c8]
def rd7_10:=mD WD WP 430 95 [0xfd139b8031a54f37b5b8031a5fbb4fa0b8031a54b8031af4db2fd1c9031a564031fd12e90d23156f624b62d231564b0b5f7420b1720d2920d23156f084c520d2,0x31564cb2cd09203156fa34f6c20315642cd031b782cdb1b62cd3182cd3156bf4b02cd3156472cd092031f4eb787201f4eb22031b756f2a4b020315db720156b2,0x20315f2af0842031f4764b370156f624fc1b303164b32c303b758b372c30b2b3231b756bf4b0b3231b7564b3d8201b2bbb3203154b3b6cb203564b3b623156bf,0x4b0b3b6231564b3b6720b22031f718b3720156bf4f5f2031564b0b37209b37ce9b3f0b2b1b320f9739b32f3309cd0d290d231f4e80d23156f2a4b3c30d231564,0xb3d231b7b2b3b60d2318b3b6b1b3d23156bf4b0b30d231564b0b3b1b3be0b4b303156fd1674f74b30d231564f74b309]
def rd7_11:=mD WD WP 419 116 [0xb370d21564b30d23156f084c5b30d231564b3c3cd09b3cd031f0db2fd16eb3cd031b2b3cbb4b3cd03156fa34b3b4f6cb3cd031564f6cb3b1b3cd031b78b3cdb1,0xb3b6cd0318b3b6cd9b3cd03156bf4b3cdb1b0b3cd031564b0b3cd9b37cd09b3cd03156f084c5b3cd031564b30f901b7b2b3b60f9018b30f90156bf4b0b30f901,0x564b3031f4eb78b3b6031f4eb2b3709b3031b756f2a4b3b60318b0b30315dbb370156b2b30315f2af084b3031f4764fd22db30318b3fbd03158b3c303b78b37c,0x308b3b603b79b3c10319b331b756bf4b0b3031b7564b0b3b1b370b1b3d8b4b3d8018b3031deb79b3031deb7dbf00b30318f00b3031b2b3031f8fb754b303156f,0xc44bbb3031b7564bbb3031b754bbb3031564bbb303154c4b3031b7564b3b60f281b2b3b6031f608b3b603156f274b3b4f49b3031564b3b6cb038]
def rd7_12:=mD WD WP 382 91 [0xb3b6c1031564b3b603156bf4b3b6b1b0b3b6031564b0b3b69b3b6709b3b6708c4b3b60319b3f8eb1b3031f6e8b37c1018cab3c1031b2b3031f715b2b0b30315b,0xf4b370156b2b3f3403b1b3f34031564c4b30315bf4b3031f176b2f04b30318f04b303164b3f5f03158b0b30d09b0b3031df8b5b0b37018b0c5b303154b0b3031,0x5da4b37dc01564b3b4b370f3fb1b37f4009c4b37b1b3f2f039b3f1db4b3f1309f61b303154b30fad31564b3f0b09b3fd1ba03b1b30f97b1b3f330b1b3031f03b,0x2b3031f308b02fd1223158fd36b20b1720fd1229c420fd12239203156fd36c4fd36d2031564fd12323156bf4b0fd1232315647fd123209bbf1f20315420fd36e,0x315642fd36f0b1c4f1f20315bf4b0fd2442031564b5f152031fd16f8b5fd37020318f152fd371b4203156fd1b34]
def rd7_13:=mD WD WP 431 9 [0xfd1b42031564f152031b78cbf152031b2f1523156bf4b0f152315647f15209f15203cf1b2caf1520382fd135031f4b5b22fd135031b2fd1702031f4b82031f4b,0x56bf4b02031f4b5647209fbeb5203cf1f4bb2ca20392031fd22ef4b54203156fd3724f312031f4b564f312031f4b54f312031564f31203154fd3732031564203,0x1b756f844cb20318b020315db720156b220fd37431564fd1bc20b1d5231b756bf4b0d5231b7564d8d5201b2bbd52031542fd3750315642fd376b4fd1b52b47d5,0x20156bf4fd1b62031564b07d520972fd37797d5ceb1f957d5201b27d520cf8ca7d5208fd245d520315b2f0bd5208fd21a2039d520f97b1bb20315f0c42031fd3,0x785647f35201820fd3799d820156f624bb20315b2fc12031b764fc1b62031b22031fd37a5b272fd2460182031fd37b87fd24720187d60156f624720fd37c1564,67952472585]
def rd7_14:=mD WD WP 385 92 [0xfc1720164fd37d2031582fd22fb420fd37e9fd37f203b1720fd13792f4c031fd24982b4fd38020318fd3812f4cb42f4c031b7b2cb2f4c031b272f4c08c52f4c0,0x31542fd109031f7c5642fd109031b2fd1bd2031f7c87209fa2b5203f8c1f7cb2203f8c1b2fd1652031f7c8fd38220315b22031b7f938cb203187209c52031f93,0x542fd3830315642031fd3848f25d82018f25bb203154fd3852031564f2520315f274fd38620315647fd387209f257ceb1f48f25720154f25c5b4f550f6931564,0xb6b5c30f693b780f69319c10f693180f693156bf4b00f693156470f699c40f693b1f552c303b78b6f55031b2f55c303b78f550319f5503156bf4b0f550315647,0xf5509b62c33b79b020315fd1734c4b5f2c203156472c30b78bb2c303154f2c2c303564f2c2b1f2c231b79f2c2318]
def rd7_15:=mD WD WP 429 113 [0x2c331deb764bb2c331b7542c303f6e5642c303df8b0f79231b78d8f79201b2bbf79203154b0f11231b7564d8f11201b2f112031de8f112031dedbf00f1120315,0xb2f00f112031dbf112031f8f54bbf112031564bbf112031542031f60b75642031b756f274b0b6231b7564b67208b6d82018f00b62031b2bbb6203154b620f28b,0x7564b0b6239f2620319b02c1b172c109d82c101b22c103cf1b7b2bb2c103154721b756bf4c023b4c4231b75dbb020d01b75642031b7f24b2b07201b7b2b0d820,0x1b2b0c52031b754b0bb2031dbf32b0231b7564b02f76b1f98b02b1b0f52b4b02d09f49b023b1f26b5b0231b7f24b2b0721b7b2b0d8b4b0c023b1b0c5231b754b,0x231deb7564b0231deb7dbb0f002318b0bb231b754b0231b75da47ce01b75647d6b47201de97201deb7dbf0072018f007201b27201f8fb754]
def rd7_16:=mD WD WP 438 12 [0x720156fc44bb7201b7564bb7201b754bb7201564bb720154c47201b7564d8201deb2d8201deb2f00d82018d8201f8f54bbd8201564bbd820154c4d8201b7564d,0x82fd38801b2d8fd3892b1f64031b78f2f2b5fd1bfb5fd1bf2031b2203cf1deb7b2bb203cf1b754bb203cf1dbf13201b7564bb20315c94f612031b754fd13b031,0xb7564bbca203154bbc02031564bbc0203154f0b201b7564bb20315f084fa6031b7564fd174b52f33b52031fd1be82031b7f03db2031b7f30b2c52031deb7b2c5,0xbb2031b754f752031b7564bb2031deb2bb2031de54c42031deb764f75b52031def8f4bb2031de64bb2031de4fd13c031b7564bbf00203154f00fd13c031b764f,0xfd230b4bbf002031b2bbf0020314bb203154fd38a2015642031b7f599bbc42031b754f75bbb4bb2031b7f59dbbb20315da4bbc4203154fd38bbbb4bb2fd38c,0xb1fd38dbb2b1]
def rd7_17:=mD WD WP 434 28 [0xbbfd38e203154bb2031dfb2f49bb2031b2f75b5bb20315fd38f4fd390bb203154bb2031f59b2fd11df4a031564fd11d20f2892f4ab42f4a0315fd24ab22f4a03,0x1f605db2f4a03156f274b62f4a3156bf4b0b62f4a31564b620315fd1bb4fd16e20f281564fc2b5b6cbfc22038b6fc223156bf4b0b6fc2231564fd13f20f28820,0xf281f60820f28156f274f4920f281564b6cb20f288b62f28156bf4b0b62f281564b6203f6e8fd13f72018b67201f608b52031f60c9b2f4920315f274b0b62b1b,0x6720156b2b62031f5064fa4b62031b2b020315f274720156b220315f27f084c420315f2742031f506b22031f5064fa420316f274b6203df564f4920fd39118f4,0x9203df8f4972018b6f2c2039b6f5bb1b6f81b4b67cb208b6f2c2038b6f2c2318b6fd11b2038b672c1018b0b62315bf4b6720156b2f04b6203164b672156bf4c4,0xb62315b2b6231f176b2f04b62318]
def rd7_18:=mD WD WP 385 82 [0xb6203f20564b0b672018b0b62f7638b0b6f5229b0b62d08b0b6231df8b0b6238b0b623f208b0b67218b0b62315da4b6f3c201564b67ceb1b67d6b1c4b672b1f6,0x4b6038b6f1d2b1b6f13209f61b6203154b6fd13b031564b6f0b209b6fa6039b6fd174b4b62031f03b2b62031f30b2f81f5b0315b2f5bc1b4b0f5bb47f5b09c4f,0x5b03b1b0f81b47f8109fd3922b4f26cb203b1cb2031f24b272c101f6eb2fd1312c101b2f2b2c103154b02031f6e5647209fd131b5203cf1f6eb2ca20392031fd,0x393f6e54203156fd3944f2b2031f6e564f2b2031f6e54f2b2031564f2b203154fd395c1031564b020315fd0dc4720156b22031fbc564f2620315bf4f26720156,0x4f26c520315472c10156bf42c1031df564b072c101b272ceb17b47d6b472c10fd24b972b172fd39609]
def rd7_19:=mD WD WP 405 111 [0x72c10f3f156472f40c108f9572c101db72c10cf8ca72c10872c10156f084f0b2c101564fa6c10392fd397b420fd39897fd24c20156bf47fc3b4fc32031f1764f,0x4fc32031b2b020d015bf4b02031df8b0203f201b22031f24b2b072018b0203fd175154b0f042031472ce0156bf47b47d62b47d6b172f3fb172f400b172f4097,0x20156fd3994720fd1c1156bf4720fd1c11564c0720156bf4f34b5f347201564c472015bf47201f1756b27201f17b2f0472018f04720164f6403156bf4f2f2b4f,0xd2352031564c4203cf1bf4031fd23656b2fd39a0319203fd1751f176420fd171156bf4f342031f1764f04f342031b2f3420fd17115b2b5c42031f17bf4f26b5b,0x2031fd0fe564f32f76031b2f3220d09f32203f209f32b072082f760d082f7603f209b072f7608b02031fd237b2f9820d01b2f98203f209]
def rd7_20:=mD WD WP 389 107 [0xf98b07201564f5220d08f52203f209b02031fd12db2b07f52201b2b020d01dfb2b5f4920d018f26b520d01f248b020fd1ac18b0f3e209b020d015fd39b4b0c52,0xd0154b020d015da4b0fd39c031564b0fd39db4b02031fd39eb2f262031df5b22031dff24b2b07201dfb2b0f58b4b0f58201b2b0c52031df54b0c5203b2b0203,0xf391df64b0203f391dbb0fd1322031dfb2b0bb2031df54b02031df5da47201df564f58b5203f39b1203f391dfdb203f391b2fd1322031df8f49203f205b2f49b,0x72018f26203f208203f201f24b2b0031fd1c2b2b0fd39f0318b02031fbc8f26b07201b2b07201f24b2b02031f24da47201f2456420315fd3a0b2c52031f2454,0xb07f16201564b0b47b5b5fd24db07b5fd24db4b072ceb1b07b1b07d62b1b07d69b0720f3f9b0729b072f4009b072f408f48b0720154]
def rd7_21:=mD WD WP 390 113 [0xb0c07201564b0c5720154b072015da4203fd3a11564fd3a22039b0f64b4b0f2f2b1b020315fd24e4b0203cf1da4b020315fd24f4b02031f034b0203fd2501547,0xd6ce015647fd13a2b17f54b4fd2517201b2f0a720158f0a7201547ce0f3f15647cef40097fd13aceb17f54b47f38b47f38ce01b2fd2517b47fd3a3ce0154f0a7,0xce01564f0a7ce0154720fd3a41564720f4f97f722097fd12cb4720156f7a47d60f3f15647d6f40097d60f4f97f72d6097fd12cb47d60156f7a420f3ffd16b156,0x4720fa8f3f9720fa8f3f1dbfd1c47209fd1c47208720fd23ef3f154f23720f3f1564f23720f3f154f237201564f237201547fd3a5015647fd1c52f40b47fd1c5,0x2972f400156fd13d472b17fd3a6201564fd3a77201547fd3a801564720fd3a9b17fd3aa09720fd3abb17201f7bb2f6470158f2f72b47f1db4]
def rd7_22:=mD WD WP 227 15 [0xf617201547fd13b01564720fadb1fd14072097fa6b17fd174b4720f97b172f33097201f03b27201f3087fd1c920158031fd1cafd1568f2f031fd1ca8f64031fd,0x1568f64f2f0318f2f2fd23fb4f2f20fd2408203156fd3ac4fd149203164f61203cf14fbf203154203156fd3ad42fd1b9031564f0b20156fd2524fd139f0b2015,0x64f0b20156fc44f49f0b201564fd140b5f0b2fd3aeb1f0bfd3af2b1f0b20fd3b09f0b2fd3b109fd3b22039c420f9731542f330fd3b331564fd3b42f33092031f,0xd3b5b220fd3b618]
def rd7:=((((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))++((rd7_5++(rd7_6++rd7_7))++(rd7_8++(rd7_9++rd7_10))))++(((rd7_11++(rd7_12++rd7_13))++(rd7_14++(rd7_15++rd7_16)))++((rd7_17++(rd7_18++rd7_19))++(rd7_20++(rd7_21++rd7_22)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 392 31 [0x2031f43564f7f20318f88b5203156f9f4cc0b931564cc031a8cc2c30318cc2031b7b2b6cc2031b2cbb5cc203156bf4b0cc20315647cc208cc203156f084c5cc2,0x31564b30b99d5b5f25b52c3b5b62b42c1b42b93156bf4b020b931564b02b120fd14cb1be20b1f5eb5720b9920b93cf920b9315c9dbca20b9315dbc0b520b931,0x56f084c520b93156420b93156da4c420b9315642031f56b220fd3b7318203156fd0d94d3031a564d303156f624d32c3031564b6d32b1b0b57d3208d3203156f0,0x84c5d320315642031f0db22fd2420318203156fa14b3bd031564bd2c3b4bd2031b7b2b6bd2031b2cbb5bd2c1b1bd20315d4dbbd203156bf4bd2b1b0bd2031564,0xb0bd297bd209bd203cf9bd20315c9db]
def rd8_1:=mD WD WP 382 125 [0xcabd2031564c0b5bd203156f084c5bd2031564bd203156da4c4bd203156420faf9fd13e20b1fd3b8b5203156fd3b94f09031a564f092031b78b6f092031b2f09,0x203156bf4b0f0920315647f09208b3031a8b3039d5031b1f25b52c3b52031ab7b2b62031ab2cbb52f01031b2ba2b42c1031a82031a5d4db2031a56bf4b02031a,0x5647209f1c2018203cf1a92031a5c9dbca2031a5dbc0b52031a56f084c52031a564f0f2031dbb8203158b82031542031a56da4c42031a564c3b4031ab78b6031,0xa8cbb5f01b5bab5c1b5031a5d4b2031a56bf4b0031a56470b1f1cb503cfb4031a5c9b2ca031a5b2c0b5031a56f084c5031a564031bc9031bcab2f0f031a58]
def rd8_2:=mD WD WP 423 75 [0xf0f031a64031fa7a54b8031a564b8031a54031a56da4c4031a56420d23182cd0b12031f4e8203156f2a4b30315f0c64b303156f624b32c3031564b32031b7b2b,0x3b62031b2b3cbb4b3203156bf4b0b32031564b37208b3203156f084c5b32031564b30d29b3cd0b1b30f909b30315fd3ba8b3031f4e5b2b303156f2a4b3c30315,0x64b3031b78b3b60318b3cbb4b3c1b4b30315d4b2b303156bf4b0b3031564b3709b303cfb1b30315c9b2cab30315b2b3c0b4b303156f084c5b3031564b303156d,0xa4c4b303156420fd122b1fd12320b1203156fd3bb4f1f2031b7564b6f1f2031b2f1f2c1b1f1f203156bf4b0f1f20315647f1f208c4f1f2039f15b42031f4b8fd,0x17e20318203156f844d52c3031564d52031b7b2b6d52031b2cbb5d5203156bf4b0d52031564]
def rd8_3:=mD WD WP 368 20 [0x7d5201564d5203cf1b2cad52038d5203156f084c5d520315642031b75f0cdbb620318f3520315db72015f0cb2203fd1de15b2f4420392c303156f6242031b78b,0x620318cbb52fd246031564fd2472b4720156f624203fd3bc1564fd2482039fc12031b220fd13731582f4c0b12031f7c8203fd3bd182031f938f252c30318f252,0x31b7b2f25b62031b2f25cbb4f257208f25c52031542c30f6931564b5b5f552c30b4f55b4f55b4b62c3b5b62c39cb2c30382fd3be0318fd3bf2b4203156fd173,0x42c3031b75642c30382c33192c3c103182c303156bf4b02c303156472c308c42c3039f792031b7b2f11b5b6b5b62038cb23192c10b4231b756bf4b02031b7564,0xb02b1720b1d8b5d82018]
def rd8_4:=mD WD WP 389 52 [0x203cf1b75642031b75c9dbca2031b75dbc0b52031b756f084c52031b75642031de82031deb7dbf002031b75b2f002031b7dbf002031b22031f8fb754203156fc,0x44bb2031b7564bb2031b754bb2031564bb2031542031b756da4c42031b7564fd11db62031b2b62f4ab1fd16eb62b1b6fc2b4b620f288fd13fb62039fd13fb4b6,0x20315fd24ab2b62031f605dbb5b6203156f274b5f49b62031564f49b4b6cbb5b6cb203b2b6cb2318b62c10b1b620315d4dbb6203156bf4b62b1b0b62031564b0,0xb629b67209b6203cf9b620315c9dbcab620315dbb6c0b4b6203156f084c5b62031564b6203156da4c4b62031564cb2f5bb1cbb4b5cbf812b5cbf81b1b5203156,0xfd3c04cb2c1031564b0cb2b17cb208c4cb20392c1031f6eb22b4]
def rd8_5:=mD WD WP 389 50 [0xfd11b2c1031564fd11b2b1203156fd0dc4f2620315642c103156bf4b02c103156472c1082c103cf1b2ca2c10382c103156f084c52c103156472015d4db203fd1,0x7c15b2f182039fd24c203156bf4fc3b5b020315db720156b2203cfb1c02039203fd1759203fd1751564f34203156bf4f342031564c420315bf42031f1756b220,0x31f17b2f0420318f04203164f32b0203158b02f76b1f98b02b1b0f52b4b020d08fd3c1b02039b02031dfb2b5f49b020318b0203f208b5f26b02039b02031f24b,0x2b5b072018b0203cf9b0c02038b0c5203154b020315da472ce015647b4fd3c272b47d6b47d6b1720f3fb1fd1c7720972f40b172015fd17db2f9572015b2720fd,0x16b9720156fd3c34f487201564720cf972015c9b2ca72015b2]
def rd8_6:=mD WD WP 331 102 [0xc07201564720156f084c57201564720156da4c4720156403cf1fd1ca8f6403cf18f64039203cf1fd1569f2f203cf1b2f2f2038c0203cf1b2203156fd24e4203c,0xf1c964203cf16da4c4203cf164f1d20315b2f13209f61203154fd13b03156420fadb4cac02031b22fd15e0315b2c020f9e9203156fd24f4fd1402031564c0203,0x156f084203156f08fd2524fd139203156f0842fd1c8031564203156f08fc44f49203156f084fd2452031564f0b20156f084f0b2015642031fd3c49fd14020315,0x6f084fa6031564fd174b520f97b42f330b12031f03b22031f30582031f30b2c5c4203154fd1c92031564203fd2509fd3c52039]
def rd8:=((rd8_0++(rd8_1++rd8_2))++((rd8_3++rd8_4)++(rd8_5++rd8_6)))
def rx8:=t16 rd8
def rd9:=mD WD WP 163 86 [0xcc203156420b9b1d320b1bdb5f09b52031a8b5b320319b3b4f1f2b5d5b520315f0cb2203156f624f2520315642c3b42031b78b620318cbb52c1b420315d4b220,0x3156bf4b020315647209203cfb120315c9b2ca20315b2c0b5203156f084c52031564203156da4c42031564]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [33756516]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zE 1 2 rB s16B s16L (zS 0 rB s0B s0L (zS 1 rB s17B s17L (zS 0 rB s23B s23L (zS 48 rB s4B s4L (zS 1 rB s27B s27L (zS 8 rB s4B s4L (zS 4 rB s6B s6L (zS 20 rB s3B s3L (zS 3 rB s4B s4L (zS 0 rB s35B s35L (zE 0 2 rB s40B s40L (zS 48 rB s4B s4L (zS 16 rB s3B s3L (zE 2 4 rB s44B s44L (zS 9 rB s4B s4L (zS 2 rB s45B s45L (zS 16 rB s4B s4L (zS 0 rB s14B s14L (zS 32 rB s9B s9L (zE 0 1 rB s46B s46L (zE 0 4 rB s51B s51L (zS 0 rB s28B s28L (zE 3 5 rB s52B s52L (zE 1 4 rB s56B s56L (zS 1 rB s18B s18L (zS 16 rB s22B s22L (zS 16 rB s0B s0L (zS 0 rB s4B s4L (zS 18 rB s54B s54L (zS 0 rB s4B s4L (zS 20 rB s19B s19L (zE 1 3 rB s57B s57L (zE 3 4 rB s58B s58L (zS 0 rB s6B s6L (zS 32 rB s9B s9L (zE 0 3 rB s59B s59L (zN)))))))))))))))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 683 17179869183 30 34 17179869184 (oL [17179869185,4398046511360,0x4000000010000,0x400000001000000,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,0x40000000100000,268435456,68719476740,17592186045440,4503599627632640,67108864]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [2,4,8,32,64,128,256,512,131072,262144,2097152,4194304,16777216,33554432,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,562949953421312,0x4000000000000,0x8000000000000,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000] [1,16,1024,2048,4096,8192,16384,32768,65536,524288,1048576,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,68719476736,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,4503599627370496,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] rC1
 have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
 have l4:=lSF2 rd4 2 rx3 (dH rP 4 11 [0xf31e0f37f37]) c l3
 have n4:41=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 41 rx4 (dH rP 54 30 [0xfd000f31e0f370f37f37c4fd003e0f31f38e0f4ce08bcf38fd006fd006f3ae04fd008f3afd008fd003f3bbcbf3f3bf3bf40e0f8af31f40f8af40f6cf25f6cfb9,0xf4df41f3cf25fb9f4df3cfb9f6cfb9]) c l4 n4
 have l5_1:=lSF2 rd5_1 41 rx4 (dH rP 34 69 [0xf4df4e11f41f3cf4efd00df25f2542fd00f70f2547f6df6d61120f32c4c46f25441cb]) c l4 n4
 have l5_2:=lSF2 rd5_2 41 rx4 (dH rP 29 73 [0x2f6ef5bf6ef5bf33f33f1921fd015f4f1f4fc4fd016fd017227f6ff70f6ffd018f327b511]) c l4 n4
 have l5_3:=lSF2 rd5_3 41 rx4 (dH rP 52 114 [0xf25f5cf5c0fd01afd01af5cf254e1fd01bfd01b4b0b00fd01d0fd01e072f5d7f5dfd2c5fd018fd01ff3340b01f38f4c2bc1418442e0791918]) c l4 n4
 have l5_4:=lSF2 rd5_4 41 rx4 (dH rP 98 34 [0x852f38b5f4c1b582f3d7979f3d8f42f421e1b5b5f5e8f5e2b522f43bc2289f5e21e1727662f43bc8d3d38fd023bc8fd02456121f8b11f5f91618819f4212f8bf,0x5ff8c1e18f14f087f08b073e1773377b52]) c l4 n4
 have l5_5:=lSF2 rd5_5 41 rx4 (dH rP 21 48 [0x33b5e3fba2b5fd0271fd027fd2d11e1f4d41cb44f4efd028]) c l4 n4
 have l5:=(LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa l5_3 (LNa l5_4 l5_5)))
 have n5:363=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 363 rx5 (dH rP 304 11 [0xfd029bcf31031e2fd000116f311e30066b260011006b23e1006336116b2161e10e010100161e1001e3c4b21e0914b21e2b21e3c461e061261e261e0606010e01,0x13e31e10033106b20f37f37c400336fbb6f380e0fbbf4cf3af38f4cf3b0063360e16f3a6f3bc4f4076e0f40660e06064f38b5f8a7f8a96c4f3b9f409410f6cfd,0x2b0fd02cf6cf31fbbf4dfd02bf38f4d441e3fd0031441f37f4c1baf4d8fd02b1e0c491b21e14919b21e291b21e04141041f411f414f3cf3c70033f16f4e00fd,0x2ff6d0e0f4efbcf6ef6dfbc2f5b0e1f0df6ef44f5b18f338f331bcf4ef50bcf6df504e21f411f3cfbc14412f33f50401f4f1f4f313311b2b23b2b23e0f6ffd0,3436979408948]) c l5 n5
 have l6_1:=lSF2 rd6_1 363 rx5 (dH rP 298 91 [0x3f70fd03503fd0341e3f6ff701e5fd006fd0063e30011b2b23b2b23003e00f19f5cfd036f5d300300f5cfd2c54f5dfd2c54f6ff3dfd037f3dfd038f70f5cf42f,0xd037f5df42fd038441e6f4f44fd2c51f3df42fd008fd008fd039141133b0fd03401f5e1f5e318bc11b2b23b2b231e3fd03afd03a1e50e311b2e000b2f43f431e,0x2f5e1f434e11e1f3ef3e4f2a141241e04d7ba8d7f3388f33d7d7f71f3dd7f3ef3ebabaf3ef72babacbbaf26f72f711d7baf72f6c8fd03ffd02b2fd03f1fd03f1,0x4f4dcbba3e00f5ff8cfd040fba300300fd2d0bcfd2d1f8c303bff03bcbcfd2d0bfe2f03fd2d2b8fbd3bfbf3bfbf0fd2d4fbd3f8cfd2d1fbb0fd2d2fd2d4fd2d5,0xfd2d6fbaf38fbdfd2d5bff51bcbfb0fd2d2f51f03f8dfbdf8df51fbefbefd2d4bcf8dcbcbf16fd2dafd2dbbccbf50f3ef73fd2ddf8dfd2d5cbbababcbcf50cbf,0xd2daf3ecbfd2def3ef74f42cbcbf3ef52f3efd043f8ef16f73f19f52fd2ddf53fd2decbcbf2af75f74f45f73f52]) c l5 n5
 have l6_2:=lSF2 rd6_2 363 rx5 (dH rP 223 128 [0x3300b0e133f25b0b0f25f25f8eb8f45b0b011fbf711441e14fd2daf8ffd2e70fbfb8f0df8f77f08f0ffd2dbfd2e7149741141141f76fc01f734414e01f771fc1,0xfd2ec1f71fd2defd2ed411fd2ee41fd2effd0451f7414f5214f7202f08f0ff8ef7602b8f0dfc014f2afc24fc343033f0fb0b8fc3331f777fc1f53fd2ec2fc412,0x497124124f752fd2ef2fc2141414f452f762fc32fc070e01016841e10e08082479279c40b101fd047b11b112121e04e1110314792121e04e111446628bc04242]) c l5 n5
 have l6_3:=lSF2 rd6_3 363 rx5 (dH rP 152 41 [0x160f9060f90678d7d7f26606f90fc5f5f2f03bfbccb2cb2bef91f160fd2f6f16f16f190179117fc6f0f0f91f082f0d0b82f0f7fd2f6f087f0df0d0b8fc641fd0,0x48bc080f92f924cbfd049fd04a4f934430f0d0b8f9348d70b01bccb1f7830303e4fd00df903fd00db06f78f78d7f78fd04b2fc5f5ffba2bcbf32101cb21fd049,0xf7911f94303e4f25f913f25b0b8f9433417911f79]) c l5 n5
 have l6_4:=lSF2 rd6_4 363 rx5 (dH rP 225 88 [0x1e0f94f9321e641e421122b0bc0b028b1c342fd04df95b06b00b066f2b001100846f95288270800bcb14270fd2fe0f160b5f0dfd2fefd04fd0f0df0d0e070f0d,0x2bc0841e0c461e2001e78202f96bc2481e288112112242c32114422f60c51e14e02121682d7f97495620f97007028820b02f960420b0012cb21124e0f9514e12,0x1841e0c41e10460f2bfd0530fd05472870e0fc7fd054b177b10740f19c447747fd054fc773fd055b1b1202c4]) c l5 n5
 have l6_5:=lSF2 rd6_5 363 rx5 (dH rP 282 8 [0x2422bc202bebc1e321e04861e0331e12bebc61e0616be113e31e10263f962d797124cb2c3f60212e04e014d71f2c7d7f97429743e77e16e0567b16e1565f61fd,0x3038f0382b8bf32bf82bf2142482e00fd058b00e041241cb23fd058f25f25b0f253b82f460b1c342fd05afd306b142214e1fd30614114411241cb41417f2cd74,0x1413348331133483311fd034050500f4655b150f463e57e13321e048b21e0b201100b20e010113e31e13e5223322b03e120866840057115520848011226e2266,637624598]) c l5 n5
 have l6_6:=lSF2 rd6_6 363 rx5 (dH rP 256 39 [0x2e1bc216841e5fd3081e2c0116841e502120fc8f985fc8fd30bbc07f07c02f98f2bbc507fd05dfd05e2201e3fd05f1ef01481e1f99161171e021481e1c9161e1,0x100b580fd30811fd0620011616fd30b1e58011fd30c00161e3b51e0b51e422101ec8802f98c0bc011616c01e3011f2b211fd05e1e071fd063161e3001e10e01,0x10fd30d101e5f621e1b51f621e3fd30e6b010f2b1121e021e2c91e121e00fd30d11b0b70101e6210062fd30c0061e20e010e01012b5cffd0670b50fc90fd31,0x80fd311717cfcffd067cf0e0fd3120fd311026]) c l5 n5
 have l6_7:=lSF2 rd6_7 363 rx5 (dH rP 211 115 [0xc81802bcc8fd069416c8fd06a4121c81e1fd06b161e0c011c81e3b588fd31308fd313b522f96fd314f7a05fd314bc7722f7ac0bc11481e7221e46841e10e27fd,0x31622f7ac0bcfd31380e1671165206080112285770fd317282270bc4408c40fd06c6e0fd318660e0606c4fd3182b8d7fd31977f2676e0fd319660e0606088f03,0xbc12b8cb1fd31afcaf160f192121e02fd31cf600806071e00820fd31a62fcaf0ff0d601814fd069601814fd06afd31dfd31e4fd31df34fd31f]) c l5 n5
 have l6_8:=lSF2 rd6_8 363 rx5 (dH rP 216 47 [0xfd06efd3214fd31efd06efd31ffd322fd323fd324bc4fd323bc4fd324b8218fd325fd326007f2cb877dbdbc0fd0694bcc0fd06a4bc2121e02771e14e1115711f,0xd327fd3282e1fcbfcc1e14e11e182fd32bfd32cfd32dfd32e070fd32b676fd32dfd32c66fd32efd070fcdfd071fd330fd0724fcdfd071fd071006fd06b7fd073,0xfd06e06fd06efd0747fd0754fd0764fd077fd332fd3334fd33224fd3330fd334fd335fd3362fd3250f9afd3262fd338fd339f9afce006fd335fd338f9afd3340,0x6fd336fd339fce2cd4fd33b4f61fd33c66768db4fd069f34fd33d5db6e0846fd32711db6cdfd0694fd33ef346fd33fcdfd340fd0791166fd341fcffd079fd328,0xfd01afd01a576fd343fd0754b766fd344bd4404066068c0]) c l5 n5
 have l6_9:=lSF2 rd6_9 363 rx5 (dH rP 297 100 [0x2c0fd06a46bc66c06fd345c084116fcb6bd66c0fd346bdc0bd11fd07bfcc10114fd347fd348fd349226fd34afd07c4b766fd34bfd345c0c04fd34cfd06e06fd0,0x6eb7fd346c074020cfb51010b5fd34d1e3001e186820080fd07d4f9bf631f9c0f7b0fd07efd352840e3fd07ff9b00fd080fd08020fd353fd35484106fd06e66f,0xd081f63fd081fd081f7bfd3520c4f2c60061e2010e11010101008200800fd3557b51212c48212828128fd355c444f9bc4fd0824f6310f9cb150fd3560b00710e,0x551f7bfd3560fd0830fd352fd0842812fd35506fd353fd357fd3546b72b52b54b8b5e0f616b56e0b56e1b5fd00dfd00d6b566b56fd085d7fd086fd3597fd35a,0xfd0874b8d7fd35bf2c7fd0882d7f97fd08674fd35b7b87b87f2cb8b577cf6676600f1ef2672870f1ef7cfd35db75f26fd35d]) c l5 n5
 have l6_10:=lSF2 rd6_10 363 rx5 (dH rP 402 80 [0x800b7f1ef26fd35f006e0fd086660e060658f1ef7cfd35ffd360676fd361f7c6e2fd35966006e0fd35a66b0606e0c0fd36276c0806fd313262806fd35b106677,0x66f6167e06e0776776f320f267f2c7f2cb56e2565665677f61fd3636f61f61668f03282fd3642fd365f47b1f542b5b5d38f03fd364f038f03fd365f038f038f0,0x3f47f03f64cf1e30e110e0101fd365fd08b86bcf47fd08c8bc21fd08d24fd369fd36a8fd36422fd36bf9d0fd36dfd36e2b0fd36ffd37077fd371f34fc8fd314f,0xd372fd3738bcf34466fd08bfd369fd08bfd36bfd08bf3400f34fd36f57fd374f34f346c0c080f98f7a8bcbd4fd08cfd36afd08cf9d10e0fd371fd375f541fd08,0xe0fd08ffd090c4b5686062481ec54fd369fd091cb17fd0924124fd36ab8cb20fd31afd36d6f16f16fd0932b50b52e0fd094f642fcafd36eb5b522f25f2522fd0,0x942b522b0fd377b51fd36ffd3770f1602870f1e0fd370f7c0f19fd3710f19875885f1efd372bc0fd373bcf7cfd3740f190fd3756f19b5121e3f0621e24b1fd31,0xc242fd378fd3794422b1b151514e1c415c4c415c4fd378144115121122121214e12121fd37914411]) c l5 n5
 have l6_11:=lSF2 rd6_11 363 rx5 (dH rP 365 29 [0x1274fd37a2fd096c44c44f01c4c4f9bfd098fd327471545fd37bd0fd096fd3284e0fd04d144914c45119c4f01c4fd0994fd09a24c444f01b812fd36ab8cbfd09,0x9fcb42fd35b7f2cb8d7fd09a42fccf01b8fd09b588fd32bfd32d288fd32cfd32e808660e3700fd37d5510e220b07668017fd356722117fd37efd37d001b7b021,0x41181e0fcd1e1fd09cfd09dfd37f1fd3301e10e010160226226e0107fd380fd09e20fd37fb70fd09f8cc2481e0fd3321171e021481e0fd3331e180fd3358fd33,0x4fd3362882700f0df9a55f0d50e070f0dfd31afd3810e280e16022080e1f0ffd338d0fd37755fd0a15f0f50e1d0fd0a2f0ff0ffcafd3832277f0ffd33922f0f2,0x722b0f0f700f0dfce22f0d200f0d7857d00110f32fd381fd38326870fd38447f9e74fd384087fd0a3fd38627b17fd06bfd387f61fd386f1efd0a4fd387fd0a40,0xf7c7fd0a4fd33bf1efd37af1efd0a4f1ef1e00fd37efd380f1efd0a4f327fd388fd3892fd0a5f61f1e0f61f1efd33c8b78fd0a65fd38ad0fd3405fd0a768fd38,0xbb7dbfd38af1efd0a4fd38b0fd341]) c l5 n5
 have l6_12:=lSF2 rd6_12 363 rx5 (dH rP 276 2 [0xf7c6fd0a4fd33ef1efd37bf1ee0fd0a4fd37efd38000fd384fd0a4f7cfd361b7fd0a4d0fd0a5c0b7f1efcf85fd3438b7f1efd344606b566b56e07e36f9e6b711,0x846e0566b566b566b5600b760e22880c08070607e001007008fd38cf03c0fd38cfd08c8bc6fd38dc0fd38e6f19fd38ffd34566b7677667767e1667e0f26fd38d,0x7c0fd38fb7fd3466df1214811c91fd3471e1b01e00e01fd3481e1b71b700c0171fd0631fd3491e382fd34a78b7fd34bfd38ec022c07e02e0c0c0fd34cfd35772,0xb022c077c0288dfc02870f1e0942fd04d11cb12c32fd04df654110024217913e11e19112f160b5f0d0f44d0030311f6db5d09f44c4f5b9d09262bad722cbcb18,33]) c l5 n5
 have l6_13:=lSF2 rd6_13 363 rx5 (dH rP 310 36 [0x8d31881bcbc42c3114212121124e0f6514e121b00e21f660b011f66f41b00b010b19f3c70b00fd39510f9f0e0b0b0110e1f16f4e00b8f550e0f559fbc2fa0100,0xfd395f9f0e1f0df6efd0a9fa06c51121b01c71e2b0116f66c5fd39922fd39a1e0f661e0c511fd399fd39a61f3311911fa1f55f5061f41126fd3992197bffd39c,0x12fd39dfd39a112824fd39e2fd39ffd3a01246628286e1116161966fa16286442977626fd39d261b026b00b006fa2fd0ab41f7d2416f412c5fa2f7efa3f7e210,0xb02022f671279fd3a7f67f7d211c7b011c71e3f41f661421e2f661e3f7ef67fd3a8d71911fd3a9cb24281122812828fd3aafd3abfd3acfd3adfd3aefd3af1124,0x8297792fa3fd3a721199fd3a8fd3a92b00b0]) c l5 n5
 have l6_14:=lSF2 rd6_14 363 rx5 (dH rP 447 108 [0x4101e5f3c2828959fd3b096b169524281e1299299f160b5fd395f0d0f44d00b00b0f4efd3b1b5fbcfd3b1fd399f67fd3b25f6e0f9fd0f44fd3b211fd3b3f55fd,0x3b1b50e1b5b00e4b5e29f2d2fd3b428282fd3b396fd3a7611282429e0fd3b579795119d0fd3b5fa099d0f44c4d0fd3b262e0f60fd0ab41e0f604c86c7fa22fd0,0xad226266772288fd3b652fa4112e01e62112202507f2d2201e08181e121e021221e09c111751122112c11e0f481e321e5c451e621141f7d8815211c44e121e4c,0x71e0b51e6f7fb5f7f22fd3ba5cfb8fd3bac8c7c82fd0adf56b52f56fd0b05fa5f33d7fd3bd2fd399fa5fd3be2e3fa6fa7f682f56fa6fa7f68b512f5622fa82e0,0xfa8f672e0fa92e0f562f50cbf572fd3b12fd3c52f7f2e0b521881121e071912121e72122122141e7c41e121e022414181e061151121881121e3fd3bdf5711881,0x21e221221e4221e621e3fd3befd3c51141e321e022141e122fa6b50e31001e000198f0a8959f0a77211266299267769599fd3c8fa524]) c l5 n5
 have l6_15:=lSF2 rd6_15 363 rx5 (dH rP 633 63 [0x16f562b5b50e0b5b0b5b5b0b0b5b066b5e16fd3a8161fd3c8fd3bd219588662668682e162e31216f0e2f0e96f0e7676526622f58f801411fd0b31e227fd0b4fa,0x6276fa7cff58796f687f80b5cfb8f587f08f80fd3cd42fa82fa941e541e121e1fd3cdfd3a714fd3cefa1fd3a9fd3b32f57dd88d32e0112977962bcbcfd023dd2,0xfd0242e062e1b52002b0b5b5b0b02b0b02e2b5224fd39e11212411214e091fd39f14419154c41919512112124e0fd3a014e1212112126fd3aa12112126fd3ab1,0x2fd3d4fd3d51191914161fd3ac88191994194fd3d4188c44e09fd3d6fd3b611571941514161fd3ad881f2d1f2d1884e051121214161fd3ae881f32192422124f,0xd3d5188c444211221121fd3b412921fd3d721241f8114161fd3af88171fd3b0188449fd3d644fa41e18181e12121e0221441e0819c111751122112c111211f48,0x1e3212118181e428114171912121122988f2d966f2d2112e072952f14fd0b42e3722b0b02b062e0146188121c44e110fd0b6331e13113e0fd0b771214191fd0b,0x717fd0b81e02b2c54b2c5227b28082042d07717f821e3b21e222d07717f831e5b21e270f460b20e010101103303e11300331e10b07f08f087fd3ddf4600fd09c,0xb8b8f8303003e110773773e200337e13373fd3de70303030fd09c0b8f823003]) c l5 n5
 have l6_16:=lSF2 rd6_16 363 rx5 (dH rP 144 108 [0xf1901f5d0fd0b97fd0b74b2717fd3df1e2711b21e276b56b56565942fd05a41e12fd049112b2c54b2c52b2b21e0c411b2191e5c411b2191e2701170e0b20e010,0x1e04b291e1d01c41e09b21e221122131e3221e722fd0bafd0bb2b5b8cf030321fd0bc2120f03bc07fd0bdfd0482b5b5bfbe2bf0fd0be]) c l5 n5
 have l6_17:=lSF2 rd6_17 363 rx5 (dH rP 169 24 [0x2e15fd0bf97fd0c0f012e0fd0c12fd0c22b5c2b52fd0c422b5b522f25f2522fd0c42b5233bbb5bbc21ef30c41191991e3b51ecc441e1481e3361e632231e1fd0,0xc6530fd3e2202fd3e23500bb55bb50bb0b82fd3e2361bbfd3e211f1a31e067e16d5651e036b531e06b53e011331e26b56b51e3001e1331e13e32e1b03e12116b,0x5fd3e3fd3e3331184cfcfc49]) c l5 n5
 have l6_18:=lSF2 rd6_18 363 rx5 (dH rP 256 58 [0x4c41e5993010113003fd3e4f7fb53e7fd3e33e1b5e2fd3e422fd3e55fd3e5fd3ba14b517cf9b8c4cf994c41e561e02116f56b53e003e3fd00d3e16b5e12fd3be,0x66262e4fd0c96626fd0cafa66fa76f68b51263e4f84232c2323e02e3fa92e0fd3e42fd3c52e362dede2de2e1b521e1481ed2241e1c41e722fd0ca314c4131311,0x2862cfb5b5fd3ea1e72cfb5b5fd3eb1e5faa0e010101103303313001e13010113003b8fd3eb03e000b5e133b53fd3ecb5030fd34d0b8fd3ea300347b54c41e79,0x94e014fd3edfd3ee44fd3ed4fd3ee91b5b5fd3ef1e2b5fd0ce1e3fd0cf]) c l5 n5
 have l6_19:=lSF2 rd6_19 363 rx5 (dH rP 267 95 [0x99362c22b52b53e0b03e06b53e0b03b5e03b5b51b5b53fd3f03606b52b51fd3f14b51b5e1fd3f1b5f01bab5e366baf78b5e1954d71f8574d72974fd0d1fd3f3d,0x74d7fd3f4f8572fd0d174d7fd3f47f857911f7119921977121e121e06f586f80114c41e3f2c7f2cb50e0be2e1be3220226cf006e1cfcfc49fd2d0bf232b8b82b,0xf33b2fd3f5b2fbd12b21fd2d64f03bf32b8b8233f03b0fd0483b8fd0d217fd0d3f921241cb1fd3f59bf23b82bf202e2fd3f62e1cefd3f72b8c2cfcececf3bffd,0x3f8bfbfcfbfe0cfcfc2bfcfcfb5bfe1b5bf37fd3f7fd0d573323b8b82fd3f83e0b032e0322f5432b8b82bf3b52481e5]) c l5 n5
 have l6_20:=lSF2 rd6_20 363 rx5 (dH rP 245 68 [0x3e0b03e0223e0b032e03223b03e0223e0b032e03223e001cf1cf122f64320b82faa31b51b5faab5fd3f81e2c441e4c41e4c41e3b5011b50e0101e0228612fab9,0xfd0277fd0d7fd3fafd3fafac2e11fd3fcfd3fd1cffd0d9fd3fd12cffd0d9fd3fe72fd3fe12fd3fffd3fafd0d711481e941141ea91e0cf1c41e091e1fabfd400f,0xab11cf1e2fd0d9fd4011e1fab1b21e621e3fd400fd4011e32121221e14b5124cbfd08d2424fd0da14fd08d4241cb12cb21fd08d24fd404fd405154fd404cb412,0x4fd405cb2fd40314217911cb11f53b5fd40342127911fd406fd2de1e1fd406b52259]) c l5 n5
 have l6_21:=lSF2 rd6_21 363 rx5 (dH rP 264 101 [0x2e0b5fd3fc2e0b5b52e4b5f75f792e1fd3ff2e0b5b52e4b5f45f942e14c32fd05afd407244212c31212214e121fd407141d7972141241cb41417f85d74141121,0xe321e244fd4082d7fd409721771e144574411fd40afd40b112e1fd40cfd40d1e14e11e2274fd40e24419154c41991fd05a141fd3edfd40a471545fd410d0fd40,0xbfd0db4e091fd04d14e0c4195142412fd405cbfd40c42fd3f47f85d742fd40dfd0db2d09f44c4fc49d09121e121e4f77b179fc1fd4069fd2ec2fd412c5121f77,0x12d09f44c4fd4129d09b51b5fd4131e22112fd0cf1e1c491e0991fd0d911fd0d911ba1fd0cf1e3b51b5b51e52fd02821fd413]) c l5 n5
 have l6_22:=lSF2 rd6_22 363 rx5 (dH rP 43 59 [0x7cf9b8c4cf9fd4142e3b52e64162fd41534c41313113348331133113311]) c l5 n5
 have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10)))) (LNa (LNa (LNa l6_11 (LNa l6_12 l6_13)) (LNa l6_14 (LNa l6_15 l6_16))) (LNa (LNa l6_17 (LNa l6_18 l6_19)) (LNa l6_20 (LNa l6_21 l6_22)))))
 have n6:1420=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 1420 rx6 (dH rP 1527 108 [0x663b236464866f316161f376161c36b2660060fbb606363f38614182161181418112110e410f271175010211f3af3b01e160b26c52cc316f40c52c23230303,0x33663e06336e036303303e103300331e03e11331e031360fd0dd13182f310232bcd3203031e3b1b21e2a1412114f401c31421e09f8a1175112211f6cfb91e44,0x61e2a1e021e06161121e09f4d1175112211f41f3c1600b1002f2a2030360010e41f270e16161161e1fd0df1e1f4d0e0150e110f4e0e0fbb0e6f270ea1661c211,0x60e51fd0df1e0f8a0ef20610e0610101b101150113e01371e1b11e150010b7313f6d060010e4120e0610061121e1f2a1e120e01c90e110b703010e2438311834,0x381320e53503c960e0f3a0b8f4103030610e0610101c9011f3b01c913e01361e1c91e1f3c0010f4e313f6d003040e03e182380e53030f3a0e3330b8f6c033003,0x30e36fbc30c93e2b831310e033006f380c93010101f3b0c910e13631313603301c91e0fb90330033031003e11133040330e4633603006f6e036f5b0704020801,0x208060e366066f33660e06062121f5096c41441479b12112112992f5b9f339119b10063360030f4f00806f6f03036f7030e2f5c0e1660602806f5d660280e11,0x2006060860e2fd2c50e150e030e1330e030e13f4f00606303006f3d30030e1b4f4296c421219f7099f5d91e04149f3d924221219e1f5e797951100f5c0e6fd2c,0x50e8363636360e56fd0e1fd0e16fd0e1f5e0ef20434383c83b23e41c53363311c5f4300bc0e03b8fd0e23e0f71300bdf310e2f4f00bdf72b8f8b3003001e1c31,0xe01e04e111f371e0f6ef6f1e261b3f721e1f5fb2b2fd02bba114e1c3bac3b2b2af5bf70a11f43babaf8bba1ba1f5f040862cc110480fd0e444f8cbc62bd1e14,0x411b1441e471f331f5d121ba1e306200b101e0c314f402c31f43c5018810e0120811804800330033061e0336fba112fd0e5fba6bd01e4c41e061e27161612161,0xe13e413e013131313e113e01e108640686e0b201208228400803300330336b2b2b91ba1d7f28ba9b10602f7140034fd0e81fd0e81241c31cbf3d2f8b1e3afd0e,0x91e09191e042411c31241e0419fd2d21175112211fbdfd2d41b21e64411441e271f501f42121ba1e3b2b91c5ba1fd2d521b91fd0eab191e0fd2d621b91b19113,0x1131c4313e01313e513e01103040e0433882380e830c903060e136fd2d60e448003300b230033c8f51cef8d0e030b100f02fbe00b10500b10b1fd2da40b20e83,0xfd2db03d8f730030e130afd2dd3080e2fd2de0e1631c8f740c70e080e2b0c7f5200b00e3b8f8e0e0b00b0030fd0ed4033b00300b0e000bd0e0bc0e1fd2db00b,0xdf5300b8f75b000b000441f51114e01fbef73110024112114b14407100b0101c7f52f531e1f450e5422421120e140e1400b00b8fbfb000b0004e0b2f8db2b244,0xb2fd2dafd2ddb221214411f74b2f8ef75b2221b21f45297792b2fbf2c0244f8fb103b00b00e2b2300330e133dbfd2e7cef763c2c23e0]) c l6 n6
 have l7_1:=lSF2 rd7_1 1420 rx6 (dH rP 1541 14 [0x3b2fc03b2f77fc1b21b21fd2ecb213177b2b2ab2e300b20b20b204b20b23b23fd2edfd034fd0340e130fd2ee03f04fd2ef0303afc2300330e440e23f770e3b,0xbbfc30b000b8fc4b000b000fd0ef0e0b00b00300b0e00b0003fc10e2fd2ee00bdf90b8fc5b00b000b00b00e1fd0ef1e0300114413311fd2e711fd2ec1144fd2,0xef11bbfc3f901e1f911e1fd037fd037b2b21144fd0f0fd2f6af76ab9b2b244fc2a11fc4fc5b91b91f9177fc6f92fd038fd0380c20f020040e0b20e711fd0390f,0xd039fc60b100b2b2b1e10e13e1b2b23300b0b011b1f92304f930b1f7804f79b103b0fd0ef0e2b2300480033c0f94cef953bebe3003b2fd2fe3b2c0c0b21b21f9,0x6b21b2100b2e300b23b23b20f97b20b28b2440e1300300c0fd3010303b1fc7303030030e31e2f9411f961e0fd3014400114401101fd0f1f35f351e1fd3031e1b,0x2b21a1f95ab9b2b2afc7441144f29fd30411f29f29b91b91fd30322f29fd3054343803033d83b23e3c9300330011c9fd3058311303c813610083803003811808,0x4003300330331e0c83316b3fd30611380b0023203003b230bc0fd306b02032c5411c861fd3074af43f7412fd3073308b24038b2b2c5b23e00306682284008033,0x330b2b2308b002320300b10fd0f40bcfd0f5bcb00e0b11005b13014cd1bbbbfd308a4b15fd308f528f008fc8fd0f78800228f00f00f528fc3f00f35f35b3b3,0xfd0f7e0f98fd30bf35fd30cb3b3bdb3d7fd30dbafd30e88d7bad7f8efc4d7d7f291ba1bae1f98fd30bba2ba2ba2212f29fc9babacbba0e2f260e0b003f260e1b,0xf26fd30c00b8fc9b000b00b033bf833b0f7180e08082fd3108fd0f8303014fd0f941fd3100302d330f72bdbdb3b3fd312b2fd0f8a49f8bcbba2fd3126306bb3,0x30bc0bdfd31300fd3140e2f4f003b8f7a3e0fd31630bdfd317b8fd3183003003bff7a3bfe0bcbcfd319b0bfbfb0b033b0f03f03b0e033f03fd31abfbfb8fcab0,0xb8fd0fab0e0fd3190bcfd31cbc0bcfd31db00b00b0fd316bc0bc0fd31ebcfca06b000fd317bdfd31afd0fbfd31cfd31eb3b3f53bcbdbcfd31ffd0fbbcbc0fd32,0xf350bcbdbdf53bcf90bdbdf35fd0fbe0fd321fd322fd0fbf35f35fd323fd324f35fd325fcafd3181cb19cbbabacbfd326cbfd327bcbcf29fd328cbe0f75fc5c,0xbcbf29cbe0fd321fd32222f29fcbfccf29b063030e0b0e5b8b000b0b0fd32bb0b033f16b0e0f16fd323b8fcb0300b0e006003f190e2f19fd32400b8fccb00b00,0xb00b00024242e64e02e5c54ba4242e04547424242e157752ed11241411ba124e2171fd32c1fd32d121b21141b9141b2b211bafc8fd31f4411b9141412414214,0x2124141414141221211257752e14e011212121212212121212e177f08130f17114fd32e0fd32cce301f02411fcdb0fd32db8130d8114fd320fd330fd331fd332,0xd8b0130308083e1030b8fd33383823108043303030335330880300383123384310330331e131134e011241411ba124417191fd3331211441b2141b911f4541b2,0xb21fd30711baf98fd321fd3341fd3351f3e1fd33614e01f4544f6011ba1fd3071fd32e1fcd1fd3301f3e14b941f9afd03f1ba1fd0451fd3381f3e1fd33911f5f,0x414f601f91414b914b91fd3034fd308bafd0fdbaf3ebafd30bfd312fd322baf3efcefd33bf3e02fd039bb0141f021fd334f024102f0803f171fd335fd04341fd,0x33cfd33d02f2a03d81fd323fd33602f08300330f0414fd324fce0be011402f143030dafd30cfd33b110808010611814181121133131310031350108144021121,0x4412ba122112977944b9fd33e44f29fd33fb9fbf44babaf29fd340fd341f294343800303133003883e0b830033fcf33d8b0b8fd3400e030e080e0f040e230b8f,0xd3413030030300]) c l6 n6
 have l7_2:=lSF2 rd7_2 1420 rx6 (dH rP 1262 53 [0x44212144b2fd343b2b24b2b2fd344fd345b211fd30dfd326b2221b21f9a297792b2fd33e214b9411ba4e11b21124141e1b2b211ba21fd30efd3274e111b91171,0x91fd346124a244fd347fadfd2f62fd338f1f74a244fd348f2afd349fd101fd304fd3282fd3392fd33f4afc624fd34a42fd334974a244fd34bf922fd335fd1027,0x4a244fd34cfd34df9bfd305fcb2fd3362fd340a4fcc2fce2fd3419474a4944f01fc92fd33b080fd0e280e1c20e3822838420e6c2f020e4fd103fd34a0808b2b2,0x30308228400803300330b2e3faeb12121481313e0b2b2b1b23311b0b021129339233233b0b03b23beb1fae0303e0b2b2b1b200122121120330b2e3330b108083,0xf17b1e03e0030b0b08228084003300330b1fd34b80e08031b2b22121481313e0b2b2f93b23311b0b021129339233208b0330faf08083d8f8ff79d83e0030b0b0,0x8228084003300330fd106fd34c0303e0f0fb1b1f0f3300b1b1bbb0bbb0fd32bf0822f082f0ffd33c2b133f0ff0f023f0f3fcf0b1fd34db1e10e0303f0d0e6b82,0x2f0d2f0dfd33d20e5fd107f9bb230b7162814c31e081418112110e517001f63010fd108101e0f9cf7b66840b2e20e010e310e1fd1080e1b20c526413c520b2fd,0x10911fd352313df02b3bc3d32031e3b11b21e1a14121141b2b211ba241ba11917121fd3541e441b21e1a1e021e1b2b211ba211ba11917121fd3551b200b10021,0xf2a23010e23834113083438132030e43b200b100f631b8fd3553003040e03e182380e23050e130f630e13b8fd35430e0600820afd356bdbda00280e1fd357012,0xbd0bd08bd0e6fd3589b8c49fd3592121cbcbfd35691e0414ba924299fd35a21219e079711030033b830030b10e030e2fd3570e13b8fd35a030e1b26ccc23c0,0xfd10a434bc031e14411b1441e471fb01fd35612c31e19fd10c1e2fd35bfd35c0fd35d200b10fd35720330200330e14004f9c0e020e2330b8fd35b03400330e3b,0xca3023e14b834310e03304e0010401f7b0c910e14634313603304c9141fd35c03400330b294c41144b29229e0c31199fd10c9911b2c53063b22bac31c50fd10,0xefd35efd3060df02fd3522400fd35e4fd10f1fd10ff291c3cb1e3a1ba1e14241124ba1e14917121fd36111b21e0b2b21e44411441e271fb11fd35812c31e19fd,0x10c1e2fd362fd3631fd36421b91fd047b19fd359211fd36521b91b19fd35a21b2401e4c4331b21e233b0133231131e0b0330b0040e0384382280ea3fd35d0e4b,0x8fd365faf04c31e04e2f4710102f54f641141b11411244017001b0041c8f472631cefd369c528343833c8f473e0633cefd36a3883e283340331e03e113311413,0x62116241c8c80382310b1fd36b41cd001070b15036067c210330]) c l6 n6
 have l7_3:=lSF2 rd7_3 1420 rx6 (dH rP 1215 10 [0xc760302f9d62be10330fd111fd36d8f00f00f5488c7f548fd112fd36efd112fd36f88bebe0e1f59fd370fd371fd372bdf9d41fd11440102bdbd0302f9dd3203b,0xdfd373fd374fd11522f9df00bcbdbdf64bcbcbdf64bcfd115fd375fd115fd376fd115f59bcbcf59fd377f5900fd3780fd379f59114e2b2141b914141e024fd36,0x91a112fd36efd37544917121fd37a1e14e1b2141b914141e024fd36a1fd36b112fd36ffd37644fd37b17121fd37c141f020fd039231041c2f170f0823041befd,0x37dfd37ed80fd377f2a230f0241f020cefd37b310410f177f0873133110808030311318343813213130303e0410fd37ffd380d8d8b0fd378b8fd37c31038830e,0x33082380480033533003e1d8b013e0b8fd37a3133f040fd379f082030330010beda0fd370f142030388323e1223323c30e140e4b00e1b8fd381b0042420b021,0x210e4440fd38224fd38303030330403003303883003b8fd0d23e0fd38400830e0bc3bd3bcbdb0fd3823e000b8f9e3223e0b9fd38644f28fd3872121c3c3b9fd3,0x81441414f28f9ea212f28fd3882121f28fd3899797443883e0b830e0330fd38a8334433d8b00030b8fd38833130e0880300381121184330135310e0144810b21,0xe53130e03be00be0e24430da0e0b8fd389303203230e0364040f472b2fd38bc81660b00b10f000e08f54f000e1b8fd38c0e0b00b0fd38d0e2fd1164b3b00b0b0,0xe3b0e000bd0e0bc00f64bd0b000b8fd38eb000b0004e0b2b2bab2442121441142141f60297792fd381b22fd38bb2fd38cfd38ec04fd38f24b10b00b04a41fd3,0x6924f60fd38b1fd117fd382bcbcfd39003032121664866112112677fd1182fd3836216166b26fd3903e463e073131373e3136b2336b23e663e023131323e3136,0xb263366b2072fbabc0314c3812880704541594a9303e10e136f9d3006b06f6936be3e2f659baf69fd119fd3933300303e260037363fd36d37033003036b13e1f,0x656fd393f66d7d7fd39588babafd36ed72299d7fd38c11f28f9ff55fa0cbf690e2330fd370300f260b8f9f30030330fd37130e160e06f5536be30e0303e20036,0xfd37230e16b0006fa033f650102fd38428008fd04bb2fd04b42144af9e2cbf6900bc03e0030fd313fd373330fd39a0b8fa1300300332bfe033bfbcbcfd39c3bf,0xbf3e0b0fd3743bf33bff03b0b8fd39d3bebe3e01fd39c20bc0bcfd39e303032fd39f0bc0bcfd39d033fd3a0fd39d2cb2121cbfa11f69d7fa2cbcbfd3a2bcbcf2,0x8f7dcbcbfd375cb2cbcb2cbfd38ef28f7efa3f283e120e03303e7b830033f673e0b0fd3773f16b0b8f7e00303e003030fd37930300f190b8fa33030030300441,0x4b941fd11a144fd11b1fd11c1e044112fd04b121e044917121fd3a71b21e0f66fa221214e1b2b211211297792fd386b22bab24b2fd395fd3a214c3ce4fd3a824,321292063005]) c l6 n6
 have l7_4:=lSF2 rd7_4 1420 rx6 (dH rP 1968 92 [0x4fd3a9244afd049fd3aafd11efd3872f7d4fd3ab42794a4fd3ac244a7fd11f4fd3ad244afd3aefd3affd3882f7e4749fa34f0194fd3892f9fc20f020e0c20e6c,0x200cefd3ab828224380e680833b2b203308328400803300330b2b23b2b23e2003e0613e06b26b23123483b23e01323e713b2b23e8b2003231313203300303b2e,0x13b2b23038830e0330823804800330033033f17b13e1b1fd3ac3123483b23e01323e713b2b233038830e0330823804800330033033d8fd38f3e1fd120fd3ad3e,0xf0f00323f083fd37d323e103300303f0fb13e3f67b1fd3ae3e20e0323b83fd37e320e230fd38a0e2300f0d0e0cefd3af002e166228228411868860770022022,0x620066260e12e1b02260e02023002e00020e7823831320e13020e030223003002e2141221e0414221122b22e31b21497792e20e330e122838223310e535030e3,0x8322338481340e130202230030082288114b288b2077002202e1b2b22e1b2200b252b200230e120e02232230e03030e43223e0230e0230300202230030041212,0xe31441e0411297792e1112e31e30401e021e021221141b1141121e00011750100112f0600880048081180130033003301e322113b031e0f0636131e433b51e30,0x1041e424112114b111071002101e121221e1d41e144121e5d4b21220e5822883140e520220e5822841380e5202e000200616166c366006fd3b28228628644262,0x28682077006fd3b306fd3b4660060fd122606e0fd3b5fd3b60082282c8448622c888fa42207700fd3b8f7f06116c8c8c7c800fd3baf56afa5c8c800c8e106b10,0xf02fd3bd05e00280b15040420e110e2800220e5500f0200d8fd3be0fa606f7f022a20280e110e1820e1d800d80e1820e3fa70e150062662c5221182282c80b02,0x220c8c7c52e1c852c81e061e101804141161e0216f68118141811fa80108081e30011b0b1010011b0fa900414018161e42811fd1231184018810e0b0100b01,0x1e1c71f57fd3c51e1fd3c61e1c82662622118228260b02002206e0266260262062c56c36c5e04e2224260e06207700b0b006116c5e0fd3c7fd3c802c720cc2c,0xce0c7cccc44ccfd3bdfd3becc4e02242cc0e0c7207700b0b00c71c71ccfd3c96fd3ba26060fd3ca6f57c7f006f58b8221210b00b0f804b04050fd3cdf7f02421,0x12b044fd3cefd3b2f562d3fa62f68fd3c5bdbdb8fb2b820b00b00b04e01fd3b41fa5171512124e011b12112fd3c711fd3c92121212119fd12411751122112fb3,0x14e01a1a1221919191221211b1b121212121b9fd3c844f60b995592f58fb229b945b942b94b9b94299214a4c144121a1a4e01719121224241244144224242424,0x2211fd3c6297792e212121212e10e010e61421121e008141811f86010010ea120262f8782280e020b10e110e120e2b0b820b00e0b00e1b05705757547747150e,0x1b0700b10b101504b14e00e1477471170b0b004514150740017002020e0b0c7b0fd3d342240e840fd3b50e140020e2b0b00220240e1120e4b0ca202b0fd3d4b0,0xfd3d5422421c90e17700c9fd3b60c9c901c904c94e00e14224211207704c9141fb302400120e320e1880060e0668282060668680e56b1060e38b02fd1232b084,0xb088bd0e160e3200bcbc0600b8bdb000b00b00e1822821127db88fd3d65507700fd3d7f810dbdbbbdb00fd3d9fd3daaf82dbdbaa00f83fd3dddbe1fd054fd054,0xf04fd3de0fd3df06f810afd3e0af04d000280e1d001200b70f040870e440e3bb557cc440033cce0bbfd125cc44fd3decc11ccfd3e1ccccfd3e2bbfd055fd0556,0xfd3d9060fd3e3bb3fd126050fd3e4f810544fd3e550f07fd3dafd3df2bd3fd1261e14411b11e0fb01f821e3441fd3e0121fd3e11e47511d050f830040e010e01,0x1fd3e2101e10101b10e2151e00e41fd3dd1e1d011bb1e10011006e0c0822821122882077008406fd3e666006e1]) c l6 n6
 have l7_5:=lSF2 rd7_5 1420 rx6 (dH rP 1967 61 [0x822821122c088c02207700480c0c0fd0f1c0e0afd3e7c0c0ac000c0fd3e8c0e2fd3e906b100b1b1fd3eab1c0028070e1120100708200b10c00e52fd0f12cc2,0xccc0c0fd0f1dfccccfd3e94e10e111ccfd3ebccccdffd3ec1e2fd3e61fd3e71e471fd3ea4e111b11e0fd3eb1e42211424181fd3e81e47110e2221fd3ec1e1001,0x1200284282008408228200303300330ccc8ccc82e557752e111223e20083403c98332233823832033031332261e0814181e1616fd3ed1e1331e12fd3edfd3eef,0x68bcbcde2bcbcfd05dd52fd3ef01e52818141e081821e021221e09fd12711751122112fd3f01e2481121e1b116161e1fa81e1716121261161e05fd1181175112,0x2112fd3f11613151051f07110808113131716d511814181153310b7313fd3f202fd3ed6010be4016fd3ef4203033061fd3f3631c910c01fd3f461e0081401c98,0x11313121e08141811fd3f13310f20313fd3f5016713151350016161e5b11e161631361e1b11e151e0beb7313fd3f5108800880b01612b82f6232331166131c91,0x3fd3f60016161e5fa91e161631361e1fd05f1e1fd3f01e0f62f62313fd3f21b0110808b82c23230808053848334083e11331e03e11331e0c818181e1b21e13e0,0x1e0b2b21e08e1f57fd0bc2c2323be3023fd3f7bce1fd3c5f842c2323118481121881121e071912121e7fd3c611212203e2088033831533843103301e03e11331,0x103e40384830c933831fd1293384310330331e03e11e03c030220284820c9118228330330662231312283f00386b0080863e040806fd3f883822030330303033,0x533038483033832233843002033033bc3bd3bcbdb0fd3ed3e0b8fd3f93bebe3e0b9fd3fa2121e04414c321c344c3e04c5b9c5fd3c7fd3c844211297792fd3f8f,0xd3f9211bcbcbdb00808b33e00804b8fd3fb3b883438232df32030330303e02121b9fd3fc11441ba424ba144211297792fd3fbba2ba44bab9fd3c9fd3e1b9b9fd,0x3eb1120b160704ccfd3e26fd3fd0307cc4fd12a42e00024cc4fd3fe30304cc6fd3ffbbfd400230fd3ec0be06cc42030cd040e0384382280e4cd040e3cdcd0e26,0xfd12bfd401bb00bb00c414149944fd401959fd4025928289c4951818597721126629926776959901100bbb1b150330033030e1400c9030cd003020801020030,0xe0fd12cfd40230036e0508640787740806e0582822030600363003303e57708083030e0778382233133b8d7d7f581414bad7fd12dd12fd403fd4044ba4fb0522,0x882e0828e02218182e162e11212c696fd12776765263e300338343483f00386b003c9808363006fd4038382233103f203033fd40586f00686f8008640686be6b,0xe40608806e0fd40482822030600363506003630bebe0be5f26f260f263b8c603be357675563656356fd406556e27760705b17e0b16b163636e1566b176765006,0xb7363fd40508c02d36fd40711fd408bd8fd409133bc2303fd407f03f03fd40983f033fd40af03f03b0f033b82c2323fd408bdfd40ad386bd2bc0d3203f8cbcb,0xcbdd3fd3ce08bd40fd4088fd3e5bdbddffd3eefd3f708bc0bd0466d3fd40b8d34282fd40c2d3d32030dffd0580330bd003630fd40edf121441fd3f944fd40bb8,0xcbcbfb2cbcbfd130d12fd40f2fd4108482e018812e0112977962e0bcbc2e1bcbc2e262e1b521e03fd0580fd411f16f16b0f163b82fd1313e0448330384830c90,0x832fd1293384313203303e3233033bc3bd3bcfd024b0fd3ef3fd024fd40f3fd40e0f19f190f193b8b503034e211b11fd4121fd4134411a1e17151212fd3fa11,0xfd3fc1e09fd13211751122112fd4141711714541575757117757514541571714e07171141414515414147117f01d1d1f01717121121242421fd3f9babafd4152,0x11297794422442121b9fd35b2212241422fd403fd40f2212127fd4162211214b9412fd417fd418fd419fd41a2112fd41b77fd41c14b941fd41421214e0212114,0xb91fd35c414b91fb3414142112fd40277f2c21211441944f01c49952fd416]) c l6 n6
 have l7_6:=lSF2 rd7_6 1420 rx6 (dH rP 2112 65 [0x88028388b103fd3fdce20303200c03007f020e1400c9020e163007028022030010e01e141181121e1b11b21b21e1b11e17151212313bb1e09fd133313511223,0x13fd41d13e3c930e1331108083e111318343813fd41d1030e0331b2b2131c910e1521b21b21e10101b11e1715313bb1e1b11e1511001e00fd1343135033003e1,0x384830c93e18238003e12213e022031007307070e3703001fd13500840300b20101e00e0101e1481121e1b11b21b21e1f861e17151212313fd3fe1e09fd1363,0x1351122313fd41e13313e0003380e133110328083e2118343813fd41e0e03030808f8708803fd3ffce2c2323b1f0fb1f0f2e10202b12e057752e13f0f3bb2fd4,0x112e0f0fb12e25200f0f5f4630e12023f0f3fd1370250f0d0f0d02020e22020e53f0d3fd4002e0f0dfd1072e20e35050e2f0d0fd1370083030833f2bfd3d3338,0x2380130033003448303e1cefd4153bebe3e1033030e1830e03070e0c90e233077300380030330e14043003033230030e6c90303020801020030f140f14fd4163,0x3e00384830c933832fd1293384310203303e3b833be33bc3bd3bcbdb0fd3f33b8fd4173e9083403286fd3d4338238313003306fd418330384830c933823831,0x2033fd420330f203e583f00386b0636fd4193e5c033be33083403c9833c0fd3d533823801320330fd138fd41ab21e0310e1b210101c90814012831361181418,0x11fd4210010fd422313fd4230030e040e0c9030302080102003033730030e030da0b8fd41b3003e3030e03377b0308083e3778343823fd424372300330e03848,0x30c93e1823831003e30330337e137733033730030e03030c00e533003fd139fd41c0380033030e01281121184110881071002101e121e0221e7084c8822822c8,0x2e0077002206112fd425c8c8c72e0c8fd13a2e3c8c85fd426757552e1c82fd4272ccc8c7fa42e3420257752eb57752efc0112626fd428662262626e126e026,0x1fd425626c81261c76c7fd429fd42a118558660f27505c8fd4260d0506116c8fd42955c855c877d0c82c0fd42b2e01182282e0c8fd42727276112c8fd42a22c,0x822c8c87121e341e1216fd42c1ed61e061616fd42d1e7814181e9616118414fd42e61e88811fd42ffd4301e2fd431fd4321e17f0a5050fd433226262e16262e0,0x6886626e220602e102fd4346626212fd42c6d32f07b72fd4352e1fd13b22fd42dfd4362262e0fd13b2fd13b2e1f682fd42c22bcbcfd437fd4382fd439fd43afd,0x43b202fd43c0b521e3fd05f11fd0e421e221221e24141e25fb011751122112fd43d1e628181421e221221e28181e25fd12711751122112fd43e1e6421e221221,0xea5fd43f11751122112fd44012121121e04121e0f99212121212112611657762e112fa8212121215fd44117512212fd44212e1fd42f45010fd44340501500fd4,0x441161e261fd430616fd4371e18141811fd4411e15101f2710fd4451fd446181401081e00f2e11fd447fd4480517151151f071161e2716fd4381e1814181151e,0x28181e0c0b711fd449fd44a1e021e0221121e2814181121e1210121021fd44b18081e00fd13d11f32b70fd42d6f3a10f2bfd4316fd43942402f20b721fd44c1f,0xd44d621fd44e1f3b11c01fd44f1161e261fd43221e28141811fd4421e281411c981e0f20f20117fd4501fd13e571500fd4511161e2616fd43a1e3fd13e1e1fd4,0x3f1e501e051510fd45211fd453fd45401151fd05d51f071161e2716fd43b1e3fd13f1e151e8fd05eb711fd455fd45617675177171177515155fd125fd05d7575,0x177171176116fd05e6b76151e051fd13f1e05171715b17171fd05eb71b7fd4501e021e22e01e4fd1401e121e42fd4571101e021f4810fd45211b7b7021e28141,0x81121e680801f071071521f482206fd43cf482fd453fd455211fd43c2112121161e221e4f481e1fd4401e8fd451fd45411b5fd45612e0082282110f3a8800770,0x1126fd4352e0f48212122b02121fd447fd44921fd44c12b5fd4592fd43562212212112fd45af3b11fd45bfd45cfd45db5b5fd45e122121126116fd4336b561f4,0x81e0fd43d1f481e0fd43e12121f06fa92121fd444fd4481b5fd44a112010b7fd434f142050fd459121141e471512121e121e0221e921e221221e1814181121e2,0x8081e20f0711750102112c1007001200840108010e31e20e110101005fd141701]) c l6 n6
 have l7_7:=lSF2 rd7_7 1420 rx6 (dH rP 1463 16 [0x72005e00280fd14150120e010080b10e450fd45f002fd142110fd46022fd46152fd4622e0022fd142282822b0110121fd463fd4642fd46508f6382fd4660fd4,0x67fd468707fd46951e02811211841108810710121ebfd46a2fd4282e06e01126e126626082fd14344c312161fd46b14481e38481e261fd46b1fd46cfd46d1e7c,0x8fd1444cc42116fd46b1c7fd46efd46f1c81e28181161e0fd46b1fd470fd4711e4fd472fd4731e2fd474fd47502105f0a50122626fd476fd14552fd146628800,0x2e1fd1462e1f5722fd477fd4782fd479fd47afd4712fd47bfd47cfd47d2fd476122021122d3fd4622fd42cfd4762e102e1fd1472fd47e22fd46dfd47ffd47622,0xfd147fd42c2bcbc0fd4602022fd1472e1fd3c522fd480fd4812fd482b5211c1121e0441171512121e3d41121e02211d41e3848112121e0881171512121e521e0,0x2211fd3c61e1540f0710400510fd472515811fd1481184110f27100184811fd1080fd463101e161e0fd46e1fd473fd477fd4801e351e15715117811511841e08,0x811fd4641c01e161e0fd478fd4811e628112118411021008810f32101e121221e521e00c0f631fd46dfd471244f9c1fd46512fd474fd479fd48221c0fd4851fd,0x486fd4872112811fd12911841e184811f7b171fd45f1e161e0fd46f1fd4751e50b7012f1450fd4660fd47b46088228226002e00770022021616e12e06fd1492e,0x3665fd488767562e162fd4892118668650fd48a6066fd4880d06061616e05665677662c0fd48b2e01182282e06fd4892727216166226226672c8fd1434c306cc,0x114e3c36446ccfd48c66fd48d6fd46b6fd48e7dbfd48ffd48c60cd0db020801020cd0e3cdfd48c60fd14afd490cdcdfd14a0e1fd4910cd0cd0e0704020801020,0x8060e2fd4920e0266066fd493660e06066fd46c68f0086e042806fd494668282b0621206e2860f24fd49506fd49670765bd60c0fd1434fd497bcfd48d66bdc0f,0x2b8fd4982e0fd14c842102fd499d3077066fd42dfd46dbdbcbdbcfd48d66fd14cfd49abdbdfd14cf24b0b0f24fd49bbde1fd49cf240470604fd48fcdbd480fd1,0x4344fd497bc62bd2121e044fd49db9fd14d442112fd48eb9fd49077fd4932fd494fd49a211b94b94fd48efd3c7b9fd3c8b9e106b10076fd49ef02fd49ff27106,0x1fd14e4fd4a0f24fd4a126206f27fd14ffd4917f17fd1500707fd15141210214fd4a226206fd4a3fd4a4fd4a5fd4a62fd49bd80fd49c0770f04060b7fd4950da,0x602c31814fd144ccccfd4a7fd4a86704fd4a9fd4aafd1524fd4abdffd4ac706fd48c4fd4adfd4aebc6604fd4affd4b0fd4b14fd48dfd42efd470bcbc660824fd,0x153fd4b2bdbdfd153df8fd1534282fd4b32b0b0dffd4b42120bde1d38bd0fd4b5df07076e182282102660675760f076bd6fd471886e0fd4b666b06e2dffd4b7d,0xb06fd48c4fd4b8fd4b9c0fd1444fd48d4bc26fd4bafd4bb2121e044fd4bcfd077fd077442112fd48eb9f2c77fb02fd4b2fd4b6211fd48e4b94fd3c9b9b9fd4bd,0xfd4beb9e2fd4bffd4c00fd4c160706fd4c2fd4c3fd4c4fd4c5610f07fd1544fd4c6fd125fd1254fd4c7dffd4c82fd152206fd152fd1257fd155fd156fd4c9fd4,0xca0707fd12a4cc4fd4cbfd4cc21024fd4cdfd4cefd4cf4cc2fd4d0206fd4d1fd4d2fd4d3fd4d4fd4b42fd4d5fd4d64400fd152557fd48c6fd4aa7675fd4adfd4,0x2ffd472fd48cfd4d7fd4d8fd4d9fd4b86fd06b6fd157fd4bd4fd1574fd075fd125ccfd4c4fd125fd4c9fd4cb44fd4dafd4dbf34fd4dcfd4ddf344e16646fd4a7,0xfd10860fd4296fd4def2765fd4df6fd4b06f344664fd4296fd430fd46efd4736fd4df6fd4e0fd4e1fd4e26f346fd4ba64fd157fd1574fd157fd4be4fd1574fd0,0x754fd1574f34fd4c4fd125fd4c9fd4e3f34fd4cefd4d5f34f34fd4e4fd4e5f342df2fd48d0fd48dc0c0fd4e6dfccfd4dbfd4e74e1f9c0602fd4b16df0fd431fd,0x474df6fd4bb6fd158fd4bf4fd1584dfdffd4cffd4d6dfdffd4e8fd4e9df6fd4eacafd4eb62fd4eb6fd4ec6fd4edfd4ee4fd158fd1584fd4d6fd4effd4f0dffd4,0xf1fd4f2fd4f3fd4f44e16646fd4a8f7b6c9fd42a6fd4ab6fd4ae4664fd42a6fd432fd46ffd4756fd4b96fd06e64fd158fd1584fd158fd4c04fd1584fd076fd4c,0x5fd4c7fd4cafd4cc]) c l6 n6
 have l7_8:=lSF2 rd7_8 1420 rx6 (dH rP 2085 63 [0xfd4b500770fd4dcfd4e8fd4f540b706fd4db40fd4b7fd4ddfd4e9002fd159f0a50050fd4f651511211fd1591e181418112110e11010e018001e20f0711201021,0x1fd4f7fd4f80cf58050060fd4f978458228210e1608cd4400fd4fafd4fb0fd48fcd66fd12bfd4fccdcdfd12bfd12b00fd4fdfd4fecd0fd4ffcd0cde0fd500fd5,0x1fd080fd0800fd5020270fd15afd503fd15afd504b700280e1b701200b70fd50508fd4fb0e4f070e4b700220084001fd5060022080fd5070e1fd5080fd15bfd,0x509fd15bfd50ab70b50e1b70b50b70fd50b0e12fd508b7fd0900502705f0a50fd5022fd09021215e0fd15cfd15c55772112fd49044fd4fcf2c52fd503fd50925,0x77f2c9955fd50c5fd50dfd50ecf528285e0cd55772112cd88cd662fd504fd50a267769955cd5cdcdcf50700f070e010e0fd4fd0060e05055fd15d5050fd50ffd,0x5100e2fd5115fd51266550e47711fd491fd4feb7b755fd15e55fd15e500b7fd5130102f0a50505050801050e040e28400cdfd4ff0e160e0cdfd4b8fd15ffd50c,0x50cdcd050e050e0cd6e15e00e27787787117cd88cdc0b7b7c055cd500b7cd0f32020801020e280cd0e160e0fd160fd50dcdcdb70e1b70cd0e0b70c0fd4fb0504,0xfd5002fd505fd50b20fd090fd090fd514c0fd515c000fd516fd5177782282112cdcd848fd4f9cdfd50166cdfd4b96776fd12cfd50ecdcdfd12cfd12c00fd511f,0xd513cdcd6e1006566868600516177db668767586606b7046806e2582826621205677604767006b706767566b76fd51877c06e07e067e06782827621216768787,0x722fd5196e0fd508fd51a2246fd47666226fd51b6622b06226e3b56fd51c2e2fd161fd161212122d7d722fd51b2e1f582121fd51dfd51e2fd51ffd5204fd4b64,0x2fd521fb0fd522fb07f2c7fd52352fd51b882e06282822882262e162121662668682fd524fd1276fd1277676526260707207202626612fd525fd526120281121,0x184110881071002101211fd0b31e421e16fd527f002fd528060fd529b7f2efd52a06056fd4776fd52b68f00866060e06fd51d668686005161b76f2efd52c06f2,0x760fd52e6fd52f6e0868fd02366b7b76b7b776567b76fd5306fd478886c06e2fd51e668787b0671716e0868b76e0c0622fd528fd531bd6864646fd47968f0086,0x226fd51f668282b0621216e1fd5328686f206f207676fd5336fd47a426288068f0086e1fd5208282662120f806e10f277675060466bd06e2f24fd532f24fd534,0xfd508b7e0fd528b722fd50875b75fd434fd47bf26f2600fd0b4fd521fd0b4fd5242e1002e1fd52ab7fd534fd4b7fd53577b752fd5087fd090fd53560b76fd47c,0x6e0060e06fd5226e300cf66fd5256e5fd090fd536b765f076b76e0b7e06f076fd47d6e0f616e2fd5236e0767b06767fd5266e3b76fd51c76757757757e25675f,0xd537755755677676576e1f61b76b7fd51c6757e056fd1627675676755b17575f61b76b7fd533622d3242e1fd538f03f03fd539fd53a77fd53bfd5192e0f03f03,0x2fd5192e1fd53c2e1b022fd53dfd53e2fd53fb5221212fd47e20d32fd540fd541b72fd43521210211814181121e621e02188010fd5421175010112f4801e12e0,0xd3fd46221128f2b2d36fd538fd14cbdfd4996bdfd539d38fd499bd6bc2bdd3226fd543fd544fd436fd47f08bc2bd24fd497bcbdbc66d3fd5458d34282fd5462d,0x3bdd3d32120fd3cebddffd547fd499bd0770bd04bd660bdfd548fd549bde2dffd54afd54bdf7b72d3fd54c2fd502fd53afd15bf070fd508fd090fd53bfd16370,0xb7fd51af072fd54d07200b7fd51a0fd163fd54efd163fd54f0280b50e1120b700b508fd55000b70fd5510e2f070e42fd5521fd55312e3112fd49a44fd545fd50,0x977fd54efd51b2e3fd0dafd0da2e1cbcb2fd51b2e0fb222fd554fd5552fd556b522fd5578482e3112bd88bdfd50a77fd54f62bcbc2e0d32e1bcbc262e0bd22bd,0xbd2bdb52077021702d3b522fd4352f4812e1fd164fd540112fd49bfd547b5b5262e4fd558f112b5fd5592e1f16f1622fd16422b0fd55ab5540fd55bfd55c04fd,0x5480550f07fd55dbdfd55e2b7fd55ff2e008fd53d5fd1485fd0238451150fd560fd5610bdbd848fd543bdfd54966fd437fd480fd562fd563bdbcbdbcfd4ba066,0xfd023fd554fd023bdfd023fd02300f2efd55ab7b7fd564f2ebdbd7b7b77c0c08fd53e757fd166847117bd88bd66b7e0fd023b5b5fd438fd481bcbcc066c0fd1,0x66fd555bdbdb5b5b0b0b5b5b7bde044866228fd53f2fd1292fd024842112bdbd848fd544bdfd54afd50b77fd551c066c02e3b5b5fd439fd482bdbcbdbcfd4bbf,0xd024fd556fd024bdb0b0bdbd00b5fd167fd49cfd54b0b5fd54d006f070f07b5b5f19f190660b5b5fd167b52e1002e1fd55fb5fd565b522121e5fb4212121e222,0x1e04144115fb011751122112fd5661e921e1d41241e1441171512121e1221e321214e0212121211fd567fd5681fd49d11fd4bc4e011a1715121211b115fd5691,0x1751122112fd56a14421215f99f995151fd490fb0fd56bf2cb9fd4bdfd50c55fd086212199515177442fd56cfd56d2475754b9b9d05fd56e551514e051511fd5,0x69f99f9951515115fd56ffd570fd571fd086b94b94b9fd4bed0fd51dfd554d051511fd124b951515e0d0fd573fd574d0d0b94b9b9471177575711755b9757571,0x714e015b9fd16971717117b944b9f01fd51efd555f0115b97171f01b94b9b94]) c l6 n6
 have l7_9:=lSF2 rd7_9 1420 rx6 (dH rP 2508 29 [0x21214e0212112b9fd16a21212112e4b944b9fd50df32f32fd16b212112b9212122b92e1b9b94f32b942112fd49afd575fd4b6fd5762112e0fd56d77fd5774e12,0xb9fd16c2121b9fd4bf2fd51ffd55622b92121b9b92e044227fd57822112fd579fd57afd57bfd57c2112e1fd57d77fd57e21214e01fd56ab9fd16c21212112b94,0xb94b9fd4c0fd50e77f2c1fb3b92121b9b947b942112fd509f01f2cf012112fd56d44f012272e1fd16dfd16d2e1fd5212292e1fd56e52fd578272e0882fd50a66,0xfd16e2112da88da2272e1f142e1fd5242292e1da52da27220082e1fd16f842112b188fd4c1077002202e1fd49efd4c2002e1fd16f200fd57f52fd580b166fd58,0x18228220e310854400220fd49ff02f02fd4c3fd50f52e0b1b12e2001b021f020fd582757502022f022fd583022b0b1b0b12e340e1b1775002202e50fd5107750,0x2202e30220022002e0020220e0202006fd57f00fd584f02fd4c4058055f025050e0f02fd5820e110e370e0f022c0fd585200fd586726fd5802f02fd4c5fd511,0x78282e0f022e1f02fd58311001721f0271182282102680602200b7601e177656656e2212112121124121e0f99212121212112fd4a011fd4c657752e112b12121,0x21215fd13317512212fd58712e217fd588fd1341fd13411c01fd5891fd4c7f2011611fd1701e38141811fd5871e071e481821b7e112212112b7fd13411b7b757,0x52e012212112fd4a111fd4c85775151e051fd1711e0512212215b12212215fd13417512e36e0767228228211068806016750202262fd58a0226226e026566f27,0x855800110e1d050fd491fd58bf17fd4c955fd17255f1750110e177d0e0f172c0fd58c2e0fd58d7262f2082282e0f17fd13411f17fd4cafd513722fd17322f172,0x2b02117f177060fd58e001200840108010e11e2010e110101010e0605001fd1740084010e040e2800150e11fd4cb1e00110010e110e01060f3200120084010e2,0x8010e11e20e210010e010770702417120221771007fd58f1717811fd13511841e0881121fd4cc1e3001e07112121121e04121e0f99212121212112fd4a211fd4,0xcd57752e112f86212121215fd59017512212fd59112e1450102501051fd4ced01161e38141811fd590001010e051010d01e080051517115fd1751161e3814181,0x151e051e481871e2212121814141fd4cf21121e18141811fd5911e5281812112e4662262822821106880077020162f480226226e026252282280112088fd4d00,0x77002102e1fd4a3fd4d12e1fd17622f87fd59252fd59306fd5940fd4a4d8d8fd4d20fd5582202802d8fd1772e20020e310e0200fd5950e050e040e55050e2d80,0xfd5960e02e5fd4a5f0ff0ffd4d357752e1fd5592e5fd1782e252e7b12e55fd59777552e1fd5982e252e6fd4a6f0df0dfd4d4077002202e4fd1792e102200220e,0x222002200fd595775002e0fd5990e2566fd59285580e05fd59afd597550fd5950e011d8fd4d5d0fd55a55d850e011077d0fd59bd0d811262fd59382282e0d8fd,0x596227fd598227fd599fd49bfd59cc0112e077d8fd4d622d822b0d8700fd4d700db47fd59d0650546450650fd59e0e0fd4d900fd59f008fd5a02e0fd17a84211,0x27db88fd5a1550677db040fd5a2fd5a3fd5a4fd55cfd5a502dbdbfd4d8db0660fd527fd55dfd17afd56bdbdbfd17afd17a00fd584fd58bdbe1f7cf7cf04fd4da,0xfd55e06fd55c0fd17bfd56cf04f04d000280e1d001200b70f040870e440e460fd5a6020801020b70e1dafd4dbfd5280fd17cfd56ddadad0070e1d0070b70da0,0xe1f04fd4dc0fd55f06505520f0450580020e0150070e4f040850e160b7050801050e040e2800b7b700dafd4ddfd52a0fd17dfd56e20dada50020e05050e2da0d,0xb050801050e0cdfd4ff0e160e0cdfd4dffd17efd56ffd17e0cdcd0fd4910e0cd0e0cd60606e1fd4e0006fd5626fd570668686005161fd59d6db6686466586606,0xfd5a70e08fd5a85fd1485fd17a845115665db848fd5a9dbf270fd5aafd5abfd5acfd561fd5ad0f2e0660dbdbfd4e1dbfd4e2fd52bfd563fd17afd571fd17afd1,0x7adbdbfd584fd58b00fd59fdbf7cf7cdbdb060fd5ae001f990084010e0150e11fd4e31e00110010e1150e01f04fd4e40fd56406fd5610fd17bfd573d00f04f04,0x5800d00e01500b70e4f040850e160fd5af050801050e0b7b700dafd4e5fd52c0fd17ffd574d00dadafd17f00d00e0fd59b0b70e2da7e36e07676b7822821106,0x880608644060266b7fd5b0065665665fd5b16e176765656fd5b17e36e0b78778711768866c0b766b7fd5b26656656e276765e2cd5b77787787117cd88cdc0b7b,0x7c07e1cdcdb7b755cd55b1b7cd624df6c0e0f246e4c0822821102880077060864406fd57566c76e2c0fd5b4bdf24b7f20bd6c0c0dfc0bd822801120c088f2b22,0x7700c044860c0c0fd4e6c06f2bf2b6fd138fd576c0c0fd138f2bfd3d3c0f2bfd59cc0c0f2bc0fd5b6f2b2242d80e37b7f04c000c0e0fd4e706fd5b700b7fd53,0x10fd139fd577c0c0028070e1120b700708200c00c00e240e4fd49cfd5b60e07c00da087404f04fd4e8f2077677f047228282002e0121f047f040fd5b8878022d,0xa454778fd5b4fd4b72e00e0c077c0fd50b66b782282112dab788b7e022dafd4e9f14fd578f14da220022dab766c0c08fd5b92fd1292fd180842112fd5babdfd5,0x4afd51477fd5bbc066c0fd180fd180fd49bf24f24bdfd5bcfd5bdfd44dfd486bdbcbdbcfd4ebfd180fd579bdbdb0b0bdbdc06e0c06c06fd5bec06e3fd4ec8228,0x211266848622f207766fd57a66fd3d46e1bd668228211266fd532667fd5bf76f20f2066c06df6fd5c0fd5c16fd48768f00866fd57b66b06e2c06c06c0fd138fd,0x59cf2be0c0fd5c2c0bd822821122c0848c0c0cac077fd5c3c0c0fd4edc0fd4eefd138fd57cc0c0fd3d5c0e011c01e021212fd5c41161fd4ef118141811fd5c51,0xe3c91121fd5c6fd5c7117fd5c81e0]) c l6 n6
 have l7_10:=lSF2 rd7_10 1420 rx6 (dH rP 1689 76 [0x12161fd5c9811fd16c11841e12171fd5ca1e10e21fd4f01e1001177fd51466fd5cb82282112b7e0c0c0fd5befd5c07e00e0c077c0dafd4f1fd17cfd57ddadafd,0x17cfd17c00fd586fd58ddadafd5bcc0c0f32c07e0c07c0fd4f2fd5167f2077677c078742827fd5cc7b0772121c07c08287e0da767f20822821127f04fd5b877f,0xd5bdfd5c2b7f3277c07f04fd4f377f047e1b077f047c0fd5c17e00e077c07c07c0fd4f4c06fd5cd6fd517fd181fd139fd57ec0c08282002121fd588fd58f28c0,0x8c0e0da070208010208060e4f070e46065660e06060e06fd5ce0f04fd4f50fd565550280f045500120e15070040e340e350500f040fd5b80e36b20e460840e26,0x6fd5cf60e0fd1220e1100101c51e100b011b21e0b2b21e03133110e0b00e0b0b0110060e1b3fd3b20e2bcbd0600b8fd5d0b000b00e78322338431320e130fd3,0xb30b3330b8fd5d1300300fd5d2a112421661bac31ba1ba2414bafd3b4aafd04dfd5cfa11ba1ba199bafd5d0ba24ba1b9297792bafd5d1200601128326fd5d360,0x6fd5d4363f35b10e0fd053b003c8041263e00fd3b80e2fd5d63030e1b8fd5d73083820323310e43030e483223384348203050e13030f7f0fd5d83b8fd5d91b21,0x6c803cc3b1fd5da0303b21e00101e2cc1fd5d6fd5d81e133100101313fd5db033030e03e11003e11e03e1133110300fd3ba0e0f0080e1b8fd5dc310e3303030e,0x4331300300300f560bdbc0300b8fd5dd300300fd5dea212411b1b114f8d1a241f8d1fd0abfa5a11214297792fd5d7fd5d921199fd5dcfd5dd1f020f08501030b,0xb0595c4212411fd2da959147192417179bab199521241e1299299d801fd5df6fd5d8b8203030830fd5e05030e133130e030e13fd2db00fa60e0fd5df30300b,0x8fd5e130030e1b42e0c4112421fd2dd922121212241422fd5e19bafd5d9911242129e0fd5e279795113010e33e01130330030e8300fd2de0e6fa70e83d03f443,0xfd5e03d00e5f44fd182d0f44d0fd5e20ef204e0fd5cf9442e14c421212b29b2b29212199fd12479795110efe040e1477475570e14574750e562636b2c8fd5e32,0xc52e0c52baba2e11411242b9242c5f74c5fd38b57752e111268f006fd5e46c7f000fd5e5fd5d822debcbdfd5df2f68bdbd014141e021e061fd5da1e071512121,0xe2c41b21b21e0fa81e07151212213b0311b0b01e0316b3113fd5db1e0fd05f1e0f061e033b01b21b21e4fa91e0b51b0116326fd5e36b2b2b382fd0bc3bef00f0,0xf57fd5e6fd5e73022bdbc2f8432bdbdfd3c5fd5e811b9141e2ba1e3414f601121e4b21b2151b21b212fd5e6fd5e8be0fd3ca0e0b00e3fd5e4be0e2b0b8fd5e9,0x828224380e76bafd5dc1ba1fd5e9f8efd38cf581b21b2fd5e621950e1b00e38b02e0b08438420e6fd38dfd3cd0e2fd5e5fd5e7b8fd5ea1fd5eafd5d91121b2b2,0x1ddfd5d0fd5ddfd5e12f75fd38efb2fd5e84e01e0fd5d21fd5de4417151212114e0fd5ec1fd5ed1141a4119fd12411751122112fd5ee12114141e02113fd5d31,0x31e033b013321e2c41b21b21e0f861e071b01212630603260404610f3503fd5d432ce0404f870e3c3600fd5effd5f000c7fd5f100c7fd5f2c8f51afd5f300fd5,0xf4fd5f500b10b10e0b10e0f02fbe00b10500b10b1fd5f6b10b10e6fd5f7fd5f80e1fd5f90fd5fa0e0fd5f00d8f7300fd5fb0e1fd5f00afd5fcfd5fd060e2fd5f,0xe0e16c5611c7c82fd5ff1c71e1010011fd5f4fd5f71e0c71e001001c7fd6001e400101e0b0fd601061fd5f16c5fd183b11c712fd602010011fd5f11e2fd5f5fd,0x5f811c51e100b01e2c71fd603fd6041e1fd6050c70e060e5b0c7f5200b00e3b8fd606110e3b00b00fd5f00fd183b10fd5f2fd5f9b00b00e1b00e0b0b01100b00,0xfd5f20e0fd3b20e1fd5fa00bdf530b000b8fd607b000b00061f516102fd183b114c7fd6080e060b0c7fd6030b000b8fd609424224210e5b050b00fd5f00e0fd,0x60ab10fd5fbb0b00e64b02e0b04b121120e1b00e1fd3b300fd600fd604b00b8fd60bb000b000]) c l6 n6
 have l7_11:=lSF2 rd7_11 1420 rx6 (dH rP 1583 94 [0xafd60cfd60d1aa1fd5f3afd5f3afd3b4afd5f6fd5fca112121b1b111fd5ff1fd6021fd60599fd606fd607fd5ff221fd6081f45297792fd609fd60b20fd5fd601,0x12412b1fd60efd60fc7fd6102c72fd611b100fd053b00b0fd18441f472fd612fd613c3c8c8f4742110b1fd614f512c5fd185b1b10fd61506461fd616fa461126,0xfd617fd5ef0b00b000fd5ef0e1fd3b80e3fd618fd6190b00e1b8fd61ab0042420b021210e4b0fd61b00fd185b1b10fd5f0b00b00e04b02e0b04b121420b0050e,0x1b00fd5f00e1f7ffd61cfd61db8fd61ec716c8021ccfd6121b1fd61f0b10fd6201c71e10101e0fd6121e0cc1fd618fd61c1e400101e0b0fd621f510fd5f11402,0xfd185b1121fd617fd62201011fd5f11e20e01e200b01e2fd6171fd619fd61d1e1fd623c70b00b10c70e0fd3ba00f54f000e1b8fd624110e3b00b0fd61b0e2fd1,0x85b1fd5f2b00b000b00e4b0b01100b000fd5f20e0f5600f64bd0b000b8fd625b000b000afd626fd627afd5f31fd5f31fd0abafa52121e0b1b111fd613221fd61,0x61f60297792fd61afd61e2fd6131fd6221fd62399fd624fd625214211b1fd628fd6292fd62a2fd62bfd62cfd62db10b00b01e30101e021e021221e1b11e121e0,0x11750100112fd62e00101e521e021e0b111071002101e121221e1d40e02020e12200b00e022121221210e5b050b00e312e1b01b121120e1b00e120200220b0,0x2e000200fd5f4f020f085010b00b00b0fbe0fd5f55f080b01001fd62f95fd630fd5f69957717175c42121e05fd62f9b1b19952121e2299299fd5f7d80fd631,0xc7fd61cb820b00b004b00fd6325f730fd5f82b8010b040fd633fd603fd61dfd634fd63550b00e1b0b0110e0b00e1fd5f9fd5fa0e2fa600fd631fd6330b000b8f,0xd63620020e1fd63792fd638fd5fc9921212e1c41121212fd6342fd6369fd609fd61e911212129e0fd6397979511fd5fd0e110e2121e10110010e8100fd5fe0e8,0xfa70e5f44d0d0f44d0fd632fd635d00e5f44fd182d0f44d0fd6390ef6250e1577575570e1fd6370757e050e522c566fd1842e2c52fd1496257752e1c50044224,0x260022077002206112e2fd63a62c7fd6122fd186c8f47112c7fd63b22c72e1c752c72fd63c22fd63a2c5fd5ffc5fd61357752ef80d42e557752e51e621e10112,0x1c7fd63d1e1fd63e1e17b15050fd63f2fd18762c7f54c7fd64022c72e1c72e0c7e020c70200202fd641c7c72c7212fd63dc7b820b00b0fd642fd61c2e1fd1882,0xe1c722fd188f682bdf64fd6312e0fd1882e1fd63d22fd643fd644200fd6450b5211c11ebfd0ed21e0212211d419fd18911751122112fd6471eeb121e0212211f,0xd63e15fd64811751122112fd6491e0fd64a1121c71fd61f1fa82171512122121121e02212121212211fd63e257752e212121212e1fd18a571500fd64b1e30101,0xe0c71e051c7fd6431e1fd18a1e1fd6481151510011fd64cfd64d0515101e951e071c7fd6441e1b11e151e0f2dfd18b11b0fd64e11b057157575177171177b07b,0x1b11b111511b11b151b01b017717117f2db0b0c7151e0517177171e4210101e021e02e01e2fd18c1e121121f0610011f2dfd18b01e3040121e041b114112110,0x101071521f06220c7fd645b82fd64cb0211fd64522101e9c71e021e2f061e1fd6491e0fd64bfd64d11b5fd64e10b0b00022042240110077011b0b02b0b021b01,0x22b0b02e0121221212b5b021b0b01b0c72212212112b0b5b5b01c7fd6011fd620fd62111fd62e11f061fa9f481b51b012212112fd63fb5b5c71f061e0fd64712,0x122121010f2dfd641b820b00b01e8211b11e071512121e121221e1d45fd18d701fd64f2b8110fd65022fd651fd6525b0b02b0b02110b00b02b02020224242110,0x1012b00b00707b05110140124112114b1110710121ebc76fd6532c7fd6172fd18efd6542fd63b2e0fd18e112e15522]) c l6 n6
 have l7_12:=lSF2 rd7_12 1420 rx6 (dH rP 2032 25 [0x2105b150125fd6552b82c7fd656fd657fd18f5f52f002fd190f572fd603fd6582fd190c72002e3fd6592e2fd65afd65bfd65c2fd656102021122b8b00fd63df,0xd656fd65dfd65efd61d020202e1fd1912fd65f2e0fd6562f53bd2fd191fd3c52fd63322fd191fd63d20fd650202e1fd6602e1b521e3fb51e3fb4121e07191212,0x1e12121212e11212121e0f4511f601fd663fb51fd602fd6051fd622fd623151fd62f1fd634121fd665fb42e0151fd64f1fd65112e0122121212121fd65555fd0,0xb02fd657fd659fd65dfd660225fd66720f2d012b8b00b00fd65afd66722ccc7ccfa42e2cc2fd13ac8257752e104cc042242c800220770022021fd6531220e210,0xe35151121141b11411210e210e210e310fd6680e095f0a1919e159921215c4957721129929925fd6555779959950fd51050c75e00e850710e055c70e1fd3ca0b,0xfd640fd6580e2b0b8fd66a424221240e9b0b00e2b0e166b0b0c7fd65600b8fd66b2e1b0b5b5b0fd66cfd66d2f0efd606fd624f5821fd6091fd66a2e212122,0xfd6572fd65922fd66b2e3121fd66ffd6702fd6719fd672fd189797fd67352fd66b202b82c7fd66f12fd674fd67501041e40024112114b11107100210121e1fd6,0x70120e0fd18b0e2b050e2b70e1fd641fd65a00b8fd671202202e00e0b050e260e1c7fd65b00b00e0b8fd672b8b0b0b8cfb0b0fd6740e0b050b0e20e0b0e1660b,0xb0c7fd65cc70b00e0b8fd673f087b077b07fd675b0b0fd66c0b07075007757757e10b057050b10b107505b15b150e1577575570fd18bb0b0fd66c0757e0507,0xb000b0700b00fd61b0e0fd3cd0e54b02e0b04b124120e5fd642fd65eb8fd676bfb0b0bfe0b02b12e1bf77bfb02b0b02b0b02b02e0bfb02bf2e3b5221212fd65f,0x20b82b00b00b01e30401e02101021141b1141121e421001175010112f0601fd676fd61e12fd6771fd67812e31129779fd66b2fd6792ddfd607fd625fb22fd636,0x2e6fd65d2fd6602fd66b2e1b52b02f06120e12b0b0112002b0ca2c72e1002b5fd67b22b0b02b0b02e200b5b00b50e0b50e5b50e1b5b50b500b5b520200202001,0xfd60c1fd6264e01715121221214e021212121fd67c1fd67d141a41219fd67e11751122112fd67f1211221aafd60d1aafd6274e01a95159fd630129fd6381a22f,0xd6804fd6814124e129fd68245fd68342fd6844fd685fd68642fd63c11fd663295592fd66dfd679221212121299211c11e621e321212121211221121e0d4119fd,0x18911751122112fd6881e0fb51ea21e021121e0d41171912122121122199121129f2d9f2d2112e07292f6a929e022c42e2fd667fd6712e37220e620042e1fd19,0x44b121120e52e10e1220b10b1e05b166114224200202200b0b0011775511b11121b11b11b12171b012122121121e0221212121211297792e212121212e10b0b0,0xb0f2db0f2d1221210e0752020b10b101501b11b1500500b1122121120770151e05022102021220b1b10b10b12b162e4c77572242240110c70157502002c72fd,0x68b02211fd68c1121fd60e1fd6281f862171b012122121121e0221212121211297792e212121212e1020fd60f0fd6290022002fd195020e320e0c90b0c7b0fd6,0x2b42240eab00c900b022010e1c7fd62c0c70fd62a2fd19662e6c72422401100770201c72f0602e050fd6110fd62bfd610fd62d2fd197f872e042240110077002,0x102e50b10b102202b12b12070b00e12e5577502e0fd67b02e452e10220220e022002e050ea20e52e50e52e30ef20882e3fd1982262bcbc2e03002e3b52088004,0x8082380130033033bcbc2213e0223223e01e54e11414114411221e191712121010bebb8822130808334080228382030133030303353308803383123384013003,0x3033bcbc1e13113882300332288223223e404080883223e0233bcbc2303302e13223e01e5441441441e27191212441e322313211f4831231e32331e40e110343,0x881180e91e00010e0808e01140088118031003300330117b7bb3782120088004808118013003300330bcbc1e5b21332db0b1fd68d03b21e00810108330102fd6,0x8efd68f118141811211331e00313500330fd0b6fd0b6038830033831233843103e10e033fd6903300331133113113e07133db030fd3d70e530e1b8fd69130308,0x3820303233100fd1990e43503]) c l6 n6
 have l7_13:=lSF2 rd7_13 1420 rx6 (dH rP 1808 66 [0x30e4832233843132030e23030f810b8fd6923003001ccdb0b1fd69303031db0730e0fd68e30e1fd3d90e0b8fd69430030e53030e33003303003030e0fd68f30,0x300fd3da0b8fd695303003030e1fd1992121fd696ab1b1fd19afd6971f7644a1511211247792fd691fd69221f761af82a99fd694fd695fd698fd699fd0b7fd0b,0x70c20e4110e0c20e1f830e0fd0b80fd0b8fd69803003e3b130e233050013e00303fd3ddb133b1fd69950b2c5f27613c5c5fd69ac23be30834038b23fc033f27c,0x533823830020330033013c5fd69b3c5c23e0503b2cc611cc6fd69c6fd69dfd69ef770263b862003be331f4605b205115313fd69f50fc102b33b8d32003f461e1,0xb111b111b21e2a141211471fd69b11ba1e091e09b9112412211fd6a0fd6a11d051e3b111411b21e2a1e021e071fd69a11fd69c1e091e09fd133112112211fd6a,0x2fd6a31d05b20e110e1100c21101e10101b10e310fd6a451e00e4b210101b101013311b11e1001313fd6a5b20010e4120e4be11fd69d11fd19b1e1f2a1e1210e,0x21001c90e31003010e23e1113083438132030e7303c9500500b7b8b8fd6a203030f46f46b210e0fd6a6fd6a7b210101c9011fd13401171313fd69e11c91e1c91,0xe1fd6a31100101010fd134313fd6a5003040e03e182380e23020e03030b70e3330b8fd6a0300330030330e0f460e1f460b0fd6a830c93e2731310e03fd6a930f,0xd6aa0b2fd2ed0c93010101fd1340c910e13731313703301c91e0fd6a103c930c90fd6a433fd6a5008803381380130033003301e03313311f040fd6abb8c60303,0x3306f0403003306030e133030e030e13fd2ee00fd3df0fd6ab30300b8fd6ac303003030e1c69b8c49d02121fc29fd3e091e04149fd6ac9bafd69299d021219e,0x3b9242911c2c50854038553e003082282002033003305e3d05018810e01208118013010313500330bb1e2fd6adfd6ae1e3fd0b9fd0b96fd6adbb0fd19c5b3fd6,0xaefd6ab2bd0fd19c1e4c41e261fd6931e261c612bb1e171e1d053b031b01b0b03e06131e66bb1e1331e408081130038118011003300330c2c2110854078bbcc5,0x577016082282003033003305e3d050e5822821120e0b0050e2be0fd3e30e1b0b8fd6afb000b000fd19900bafd6941ba1fd6affc4fd19d950e5822821120e5fd3,0xe40b8fd6b0151fd6b0fd6921b9159fd19efd695fd6ac2fc5fd19d1e1a1e1b1191e0412114b21e071fd6b11ba1e1419b9112412211c6fd6b21e0d051e3441e2fb,0x11fd6961e1441c6121fd6b31e2751e1d05915154b94151fd19f991e6fd69711d01fd2f61e7c41e0fd69819b9141e191fc614914119199115154b94191991e6fd,0x69911d01f921e003201e2c4113e0fd1a0131e2b01332f931e1331e0b0b00b0040e0366382280e2b0020e3b00c90f78050e5b055b000b000f460e0603401fd19c,0x3e16b513e063e26b5133223313310e43e083411834381320e72121594c41441442112971929924459e0770e620020e8122121120e54e01120ef20224c4212166,0x221212e06e12121fd1186fd11876765110330303e000336b023e26b21332233133f623e1fd6b40606056fd6b5650808773737e06d5658647876533600363fd6b,0x400303088033837533843603305573e1733556010e0140e03341820011814181120e31050e210c90b9921214c414921944c394b99442112977929129910e23e0,0x8340011834381320e72121b994c414414421129779291244b99e04e0c42121fd6b6942e29b2b29212199fd132797951e04b941124e0c412b21e024141e121baf,0xd6b71441e071912124e011241411ba1fd6b84417191212114c4b2141b914122112]) c l6 n6
 have l7_14:=lSF2 rd7_14 1420 rx6 (dH rP 1928 53 [0x7e244975757e297974549575754e075799494745954949475579d1d1975790e38322338481340e720233200220030e130c80e0823834820e513cefd6b80e6200,0x20e8122121120e54e01120ef308803003831233843103300330113e111fd6b9a2121661e0414fd3e6a11baf292112977924b92b21c00332b1fd6ba03b21e0081,0x108330102f59f5911814181121133110330100313003883003383123384310335330e0344830331133113113c0012331c00ccb1fd6bb0303c0012fd6bca2121,0xb1b1f28fd6bd14f951a241f951afd3e7a11211297792c342f28e0fd6be3e1c930033030320303fd3e8c9001300c9fd6be20b2c5f24613c5fd6bfc23be3083403,0x8b23fd2fe33f24c533823830020330033013c5fd6c03bebe3203b2cc6116fd6c1fd6c2bb61e3b111b21e2a141211412fd6c011ba1e2219fd6c31175112412b91,0xe4411b21e2a1e021e12fd6bf11fd6c11e2219fd6c41175112112fd4211b20e110e21f2e0e2c211fd6c21e1fd1a11e1fd6c4100150e110e210fd4220e0f970ecf,0x2e0e41d0d010e1d011d00e51fd1a11e0fd6c300fd1a10ecfd1a20b210e0b210101b1011501e0b2313bb1e1b11e151100131310313fd423008803383123384013,0x3300330131e03313311c00f08c603300303c00033030c69f08c42121e077fc79fd3ea91414119bab199b12121e0771129429930730030303070e3303773030,0xe183403833223e00038238300203300840223223c01e00810108110102c0c0118181e0010311033010041801e461fd6bb1e271c6121e0c411fd0f11e32113434,0x383313e213131313e28831300331e1088030038138013003300840113311313313e184343311388311310033028482001608228200303300840c0cc2e71e3a12,0x1e221142411fd6c61ba1e1419fd6c71175112412b91b21e121e6fd6b91fd6bc1e271c64411441e0fd6c81e2221e121b94121244121f10221e4fd6bd1e071e121,0xfd3041e12b9141e2fd6be1e2711244121221e1fd3051e03843e08228284253352332303061121221200203300330223e088b283223384323e6123e123311223e,0x636fd6c93262632361223232e3161686822864282e03365fd1a4363562e0363fd6ca23e088cd823835323e700553553e08823e42023683822838223323e1fd1,0xa43e153e288bd8322338432323e3bcbc23e220223223e02e2424224e02e5c344c32e157752e3422b924547424242e93e288be823832323e3002232322323e26f,0xd6cb01303e112331b13103300330131e03e11331163e1c7fd6cc32c72c73231e30101e0313121221e1b11e123310031350100313fd6cd0e020e2230030e02213,0x3223310e535030e33322331b131320e130e02023030022300300112112212112e012121211a1a11212117191212211297792e212121212e13e21331331331e03,0x13e1223e223e1030b032e03e003223223e223323e32e13002232322323e22088013112e03822822613e1033003301b21b2262fd428fd5e32fd63b21221326131,0x2257752e3fd1a52e1fd6ce23352332e01e12ba22c5ba112bafd6ce22ba52ba3e663fd6ca13fd6cd3b23223e0231323e21332263e023363fd6c9fd6cb3fd6cc3e,0x12323e5fd1a666fd6cf36236226c233c2233236636226c2336233232363e5633223323e11121e021221e7fd1a51e121e05fd6d011751122112fd6d111b2b2112,0x21211257752e11e3212117151212121e0212121212212121212e1]) c l6 n6
 have l7_15:=lSF2 rd7_15 1420 rx6 (dH rP 1213 32 [0x51e46151fd6d0cf51e371e02fd6d22121e42121fd6d11e133113e2bb0033bb535c23be3e5fd6d33e1ce232c2323fd1a7bcb301e4c41e02161e2716161261e061,0x363161e036131e331133661e2fd1a8bcbcfd6d4fd6d5fd6d6c0fd6d71e348116121e26171216161e06fd6d40180016081e001601e101100160016061e061e26f,0xd6d5118100816331313661e031731e331633161e06fd6d61e101201e101100160016061e0616c011810081bc23316fd6d7313261fd6d761131231e331633161e,0x6ce5303030303fd6d822b821c23232300fd6d952e032e0defd6d82fd42cfd63dcefd6daf842be3c23231e021121e521bafd6da1e4c11e021e221e071512121e7,0xfd63e1121223e61313e115331b1313e11e03e1133113e61313e11fd1a9331f06313e11e03e11e03e013121331331e0313e12fd1aa3e023e2233ceb33bec23be3,0xe021fd1abbbb8c6030325bb230fd0bece7959fd6db21219c455161655772112662bbc62677655cf517ce530fd6dc3e4613fd433fd63f3e023131323e3fd1acfd,0x6db3fd1acfd6dc32e2bafd1ad2e1bad72ba2e0bae022ba2e4fd6ddbaba2ba267702bbbebebb22bbbbfd434fd641f26f26fd0cafd6ddbbbb2e1332e0be2bebbbb,0x50020bbbb2123fd1aeb82c23232bbcec6033003036122cefd6dabafd19ed12fd6de2de1c112e016612e0112c677c662e4b3fd3902e262e1b52122bebb3b82fd1,0xaf3e16313e12fd1a9331f0631323e5233033b03fd435b0b33b8fd6de2defd6df6fd6e0bd0fd6e1bce002defd6e2d5fd05dfd382fd6e3bc0fd6e4bc2bd0fd6e0f,0xd6e1fd6e3fd6e4de2e4fd6e577fd6e6fd1ae2e0f03f0322de2e03322fd6e7fd6e82bf2fd6e9bfb52e0de0fd6d82e2defd1abbbfd6e5bb0fd0befd6e6bb0b32fd,0x6ea2fd6eb2e4ba2e3fd1b0fd0f52e1cbcb2fd6da22fd6ecfd6ed2e0fd6ee2b522de2e462e1de2e1b3fd6d42b322b3b32e0b32b527722deb5202b322fd1b1d22e,0x7fd6efd62b5fd6f02e1f16f1622fd1b1233fd6f1b55bb2d50bbbbfd6e75fd1b45fd1b555cfcf66fd43afd643b3fd6d5fd1b5fd6ecb3b3fd1b5f1ac2c2f1afd6f,0x1d5d5bbbbf1a00b30fd6e8757fd1b677fd1abb366d5e0f1ab5b5fd43bfd644b3fd6d6fd1b6fd6edb3b3b5b533b5b5d5beb7b3be22fd6e92fd1a92fd1b72e80b5,0xb5fd43cfd645b3fd6d7fd1b7fd6eeb3b333b3b3b5fd1b822b5fd6ea6b3b5b5f19f19b5b5bbb52e1332e1bbb5bb00b50221e5fb51e24141e121e021221e05fb11,0x1751122112fd6f21e6d41e521e021221e09fd1b911751122112fd6f31ce71519fd6f41e5fd1b41e3ba1e051bafd6ec1151519fd6f511fd6f6fd6f715151f1f1e,0x5fd1ba1e351e071bafd6ed1e0f01d111fd6f8fd6f917117155715757571177575115115717115571711b21b21151511b21b27117f01bad1ba7171e6fd1bb1121,0xe221e02e01e021f0c19fd6f511f01d11]) c l6 n6
 have l7_16:=lSF2 rd7_16 1420 rx6 (dH rP 1954 77 [0x1e3fd1bd1e041421e091f1f1171521f0c2e0fd1a9bafd6eefd6f6fd6f8211fd6ee22121e5fd1a91e3ba1e021e1fd6f4fd6f711b5fd6f91211214412e21129779,0x112e2121221b2122bafd6de221212b5fd6fc221121b2b21fd6deba2e0112fd6fdb5b5fd6fe11fd6f211fd6f321211f06f0621211b21b211fd43d1fd64711b51b,0x22112fd6dbb5b5ba2121911f01cefd6dd952fd6fc9c42121515155161616165272bb65621215151e02bbfd6ff2cf5fd70051e161611f1f1e0fd13e5151515116,0x1611fd43f1fd6481161616165116bb656cf6b3651515151cfbbfd701cf71171657157675711775751e17171151e057171161611515116167117b36b367171e22,0x121121e0221212121161611212112212216162112e4bb6bb6212121212e211216612e2112fd6ff77fd702112e012122161226b3221212b5fd703221121661b36,0x2e0112fd704b5b5fd7051e121211f0c1e0f062121161611fd4401fd649116162112bb6b562121fd6ff11c6f14bbfd70052fd7031e3481e061e06216161e35fd1,0x1811751122112fd7061e5c41e06161e27151212161e0621e00101e021e021221e1b11e121e00011750100112fd7070213232ce203033012fd1be2fd708323088,0x33082380130303e0500330221323323e122313361ce5fd70870fd709061fd1bf23fd709b53d232fd70ab5162f6212fd7072e0113632fd6dcb51212e0331e03,0x31e421e1b11e3313121223319fd1c031351122313fd70b13e1fd1c13e0001e03313e1113113f063313fd70b13e013e0d5bb31fd1c110be1b752110101e031312,0x1e2b11e1511331e00fd1c13135011680816223232e4864282e03360fd1c236350202363fd70c03e56fd70c331f623e223132332213e02233130730702b81332e,0x3b531b5fd70d1e136131e0fd1c31e0f0633121e43131e321e1fd04b1e3313121223319fd1a031351122313fd70e113e103e2001e03313323e11e03f063313fd,0x70e13e26611680816223232e4864282e03360fd1c436350202363f1301e10101e0313121221e1b11e123310031350100313f13023032ce2c23232e0fd6effd1c,0x6230fd70f51c252fd710220f0f0f0f223232e05522bb2fd6f02e0bbb12e25233bb5faa353502023bb3f13025220f0d0f0d223232e0772e2fd1c7fd1072e233fd,0x70f00353502003fd7123f1306156bbfd70fc2fd6f1fd1c8530fd7136122fd710bbfd71220b82fd7133bebbb8fd6ff0303023005502332f1abbfd714bb3bb32fd,0x715bbbbfd716fd451fd64b161616163632bb6bb6fd1c9fd6f412121bb1fd1c92133fd7091bb1e1010d5bbcefd70030fd714d5bbcefd70130fd7150e7fd4520ea,0x1661cf1160e71fd1ca1e0fd6f50ef306600660155101100bb5011fd453fd64c1616f1a6b36fd1c9fd6f61fd1c91f1af1a1fd7131f1abbfd715bb1661b366f1a1,0xfd1c9fd1c91fd71311f1afd715bbbbf1a16161e3fd4541fd64d116161661b3116bb6bb61fd1c91e0fd6f71bb1fd1c9fd7091bb1e0686816773737e06d5658647,0x87653365fd1c2363566beb7363fd71863e76fd718331f623e2231313233b5b513363e1b5b5133b5b5331e056fd1c2116e1773737e06d56566b176765336beb73,0x63fd719661e25105d51e5313171bbd51e1b11e15331beb7313fd71a13e26313e273131373e5fd455b013363e1fd1cbfd6f8133b5b53313e26313e2b531313b53,0x6fd71931fd71a3e2b531313b536131e3fd4561fd64e1363131361fd1cb1e0fd6f936313e223131323e26131e3f481f0611336323131323e11f061e0f0c133223,0x31e23123121e042331233136131121211336133231323e5233123313e172bbcefd702033003031120313d5b8fd703fd7143d5b50b8fd704fd7153b506d2fd1cc,0xfd7052331fd71630e0330303e000b5b513363e1b5b53213322323313e253e223003e26313e2231313233fd459b0b8fd6fc3223e113e213131313e21331300331,0xe13131e03e16b0b06366312212112b03366b23e063e223131323e0fd71b3e0f623e01336b06b2]) c l6 n6
 have l7_17:=lSF2 rd7_17 1420 rx6 (dH rP 1275 107 [0x613131e0003e016b3113d21e633b0331e0b01e1313121e43e01321e1f061e1fd71c331fd71dfd71e313fd71f13e0131332331fd1a9331f06313e113e11e23e06,0x313e223131323e1b53003e1fd45db0b8fd6fd3b8fd70a3e6b5b5b0313363e3b5b513f063323fd7203b523313e36fd721331f623e223131323e5b5e13b5b53e0b,0x53003e3fd45eb01336b03e4fd1ccfd6fe133223313fd70d3e01fd1843e213e1001e03313311313e014313e711c413e11e2b23e0b2131e633b21332fd722fd723,0x84118131800831083003318131800fd7248fd725fd72638fd7228c0fd1cd3bcfd723bcfd724c03384831fd18433831fd7273384313e71e03e113311313e01b13,0x13e053e0fd1ce3e0fd7273e02331133843e0b2131e633b21332331e2b233c41fd72880fd1cfbc31313e01b1313e311c413113e055133b213e4c4913321323313,0x13e52213133b23e3221313323123313e1fd7293e153e01313e01f2a313e31e1311332fd72a3e02e013fd722332323e12e13223e623e0223e2233fd723332323e,0x12e13223e40330e033013e113311311313e011fd1d01441171e0919121e0c41e399fd72c711fd64f595c42121e0591414112729952121e229929910e03311303,0x3030e03fd1d10e130fd72d313e213e101e13113e8fd7243e1fd6d833fd460fd650cefd72e3223e2fd72ffd730112fd651fd72e22fd73150fd725303e1cffd729,0x33b8fd1d23fd6d903300330fd461fd652cf3e1cf3e1cefd7313e8fd7263b03e175335b1353e15573e173e1fd72f55313e213e3030b03fd462b0fd6d83e003b8f,0xd7323203e2b42e1112121221e04142fd7322e11121212fd7339fd734fd735797fd73651e23e211313303e013e3003e013313e45fd466b000b8fd733323223003,0xe1fd467b0b03030b03e0030b8fd734be33be3be030be3e15330e7fd4680e83cf3b83fd6d93cf0e5b8fd1d2cfb8cffd7350ef203e30fd469b0b03b033b03e3b8f,0xd736f083373be733be3e6103e113e11331131131331313e014313e31e13113e310331131131311f2f1441121e0719121e72e0fd1a5613e0fd46afd65431cefd7,0x38b288b22282e1b2846257752e11b221b212e062e30110121e021e0b111071002101e721221e1fd73962fd7382fd6ce2211221e0221fd7391e132363fd7283e1,0x2fd72a336fd1a53e513e0121e421e0fd1a51e071512121e13e11e1323e1002233fd1d4121259fd65512303e563e1633fd476fd656cefd73b3223e2fd73c62fd6,0x57bafd73bfd1d553e003e306303e175336b13603305573e173e1fd73c55fd73d2fd0c9d7d7ba2eafd5e62fd6592e0fd73ffd740fd7412fd73b3e3f263e1bb3e1,0xfd47bfd65afd0bcfd73f32322323e063e160033fd47cfd65bfd1d6fd7403bebe3ea63e160033fd47dfd65cfd1d7fd7413773e0fd73c]) c l6 n6
 have l7_18:=lSF2 rd7_18 1420 rx6 (dH rP 1708 24 [0x3e223e0fd35e22323e12212211212defd7322fd65dfd6dafd73b0fd743bc0e0fd744fd745fd7463e223bf33fd7433fd74432332fd7473323e3f033e12bf33bf2,0xe13223e02232e00fd47efd65ff84fd748f842be3c2323e12fd7473e023e5f84fd7493bec23be3e3fd7453e023e22332e13223e02e3fd74a2e1fd74822fd73b2f,0xd74b2decbcbfd6da22fd72e2e7fd5e82fd66022b52003e5f193e1b5330330b5e132322323e01121e2221e051fd72c1fd730121ebfd6651161fd73dfd74b11c11,0x441121e071512121e9d41e3212211fb41e221e071912121e9d41121221f0191fd1d859fd7332fd667fd73f0101e121e021e0b111071002101e12122113313e11,0x3e0113e01e1331b1331231313e013e61e23e013303e401303e115331b1310335330fd72d1e03e11e03113088b0338322338432033003301e0323e123322331fd,0x1d9331231313e013e61e23e0133088b0338322338432033003303b21e0323e12332201303e112331b13103300330131e03e1133110f0f303e122332b13203e00,0x3302e03e123e3f13223e10f0d303e122332fd10732033003302e03e123e12e146688228284257762e101601221200207700220216122cd8cd800cd5778228255,0x2662bbfd751267765e3cf5bd88bd2282e1fd1da842e1fd75177fd75262bcbc202bd2e062e5b5224242e34e02e5b94ba4242e04547424242e157752edda88dafd,0x75166fd1db82282e372002dabb2e97220e312e1b01b121120e160e020e02206002e000200112112212112e012121211ba1c311212117191212e011fd73929779,0x2e212121212e532232e433223323fd1aeb032e3b033b023323223223e5233223323e1d526fd751003fd7520033030036c49129959fd75321219c495191959772,0x11299299257799599033030e2fd4f60030b501010b50030e0fd1dcfd75330035131325032d32003bb1e3fd1dd1e24145151121e091e09f1f112112211fd754fd,0x7551cf51e141e55151121e091e09fd1c0112112211fd756fd7571cf50010e05151101e10101fd1d10e310fd75851e00e411003e11e1001313fd75910e4be100b,0xe1121e1f2a1e1210e21001fd1c10e310010e23e1113083438132030e7303fd1c1050b8fd75603030faabb0e0bbfd75b1101013e013b51e1fd1dc1e1fd7571100,0x101010fd1c1313fd7590e23e182380e23020e030fd4f70e3330b8fd754300330030330e0faa0e1faa0b0303e2b531310e03fd75c30fd75d0b203010101fd4f80,0xfd66810e13b531313b503301fd1dc1e0fd75503fd1dc30fd1dc0fd75833fd759008cd0e1507020805020e360e05e00050e133030e030e2fd5020bb30300b8fd7,0x5e303003030e1c69b8c49cf2121fd503914149fd75e92729cf21219e3fac2929e001fd5060e33e013211814181121010e210e010e210e210fd1c10e130e23500,0xfd5080bb300b8f49303b503b530e03b4291fd760192214419f0121129e1c69b8c49cfb5b5fd5099f4999cfb5b59b5b5903fd1c10e230e010e13033b530030e0b,0x50b5b530032f49f01fac950107b15033fd7615927259fd75e2fac9141494fd7624959fd7639921215e1fd7644fd765459fd7665c6fd767772112f8552c6c6257,0x7f8555cf55921215c4951919e059e07721129929925779959e0192959fd7681151e39fd1de119114141151121e0419f1f112112211c6fd7691e0fd02751e251c,0x41e04141e0741e1919121199]) c l6 n6
 have l7_19:=lSF2 rd7_19 1420 rx6 (dH rP 1595 118 [0x21fd1df7959fd76a125121259e05e0fd1e0ba5e0fd1e19955115511557711cfcf5911955c41199597799f1f199119e0ba9e1599595e0fd1e2ba59e1551155115,0x57711cfcfc421129531239c4933913593e01323e793e008b00e1303020805020e330e05530030e3503e182380e23020e330fd1c10300355300300faa001b21b2,0x1e32121171512121221211257752e1141e0212121212212121212e2d74baba19b1d721ba4bafd76dfd76e30e26e2b06b00e56060e26fd76d3b0006b0b06b0b03,0xe060067767b06703306e0b0336e0fd76e3b03e06fd76f3e22b03fd519b0fd1ae3e0b8fd7703223e2fd771fd76f13606fd772bec23be3fd77326b06336fd77003,0x2b500fd51a0e0bb3030300cefd7743b530b530e23b40e03b4fd775fd77022f49fd7742e0fd776fd777bafd7786622baf69fd51bfd66bbafd73b2e1bab5b5bafd,0x7792e0bebe0be2b5b5b3be2e162b42062e43e3b43b43363b03b7b73b5fd77136fd1e33fd7733b5363b03e2b5b436b43b53b536b363f656e1b56fd51cb0fd66c6,0x363636b33fd73c66fd1e3b56b5fd779fd161d7d71414bad7fd12dd12fd77bfd77c4ba4fb152fd1612e2121d7d722fd77dc62fd77efd77f4fd78042e1fd7762e1,0x1212c6fb1fd781fb17f857c652fd776fd161bafd7821ba1fd783fd30dfd3951b21b2952fd1612e2121fd784fd785221fd7861fd7872e1fd7772e11212c69fd78,0x8fd1b9797c652fd7772e0ba2e0c62e2babad72e1baba22ba2e6c6baba2baba2fd778fd1e452e0ba2e1d7d72e8c6fd789c62fd7781e12121e341421e04191f1f1,0x171521f0cba12e1fd78bc61e021e2214141e022141e17191212fd1e5171729762e0fd66fba12fd78cfd78d11fd1d9144112121e071912121e5fd6701212f49f0,0x1f01d122f4975d15c6e1b8b82e1fc9f9ffd521fd671fd6ddfd73f2e3fd78f77d152f497facfd78fba9d1fd781fd788bafd78966cfbabafd78bbaf55fd522fd67,0x29ba9fd76dbafd740ba9ba9e0cfbabafd78cfacfd790d1ba5facbad1e2bafacc6c6bac6667ba7c6bafa0fd523fd673b1babafd76ebafd741baf01bae17ba7fd7,0x8dd1bafd779775775757575757e25575575575575757557575b1babafd39375e17b1f2db1f017557f01d1bad1fd779ba75750020e22200b00e022121221210e5,0xb050b00033230e1202232230e33030e582e1be8433120e0be050e220e1be0be2e00e2fd7910e0c20e4c250e120e02200202e1030e0befd7912e1882262e28282,0x202e1662668682bebe6fd79276765260020e22200b00e022121221210e5b050b0b3be06befd7920be06cfcf30be03be06cfbe6bebe6cf6becfcf33033003303e,0x1bebebabe221b21b22e3ba2e2121221212bebebafd7937ba7ba52ba066030036becffd793bebe6fd1d63303300330fd525fd67466fd1e6fd78c3e2be30bee306,0x6036036be757be6b1330330fd526fd67566bebefd1e7fd78d331e22121141e071be12121e021e021b21b21e32121171512121221211257752e1141e021212121,0x2212121212e10e030e43f0700fd5350bb300b8fd78f303be03be3035030e23f0700fd5360bb300b8fd790303be03be303b4b20fd79413e0182fd31402323d323,0x3030b0fd1e80300b20e411b8fd7953003bfe03bfb84bffd794bf2bfe43f7abfbffd407bffd6e033bfb8fd7963bfbf3bfbf2fd1e9b2fd316bd0031fd796034fd,0x7972f28f3d1fd796fd7951fd3183e1b0f03f03b0e03e0f03bfbfb02bfd32f03b02bf33bfbf33bffd6e1fd743b8fd7998008082b008fd799b2fd799fd79541cbc,0xb241fd79a4330102bdbd0320d323033b0bfbf3b8b13fd79a32bf33533bffd1ea33fd0d233f03b0fd6e33b8fd79c2fd1e917fd1ebfd3848008fd79c]) c l6 n6
 have l7_20:=lSF2 rd7_20 1420 rx6 (dH rP 1559 77 [0x1fd79d29d1fd130f9eb2fd79c4fd79ecbbfe1f03bfbf32bf2bfb8bffd79fbf2bfe83bfb8fd409bfe2fd6e4fd744b0bfb8fd7a0b0bfbfb0bfbf20d308fd7a12bd,0xfd7451fd7a00b00b2fd79f11fd7a1383d3fd39a02bc3d32031fd7a041fd79ecb2fa121332fd76f32bfb8b823c2323fd319fd39c22bff03bff033232fd74732,0xe0bf2e0fd76f2e1fd7a22e0f2fdd2e4332323fd7a3bffd7a43fd7a535bf2bf3fd7a63fd1a9bfb52bfb03bf3e02f0932bf33bf33b032e03e2223223e0bfe23bfb,0x8b1bffd7a8bf2bfe3fd53abffd6e533bfb8c63bf3bfbf3bf3bfe1fd1edbfbffd53bbfe4fd6e63bf33bfbf33bfcec6bf33bfbf33bfbf33bf3bfbf3bfe2fd1eebf,0xe4b8e12e0b82dd2e042b82fd7a22e1b877ceb82b8b82e6b82e7b52f2f2f2ffd796fd799fd79cfd7a02e3c677c6fd7702e6fcafd39d2e2fd7702e1b523b03e022,0x3e2fd04bb032e03e022332323e2fd7ab33fd1a93e0b03e02323e7233233fd7ac33b032e0322bfe13b5b53bf33bfbf33bffd1eeb03b5e03bf33bfb5b532322323,0xe188b0338322338432323e3bcbc2023e2223223e00e33322331b131320e130e0202303002230030e53322332f0932320e130e02023030022300300217b8c6030,0x3cec63303300303fd1effd7ad12212b8fd74822fd7aefd7afd12fd6de12212d3fd74922fd7b0fd7b1c62fd7b22f2f1f2f12e01b2b212e0112c677c6fd7722e4f,0xd31dfd39e2e2fd7722e1b5212132befd7b3fd540b0d2320b8fd7aeb82fd7b43e523e2be33b03d23b8fd7b0fd7b53fd7a31c21cfc2f1a0cefd7b13fd7b50fd7b6,0xe31c2cffd7a4cfc21fd1f00e1cf11cfc20e0fd5410e0f1ac20c200cefd7afce0e1fd7b4fd7a5133703d53fd0d5c63b53fd7a61332303b33b8fd7b2fd7b63b5f,0xd7adfd1ef3b50b8b503031e3fd1f11e24142121121e2219fd7b81175112112f0c1e241e52121121e221fd7b9fd7ba1175112112fd71c1cefd7b931d500fd71d1,0x10101c21010cf1e1fd1f01e1fd7ba11d5151e2f1a10011f1afd71e0ecfd5420e41cfcf10e1cf11cf0e51fd1f01e0fd7b800fd1f00ecfd1f20b21d5101e33e013,0x71e1b11e151133131317313fd71f13e22fd1f3332e032e0f2f2fd73212122fd1e9d5fd7bd00b8c603033b5fd7be00cec603303003e1b52282e1f09842e1bd88b,0xdfd7bd77fd7be62e0bcbc262e1bd2e1022bdbd2bdb520e312e1b01b121120e1b00e220e0220b0002e000200fd7a813e0132d50fd54c323d323003faa7fd7bf2f,0x1fd75efd7c0c6d19f49facfd7c1c679d1fd774fd19e2fd7c20e133fd7ad330e2fd54d0fd6ea300b8fd7c2300300f88c69cec42121d19b5b5fd54e9141499272,0x99d1fd77492121d19b5b599299f1f9b52b599b510e23e1118343813230e330e53003033b530030e030b400b50e3303b5b53030e02122fd7c3fd7c4f1bfd7c5f1,0xbfd7c622fd7c7d12fd7c82e01b2b212e0112fd7c0fabfabfd7c1fd775f1bf1b2e0fd7c9fd7caf1bfd7cbfd325fd3a0fd552fd677fd6ebfd74a2fd775f1b2f1bf,0xd7ccfd7cdf1b1e2fd7ce1e0fd7cf2121e0212112f1b112114412121e1419fd7d01175112112f0c1e6f1b121121e04fd7d1fd7d21fabfd7d312f1b1f1bfd7d411,0xb21b211fd5531fd67811b21b21b2122112fd761fabfabfd0d72f1bf2f221212f1b12fd7d512fabfab22f2f2fd7d61211f2f14411241e1719121e821441fd7d74,0x4fd7d8fd0dacbe1fd130d12fd7da2fd7c31fd7ce12e0fd7db44fd7dc2e0112c677c6fd77622fd0da2e3cbcb22fd7ddc62fd7de2e0fd7762e1b52121fd7dffd7e,0x11b2b21fd0dafd7e1fd7e2fd7e32fd326fd3a22fd7c41fd7cf12e01fd7e4fd7e512e01129779fd77722fd0da2e3fd7e6fd7e722fd7e82e1fd7772e1b52122fd,0x1b0f1bbafd19ed12fd7c82f1b2e4ba2e1fd1b02e0c62e1cbcb2e1fd7eac62e0fd7eb2e0b52121221fd1b0fd7d62fd7782fd7c52e7fd7782e1fd1b02e1cbcb2e2,0xfd7ec2e1b522fd7c8f0c212e2ba2e1f102b5fd7ed22fd7c6112112211b5b52e4b5fd328f7d2e1]) c l6 n6
 have l7_21:=lSF2 rd7_21 1420 rx6 (dH rP 2422 100 [0x17711279fd1e5b522fd6de2f0c12fd7cc1fd7d5121122fd7ae112b5b52e2ba2e2b5fd7ee2e5fcbf7e2e1fd7cdb522b5b5fd7c2b5e0fd19eb5f1fb5e32e1fccfa,0x3b5e3bab52e30e120e5c28282e1021330e1c20e320020e58322338431320e130202230030e312e1b01b121120e1b00e020220b0002e00020e43223e020030e03,0x3230300202230030e13223e020e030e2202303002230030e12c2c20e420e0220020220300fd1f60e13313030e030e2b50b530300b5b5303003030e13b03b0322,0x32fd7ac3b8fd1f73fd7b3323b43e0b43bbfd32bb03f67b022b82fd411fd559b0fd67b2b033b0323b83bbfd6f03f1323e12fd1f72e0fd7eeb5b4332b4233b5002,0xc2c20e42060b3002e0022030e121214e0212121211fd7ef1fd7f0441e07151212fd7f11fd7f21e39fd13211751122112fd7f312121b9fd7f111441c3424c3144,0x211297792fd7f4fd7d724c3e04b9fd5ec112121b9fd7f211441ba424ba144211297792fd7f5ba2ba44bab9fd5edfd6b3b9b9fd6c811711714541575757117757,0x514541571714e07171141414515414147117f01d1d1f01717121121242421fd7d7babafd7f6211297794422442121b9fd3622212241422fd77bfd7da2212127c,0x62211214b9412fd7f7fd7f8fd7f9fd7fa2112fd7fb77fd7fc14b941fd7f321214e0212114b91fd363414b91fd5ee414142112fd76377f852121e121e32121e14,0x141e321e0221e0415fb111751122112fd7fd1e521e04141e6241e17151212112e0121fd7f1b91144fd7feb9442112fd76477fd7ff2fd800fd7db24b9b9fd7fe4,0xb9fd5ecb9e1112121fd7f2fd0771144fd7feb9442112f8577fb12fd801fd7802fd7fe44b9b9fd5edb9fd802fd803b9e2fd804fd8051121219944515177fd764f,0xb1f85fd8062112442c6c62b9fd80259475754b9b9fd76655fd0d15151d05c6551511fd132f9951514e051515e0fd808fd809fd0d1fd80a5115d0fd80bfd80cd0,0xb94b9b9fd803414b91fd1244d0b94b9b945115d0fd77dfd7ddd05151711755b975757117757515b971714e07171b94b94145154fd0dbb94b9b947117fd0dbc6c,0x6fd0db7171212112b921214e0212122b92e4112e2b94b94142124b9b94f32b942112c6f32f32c621212112e0fd7dbfd80efd780fd80f2112c677c6442b944212,0x1b9fd80422b9b92e04422fd77efd7de2212127c622112e1fd810fd811fd812fd8132112fd81477fd8151fd7f3b921214e02121b94b9b9fd805414b91fd5ee4b9,0xb947b942112fd76777f852121e64e11414114411221e191712121fd7efa112421661bac31ba1ba2414bafd412aafd05afd6b6a1e199bafd7e1ba224ba1b92977,0x92bafd81622124fd7f0a11b1b11fd34344fd04b1211214297792fd817fd7e021fd3431afd413a1199fd782fd7e22124595c41e07449129ba9b12142112992fd3,0x4495917179511992e0c4112421fd345922121212241422fd7e39bafd7e0911242129e0fd818797951e221e32121e621e0221e29fd1b911751122112fd8191e52,0x1e821e271912121122fd7efa112121b1b11aa1fd81aafd81afd412aafd81bfd81ca1e199fd784fd7e6fd81d221fd81e1f9a297792fd786fd81f22121fd7f0a11,0xb1b1fd81aa11211297792fd820fd7e521fd81a1afd413a1199fd785fd7e72121595c411779b19b12112112992fd81b9591717951199292c4112121fd81c92212,0x12e1fd7e89fd786fd7e5911212129e0fd821797951e121e051e0c6c61e151e271e0c6fd8221e0212112e01fd1df171519fd8231e0ba11fd1df1e2fd0d91e451e,0xbafd7ea5151e29fd82411fd825fd8261155151f1f1e051e351e471e0bac61e2f01d111c6fd8271715175155715757571177575115115717115571711b21b211,0x51511b21b27117f01bad1ba7171e121121e22121e42e01e021f0c1e29fd82411f01d1112e1f1b1bafd7ebfd825c621e0f1bfd7eb22121e0ba1e3fd1f81e421e5,0xfd823fd82611b5fd82712f1b1f2f12214412e21129779112e2c622f1b1212e01b2122bafd7c8221212b5c6221fd7d412f1b1b2b21fd7c8ba2e0112fd828b5b5f,0xd82911fd7fd11fd81921211f06f062fd1f8121fd8221b21b211fd5661fd68811b51b22112fd76ab5b5ba212124242e34e02e5b94ba4242e04547424242e15775,0x2edfd82a711212159fd82a55c41e0441279221121129925911951199112fd7ec22fd82b52e1112121221e04142fd7d62e11121212c69fd82cfd82d797c651121,0x21551166551441e0211292292d1ba2b2b255117721121b2b21d1f01d1f0121125752e01151152121155225122151b21b211515117152112577522122124242e3,0x4e02e5b14b14242e045b9475424242e157752ef301212e0514142e3ba7572e0112ba9157592e1ba2fd82e224242e34e02e5b94b94242e0454742242b942e1577,0x52ef301212e052214142e5ba221129779221ba2f0c2252ef0052e1b1fd349b1fd3aa2e357752e557752e1fd7ed2ea521121211a1a11212117191212212112e01,0x212121211297792e212121212e2fd82f1c112e014412e011217792eb992e01215511661441e0211292292d1ba2b2b2551177]) c l6 n6
 have l7_22:=lSF2 rd7_22 1420 rx6 (dH rP 1094 9 [0x21121b2b21d1f01d1f0121125752e011511521211552212211b21b211515117152112577522122124242e34e02e5b14b14242e045b9475424242e157752ef301,0x212214142e3ba7572e0112ba9157592e1ba2fd830211fd1e514411ba1fd8311e02121e0c41e72e04242e34e02e5b94b94242e0454742242b942e157752ed1121,0x12212112e012121211a1a11212117191212211297792e212121212e61212214142e5ba221129779221ba2f0c2252e01212e114142e211297792212ef5052e1b1,0xfd34db1fd3ae2e357752e557752e1fd7ee2ea52ef409f9b9fd3af2e397792e597792ee121596c414417721129229299f1f992597799ba9e02e10e360e0228282,0x202e10e760e582e1c2842e10e92e10e32e00e220e22e10e150e022121221210e150e920e012e1c21b121120e52e10e122080fd8328bffd8323bfe03243232bf3,0x3bfbf33bf2e0bf32bfbf332e00e530e12283823023310e53503075057571221210e02200b20b201010120210e1122121120220121e02021001200b2b20b4b7b4,0xb7122102b7202210e0b20b20101002020012021122102202112022102121e02e1363b03e22363fd833323e2663622626fd58ab0fd68b2b0336323636323e12fd,0x1f92e0fd8306332233b550e253030e155303083820303233100fd1fa0e4350300340e1fd58e0e0823831320e5130e1cefd83130300303004813b133113313e21,0x3e0fd1363e1533fd41e314313e213e31c413e01133131e03fd04b1e03313313e0fd1a03e1533fd70e31fd1d931313e013e31e031e0331b131313e213e11c4131,0x31e0313e01e34811b21e1231fd1fb31e29fd13631351122313fd8351e5c4113fd1fb131e233b01332b21e121313e0112121e421e39fd1a031351122313fd8361,0x13e013113113113e01313e50e38322338431320e230e220e0223003e4b7335533233223003355322338080310e23e30011834381320ef2020e8122121120e514,8055222048]) c l6 n6
 have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 (LNa l7_6 l7_7)) (LNa l7_8 (LNa l7_9 l7_10)))) (LNa (LNa (LNa l7_11 (LNa l7_12 l7_13)) (LNa l7_14 (LNa l7_15 l7_16))) (LNa (LNa l7_17 (LNa l7_18 l7_19)) (LNa l7_20 (LNa l7_21 l7_22)))))
 have n7:1446=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 1446 rx7 (dH rP 4967 104 [0x6f310a60101001f3700aa10014f37c100a140e51661fbbf3811f4c66dc1c1146206b1006f3a01a1e0f3b14ac1121412f40f4a0b1100a10e21b1001f8a00f6c0,0xfb915b1f4d5b40e0f410b41f3cf4ef6dfbcf6e0e5124c114020a241c1221dc141212140e215220e112e00e06060101001200210e512212211f5b207700220121,0xe020210021001200120ed50e0b10e020e040e0b10e020eaf330e6f500ea363636360e1b10e26b1b16b1f4f0ef50f6f0e7f700ef30363636360e5f5c0e1f0e040,0x6aa6af5d0e82040eaf3c020e8fd2c50e4b40e04e06c3e0060406f310a60a0e0f3300f6f0a0e146a3a43f3d636b3033003b33f4204e1b34b3b3f5e4043004304,0xaa4af430340034003300330e24e004120244021f370a121ab60a05050f50020f700a024664f7111664b346b306b1006f7204a141f8b4a4e0b60b1400a40e21b1,0x1f5f00b64b1b600b64b6b60e23c503033dc0304343e023c533fbbf3833223e5043dc0304c53f3d33f71c5334c53436033003303133c5f8c1e061e7fba16161,0x612161e1041b30104113131616fd2d01141b11411fd2d133100313b10100313fd2d2030033dc34430e034dc430033431fb6334b13103300330313e0131331f4c,0x331f5b3e513e01e03e11331166fbd064b6460011466433033003306e222626cc2cc77626cc266b36e0cc31316fd2d40e03f00020606020e63f2103b30060e263,0x30e06fd2d54346be3310e53b1030e030b43040e130dc0e343b8fb6334b1313fd2d60e130e13bd020d30f3a020e4f5c0e0b403f4200f720fd2d030300b8f513,0x300121f8d121a11fbe11afd0e81fd2da11b1b191b1191fd2db11c3e2121f3b1a121a95159f4f129f5d1a92aaf431c3e011f8b1a119191919f8c11fd2d49b1b,0x199fd2d5f51991b1191f7319e10e03010101010e93f3c0e132030010e23e1113043b13413fd2dd0030e530e030fd2de3020e130b60e13e14b8340e030b10e130,0xe13020f2a0f8a020e320e0c900300f5f0e13b8f73030e2ac70af74b2ab60b2a04a4e00a0e0f5200f8e0a0e14c7a4f53b2b2c70b1b100c7f75f45fbf04b142424,0xb1b224b6b2f8f420045b150e14b6b6fd2e7004ab24b2f760b1400a400b2b100b2fc00e3ac20c2f77aab60b1040afc10aa04400fd2ec0a0e14bbc24c2bbc2bb0b,0x1b100c2fd2edc2fd2ee04e1b64b6b6fd2ef4045b15004b604aa4afc20b1a40a0a400fc3b1b1fc400f90fc500fd0ef0e0fd0ef00a3003f91c0ab60b1040c0fd2f,0x60ac00a0e0fc60440e04a343fd0f13fd0f1033003f153f1504e1b64b6b6f9240430e043004aa4af93034003a40a03300f1533f780e38c840f79a8c53f3dc53e0,0xc8f53c2c833b2b2f94c8f958fd202fd0e28660b1b100fd2fefaf0c5c56b2b26f96b3b3f97c522c52c8fd3012c233c82332fd202fc730a83840b2c8b2b2fd3038,0xb2b2fd203b2b284660b1b200fd304b201313e0b2b2c2b23311b2e066b2b3fd30512212112c233b22332b2b200a0e140e0303cd0e3b10b1b10bb080b20bb0e5bb,0xfd204f96bb60e2b155b15cdfd30650e5fd204fd307bb00bb008f00b3080808f000f7580fd2ed0e0f0000f000f150e0b38008b38e1b38b3b3fd308808b000b308,0xb0b3006ab4a80e18fd205fd2058fd205fc80b0800b08086860b0b000b0b00b366b30f1500f9800b360b0b3b0bdb330a83840e38fd30bfd203fd203fd0e2fd206,0x84fafb2b2fd30c0b1b106603f420bc3bd33bdf45c2bd3300bcb3fd0f5bcf97b3fd305b30b0b0006b0b360d322d32bdfd30d203300330fd206fd30efd206f15f1,0x5fc9bbbb0fd3100bcbcbd0e2bcb8fd311b0bcfd206b0fd312b0fd3130b0b00b0b3b3bcbdbd0bc0bc0bcbd0fbfbc0fd2ee0e0bd00bd0f150bce1bdbcbdbdfd314,0xbc0bcb00e0bcb000bcfd206fd206bcfd206f7a0b0bc00b0fd206bc0f150b0b000f15b0b0fd3160e0fd31700f15c54c5420442dc202a4e32442e044547424242e,0xa2d420422422b32e057752e1442e14e220252e00202e2042e042e0fd31842424242ea1f8f0a4e0b64101d4b3a10fd3012441fd3192fd31a124fd2074c14e010,0xfca515fd31c010fd31dfd31e1fd31ff3501f5e414b64e1144b6b61f8f441fd2ef414b614b61f9244b3fd0f94fd3011b31b3b3fd306b3fd208b3f35b3fd308fd3,0xdfd314b34fd2071fd20741fd207fd320fd3214fd2074fd2074fd2074f35fd3221fd3231f351fd3241f35fd325fd326f35004e1003dd3a0e144b82324432c0fd,0x3273fd31fc02003535004e00404040404b60fd2e740e340044b3343b33b3033003b330b34fd209fd2094fd209fd328034003fd20940f1503300f1533fcb0e0fc,0xc00f15b24b94b2fd32bfd0f8b2bab2b224b942b2fd32c4e0fd101b2fd32db2f29b2fd32eb2aaf43bac34c34c3c3b24b9b2f764afc24a4b9a4b9af934bac3c3fc,0x7b2b2bafd307bafd20abaf29bafc8fd30ef7abab2b92fd3184b9b2b9fd320fd32142b9f5a45b954b9b924b9b9fd32842fcdb2fd330b2f29b2fd331b2f29fd332,0xfd333f290e0c20c20e0400a0f020e0fc30e46fd33400fd20c00fd03922fd0390e0804f020fd3350e02f02fd32220e1f02050e3fad80fadfcd0b10e3b20e3303e,0xb2b2b1b20b2a808b243300bbb2f186b26b2b3b0b0122121120330b2b2fd336834b2358b240330b2e18b24b28b2b2f9ab20b20e0b1b2faeb1b20f15b2b2faefd,0x33800b1848b10ab166bb3b12b184384b1bbfd3398b1b1800b2b20faeb100303e0f17b1e0fc4b1b13300bbb1b0b0f0822f082bbfd3232bb0fd20e3b13500330b1,0xfd3300b2b20b1fae00a0e040060fce0e1840e1b2500b2fd20f00840b20e6b20b2b20e6122121120e5b2e00e0b20e1303e0b2b2f90b233083403a800b0b0fd33b,0x6b261221211203300330b222834b23fd31f824b2e18b24b28b2b2fd33cb20b20e1b20b1d8b20d8848faf0afaf66fd33d3d82d884384fafd8fd33e8fd210faf80,0xe0fafb1fd33fb1faf0fd340b2b20303e0d8fc0fc5d8c93c93f7800f15b0fc9b0fd316f2a22f2a2d8fd32420330d8023d83fcb0fd210fd3310b2b20f15fd3410e,0x303f040e4a0e140e1bb0fd31706b10f0822f082bbfd32520e5bb0fcc0e1804b1050e0b1fd332b100b1800b10b2b10e8a0e040060fae0e1840e1dab70fae080b,0x20fae0e4303da0e4bb0f9800f1422f142dafd32620e5fd211fd333fae0fd21100fae0fd3410e2ab20b2c30101001fcf00aa10014fcfc100a140a0e0fd10800fd,0x3430a01aa1fd3441b31b3b3fd3442141d4b3b30b1b100b3fd34501a1e0fd34614ac1121412fd347f4a0b1100a10e21b1001fd3480e015b150e11fd349fd34afd,0x34b0e4c80c300142c1002a140101001200210e5221b31d424122121b312207700220141212140e215220e112e000121e020210021001200120eefd34c0ef303a,0x3b83b33b30e3b30e340dd00b8aab8afd34d0e3a0e32040e7f9b0e1fd349020ef104e004120244021fcf0a121ab60f0705050f1c020fd34c0a024664f631166c3,0x44c3606b1006f9c04a141f7b4a4e0b60b1400a40e21b1001fd35200b60fd2134b1b60e0b64b6e0fd353fd3540e440e3fd3430ed463436360e9c304aa4afd3550,0xef40b60e7fd2130e533c5fd356fd303c5c8c522c52fd344c52c533c2233204fd184c30c5043c5c53f63c5c5c233114c5c54660b0b000b0b006116c5fd35711f9,0x5300434c301c5411fd214114b1110b0100b010331b21e633c2133231131e0c2331e161b3fd35811b00f150e130c30e04b0b8fd214b0b04b1b011fd3590e160e1,0xbdbd020d30fd345020e83f9c0e2b3fd3580600b8fd35ab000b000121fd35b121c311fd35c11afd10f1ba11b1b191b1191fd35d11c3abac3b9121fd3461c3121c,0x395159f30129fd34d1c3921c3bac3e111f7b1a11a919fd10c19fd3551a9fd35711ba9bab199bafd35a991b1191fd35e19e10e0b2010101010e93fd3490e1120e,0x310e43b60e1fd35f1161e0041b11411fd3600010e510e0b00fd3613020e1b00b60e1b066fd3624b8b040e0b00b10e110e1d8020f2a0fd348020e4f9b0e020e0,0x3fd3520e4c90b0b8fd35e010e114dc1c34e2144b6b61fd363441044b610fd363a44141414144fd216fd1144fd364fd36511f47f54f64a1c110f542fd369fd36a,0xfd111fd111f59fd36bf9dfd36dfd36ef594fd216141fd36f44fd216c1124412fd370f894fd2164fd2164fd2164f594e0fd3711fd3721f591fd3731fd374015fd,0x375510f5901fd376fd377fd37810f59fd379fd37af5920442b6202a44cc4c34e22442e04454742424202c12e0a442e14e220252e00202e2042242e1fd37b2577,0x52e142242242424242ea04dc0c34040404b60fd37c40e340040044004e0fd1fb343fd37d3fd37e03300f2133fd37f03a3f0e0e14fd218fd2184fd218fd380034,0x3fd21840f21443244be203300f2133fd3810be23fd37632befd3820f2100fd3830e03500354e0b2ab60ac30c3a0b2a04a4e00e84b142424b142b2fd3634b6b,0x2200b15450e1b6fd37c4b6004aa4fd384b2b2f9e0b1b100fd386fd387fd388fd38904ab24b2fd38a0b1400a400b2b100b2fd38b0e23c883433a8340303e023c5,0x33fd364fd36533223e5083403a833c53c8fd384338ce3836033003303b23e3cefd38c661e0221211266fbd656fd2192fd37d6216166b2086406c38663b236e1f,0xd38d6b28646866fd38e3360fd21a363fd38f060f21363fd390038433a3003840384830a3383b2fd21b338436033003303b23e0231331f47332fd37b3e713b2e0,0x3e1b233b2b266fba0684860c366866833033003306e22262f5462677fd21c2fd37e626e2f9e363b2f6966f656fd39330e130a8040e2353b13fd36935030b40e8,0x400a00300cd0030ce080b20f660e3ce33f6930e2cefd395300300360037363fd36a370330e233003036b108083030e0336f9f8386c233b2330330360032363fd,0x36b3203300330e283b3036fd38608088638363603303033f550e06fa08386be33b23303fd21a3033fd399338b3b38e2f00f9d8f00f000380e0380e380808f000,0xfd38780e780088fd21dfd21d8fd21dfd39a03800380838603300330be33be0f2100fa100fd39c303fd39d3bdf5538433a0e4384830a0083cefd21b33843b23fd,0x39e03303e0bd00323d33fd36d320330033fd37f330b40bc3bd03bdfd388bcce3bc3fd38d3f650330033f5530cefd39f3bebe3e0bc3b4bda0e3bcbdbc0fd3a00b,0xcb8fa23bcfd21e3fd3a23f7d03303f55f00bcbdbdbce2bdfd36ebcbdbd03bc0e03bdbc0bd00bc0bc0bcbd0fd389bc0e5bcfd21efd21ebcfd21ef7e03bc003fd2,0x1ebc0f2103300f2133fa30e0f6700f2142b2fd3a7b224c3b24b94b2fd3a8fd04bb2fd3a9b24e0fd11eb2fd3aab2f28b2fd3abb24c3b9c3c3a42b2fd36f4c3b22,0x4c3c3545c3f5a42c3fd3804c3c32c3c34c3e1b24b9b2fd38a4a4a4a4a4fd38cb2b2fd393fd395f9ffd119fd119f28fa0fd39afd39ff7ef28fd3acb2fd3adb2f2,0x8b2fd3aeb2f28fd3affd3b0f28c20e0fd03922fd0390e0c20fd3b18040e02fd371c220c2050e6c20e2400a0f020e16300c20e0ce80cefd3ac030e3b20e23b200,0x32313132033083433583433fd3b203300303b2b2080833fd21a3e1fd3b333b2b23b283438b23fd3b4b2030e03e20f213e0fd3b50]) c l7 n7
 have l8_1:=lSF2 rd8_1 1446 rx7 (dH rP 5465 60 [0x38433fd3b63323840384830a3e18b138003303303b100323f083fd372320335330fd21f03300303f17b1b13e2b1fd3ad03b20330e1b250e1840e260300b2fd22,0x84030e3b20e0122121120e6b200b20e0b2e00e0b20e03b200323131320330033083433fd3768343320303b2b208083e3b2b23b283438b23fa4b2030e1303e,0x18433fd3b83323840384830a3e18fd1fb380e033f7f330fd3ba3e0d800323f2a3fd373320330033fd38133020303d8fd38bc93e2fa3fd1fbfd3ae03b203e00e0,0x323f083fd379320e83058040e1300f040e430f670330b1fd3af300380030330ea3b70e1840e23030be080b20be0e130e0323f143fd37a320e230fd3830e2300d,0xa030fa100cefd3b0303003030e3600600640064020606f560a20e862e16226b222065006b3b3fa50642e164226c1b2d4240065e00e16b3b3fd3bd002a2e0fd3b,0xe0260022005200220e4b24340e2342232b2434b2c13d4220035350e13fa63fa70e1b2003020b20b2f680a20e532232b232b2322033003fa83fa902a2e0f57033,0x33003300330ed50e050e020e040e050e020ef3050ea522525520e5252e050020e820ef3020ef30323232320e8b30fa7002e30e320e32040e720e12040ef002,0x2f56022f680412024e212b6fd221020502050202020242242112b644b6077002204214124a4e0202400240e212001200b647500242b60e211fb4161b21e5fd3c,0x6151512121e104041121e021221141b1141121e00011750100112fd3c7011dc0440124112114b1110710021011d43b2131e433513321e521221e1fd3c900f110,0x6b3003fa80202020e93b30e1b0fd3ca0e020e32200b00e022424221210e5b050b00e0b00f5830fa70e642e1b04b121120e1b00e0f1100b3fa5003fa90202020,0xe8200220b0002e00020012121212112112212112e0121212112af0b122fd3be122f571221225122512e012e01b21b21a2121217191212e011fd3c9297792e212,0x121212e10aaf800aafd3cd041a2fd223024a4c10a05050fd3ce020fb20a0242242fb31f861f872fd3d3b6fd3d44b64b6b6fd3d505500fd3d6fd3d7044aa1a441,0xaf81fd3d94b1aa424b142b6fd3da02400240e01b12b10e11f822f830e0b60fd224455b65fd3dd0e0b60f114b6e0fd3defd3df0e4a0a0b1a04ae0c10e54aa4b64,0x4b60b1b100fd3e0fd3e104a4e0b60b1400a400b64b1b600b64b6b60e3aaf1c0f07afd3e204120244021f6b0a12155044020fd3e30a0245545115b64b64b6fd3e,0x405500fd3e5fd3e604a141fd3e74a4e0b605a40a0540e2fd3e815fd3e9001500b6455b65b400b64b6b600fd1260e0fd1260ac0fd3ea0ac0fd3eb04120244021c,0xa0a121220a05050fd3ec04e02242112b64b64b6fd3ed0b1b100caca04a141fd3ee4a4e0b6024002a40a0e11200ca12fd3ef00b64b1b600ca0b44c0b60e422824,0x2a824f71c8f63c82e3c52fb32e057752e11182282e0c8fd3f00520022061123c83b32e0c8f092e3c5c85fd226353552e03c83fd3f1216161e5f861e001a8140,0x1a814161616121161e061fd3f21161b3216fd3f31e1c11e1fd3f48141811fd3f51e3a8140108141fd219fd219115fd3f6112d211fd3f7fd3f8110f1c115fd3f9,0x10ca11fd3fafd3fb010a18418410a12811fd22711841130018438411a05100fd3fc101b21b21e5f871e151b21b2121e16131fd3fd13b31fd3fefd3fffd4001e,0x1d41e1fd4011e0c2fd228313fd402112d6313fd403120228428420a1182282e06dc052002206e12e362fd3d32e057762e21616e12e06f092e3665fd21c767562,0xe162fd40423044dcdc60c344344dcdc6c34e3c54b6c5fd3d44c5434be434e3623244326a306230353530303fd4053fd40630463436fd3f23fd3fd63e54fd229f,0xd2294fd229fd407434c2434bec233c2be33be3e1604b34b6446b304e262624462b3a60b3260bb565bb060b3fd4086b3df06b344644b34e1cc4b6ccfd3d54ccfd,0x3e44cc4fd125cc4b6ccfd3ed44664b36b3b3fd3fe6bb6bb6df6b364fd22afd22a4fd22afd4094bb4fd12a4fd22a4dffd40abbbbfd40bdffd40cfd40ddfdfbbfd,0x40edf00a00400a0040cd0cd050cd0e25050e65020801020e1840e1cdfd40f0e33cd3bb60e0f0afd410b1cdf0a5b15cdfd411f0a0e1fd4120e1cd0b40e2cd0fd4,0x130e06e27760705b17e0577606a874075864b16b1636366060e06566b176765828200212160fd22b3635066fd41483463586460b7363fd41505606b70686f006,0x86f006226020fd3d6fd3e02e0fd3e56b7626ca206a86406a8646fd3ff368b338f0066060e06fd41666f0e2626fd417828200212160fd22c363b4060b4363fd41,0x8066fd41983463b3864cafd41a06f1c6056fd41bbd6fd41c0abd84bd84fd41d0a008fd41e2fd2272dd8421123bdfd406bd84384fd41fbdfd420055066f72bcbd,0xbdf9cbcbdbdd322d3020fd3d7fd3e12e0fd3e6b7b7bd2bdca2fd3f3fd4003bdbcbd3bcbdb30660ddfd421d3bddd2d32bdfd422dddd00cafd423bd0fd22d3bd3b,0x40bd0b43bd3fd4240fd425ca124b9421fd42621214e01ae0212121211f8b4b91f7b4b91a21af81fd3d9424221fd3e745154b9124b91fd3ee422112b9fd4074b9,0x4c3b9fd409fd41055fb02fd416fd42121aa21212121b9b9f5af5a455b95fd4274b92b92f054b9e0fd428fd4294225fd42a244b644c124242f4a424c124242424,0xa4a424b6afd3da4a45424a42fd3f4fd4012fd41155fd1272fd417fd422225252e25c620f020f02020200200400a0040e220200fd3e80e050e36fd42b0c2f02c2,0xfd40a0502802e0f02fad2e2020b1b10e510e45050e2f020fd42c0e01b21b21e10101b11e171501a8140158141b212313bbf1c11611b11e1b11e15118141811fd,0x42d001010e010f6b3135011a8340e310b7313fd42e0212210ca11b7fd42f020228428420a262f1c82280e2110220b1f17b1f172e10202b12e015fd3e9717552e,0x13bb3bbfd412522b12e0b1b12e20e0110f170fd21f353502023f173fd43002200a0040040050605001fd22f0084010e1840e1150e4b20b201010e21010e5c211,0xfd40b1e1f3f1e1510e210e21050e210fd4310e01b21b21e10101f821e151b2121201281401a814313fd40c21121e1f101e12118141811fd432001010e010fd23,0x1313b40102313fd43301128340e41022120228428420a262fd43482280e325fd435220fd43611f5fd8fd352d82e10202f832e0577512e012fd3ef23d83fd40d2,0xfd4232e0d8f102e20e0110d80fd232353502023d83fd13702554b44b1b45b45b445545e2b75b7b14b14e254b6b1fd3dd4b14b1445545fd3f6fd4025b7b4b4b74,0xfd233545fd42745455b45b7004ca4ca440203fd4063b33b33fd4374422324432c0a0e33535004e004b60fd3534040404ca0fd3de40e2c92ca040c904242343fd,0x3f73203300ca3fd4183fd4240ca4f36242fd4280340043f36440ca03300ca3fd4333fd1370ca0ca0fd4380fd4390cac94b64c9cafd43afd43bfd43cfd43d4f36,0xf364fd137fd43ec9cafd43ffd440fd441fd442c94b6c9fd3544e2c94b6c9fd3df4c94c944f36fd1294fd3f1fd3f8fd403fd404fd413fd415f20f204f36f364f3,0x6fd4294f364fd135fd42cfd42efd430fd4310f040f0402050e22020e7a0040050043bb3bb0fd42506505e0b1b125255200280e120120e25050e2f040fd4380e1,0x8045050eaa00400400b7060b7020801020e1840e1b7b70e2da0da020f140e22020e53da3fd40efd41a0f6afd42af14daf6a2f142dac62050e12050e1b70b70e2,0xda0fd4390e222fb5242e242e2fd444fd4452e052e052eafd4462e2fd447c8c8fd44857752e8f092ebfb32e55fd44977552e1fd44a2e212e112fd44621fd44b22,0x6fd44c116fd44d2e0fd44e65626fd44ffd450fd45121c11e0fd4521c11e0fd45314c1c1121412fd454fd455121212121fb4f861fb5fd44b212121211f37141a1,0x4fd456fd45715fd45812fd4591fd45afd45b1fd45cfd45df1cf1c155fd45e5fd45f1f072fd4602ca1fd461fd462fd463fd464fd4651225fd4662e1141fd4672f,0xd227121fb54c11fd44bc11a14141fcf1fd4695515fd46afd46b12fd46cfd46d1fd46e2212e11221fd44b2fd46f2fd470fd47111fd472fd473fd47455fd1452fd,0x475fd476fd477fd47821fb51e0fd4791fb51e0fd47a121212121d4f8721212121fd47bfd47c15fd47d12fd47e1fd47ffd480125fd4812e0c1242e242e2fd482d,0xc2e052e052eefd46f26e157762e8f092ebfd3d32e55fd48377562e1fd4842e24e2626244fd44726f37fd485a626fd486b6fd487fd48865f2756fd489f2426fd4,0x8afd48bfd48c624664fd4476fd44cfd470fd47164b64b6446fd486fd48d6f276f246fd48e64fd229fd2294fd229fd48f4b64e0b64fd2294fd1514fd2294f24b6,0xfd3d4b6fd490fd491fd492fd493f24fd494fd495f24b6b64b6b64f24b64b6b64f24fd496fd497f244e262624462fd498fcf6afd44826fd486b66f07fd499565f,0xd49af1c62fd49bfd49c6fd49ddf24664fd4486fd44dfd472fd47366fd4864e0b64fd49e6fd1526df6fd49f64fd22afd22a4fd22afd4a04b64e0b64fd22a4fd12,0xa4fd22a4dfb6fd3d5b6fd4a1fd4a2fd4a3fd4a4dffd4a5fd4a6dfb6b6fd4a7fd4a84b6b64fd125dfb64b6e0fd4a9fd4aa4dffd4abfd4acdf5e0045202f0a402f,0xd4adfd4ae0fd469520fd488cd404fd4affd4b00f07f07020fd4b10fd4b202f0a55f0a5fd44efd4745fd48dcdcdfd49e5f1c5e00f070fd4b3fd4b405f0a5e0fd4,0xb5f0af0a5cd5fd4b605f0a50f0a05f0a0e2fd4b755fd4b800fd4b9500fd4ba55fd4bb00fd4bccdfd4bdfd4be00fd0900e0fd090677676576e15f1c575656f075,0xb76b76757e056fd23576757e24727472676755b17e2275727575755fd4bf77566fd4c0747564b7b76b7fd4c1675e075752755b772622626fd44ffd475fd47626,0x6f006f006fd4b36b762ca2cafd4c22e3f0e2e0fd4c36f0e262fd4c46262e264226422fd3d6f11fd3e02b72fd4c52e36fd46122fd4c6fd4c7fd4c8fd4c96b7fd4,0xca62ca6cafd4cb26fd4cc646fd49d642cab7b7fd4cd2fd4cef1cfd4cff1c656f07b75fd4d0fd4d1caddfd4c22e0d342fd4d22fd22722d3dd4c122fd4d3fd4d4f,0xd4d5fd46e22fd4d6fd48cbd4bd4fd4d7fd4d8fd4d9fd4b2b75f075fd4dafd4dbcafd4c2f0ed322d32fd450fd451fd477fd4782fd48ebde1fd49ffd4b4b7f07f0,0x722cafd4c22ca22dd2e0fd4dcd3dd2d32fd4ddd32d32e0dd22ddfd3d7f11fd3e12b72fd4de2ca22fd4df2fd4e0fd4e1b7b7fd4e2bd2cabdcafd4e322b7fd4e4b,0x72ca2fd4e52fd4e62c1c1fd4e7f4afd223f4a25252e2fd452fd4792fd48fb9b9fd4a0fd4b555fb02fd4c3fd4dc2f81f0bfd3d925252e1fd4e8fd4e955fd4eab9,0x2fd4ebb9fd4ecfd4ed225fd4ee224242f12424c14c1c1242424242fd453fd47a2b644b6fd4b655fd1272fd4c4fd4dd2b6fd3dab625252e1b6b645b642b64b6b6,0x425fd4ef2e2022f1c2fd4f002e2fd490f02f02fd4a10fd4b777500220042e0402e5f092e1022002202e2fd4f1fd4f2025020202020e0225220202200fd4f3775,0x2e0fd4f40e0202012212112fd49111fd4a257755f1c15155fd4f52b7b72155fd237115151fd2371e05122122145c11214125fd4f6121215b12252215155212,0x15f6b17511f6b1415142b71b7fd4f712e2752e052ca15e0b7fd4f812e1fd4f92e0f1c242e242e2f6bf5a2252edfd492f17f17fd4a35fd4b877552e4fd2382e3f,0x92ebb12e352e15fd4fa77552e1fd4fb2e40fd469750f077504152fd22f02154c11550a14041502202050fd4fc0212212112fd49311fd4a407700fd4c5fd4de0,0x151e051fd2391e050221020210e221522501200fd4fd17500fd4fe1fd4fffd5000020e0212212112fd49411fd4a5fd4b955fd23a2e31fd4611fd46e22121e021,0xf091e021212122122142c11214122fd50112f8221212e212122fd502fd50315fd50412212fd505112141a142e3151fd4fc2e5fd5062e0fd507242e242e2fd508,0xf112e15fd5092e15fd50a2e8fd495d8d8fd4a657752e1fd4df2e5f092ebf832e85fd50b77552e1fd50c2e25245545fd456fd47b50fd488fd50df1cfd50efd50f,0xf07b64b64b6fd4a70fd4ba5fd4bf5f270f270fd4c8fd4e004fd23b545fd4e8045244024b64e0b6045fd23b440fd174054002f6bf6b520a0e1fd4f35f6b5fd4f,0xa0fd4fd0fd502505e0044020fd5100fd511024455b65fd21f040b64b6b600f2e0fd5120fd5130f2e4fd23bfd1484fd449fd457fd47cfd483fd514fd515fd516f,0x27b64b64b6fd4a8f2efd4c9fd4e1f2e4fd23bfd23b4fd23bfd4e94fd23b4fd1744b64e0b64fd23b4f2efd4f3f6bfd4fafd517b6fd224b6f2efd503fd50bf2eb6,0xfd21fb6f2efd518fd519f2ef2eb64b6b64755fd51a755f1c447272447275757255b64e0725b7755247747557b644b65fd4bb75755fd152b7e14574754b64e054,0x4754475474755b17575757575755b65fd21f4e15b7b74b7b645b7755b775]) c l7 n7
 have l8_2:=lSF2 rd8_2 1446 rx7 (dH rP 4902 56 [0x5fd51b5fd51c45545e1b6fd21fb65b75b745545fd458fd47d5b644b6b7fd4cafd4e2b74fd233545fd4ea4b64e0b64545b6fd3ddb65fd5045b7b7b64b6b644224,0x2fd459fd47e22cae12b644b6fd4bcb7b7fd13d4fd23c242fd4eb42424b64e0b64242e2b6f11b62b72fd4fecacab62b72b7b6b64b7b64fd51dfd48cc0fd51efd5,0x1ffd49dc0fd520442e14422c0cafd521a2e2fd522fd511c05b75c0fd5234e12242fd45afd47f2b64b64b6fd4a9fd4bdb7b7f202cacafd4cbcafd4e32ca4f3624,0x2fd4ec4b64e0b64242442f36442cab6fd3deb62b72fd4ff2ca2fd5052fd50c2cab6b64b7b642ca2ca4e122cab7fd524b7fd5252cafd526fd527fd528fd5294f3,0x6f364fd50cfd52afd52bcae1fd52cfd52dfd52efd52f4f36fd1294fd44afd45bfd480fd484b64b64b6fd4aafd4befd4c1f20f204f36f364f36fd4ed4b64e0b64,0xf364fd135b6fd3dfb6fd4f4fd4f7fd4fbfd500b6b64b6b6452252552fd496f04f04fd4ab07700b7e0fd4e400f1c75750fd530252e055fd23d252502270202200,0x42274020e1272200220027522050fd51277500b7e0fd52400fd53174750405205020220b750fd4b2b7b70f07b7b7042202f14402b7b70fd4fc220fd511b7404b,0x7b7022055f1422f142fd466fd4812fd497dadafd4ac05500b7fd4cdb70b72f6a2e0fd4eef14f6a2f142fd4ef0225020252050e1252200522500fd51355b700b7,0xe0fd5250020505200aa6006c300aa640064c3060606f800a60a0e0fd12200fd5320a0e16e1b36b3b3fd5336006b10e06b3b3fd534064626264b3264b3b662006,0x5b150e16b3b3fd535006aa6afd5360b1600a600b1b100fd537fd5380e4c84f7400aa3400c8f7400a30b10b10c8fd3cd0ac80e834ce232b1432f64dc34fd53920,0x35350e13fd53a3fd53b003ce3b13fd53cfd53d3fd53efd53900330e03fd53f3fd5400b1aab1afd5410330033003300330e4f520e6fd3ce0e8a0ebf0855f085f,0xd542c250e0b10b10e3b10e25b15e0fd5430e02040eab1020e1b10ef80f8e0e6fb20ef00a0e4323b83fd544320e5fd5450e1b30fd53b002a2e0fd5460e82040e5,0xfd5470e34020e8fd5480e4b40ec40ea477475570e45050e34574750e42050ea5020ef50fd5320e840ea42242b2b220e8b60b6004a242fd5490e820b10eab6020,0xe6fd2240e4fd54a0e022c52dc3b3c532e2c52f09c525335233202042b6020422c5f53c5fd3842e2c52fb32257752e1114224220b0200220fd54b112e2fd54c1e,0x16b311fd53cfd53d1e0fd23e1e0c11101041401011dc151fd5421fd544121b21b21e4f861101041b601041b6151b21b21211fd54b1e021fd54dfd54e1141b114,0x11fd54f1e00011b0b1010011b0fd550003011b60104341131b3fd533113fd53e1e0fd23f1e0d41e033c2133210014b614b610012411fd240114b1110b0100b01,0x1b21b21e4f871e051b21b2121e1fd5511fd552fd5531e1fd554cc2fd3f022cc66fd5392e2cc2f096257752e20024b6242200114224220b0200220ccc7ccf9e2,0xe262fd3d32257752e21fd5511220e16b3003fd53f002fd241006f0e060e93b30e1b0fd55500c7f7500fd386fd387020b800fd3d6fd3e0020e9b0b60e1b0b6fd5,0x4dfd55200b00e0b8fd556424221210e5b0b10b00e0b00fd55730fd53b0e3b00b6b00b60e24b02fd2402b04b121120e1b00e2b3fd534003fd540002fd24200d3d,0xd0bd0e4fd5450e0b400f45fbf00fd388fd389020b800fd3d7fd3e1020e5fd54efd5530b000b8fd558b000b0001af12f121221aafd5361c3afd5411ab91a95159,0xfd543129fd5461a22121fd559121a21211b1b1212121211ab2f761ab2fd38a121af81fd3d91a21a95159fd124129fd5491a2e0fd54c11fd554295592fd556fd5,0x5822121212129920e0fd537030012001f10010e4fd5470e020e1340e1120b20b20101001f82010e91b60e11221121e0041b11411fd55a0010e5120ca0e020b62,0x20e02fd55b2fd55c42240e020b10e110e1fd538030022002f10020e320e0c900fc00fd38b0202002f83020e320e0c900b022010e3aa00afd55daafd55d0b1a0,0xb1ae0f800a0e0fd55e00fd55f0a0e1b1c7ab1fd560c7fd561fd562fd563c700b1b10e0c7fd564fd565fd5660b1b1c72a2b1b1fd5602c7b6fd567f8fc7200b15b,0x150e1c7fd568fd569fd56a00b1aab1afd56b0b1b100ab100b1b100fd56cfd56d0e2aafd55d00afd55d00a0b1a0b1ae0fd3cd0e8b1b1a2a2b1b1fd56e2fd56ffd,0x363fd570b6fd571200b15b150e1fd572fd573fd574fd57500b1aab1fd56efd576fd577fd578fd579fd57100b1b10e0fd57afd57bfd57cfd57d0b1aab1afd57e0,0xb1b100ab100b1b100fd57ffd5800e3a0ab1ae1fd2230e5b122b12fd581fd582205500fd583fd58402a2e0f0b0250022005200220ee50eb577575570e150e1505,0xe3757e050e42050e550e35020ef70fd55e0e8fd3ce0ebf0855f085fd585fd58650e0b10b10e3b10e25b15e0fd5870e020b10eab1020e1b10ef80fd55f0e8fb2,0xebb822b82fd588fd58920e5fd58a0e1fd5680fd575002a2e0fd58b0e820b10e5fd58c0e3b6020e8fd58d0e4fd58e0e02fd58f2dcc5fd560c5fd56e2e2f092fb,0x3257752e3d42e90252e00202e202e2fd5902e257752e9fd5912ef201c7fd5611fd576fd57711fd58111fb41f86c1101b6101fd363151fd5851fd5881212e112f,0xd59021fd5922e2fd59355c72c7fd594fd595fd59621fb41e0fd5971b1fb4a121b112fd598fd599121212121d4fd59221212121fd59afd59b0fd243155fd59c5f,0xd59d102fd59e0f111fd59ffd5a0fd5a1fd5a2fd5a31025fd5a42101f8f101b61fd562fd5631fd578fd57911fd58211d41f87fb5151fd5861fd58912e11b11fd5,0xa52fd240121d4b1a1fd592fb4105515fd5a6010fd5a7fd5a81fd5a92012e11221fd5922fd5aa2fd5ab55fd18f2fd5acfd5adfd5aefd5af21d41d411d4fd5b0fd,0x5b1121212122121212125fd5b222fd5b32fd445ccc7ccfd5712e2f092fd3d3257752e3fb42e90252e00202e202e6fd5aa257752efc00ef40f0a0e950e020e0b1,0xe0fd5b40e020e8b155b15fd593fd5ab50fd2430e65fd2445e0fd5b500fd2440e8fd5b60e9b10b107505b15b150e37500b0b10e1577575570fd2430750e3b0b0,0x757e0507707572757207b000770727572750b0707550e375b0fd18b0e0c7fd5640fd57afd57b02fd5830b8fd245fd3d6fd3e0f0e0e7b0fd56800b0fd5b7b822,0xb82c7fd594fd5acfd5ad20b0b000f110b0fd5b80e22fd2452e0fd5b902b000220b8b122b0b1220b020022022b0fd59f22fd5bafd5bb0f1100fd5bc0e0fd5bdfd,0x243b0500b05fd5befd5bfb0f11fd5b800b0fd5c0b0fd5750e2b0b12fd5c12fd24022b8fd246b1a22fd5c2fd5c3b0fd5a92200b05b0500b0fd5b8f110fd565fd5,0x660fd57cfd57d02fd5840b8fd246fd3d7fd3e1dd0e3fd58a00f11b822b82fd595fd596fd5aefd5af20b0b00e0b0fd5b80f1102fd2462e0fd5c402b0002fd2462,0xf110b0200f1122fd5c50e0fd5c600f11fd5c7fd5c8f12f12afd56bafd57ef81fd3d9f12a55fd5872fd58ba22fd5c92fd5ca2aa25252e2fd591fd597fd5b0fd5,0xb12fd5b555fd1892fd5b9fd5c4225252e25fd5cb20eaf5a0020e72e10e0fd2430fd5cc002e10e150e5202002e30e720e920edb10b101501b11b1500500b10015,0x1b10e11221211207705fd24315155fd5cd0b0b00151e05022102155a1215125fd5ce0210020220e31202e0020e02050f1115b05fd18bfd5cf0022b1fd4f22e,0xfd5d02e0fd2432e50e0225002e10e0b10b102202b12b120b10050e22e50fd5b6775002202e302200220e0220200220e02020ef3050ea50e050e12fd2470e15a,0x50e8122121120e5151e050020e920e9fd56c0fd57f01201f091f8220e3fd58c002001b60012122121120b0b000220221fd59f1fd5a922121e0202100221021,0x22a1212122fd5d10120020220e815002e4fd5d2ca2e0fd5d32e0fd5d42e50e2225fd5d522020fd5d62e00fd56d0fd58002202f092f8320e2200c902e5077002e,0xfd5c502e3022002200220e022020020050ea50ef00522525520e5fd5c60e150500252e050020e72050e320e55020ef80fd18b0e0fd18b0e020e0b10e0fd18b0,0xe020ef00b70e9b822b82fd5a4fd5b220e3fd5bc0e02fd2482e0fd5cb0020e250e420e250e51441441044104e314b61fd221414141414e22e14221122bb65626b,0x3b3fd5d7244121244121c11d410bb015e010201b3b3fd5d8104fd249141fd5d9424242422121212125fd5da2304e1104e2123244301c13d41230353530303fd5,0xdb3fd5dc3034414e314b61fd2214143414344223243213223e3fd5dd3fd5de34fd24a141fd5df43424342233123313e1040404040420240e340040044004e023,0x4313203300330323b33fd5dc32421412034003240244324412033002332012320e73500324e011c12121e6dc21212121e208081121e0212211814181121e00fd,0x24b11750102112fd5e0011fd3c608801281121184110710021011fb531231e323312331e621221150f0a0e010fd5e18040e03bb535e10ec50e07020801020e36,0xe05e00050026f0e326b3223fd5dd2e10e0330033082413b383416fd5e288020208082e0060e022828221212fd5e306fd24b7076526384fd5e41fd5e531fd5dc,0x2840880e082e1f098421120770622bddd32b3fd5d7223fd5de2e10e03300330bcbc0202e006202e3b524212124214241221214e02121212142b9f12421fd5d94,0x21fd5df1224215421542124212141412421a214141414211257752e212121212e10e11b70e1840e260fd18b020801020e120b73fd5da232e10e8200fd5e302e0,0x2002020e3dbf774340a0a0e034ce232b1432fd5e6fd5e73fd5e8fd5e920035350e13fd5ea3fd5eb0e1dbf7700a30b10b10dbfd3e20adb0e53ce3b13fd5ec3fd,0x5ed00330e03fd5ee3fd5ef0b1aab1afd5f003a30a03300fd5f133fd5f2003300fd1990e0fd1990b2fc10ab20101001f6b00aa10014f6bc100514005050e21551,0x5115fd5f3fd5f41b31fd5e8fd5f5b305500fd5f6fd5f701b1aa11b11fd5f814ac1121412fd5f9f4a05a10a0510e2fd5fa015fd5fb0e01500f6b0b6155fd5fb20,0xe0fd5fc0b41fd5fdfd5fefd5fffd600fd6010e0f460e0f4600124c114020a221b3221fd602141212140e215220e112e00e0a0a0101001200210e512212112077,0x220122a1121202100210e0120e0120e4fd2ec0e6fd3e30ef303a3b83fd6033fd6040e5fd6050e1b30fd5eb00b8aab8afd60600a0e72040e3b40e5fd5fd020e,0xab60e733030c55fd6070505323c2c5352252552c552332045b60504c2c55e033c5114554550b0b000b0b00c2115e4d051e061fd5ec1e501011b301011fd60816,0x1fd60312bb1e0041b60104151e1c21e051fd609fd60a1141b11411fd60b1e40011b0b1010011b0fd60c0fd19cfd19c30011fd60d31fd5e810e014b6410015411,0xfd24c114b11101b0b1110e0b0103e0c2131e6b21332c21e1331e2c21c2c21e3c2c22005ccfd60e25250e054b64500114554550b0b000b0b0077cc66fd5ed6226,0x2552662fd604cc2bbcc55677651c215e3d050e16b3003fd5ee02060fd5f6020e73b30e1b0fd60f0c2fd2ed00fd3e50e6fd609c200b00e0b8fd610b004b0450b0,0x51b0100fd24d0e5b0b10b00e0b00fd61130fd5eb0e1b00b60e34b05fd24cb0b04b1b01150b00b10e1b00e2c2fd24e003fd5ef020d30fd5f7020e2fd6050e0b40,0xc2fd2ee00fd3e60e2fd60ac20b000b8fd612b00b000b00b00e1fd24d]) c l7 n7
 have l8_3:=lSF2 rd8_3 1446 rx7 (dH rP 4557 51 [0x121fd613121a11fd61411a51511b1b19fd24f15fd615191511551aaf301c3afd5f0121fd5f81a129ab9129fd6061a921afc21aa11fd3e71a19a5159a19195115,0x95599fd610fd61299fd61615fd617191519fd19d9e0fd19d0e5fd5f10e5b60e4fd5fa0e9fc30eefd3e80e415510e151150e3fd19f0e01fd19f1e0fd6160e3b10,0xe7b0b1b10b0b14b6b040b1b0b1b0b115b1b0b110e2b0b00e0550b1b10b1fd5f2010101fd5fb0b1100b40b100b1fc40b1b1010101fd3e90b110e1155151150b0b,0x1b11e0fd6170b01001b00e1fd25003010101010e73fd5fd0e112f90010e6c211fd6181e001041b11411fd619010010e81b1010e0b00fd61a3020e1b00b60e1,0xb0fd61bb0c245b040e0b00b10e110e1fd25103020505020e120e0c90fc5050e5b055b000b0010e1fd24d006508081516e0773737e06e2d565864787651212332,0x12160036350600184684100600363fd61c01126d520880338375338436033030038438430e03305513e0b2373e173e355133223313e30e740e020e040e0fd61d,0xe020efa0b60ea463436360e74fd252545fd61e0ef2074549575754e07e22454275757994947459549a575454b959494755797799f3045459fd61e9d1d197e22,0x4542757579755979792459d1420eab60e0a0e220eb42240e0b30f4b002e10e8204004224220e740eff0a0e750e050e12fd61f0e14c10040ef905b60eb4774711,0x70e54514150ef508340308332e03e023e082383203300330300384384300323e32e0332233233fd2263e15336e0b2086406081212e23232e06d26e2b28642826,0xfd6201212332121600363b40600363fd6210600184684100fd2196fd2196656fd622110384830033832fd2543384360330033030038438430033b2b213e02323,0xe123e3b2b21332233133fd2283e1fd62333028482002682283303300330200284284200662e162e032326e12e7fd21c6fd21c76765260e2b40e5dc0e7b60ea40,0xe020e040e0fd6240e020ed463436360e74fd255fd2554fd255fd6250efc040e020e040e0fd6260e020efa0b60e8463436360e74fd256fd2564fd256fd6270ef2,0x24b949fd6282b22b24e02b2292e34b9429fd62994b99fd355424b99fd549494942a29a4242e0b2b229f2df2d92f05f0529fd6254b94c39fd6272b2292e34b94,0x29fd62a29929f5ab9f5a454b995b9fd62b9aa0eab40e0a0e220eb42240e0b30fd62c002e10e8204004224220e740eff0a0e7b30e0fd62d0e12fd62e0e14c1004,0xef00b60e7b6b60eb422421120e54fd257141fd62a0ef90b40b4050405050e2404040404b60fd54a40e145545fd622fd62350b4b404fd258545fd62b05400b45,0xe0600300640034060606fd3ea0a60e836363636033003b33f15034623264326b33fd62f620035350e1343b6006aa6afd6300330033003300330e4c04f9100aa,0x3400c0f9100a30b10b10c0fd3eb0ac00e834ce232b1432fd631fd6323fd633fd63420035350e13dc34003ce3b13fd6353fd636033003f213f210b1aab1afd637,0x33003a30a03300f2133fd6380e3b2fd2f60ab20101001ca00aa10014cac1002140e220e0212212112fd639fd63a1b31fd633fd63bb30b1b100caca01a1e0fd6,0x3c14ac1121412fd63df4a021002a10a0e11200ca1ca2fd259ca00fd63e0fd63f15b1fd6405b40e0ca014c0fd43ecab60e4c00c0010100142c1002a1400120021,0xe51221221b31fd6412e01120770022014121412121e0202100210e315220e112240e0120012e00e4fc60e6fd3ec0ef303b13f083fd6423fd6430e0b10b10e3b,0x10e2f08b1b1f08b1fd6440e02040e5b10e3b1020e1b10e4fd6450ef003203033fd6460303323e223232323e3043b6030433223323e0423432033003303133223,0x2231e061fd6351e501011b301011fd647151fd64216fd0f11e0041b601041e0211313121d2d21141b11411fd64811331e000313b10100313fd649003033fd64a,0x3033fd633313e213131313e3034b6430033431fd25a334b1310330033fd64b33003311331313e1133113113020c02fd64c0202e2cc66fd6362e5cc77fd64362,0x24b642001142243303300330fd0f1cc2e062231312e3121fd64d1a121221aafd6301c3afd637121fd63c1a121a95159fd6449ab911fd64e11a21211b1b12121,0x2f0512fd64f11af931aa11fd3ee1a11919129a2a221129b1b192f05f05221212f0512fd6501299203c9fd137b60c9340220c9303fd638010101c9fd2590c91c9,0xc90e0fd6450b0fd1374340c93e22c93c910e13fd13730fd1370c9f780c93010101fd3ef0c910e13231313203301c91e0fd65003300330232c52fd6518343c8f,0xd1843e02e5533523322b22c5082282e05252e13c83c562e853352332e032fd65222fd651a342232242e032353235323232323c83fd18432322fd653232e03e52,0xe753352332e53322332233223323e1dc44c342242fd654fd6522fd65555fd1a42fd656fd65724e124c1b6a4b645424b644fd25b242fd6584242424225252e25f,0xd659233c5243c8c532e553352332030c52fd6512323f79c532e5533523321e0221220b0200220fd65a112e1fd6512dc3f79c532e75335233232fd65b32e032e3,0x303532303032323032322fd65c232e03e52e43322332233223323e10a0a020b10ac10a20e5b122b12fd65dfd65b205500fd65efd65f02a2e0fd6600250022005,0x200220e23c83c53322332f0932b33e6b23fd65213fd65b33b21322323132b33e623131fd6613223e52231313d42c131231f091fd66123e6221231e3212113351,0x3323223212e03e32323121e0213321332233123313e12e6c122b32e2332233232e1336632e15336233232b332323e62323e5233223323e10e2dc0e0a0e920eaf,0x4b0e020e040020e8323232320e52e30efd050e050e020e040e050e020ef3050e8323535320e150e2252e050020e820e83fd2feb032e7b033b023322034302432,0x323223223e2233fd6623323f0e3d6302e433223232e0432342e0332e0332e13232203233fd663330353032322162fd65412fd65d21b21b2262fd446fd54b2fd5,0x902c5c8c5c81e02212e0b3fd66425252e1122131fd6612e257752e3fd25c2e1fd6652b3f092e23323352332b35fd25d353552e03b33fd666236fd653fd65afd6,0x5c336636226e2c233623323fd661b33232b3fd667b3fd6683e62362e03e56b3262b363322332c2b333b362b333b323e11221221e32121e3715121212e112e2fd,0x669fd66a2e7121e021f091e021212121212fd661212121215fd66b17512212fd66c12e10cd3fd65503033c8c53f9635530033b43323003e053535033b4330e03,0x303e0235335fd66d33223e453e3553553e0063fd65603fd65e3b3322be33be33fd1ad3232320330033033d6323e52e033223323e1fd25d3e153e0c83c533233b,0x433d60303e122332f09332fd66e33223e30bd3fd65703fd65f3f9732233d63232320330033fd662330b4323e3223223e02ef01b92fd6582a2fd66022f8cfc7fd,0x357fd38c2e2fd54c2fd591257752e3f222e352e052e6fd6652e257752ed3be3be03033b70303323e223232323e10da3fd6590303223e0232320330033fd66333,0x323e12232322323e21e06161e741616161261e2b30101e061e0616fd66f1e1b11e1fd6701e00011b0b1010011b0fd6710116121e806161216161e181411b31,0x161e0616fd672118141811fd6731e0fd674fd67511fd676fd67711c0fd67811fd679fd67a1e3221e0fb71e0c1151fd67b1fd67c121e0fd44b11fd5921e431fd6,0x6161b3212b3fd67d11fd2601e1fd67e11d41e1fd67fc2331be3311c2f4b313fd680112d6313fd681131313fd661b331fd68231fd2601d4c1c13e66131e633613,0x3636b33fd1aa16b3b33e3b33fd68331b31e0b3133c2133bec2b333b31beb333b313e112e01212e112e2c1c12e71e32121e37161212121e021b31e02121212121,0x2b3212121215b317512212b312e11616fd44efd5930cd0cd55122121125e0662bbfd6842553535e06556bbfd685fd1d4fd686b1bbf0a5b15bbfd687bbfd1d433,0xfd688bbbb003bb3b40bb003bb3fd6890fd0befd0be622626fd44ffd54dfd594266b366f00fd6096bb626d226e12fd0c92e0fd68a6fd0c9262b36262e2622622b,0x3fd1adb32bb2fd68b2e3b3622b3b3bbb36bbb362b306b3b3206b3b4b462e002d2bbd5fd68c2bbb366bbb3b3deb31661221fd68d2fb72de1c12112e1fd68455fd,0x68e66fd2d0b3b3fd38dfd450fd5950bd0bdde22de323fd67dfd6832e0fd685d5d5b326b3b362defd68fd3dedd2d32b3fd690dede33d2fd691b30fd24e3b33b40,0xb30b43b33fd6920bbbbfd693fd694fd695fd696de2fd6972fb722dede22d2fd6982e2fd699d5d5fd69ab3b3fd0c9de22de2fd3f3fd451fd54efd5962fd66fb3b,0xdb3fd672bdfd60ad5fd05dfd05d2d2d222de2e0fd69bdede2de2fd69cde2d52e0de22defd67dd6fd6832d52fd69d2d222fd69e2fd69ffd6a0d5d5fd6a1b32d20,0xb4b3d2fd6a2202d5fd6a3d52d211fd6a411fd6a52212211c1c11f89fb7fb6212121211b21b211fd4521fd59711a1b91c31b9151b21b2122fd66521fd67e2e2fd,0x68655ba2bafd68afd68ffd69b21f22fd67e21212121fd6a6fd6a7f30f30155fd6a85fd6a91f1f2fd6aa2f051fd6abfd6acfd6adfd6aefd6af1225fd6b021e122,0x12211f1d1e0c11c1e021212121161611fd4541fd59811fd6701b31b31fd673161616122b321b32e2bb65626b3b3fd69c21fd67fb321212121bbb3fd6b1fd6b21,0x55b35fd6b31b32b32fd6b41b3e0fd6b5fd6b61225fd6b722fd6b82fd6b92b32c12f4a2e0c125252e1fd2d1b3b3fd38e2fd3f5fd455fd54ffd5992fd60b55fd11,0x82fd620fd64822b3fd67f2fd68755b32b3fd690225252e25c62]) c l7 n7
 have l8_4:=lSF2 rd8_4 1446 rx7 (dH rP 4689 18 [0x162fd21912fd6ba2e00f020f02112e06fd6bb2e0c22e0fd6885221212e1f09fad2e5fd6bcfd6bd112e2c21521fd6be00757502002fd6bf2fd6c0022110101e43,0x13121bb1fd2621161b3bbd51e1b11e151e1c11e1fd6c133151e20fd2623135011fd1d013513510010b7313fd6c20212212d211d5fd6c31126fd6c4221fd21926,0x2bb12212e0bbf18112e30bb0f1711223232e0bb52e2bbb12e2332115bb0fd20e353502023bb3fd6c50221e36511551e0fd2631e0c11101011501011512151211,0x101e051e021fd68bfd69d1e1f3f1e151e451001175010011fd6c6fd6c7022110101e43131212e012112121e1f101e121e1c11e1fd6c833121e20fd250313b40,0x102313fd6c9011213b313d6100211221126fd6ca221fd6cb2e062e0fd6cc12212e0fd6cdd6225fd6ce225fd6cf11220d80d811223232e2fd6912fd69e2e0f09f,0x102e2332112fd6d00fd251353502023fd6d13f13025fd45cfd59a16160bb0fd674161655c25c25bb65255bb6bb6bbfd69ffd264fd6a61212cebbfd2645bb5bbf,0xd6b11bb1fd1dd2121c2c2fd6be1bb15e0112bbfd6d2215b3bb5fd20e100bb00bbbbfd6d3fd6d40f1abbfd6d5bb16161e3fd45d1fd59b11616101b3101fd67516,0x1616b36fd1b41b3b3fd66b1b36b3bb6bb66b3b3f1a6b3b3fd6a061fd2641e0fd6a71bb1fd1dd1fd13eb3fd2641b31b31fd264b3fd6b21fd2641f1afd6be1bb11,0xf4bb3f1a1fd6d01bbfd20eb3b4f1abbfd6d6bbf1ab30fd6d71b3e0fd6d8fd6d910156fd6da651fd219562bb122121125bb0112d55255b0bbb0fd676161677373,0x7e0bb656bbd55e0bbb1757551515335151bb5fd20e13515b3bbbeb73bb3fd6dbbed55d5516fd6dc61fd6dd566bb15515115bbfd20eb3f185d55d516161e3fd45,0xe1fd59c11b11b31b11fd67716161656515b351b365655d56b3b3fd6a161fd2651e0fd6a81b1b3fd265151b115b3fd6b315151fd680b35151d5b3b7b41b3e0fd6,0xdefd6df1b75b1b45b1b45b45b45e6b75b7b1b3b1fd38fb155b15fd3f9fd45fb1fd59d5b1b4b1b7b155b15b3fd6805b7b4b4b75fd2655e0fd6a9b15b155b45b71,0x6161e3fd4601fd59e116d21d22101b3101fd678161612e112b321b32e06b3b3d22e1bb6bb61fd2661e0fd6aa12121f2ab3f10121f2a12b3fd6b4121221211d6b,0x32121b3d2b3f0c2bb2d5bbb30fd6d71b7bbb3b7b41036131e3fd4611fd59f11336133210343014323131323e6221fd1d91e0fd6ab1332133214b3c1323412b3f,0xd6e1233123311d6b33e20b3f18353035b3b43d2b3f0c1661d2dede62e112212112e00fd6d255fd6e211fd462fd5a0b0b3b0fd6791616223232e0b36b3e0d2fd6,0xa26f0cfd6acb8b3f0c2b82b3fd6b51f0c1d233d21fd6d11b3fd6d3fd6d83b33fd6deb3b32d213b312b3d2bbfd6e3bb1661b3fd6a266b3b31f0cf0c1fd6d111d2,0xb3d2b3b4fd6e4bbbbfd6e516161e3fd4631fd5a111fd6711b31b31fd67a161616b36fd1a91b3b3fd66c1b36b36b3b3bb6bb61f0c1e0fd6ad1f06b3f0c1b31f06,0x1f0cb3fd6b61bb1f0c1fd681b3fd6bf1bb1bbb3fd6d4fd6d91b3bbb3fd6dbfd6df1b330b0434b003dd3b33230342232b8432d2d23d620303535303b3b33b3b03,0xb022b82fd3fafd464b0fd5a22b033b02d23fd6213fd6492d2323b83b3323e2d23b33fd6923b32f0c2e0fd6aeb83322f063f0c3f062d2233fd6c62d23fd6c93f1,0x32d23d23fd6e63fd6e73d2fd6e8fd6e9fd6eafd6ebfd692b3b3d2f06f0cf0cf06f13fd6ecfd6edd2fd6eefd6effd6f0fd6f1fd2d2b3b3fd390f06f0cfd05ffd0,0x5ffd3c7fd3fbfd465fd550fd5a3fd5e0fd60cfd61cf62f62f06b3fd1a9f06fd666b3fd681b3fd689b3fd1c1b3f06f0cf0cf06f0cfd6aff06f0cf06f0cfd6c0fd,0x6c2fd6c5fd6c7550bb0f041616223232e0bbe0d5fd6a3bb6565e0bbb125255221212332e0121bb0035350bb003bb3fd6e60bb001355351005252e0d551661fd6,0x8466d5122121120fd6d20be1b7010bed5b72255fd466fd5a40da0da223232e0bbd5fd68cd5bbfd1d8fd6b0f14fd1d8f6a2f142fd6b7c62255332255fd6d5003d,0x53b70d5003fd6e33fd6e7025523343133fd53e331fd23f331d431f4c3e61fd6f233003e11fd6f3331b13103300330331e03e11331131fd6f23841e001c8811fd,0x6f411841e0fd6f51fd6f61fd6f71c03e11e0b23e0b2131e633b213321e161fd6f8fd6f9113303133fd3fd331fd267331d431f473e0f4b3e0fd2283e0fd6fa3e0,0xd6338431fd18433831fd6fb3384313e71e03e11331e14300131fd1841c51e0fd6fc1e0b1110b0100b0103e0b2131e633b21332331e0b2331e1fd6fd1fd6fefd6,0xff113fd6f31fd6f43fd6fb1fd6fc3221d4d4c11fd682fb73fd70035353fd701323fd7023fd703323b2131e3fd4671fd5a51133b21332322321321fd6822fd704,0x23e3fd7053fd70631d41e0f2213321332233123313e353131335331fd267331d431fd7073e301303e11fd700331fd2683133f4b330e03301e03e1133113113e0,0xe750e12fb60e14c100fd1d00ef30fd4690e8353131350e51fd2681e0fd70800fd2680e8fd1d10e83fd6f53b03e175335b13533f4b3353e003e15513133b273e,0x173e55513323123313e50fd6f6303e15fd70133cefd2693fd67b3353003e0fd1a40330fd46afd5a6133b21353e153e5cefd70913322331313e50e7fd46b0ef30,0x353ce3fd67b350e050f4b0e3fd1a40e25fd2695e0fd70a0e02040eaf18020e1fd70b0ef603fd6f73b03e12fd70233b8fd26a3fd67c3e3d633fd70c3e00fd46cf,0xd5a713133b223e123e1fd70d3e0fd1ad3323fd1fbfd70e13323123313e1fd70f3e1fd7103e0fd304b03b022b82fd3fcfd46db0fd5a82b033b02d633fd64b2b00,0x3430b04323b83fd67c323e2d633fd71133d63f0e32302fd26a2e0fd712b83322332be432342e033c223fd71332d6203b332bed63d633fd714330fd715fd71635,0x3035fd717b43d6fd70c3303131332331fd267331d431fd7183e41313e11fd703331fd1f1313e4fd70c33d61e03e113311311330143410322341fd7192fb6321f,0xd1f14c11fd71ad2303535303fd70cd63b2131e3fd46e1fd5a91133b01332323131323e51fd1f11e0fd71b133213fd1f132d623312d633f1313e1fd71c2fd664c,0xc66cc2e4f092f096257752e112b2fd71d221fd71e1e022133233523321b21b2262fd46ffd5512fd5aa2122132261b357752e3fd26b2e1fd71f23352332b3fd72,0xb3fd668363fd6fd32232fd70436fd26b3e526b326b36b3b32e2335233236636226c2336233232363e5633223323e12fd7212fd66a1e3211f091b32171512121,0x2e01212e112ea1e3212117151212121e0212121212212121212e10cd3030033b43353003e15fd26c33b1f0a3bb033b4330e03303b213fd474fd5ab3e0231331f,0xd707332fd7223e353e153e3cefd7233c2c23e006303e175336b136033033fd25d033055133b273e173e555133223313e306303e12fd26d336f0e360330033033,0x23b3b33fd475fd5ac133b2323fd0bc33b3b3323e5fd7243e0fd1adfd725133223313e1f4b3e1fd7263e0fd6f8f003f00fd6fe32fd7053fd0bcfd1adb3b3fd0c9,0x3e203e00322fd0bc22fd0bc2fd3fffd476fd552fd5ad2c233c22332be33be2fd1ad2e0fd727fd0bc3322332be3232e033c22332e0332be3d633fd72833fd7293,0xe0fd72a3d6fd72433d633b43320303b2313e12fd267331d4331fd718332fd72b3e30bd303e12fd26e33d3dd3de0330033fd711330b43fd305fd3583fd477fd5a,0xe323f8433fd67dfd683323e4fd72433cefd72c3bebe3e2b4d6b432303fd72d3fd72e32fd72f2fd26732f84fd26f32fd730fd73132fd73223e2fd724fd1ad3fd6,0xf9bd3bdfd6ff32fd7063f84fd26ffd67dfd683de3e203fd70d33d60f8422f842fd400fd478fd553fd5af2c233c223322fd26f2e0fd733c233223fd26f32d6233,0xc22d633f13233fd73433d61fd735f1df1d1a1b91c31a2e01fd67ef1d1fd7085515fd709fd70a12fd70efd7121fd71b2211fd73611fd7372212211d4d42121212,0x11b21b21fd3c91fd4791fd554fd5b0fd5b11151b21b212e01fd67e2fd71f2fd72355fd1d52fd725fd727fd72cfd73322121212125fd73820f02c202e4c22fadc,0x22f18c221007175002201b22fd22812fd7392e011223c2322c222c25221212e03311233213312201303e115331b1310335330fd70b30033533533f1803301e03,0x3113e1133f4b3e1fd73a33113113d43313fd73b13e013e4d63e0fd73c3e0fd6bd33b2fd73d331fd2283e2231323e30f17303e122332b13230fd1d13e05003302,0x21323e123e1223313e10011531510e0110121e051e0f3f110175110e0c2101e1315511351e0fd2701e0d4331213321e351c2c21e23132201303e112331f10310,0x330033fd713330230033b333d63321e033113e113e123e12113113d43313fd73e13e013e6d233b2fd73f331fd7403323e0233231323e0fd7413e0fd742330d83,0x3e122332f103203303023e0f130221323e123e1f13223313e00f04303e125335b1350335330e033030033533530055133b223e123e1fd7343e1553213322323,0x313e503033b703033b73b2313e223131323e10da303e12c633f14f6a3d5033b7330e033fd7143300fd481fd5b223e1233fd72833cefd73832352353e22e18426,0xfd7432602682282e05252e36e12e557762e16e12e557762e362e2fd743a22b3242e242e352e052e56e12e757762eab3257762efc0b64b34e224c1b6a4b645424,0xb6442242b3fd71d2fd74455b32b3fd74524fd271242fd7464242424225252e25fd747226420026fd7432e01e0221220b0200220226e12e557762e16e12e55776,0x2e21612e1fd743b622b32e90252e00202e206e12e757762eab3257762efc00a0c3020b10ac10a20e5b122b12b3fd71e205500b3fd74802a2e0fd749025002200,0x5200220e23b3b032e7b033b023322034302432323223223e3b3332303b33dd32e533223232e042c132342e0fd74a2332e0332e13232203353323035303232205,0xcdfd74455005bbfd2625bb5e133600363b400330cc6cc6bbf69557762262552662bbfd74b2353567765e3cf5d22d2cc66cc2e4f092f092e1fd74b77fd74c6202,0xbdfd745220fd7482dede2e133033020b4323b30b3f65223232262e5b52ef21b9fd7462e1afd74922f1d2e352e052e5fd2d4babafd3932e357752e6fd71f25775,0x2ed020be2b70202e0cc66ccfd74b66fd1ab2e77202dafd74722002d52e133033020032350223232bb2e97220e1fd4ad0e3505010e350520e33e0bb35bb0e0fd1,0xd0fd74db1bbf0a5b15bbfd74ebb0e3bb0e2bb0b40e2bb0fd74f0e1b20b2010101fd4ae0fd5b41001400140e515515fd66d11fd7075bbb41c1155205500bbfd75,0x1fd1d01e0fd75114fd1d0c1121412fd752f8905fd1d010fd1d00510e2fd753015fd7540e01500fd2620f18155fd75420e0fd7550b41fd756fd757fd758fd75,0x9fd75a0e0faa0e0faa]) c l7 n7
 have l8_5:=lSF2 rd8_5 1446 rx7 (dH rP 5005 53 [0x50fd75b0e150fd1d03bb535e10e350b40e6500702050e050e63350e05e00e150e2224b624020a2e0c12e0b4242e240e225220e12e10e0bb0f6602020220220e,0x52e5fd7222077002202e302200220e0220e0220ecfd4b10ef103bb3b83bb3bb0e5fd75c0e1f0e0500b8fd272c6b8c6fd75d00b40e72040e3b40e5fd756020eaf,0x880ef20b70e12fb60e14c10e0fd75e0e020edfd4b20e83ce3b83fd6843fd74b0e3f490e0b8fd273c6b8c6fd76000b40e2fd2730e4b40e2fd7610ecfd4b30e330,0x2060bb020e1b40e0f49003b7bb330e230e0fd1fbfd76230be33503533be00f880e53b4030e430b43050e2335fd26c33b1f0a3fd76335030b40e130e4fd4b4003,0x20d30fd750020e2fd75c0e0b4fd685330e1300cefd764303003030e1f889fd765fd76659fd76792fd768fd769529fd76a5fd76b5fd76c5f0af0a9fd27455fd7,0x6d99c6599a9b99a9c39fd3079fd3959fd410fd4b59fd5b559e55e092fd74dfd7519fd708529f1ff1f929fd75d9fd760925fd686fd72355f305e09f1f9fd762fd,0x76499fd76e55fd76f99fd770599fac9e0fac0ef40fd4b70e650e5f180e4fd7530e7c255ce00b30e25fd688c250e3fd1e10e05fd1e15e0fd76e0e3b40e8b1b430,0xb43b4fd26233b33b4335fd2753b450e2330e0b100b100bb03050b10fd412fd4b80fd5b650e1355050b10bbfd7540fd1d1500b40b40353b13bb3503305fd2755e,0xfd76f03300330e2fd4b90e33020101020e73fd7560e13230e03e1fd1fbfd7703030b13f0a3353fd771030030e83b403030fd7720e430fd7733020e03e25350e,0x30b40e130e250e13020505020e120e0fd761030e13553003030e1f880075575575757557e227572757575b1babaf9f75e1757755a75755b9b1f2db1f0175575,0xf30575e1f1f5f01bad1ba7e22757275757575e075752755d172b1b3b1c22e20242b6202a242e357752e8b32d42022b32e05fd25d77552e242e042ef200252e00,0x202e202252e8101414101d475107214152fd77412154c11551075157010751b4701b21b21e3515117151b21b2177171b31755775b7c2c2b7151e051717171771,0x5751717157570e16b4003f00020606020e66406b30060e13b30e16be0060e06fd7751616be1610e56b1063383f0060e162262b06203300330e186b3686b03308,0x3403b36be6060e06fd7768686be66b2b0b006fd77760b06fd778b06363b03b4b43b8fd77936fd2763fd77a3fd77b3f493e0fd77c3ddf0ec136b363f556e1b06f,0xd4c2b0fd5b86b03366336363636b33fd72463e2b4b46fd276fd2766fd276fd77d633c263b336fd276c233c2befd77e33b3be3b33b433b4b3fd77f2fd780fd781,0x2fd782fd7832bafd7842fd785fd7862f0ef0e2d12c62e3bafd78722fd788fd789fd2d5bafc8bafa0fd39a2fd416fd4c3fd556fd5b92fd610d1fd12dfd12d2f05,0xf052fd775abab9bac3fd776b92bafd68afd725fd7272fd762bad1ba2f052f05fd77d2e3d12fd78a2e3bafd6ab22fd78bfd78c2f05d1d1fd78d2fd78ef30fd78f,0xf30ba5baf1fd15fd790fd791f05f05fd77d0e2fd22c00fd792020e560b330fd7930220c200c20e12202e3030e73b30e1befd79420e02e10e1fd7950e3c250c20,0xe2603002fd277006f0e030e7350e1be500fd4c50e2fd68bc200c20e0fd278fd78a2012120020212100fd1f60e5c250c2b3be062fd79602fd7972e0beb3b3be36,0x2b432fd1ad062b32e1be2ea33033003302bed63323b3232e0bee0fd7987be7be52befd77ebeb3b3be2e20242b6202a242e357752e8b42b42d422022b32e25775,0x2e1fd77e2242e042ef200252e00202e202eb520660be3fd1ad620036be2fd7992be6f0e33033003302e0b3befd4c6fd5ba1b21b26b3b3be6be2be2e0fd1bdfd7,0x8b121233213b323b3bee1fd79abee1fd79bbebe101414101d4beb41022141fd79c2fd79d121fd1bd4c11b3b310be515be010bed61d6201b21b21e3fd4c71fd5b,0xb11b21b21b212122121b312b3bee12bebe21fd1bd1e0fd78c12121212212121d62d612bebe20e2f493b703b7b40be0be0be0be0b4b40f493503b7b4b40bbf980,0x3fa10b80b80fd41afd4cd0fd5bcfd5e30e230b03bb3b83bbfd68c3fd728bb0330e1b8fd279c6b8c6fd78d03b430fd279be353be50fd79533b40be5335be0fd79,0xe35035b4b400fd4ce0eabb303300330e030e0fd27afd78e03300330be33be03300330be33be0e1b40e0f49003500f880e0fd79e003b40e13b40306b303fd39c0,0x60606fd4cf0fd5bd60e73b3006fd777363636b33fd729603300b303b30e26fd27afd27a6fd27afd78f033003306fd1d63b33b36fd27a03300330befd7983b33b,0x3befd79a0f8800fd79f03b4e03f88b3363b03e2b4b436b43b43b433b433b43b4b3f8836b363fd39d6e1b06fd4d0b0fd5be6b03366b13b33b16fd778363636b33,0xfd72a63b4b73b33b73b7b76fd27bc66c6fd790633be6b1353b165be33bebe53b335befd79b3b4b3fd77f5b15b15b45b455b455b45e2b7b45b7b4b1b3b1fd399b,0x155b15fd41bfd4d1b1fd5bf5b1b4b1b7b155b15b3fd7265b7b4e0fd77fb75fd27b5e0fd791b15b155b45b70340e03f21002fd24200d3dd0fd7a0020e3f5c30fd,0x7a10e333b8fd7a2331b1313fd7a30e13003fd31000fd41c0fd69330300b8fd7a430030030fd7a13840e38b0b8fd7a5b0b084b0b2b0fd7a60b0b00663e0bcbc3b,0xdbdb0e03e0bcbdbd0e1b022d32bdb0203300330fd694fd72d0660b8fd7a7b0b8f15b0e00e03b00e0332fd26e33d3dd3fd7a832033b4330fd22d33fd37f038430,0xfd1e80083b8fd7a933843b23fd7aa033033bc3bd3bcbdb0fd69530330b8fd7ab3bebe3e0b0040e130fd1e8001b0b8fd7acb0b01b1b011fd7ad0e1b00e2bdbd00,0x3b4020d30fd7ae020e83fd3a0fd41d0e2fd696fd72e0b000b8fd7afb000b0003fd7a2b0fd7a53fd7a9b0fd7ac322b8ddddc132fd7b0fd7b13fd7b2223fd7b335,0x353fd7b43fd779fd26d3fd30bfd311b03fa2b022b82fd41efd4d2b0fd5c12b033b02332323b83fd68dfd6973fd72f23e223fd7793fd27c22fd7b52e0fd7b6b83,0x3223fd7b732fd27c233c22fd27c33fd7b8233fd7b933fd27c33d603b0fd7ba330fd7bb33d6332fd26e332dd32033b4330fd7bc33fd6623b03b03e122332f0932,0xfd1f333223e3b032e03e2223223e01b2b21221fd7b02fd7b12f2f1f2f32fd1f331fd71a2e1fd7bdd5d5fd7befd77ad2fd312fd3a2fd4d3fd5c20bd0bd3d23fd7,0x30fd7313ded2de02022fd77ad22f2ffd7bfd3f2fdd2d32fd7c0fd7c1f2fd233d23fd7c23fd7c3fd7c40fd7c53fd7c63b40d20b43fd7c73fd6920fd7c8d21b21b,0x21e3fd4d41fd5c31101410141b21b21b21212212fd66e11fd7182d2b41c11022fd763d5d5fd1ef2d2d221f2f1e0fd7c914f2fc1121412fd7caf89121212f2f12,0xd21d6fd71a21212d21d22fd1f3d21fd7cbfd7cc0fd7cd15d5fd7ce5b4102d201b3d2fd6ecd2f0c102d5d523320b030332332fd26e33d3dd3d2033033fd7113b0,0x313e12fd7b2331fd1f1331fd71a32fd7cf3e3b03fd4d5b0fd6983e2b8fd7d03bebe3e0fd7a3fd7a6fd7aafd7ad2e4fd1e92fd1e9d22d232e032fd7cffd7d177f,0xd7d2fd77b2fd313f7d0bd2fd7d302fd7d42e00de2de32b423232fd7322fd77b2e1dd2e1fd7b62e133033020b4323b302323f13b52fd2d6fd30cfd359fd39e2e2,0x242b6202a242e357752e602c122b42b42e4fd72b2257752e242c12e042e0f892ef000252e00202e202eb0350e23b7002fd26e00d3dd0fd7d5020e1fd75c0e33,0x3b8fd7b333b8fd2733fd7bd3fd7d130b40e130f4900fd4d90fd69930300b8fd7d6303003030e1f880e333cefd7b433cefd27d3fd7be3fd7d23050e130b430fd7,0x7c00fd4da0e4fd69a30330030300cefd7d7033030033030030e2fd24e0e0b400fd7d80e9fd4db0ef303ce3ce3fd68e3fd74c0e050b40e3b40e0fd77c0e0cefd2,0x7dc6cec6fd7d90e02040e5fd27d0e3fd7da020e1b40e4fd7db0e6f180ea22fd7dcfd7ddfd7defd7dffd7e0fd7e12fd7b62f89fd7a4afd7a7b9fd7abc3fd7afa2,0xe2fd7bffd7c9fd7d0fd71b22fd7d6fd760d15d15fd7d7fd7d9f05fd77df052fd7e2fd7e32fd7e4fd7e52fd7e6fd7e72fd7e8fd7e92dddd2d12c62f0522fd7ea2,0xf51fd30ef7afd35afd39ff7e2fd421fd4dcfd558fd5c42fd612d1d1fd1302f05f0522fd68ffd69bfd72cfd7332fd764d1d1fd19e22f05fd77d2f0522d12fd7eb,0x2f0522fd7ec22d1fd7edd12f050e32e2c22fad0e0c20fd7ee30fd7ef0e02e10e1c2050c20e3fd22d00fd7f0020e1c20fd24e30fd7f10220c20c20e02202e0003,0xe2fd7f20e0b420e1200fd7f30e2c2053050e61c2252c21f3f21120c2050e1c20e3c203002fd27e00d3dd030e2fd7f40e0b400fd4de0fd69dc20c200cefd7eb2,0xb50e0200b50e1fd1f633fd692f13f0c3f133b33c9b03b0c932232fd7b83b8fd27f3fd7c2fd7c3fd1f33f132f133fd7613e0fd7db3b0f133b0f1333f13b33b33,0xf1332fd27f3f1322b4b433f13b4fd7f53b43f133fc9fd316b03fa3b022b82fd423fd4dfb0fd5c52b033b0323b83fd691fd69e3f1323e12fd27f2e0fd7ecb5332,0x233b50b030e13b5fd7b93b8fd2803fd7c83b5003b430fd7d80e03b430fd24e0f180bbfd31703f670b50b80fd425fd4e40fd5c6b50e53b53b83bbfd6a33fd734b,0x50330e03b430b30b5fd280b5e0fd7ed03b430fd28003b430fd2800fd7f333b400fd7f633b400b4b412f99421fd7f7afd2231aa21214e0212121214221fbe4b91,0xfd35c4b9124b91fd559421fd61445154b9124b91fd64e42b9fd7f84b9b9fd7f94c3124b91a42b9b9f5af5a455b95fd7fa4b92b92f054b9e0fd7fbfd7fc422112,0xfd76555fb12fd780fd7e222121212125c62fd7f7f4afd2232fd7fd2fd7fe2c1c125252e1fd7ffb9fd800b92b9f12fd559f0b2fd801fd80255fd803b92fd804b9,0xfd805fd80622fd6a4fd7362fd76655fb12fd781fd7e3225252e25c6212242b9f12421fd807421f89122a4215421542124212124212a21214e021212121141414,0x212414141414211257752e212121212e11b9a121fd7f7afd22312a21211b1b1212121211221aafd8081c3afd809121b91a121a95159fd80a129fd80b1a221ab2,0xfd32b1ab2fd3a8121fd4261a121a95159fd132129fd6281a2e011295592fd782fd7e42212121212992fd7f7f12fd2232fd80c2fd80d2aa25252e1afd80eafd80,0xf2fd426f12af0b2a55fd8102fd811a22fd6a5fd7372fd76755fd1b92fd783fd7e5225252e25c6211fd7fd11fd80c22fd0e5221fb71f89fb71c1c12fd281121fd,0x8122f1b121f1b1b21b21a1b91c31b911fd4e51fd5c91151b21b212e31122fd76b55ba2bafd784fd7e6fd7e72121f1d1f2212fd813fd814f30f30155fd8155fd8,0x161f1f2fd8172f051fd787fd818fd819fd81afd81b122121212125c62e5b9fd81c2e1af4a22f1d2e0fd2822e052e052ef20f892e552e3fd2dababafd3a92e357,0x752e757752ed11fd7fe11fd80d1f1dfb7221fb722f891d4d4212121211a1b91a1c31b21b211fd4e61fd5ca1151b21b212e1121f1d1f22121fd76a5515fd81dfd,0x81e12fd81ffd8201fd7e12e11122fd76c55fd1e42fd785fd786fd7e8fd7e922121212125c621151152121155225221515521211b21b211515117151a15151b91,0xb212211257755f3015155fd8212d1d12e012211215121521212e2752e052f0515e0d1fd82212e5b9fd8232e1af4a2e0fd8242e0f302e0fd2832252ef9052e1b1,0xfd32db1fd3aa2e35fd61577552e55fd76d77552ef2011511521fd812251155155221522521c62511b21b21a15151b9115151171919121fd76a75751f1f211297,0x792c6c6212151512e112751c62e112212121227922112112212112e1121c62e2121221b21b2112121151b21212121b91a122112c655c62e31fd7871fd7e12e01,0x2122122112121212e4151c62e9b9fd8252e1af4a2e0fd8262e0f892e0f102e15fd8272e15fd2842ef3052e4fd2dbfd32efd35dfd3ab2e357752e1fd64f2e2577,0x52e1fd7ea2ec52efe09fcd9fd3ac2e0b92f5a2a2fd8282e59fd61677592e4f302fd8292e39fd76e77592e652e752eb1151152121155221221155fd20f21211b2,0x1b211515117151a15151b91b212211257755f3015155fd82a2d1d12e05221515521212e2752e052f0515e0d1fd82b12eab9fd82c2e1af5a2e0fd82d2e0f302e2,0x52efd0b1fd330b1fd3ad2e35fd61777552e55fd76f77552e752e7]) c l7 n7
 have l8_6:=lSF2 rd8_6 1446 rx7 (dH rP 3191 91 [0x155fd2851a151b9151fd708751f1f751552e012751fd82e22115115212115522122121211b21b211515117191912211297792fd78afd7eb2e015225212122792,0x2112112212112e0121221221122f101b21b2112121151b21212121b91a122112fd77055fd2862e31fd6ab1fd71b2e01212e21212e5151fd82e2eeb9fd82f2e1a,0xfd8302e0fd8312e0fd8322e45fd8332e15fd8342ef80f73fd331fd35efd3ae2e357752e1fd6502e257752e1fd7ec2ed5225529525252552272272e37522759fd,0x3329fd3af255952977929929a75759b9255297792d1e0fd7ed29f3075759fd8352272272e3752275252952e29d1522f01d19c6229a9b99b99a9fd760f01d19f1,0xff01d122f01d19fd82e2e29552c6c629c62c62c62c6f6a2252292522529fd3339fd3b02fd42afd4ee9fd5cb29e129922fd6b0fd738295592d1fd78dd12d12252,0x29252252e095252e20e0fd8360fd837002e10e550e5204002e30eb20e0a0ea20e120ef21b60020ea2e10e0fd8380fd839002e10e150e5202002e30e720e920ed,0xa0a020b10ac10a20e5b122b12fd6bafd739205500fd792fd7f002a2e0fd8280250022005200220e5fd83600fd838020e4220e0c20e0220e250e12202e3020c2f,0x4b0e32e20e45050ea2e2c22fadc20b32e10e15050e5fd83700fd839020e0220e0c20e0220e050e122022030e320e4fd83a4340e2342fd83b2fb632cefd2874c1,0x32fd6bbc13d4220035350e13fd83c3fd7ef0e0fd33403020ce0fd42bfd4f00fd5cc20e532232ce32fd6bb32200330e03fd7933fd7f102fd2872e0fd829033003,0x3003300330ed50e6c10020ef4020e412210e121120e320e0121e020e320ef2020ef10323232320e5fd7f20e1b30fd7ef002e30e320e32040e720e12020ef20b2,0xb201010020200120210010010e11221022021125fd25d11550220022102121e02151e0202102e25fd83d020e020e11200212252fd83e0ee20ea2e10e12e10e1,0xfd7f30e250e020e02e30e720e6fd1f60e320eeb40e5b40e420ef5020e42e10e12e100fd7950e220e02e30020e220e9206034643035564326234623f186032303,0x53230303b43b43036b363fd3b36e156fd4f5b1fd5cd6b1336be336363636b33fd73a6335353e26fd288565fd82a633563355335533be3e12b12b12b12b12f4a2,0xe0c125252e1b1f9ab1fd3b42fd42dfd4f6b1fd5ce2b155b12b4b122fd6c1fd73b2b455b42b4b4225252e25b72b1b7b4b1b4b7b4b7b155b15b7b45b75b45b7b4b,0x1fd338b1fd3b5b155b15fd42ffd4f8b1fd5cf5b155b1b155b15fd6c3fd73c5b455b45fd2895e0fd82b55b455fd2895fd83e55b45b14b14e224c1b1a4b1b645b4,0x424b1442242fd6c4fd73d2b455b42b4b424fd28a242fd82c4242424225252e25b72366330646034622626fd4f9b1fd5d02b133623323223223263263223b3353,0xb453e0b43b4334223264326c13d4203b30353b45b4303b40b43b43b3b4fd83f302fd28b2e0fd82d63322332233523323e1225fd83d02e002e212e110e2220e0b,0x10e050fd1d170750120151520020200b20b201010120210e1122121120220121e0202100120e0545dc005a340fce0307050550570e8347232743275357200353,0x50e13fd8403500373535535700330e0330757e05035305033005335003300fd1fa0e050e850e05005c10050ef3050e8122121120e5151e050020e920ef3050ef,0x30323535320e5fd7f40e150500252e050020e72040e320e050e35020eafd1f60ef30b30e0fd8410e12fd20f0e14c100b70edfd4fc0e8323131320e51fd28c1e0,0xfd82e0020e250e420e250e95030012001f10030e250e020e1350e11210e221121e001011f3f1e150010e010e81201331133032083413e611318343813fd84213,0xf10331321030e430303fd2313033b43e1fd4330e33030012001f1001ca0e3fd5470343010e5323e1113013b13313fd8430030e53c930242dc202a343fd33bfd3,0x5f32e7c233c2233232d63422322432e03022303532303032323032323223223e323232e433223232e0332e033223e11e033103013323e0233113113fd1d93313,0xfd84413f103313213e01313d63e103fd2503033b43e1fd6c933d601303e112331f1031d2033033fd71333b31e03313323e02113113fd1f13313fd84513e013e4,0xf132034243032b32432e03422322032303532303032323036632e7fd618336233232323223223e323232e43322332233223323e11e13123121e0223312233211,0x22c13b213112121133b01332123fd8423fd8431231323e623fd8443fd8453223312e032121223e22353fd8463232e0fd8472fd8482fd8492fd84a2f4a2e0c125,0x252e1fd2ddfd33cfd360fa42fd432fd501fd55afd5d12fd61955fd1362f05f0522fd6c8fd73e2fd77155fd1a02f05f05225252e25d120e720ef30323232320e0,0xb30fd84b0e3b40e22e30e02040e520e32020e120e420ef503030012001f1001b70e1503510e23e111303013fd28c3313fd846030030e732035b64b64e224c1b6,0xa4b64542ca4cab6442242fd6cafd73f2fd77255fd1c42caca24fd28d242fd82f4242424225252e25b720a0a020b10ac10a20e5b122b12fd6cbfd740205500f11,0xf1102a2e0fd8300250022005200220e2366330646034622626fd506fd55bfd5d32fd61b33623323223223263263223e2b33b33b3d2334223264326c13d420303,0x535303b303b33b3d2f0c302fd28e2e0fd83163322332233523323d233fd84c330fd84d4fd84e0343fd33dfd3623ce22ce2fd434fd507fd55cfd5d42c233c2233,0x2322342232ce430fd6ccc13d42230353530303d63d63032232ce32fd6cc3223e3d63d632fd28f2e0fd83253322332233523323e1b1fd33fb1f7fb122b12fd435,0xfd509b1fd5d52b155b12b4b12b122b12fd6cefd7412b455b42b4e0fd7f522fd2902e0fd8335b4252b42e25252e2b45b7b420e750ef50323535320e05050e2505,0xe3252e050e02040e22050e65020e25020ef80fd3400fd3ba020fd1070fd436fd50a0fd5d620e5fd10722fd1072fd6cffd742205500fd1f6fd1f602fd2912e0f,0xd8340250022005200220e335b7b435050b0530533fd84c3533253520e135535050c90e0c90fd761303b4020505b7505250220fd3410302050550520e13235353,0x20330252e05032302023320e850e020e040e0fd84f0e020eaf180ecfd5300e8363636360e8b3006fd292565fd8350ef11b60e0a0e120e82e10e0b30f4b002e10,0xe5fd7f60e1204002e30e720efb150e050e12fd8500e14c10050e2b40ef5050e8122121120e5151e050020e920eb]) c l7 n7
 have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa (LNa l8_3 l8_4) (LNa l8_5 l8_6)))
 have l9:=lSF2 rd9 432 rx8 (dH rP 3186 3 [0xae1dc0c1b1a0ab1c10aaf310aaf370a0b40a0fbb0a0f380a0b4aaf4c0ae00b10b10af3a0aa0e5b1aab1f3bf40f8af6c0b1b100fb9f4d0b1aab1af410b1b100a,0xb100b1b100f3cf4e0e2aaf4caa4dc4dcdc4e1a4b6af6d4afbc4a4b6a4b6af6e4ae04b3fd2034f5bb3f33b3f50b3f18b3f15b3f4ff6ff70b34c14b64fd2934c1b,0x6f5c4b6b6f5d4b6b6fb84b4b6b44b6b6b44b6b6fd2c54b44fd293fd2934fd293f3d4fd2934fd20f4fd2934f15f42f5ef43f71f15f72f8bf15f15f5ff8cf150ae,0x1b60c1b1a0ab1c10aafba0aafd2d00a0b40a0f390a0fd2d10a0b40ae0c3e00b10b10afd2d20aa0a0e0fd21300fbd0a0b1aab1fd2d4b3fd2d5b30b1b100b3fd2d,0x60b1aab1af510b1b100ab100b1b100f8dfbe0e24dcb6ae04c14fd2964dc4c14dcdcfd2da4dcdcfd2db4dcdcb44b4dcfb84b4dcf734dcdcb4aa4dcc3e04e1a4b6,0xafd2dd4a4a4a4a44fd296fd21b4fd2def74f52f8ef53f75fd21afd21af21f45fbff8ffd2e7f214fd296fd2964fd296f764fd2964fd2204fd2964f21fc0f77fc1,0xfd2ecf21fd2edfd2eef21f21fd2effc2f210aaf0b0aafc30aafc40c12a0a2c12ab60a0b40a0f900a0fc50a0b40a0a020b1aaf910a2a0e5b122b12fd2f6fc6205,0x500f92f9302a2e0f780250022005200220e2af3a4b6afd2d24b64c14b64fd2234c1aaf91aaf79f944b64b6b6af954b6af6b4b6aca4b6afd2fe4ca4f12fd2274f,0x96f97fd301fc7b6fd3034b64dcb6fd304fd305fd306f1cf1ccafd307fd308ca4f12f124f12fc84c1b6f0b4b64c14f12b6f984f124fd22f4f124caae0fd30bfd3,0xcfd30dfd30ecafc9fd310cab6b6fb8fb84b4b6b6b4fd3114b6cab6b4d94b6e0fd312fd3134b4cafd314f7acac1f12fd227c1fd316fd317fd318fd319fd31ab6,0xb6fcafd31cfd31df1cf1ccafd31efd31fcac1f12f12c1f12fd320c1f12b6c1f12fd321c1f12c1fd22fc1f12c1caf79f0bf94fd322fd323fd324fd325cafd326f,0xd327cafd328fcbb6fccfd32bb6cafd32cb6fd32dfd32ecacafcdfd330ca0aa0aafd3310aafd3320c1b1aafd2980ab1ac1f0baab60a0b40a0fd3330a0fd3340a0,0xb40aaf6d0aafd2dd0ab1a0ab1a0ae0f79f94aafd2210a0fd3350a0fd2240a0fd3360a0f11b1aab1f9afd338fd339fce0b1b100fd33bfd33c0b1aab1afd33d0b1,0xb100ab100b1b100fd33efd33f0e2afd340afd341aafcfaaf0bf79f94f12afd343afd344afd345af11af0bf0bafd346fd347fd348fd349fd34afd34bfd243fd24,0x3f11fd34cfd34df11af0bf0baf0bf9baf0baf0baf0baf11f63f9cf7bfd352f11fd353fd354f11f11fd355fd356f114b6b6f124dcb6fd3574b6b6fd3584c14fd2,0x994b64c12aa4b65b44b45fb84b42fd3594b62b4a4a4e22a4b6aafd221a45424a442242fd35afd35b2fd35c55fd24b2fd35dfd35e24fd299242fd35f424242422,0x5252e25fd36020aa0aaf390aafd3610c1b1a0ab1c10aafd3620aafd3630ab60a0fd3640a0b40afbc0aa0b10b10af950aa0ab40a0a0e1b1aab1fd365f47f54f64,0xb1b100fd369fd36a0b1aab1afd36b0b1ab10a0ab100f9db1b1fd36d00fd36efd36f00fd24d0e0fd24d0404040404b60fd33540ab40a0b40b6b40e145545fd37,0xfd371505500f394b44b40fd3720b4b404fd29a545fd37305400c14b44c10fd29a054005500fd3744b44b40fd3750b4500aa0e2b40b40b40b404b60fbd404040,0x4b60fd33640e2ab40a0b40b4b44fd29bfd2544fd376fd377fd378fd3790b4b400d9d900fd37a4b64dc0fd37b4fd29bfd29b4fd29bfd37c0b4400f10400c14b64,0xc10fd29b0b4b400d9d900fd37d4b64b60fd37e0e2fb8b6fb80b40b60b4b6fd37f0aa0aa0aafd3800aafd3810c1b1a0ab1c10aafd3820aafd3830a0b40a0fd384,0xab60af6e0aa0b10b10afd2fe0aa0e2a0a0ab4b1aab1f9efd386fd387fd3880b1b100d9d90b1aab1afd3890b1b100aab10a0b1b100d9e0fd38a0e22afd38bb6f,0xd38cfd38dfd38eafd38ffd3902dcf3bf5bfd2d4fd2def0922f092f96fd316f9afd3462fd36555fd2262fd376f9e2f69f65f222c12fd2822fb62c12fd393fd29c,0x2f665b42b45fd3952b42f9f2f232b4f0922f09f55fa0fd399f69f652fd393fd39a55fd25d2fa1fd39c22fd2822e0fd39d5252e35252e25fd39e2f40b3b3f74c1,0xf1dfd23ec1fd2f6f97fd317fd338fd347fd35afd39fab3b6b3afd3a0b6f47fd370fd219fd219d2fd377fd386d2c1b3f1dfb7fb7c1f55fa0fd399fa2fd3a2b3f7,0xdb3fd29cf7df7eb3fd262b3d2b3fa3f67fd3a7b3c1f1df1dc1f1dfd3a8c1c1f1df0bb3f1dc1c1f1df1dfd3a9fd3aac1f1dc1f1dc1f1dc1d2fa2f22fd3a2fd3ab,0xfd3acfd3adfd3aed2fd3affd3b0d2fd3b1fd3b2f39f39b3b4fd3b3fd3b4b4fd3b5b3f18d2fd3b6b4d9b3fa4fd3b8f7ffd3baf56b3b4d2fa5fd3bdd2fd3beafa6,0xb6fa7dcf68af69f65fd282d4c1f22fa8f22fd29ef22fb6d4f22c1f0bfa2fd3a2f1dfa9f57fd3c5b4f4bb4fd3c6fd3c7d6b4fd3c8fd3c9fd3caf58d6b4f8af33f,0xd2d5f52d4f22fd23fd4fc6fd301fd318fd339fd348fd35bf54fd371fd228fd228d6fd378fd387d6d4f22e1d4f69f65fa2fd3a2f80fd3cdfd3cefb2fb3f4bf4bd,0x6f86f87fd3d3fd3d4d6d4f22f22d4f22fd3d5d4f22d4f22d4f22d4d6fd3d6fd3d7f81fd3d9d6fd3daf82d6d6f83fd3ddd62afd3defd3dfb6fd3e02b6fd3e1fd3,0xe2afd3e3b3f7df1d2c12fd29c2fd29c2c12fd393fd2822f185b42b45f392b42fd3e42f232b4f6cb3b3f8ef0922f092fc7fd319fcefd3492f6455fd21c2fd379f,0xd3882f0922b32fd393b3f7df80fd3cdfd3cefd3e555b32b3fd3e622fd29c2e0fd3e75252e35252e25fd3e820a0b60a0dc0f500f530fd29f0f0a0fd305fd31c0f,0xd34afd35c0e5b4e00c1fd29ffd29e0fb6f0ac10f66fd3e9fd3ea0f57fd3ebfd3ec0f18f180b40fd3ed0fd3ee0b4f0afd29ffd26cf0afd39af7efb2fd3e5b4f39,0xb4e00f180fd3effd3f00f0afd29ffd29ff0afd29ffd3f10b4fd29ff0a0fd29f0fd29ff0a00fd3f2b4b4fd3f300fd3f4fd3f500f880e0f88b1b3b1f75b155b15f,0xd306fd31db1fd34b5b155b1b1a5b45ab1b6b1b4b1b7b155b15b3fb35b4f39b45b4e1f18b4b7b4b4b75fd2a05e0fd3f65e2c15b45c15fd2a0b15b15e3fd3f75b4,0x5b45fd3f85b45b75b4b4b75b75b7b45b4b7b45b4fb9b3f4fb3f45fbff0efd2a1fd241f0ef92fd307fd31efd33bfd34cfd35dfd369b4b4fd22cb4d9d9b4fd3f9a,0xb3b6b3afd3fab6f0eb3fd26df0efa1b3fa3f86f87b3fd3efb4b4b3b4d9b4d9fd3fbb4e2f0efd2a1fd2a1f0efd2a1fd3fcf0eb4f0efd277f0ef10f0eb4f0ec1b3,0xfd2a1f0ec1fd2a1fd2a1fd3fdb4b4fd3feb4d9d9b4fd3fffd400b3fa4b3f23fd401fd402b4d9b4b4fd403b4fd404f39fd405f39b4b4b3f18b4b4fd406fd407d9,0xd9fd3fbfd408afd409b6fd40adcfd40bab4e0ddc1fd2a2fd40cfd29efd29efd26efb6ddfd2a2c1f0bfd40df23fd40efd40ffd410f58fd411fd412fd413fd3eeb,0x4e1fd414fd415d9fd3fbd9f4df6ff70fd2d6f8ffd2e7ddfd2a2fd242ddf93fd308fd31ffd33cfd34dfd35efd36ab4b4fd22db4d9d9b4ddfd2a2fd26eddfd39cf,0x67fd3a7fd3d3fd3d4fd3e6fd3f0b4b4fd24eb4b4d9fd3fbb4d9b4ddfd2a2fd2a2ddfd2a2fd416ddb4ddfd27eddf10fd2a2ddb4d9fd417b4b4fd418b4d9e0fd41,0x9b4e0fd41ab4b4d9f4afd41bfd41cfd41dfd41efd41ff89fd420fd421fd422f0be0fd284fd423fd424fd425f05fd426fd427f05f41f3df51f76f78fc8fd320fd,0x33df9bfd35ffd36bfd373f5af5af05fd37cfd389f05fd39dfd3a8fd3d5fd3e7fd3f1fd3f6f30f30f05fd3fcfd416f05fd428fd429fd42afd42bf05fd42cfd42d,0xf05f05fd42efd42ff050f420fc0020fad0a0b6fd430fb80afd431fd4320b60fd30bfd3220f6320f9d00fd2a30e2fad22fad0f66fd433f39fd434fd4350f182fd,0x3abfd3d620fd3f255fd25d00fd3fdfd41700c12fd2832c10fd20f2fd2832e0fd428025002202b4b40fd436f3f0b40fd4370f230b45fd438b42b40fd4360220e0,0xfd4390fd43a0b1f5eb1f77b155b15fd30cfd323b1f9c5b155b1b1a5b45ab1b6b1b4b1b7b155b15fd3acfd3d75b455b4b4f395b45b4b4fd43bb7b4b4b75fd2855,0xe0fd42955b455fd2855c1b4f0b5b45c15fd285b4fd43cb15b155fd438b45b45b45f3fb45b45b75b4b4b7b45b75b4b7b4b4d95b4b7b4b4fd43d5b42ab1b4b6fd4,0x3e2b4b1b4afb82b4b4fd43f2b4b4f392c12fd2a42b42c12b4fd2835b4b42b42b42b42b4b1f43b1fc1b122b12fd30dfd324b1f7b2b1fd36d55b4b12b4b12b122b,0x12fd3adf812b4fd3f355b4b42b4b422fd2a42e0fd42a5252e3b45b45fd440b42e25b4b7b420a0b60b60a0f575f390f185fd4410c15fd442f3ffd2a50fd20f5f3,0xfc1f0b5b4b40fd436fd2830b40fd4430fd4440b40f710fd2ec050f3f0fd30efd3250fd35250e5f3f55f3f5fd3aefd3d9505500fd3fefd41805f3f5e0fd42b05f,0x3f50f3f05f3f00fd4365b45fd440b40fd445500fd1f60e0fd1f6f3cf72f8dfd2edf1022f102fc9fd326fd33efd3532fd36eb4b4fd2312d9d922afd446b6fd447,0xa2b6f1022f102fd3affd3da2fd3f4b4b4fd2502d9d922fd448fd449fa4fd44af582fd44b2fd2a62e0fd42cf102b42e0fd2a622d92c1fd2a6f0b2fd2a62c12fd2,0xa6fd44cfd44d2b42fd4452d9b42f232b42b4b42b4b422fd44eb4b4fd44ffd4442b42d9f232af23f23b6fd4502b6f23f23afd4512f23f23fd4522f23f23fd4532,0xc12fd2a72f232c12b4b42f235f23b4fd4542b45f23fd455fd4562f23d9f4ef8bfbefd2eef1022f102fd310fd327fd33ffd3542fd36f55fd2322d9e0fd38a2f10,0x22f102fd3b0f822fd3f555fd2512d9e0fd41922fd2a72e0fd42d5252e35252b42f232fafb42d95b4fd45720f5f0fd2ef050b10fd314fcd0fd35550e6a0b40a0b,0x6b155b15fa5f83505500b4e0fd41a00f395b45b40fd4585fd2a85e0fd42e05b450fd2a805b100c15b45c10fd2a80fd43955b400b4500fd4595b45b40fd45a0b4,0xb40b40b40b4b40b4b40a0b40b60a0fd3eeb7b40f18b7b40c1b7b40fd20fb7c10f23b7b40fd444b7b40b4b40b4b40f8c0fc20c60f6a0f7afd3300fd356fd3600e,0x5f6ac6c6f6afd39efd3bdfd3ddfd3e80b7b700b4fd403b40b4f6afd2a9c6f6ac6fd42f0b7b4b70fd2a90b4fd2a9b40b40fd43ab7b7b400b4e0fd45700b40b40b,1204]) c l8
 have l10:=lSF2 rd10 31 rx9 (dH rP 64 77 [0xf31f37fbbf38f0bfd2aafd298f0bf4cf3af3bf40f8af6cfb9f4dfb8fb8d9f41f3cd9f0bfd2aafd29ef0bf4ef6dfbcf6ef5bf33f39f39d9f50f4fd9f0bfd2aafd,0x2aaf0bfd2aaf6ff0bfd2aaf0bfd2a5f0bfd2aaf0bd9f70f5cf5dfd2c5d9f3df42d9d9f5ef43d9]) c l9
 exact lSr2 rB l10
def T_raw:=17298888096424262673
def wit:Circuit:=⟨[⟨.or,[0,3]⟩,⟨.or,[1,6]⟩,⟨.not,[7]⟩,⟨.and,[6,4]⟩,⟨.or,[1,5]⟩,⟨.and,[2,3]⟩,⟨.or,[11,8]⟩,⟨.or,[3,9]⟩,⟨.and,[13,10]⟩,⟨.and,[4,5]⟩,⟨.not,[15]⟩,⟨.and,[14,16]⟩,⟨.or,[17,12]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=0) (p1:=8) (p2:=40) (p3:=56) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_128084__k13
theorem PEqualNP.Outside.V_meta_128084__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128084__k13.upper, PEqualNP.Outside.V_meta_128084__k13.lower⟩
