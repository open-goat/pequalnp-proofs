import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129018__k12
open PEqualNP.CircuitLowerBounds
abbrev aH:=BitVec 64
abbrev aR:=Fin 64
def zero:aH:=0
def dj:aH:=BitVec.allOnes 64
def fv (a:aH):aH := ~~~a
def bA (d:Nat) (a b:aH):aH :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aG (a:aH):Prop:=a ≠ zero ∧ a ≠ dj
def aI (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dn (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aJ {u d} (h:aI u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eZ {u d} (h:aI u d) (a b:aH):bA d a b = bA (dn d) b a:=by
  rcases aJ h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dn,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gt {u d} (h:aI u d):aI u (dn d) ∧ dn (dn d) = d:=by
  rcases aJ h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (az:aH):Nat → Finset aH → Prop
  | 0,S=>S = {az} ∧ aG az
  | k + 1,S => ∃ (U:Finset aH) (a b:aH) (d:Nat),aI u d ∧ S = insert a (insert b U) ∧
      aG a ∧ aG b ∧ a ≠ b ∧
      bA d a b ∉ insert a (insert b U) ∧ Live u az k (insert (bA d a b) U)
theorem Live.stop {u} {az:aH} (hp:aG az):Live u az 0 {az}:=⟨rfl,hp⟩
theorem Live.binary {u} {az:aH} {k:Nat} {U:Finset aH} {a b:aH} {d:Nat} (hd:aI u d)
    (ha:aG a) (hb:aG b) (hab:a ≠ b)
    (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u az k (insert (bA d a b) U)) :
    Live u az (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {az:aH} {bg : ∀ (k:Nat) (S:Finset aH),Live u az k S → Prop}
    (stop : ∀ (hp:aG az),bg 0 {az} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aH} {a b:aH} {d:Nat} (hd:aI u d)
      (ha:aG a) (hb:aG b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u az k (insert (bA d a b) U)),
      bg k (insert (bA d a b) U) tail →
      bg (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aH} (h:Live u az k S):bg k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dw {u az k S} (h:Live u az k S) : ∀ a ∈ S,aG a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gz {u az k S} (h:Live u az k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bA d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aR) (a:aH):Bool:=a.getLsbD i.val
private lemma ba (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bq (i):bit i dj = true:=by simp only [bit,dj,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cq (i) (a:aH):bit i (fv a) = !(bit i a):=by simp only [bit,fv,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bY (i d) (a b:aH):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aY {a b:aH} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cw (u:Bool) (a:aH):aH:=if u && bit 0 a then fv a else a
theorem gE (a:aH):cw false a = a:=rfl
theorem iP (a:aH):bit 0 (cw true a) = false:=by
  cases h:bit 0 a <;> simp only [cw,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cq,Bool.not_true]
theorem fM {u} {a:aH} (h:bit 0 a = false):cw u a = a:=by simp only [cw,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem h7 (a:aH):fv (fv a) = a:=by simp only [fv,BitVec.not_not]
theorem gj (a:aH):cw true (fv a) = cw true a:=by
  cases h:bit 0 a <;> simp only [cw,cq,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,h7]
theorem fO {a:aH} (h:aG (fv a)):aG a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fP {u} {a:aH} (h:aG (cw u a)):aG a:=by
  unfold cw at h
  split at h
  · exact fO h
  · exact h
def bU (d:Bool) (a b:aH):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aH):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem gF (d:Bool) (a b:aH) :
    ∃ e,e < 4 ∧ cw true (bU d a b) = bA e (cw true a) (cw true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aY
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cw,bQ,ha,hb,bY,cq,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aH) (g:Gate):aH :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dj
  | .or=>xs.foldr (bU true) zero
  | .not=>fv (xs.headD zero)
  | _=>zero
def bN:List Gate → List aH → List aH
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aQ (w:List aH) (v:aH):Prop:=v ∈ w ∨ ¬aG v
def cM (u:Bool) (w:List aH) (v:aH):Prop:=aQ w (cw u v)
private lemma e8 (a:aH) :
    bA 0 a dj = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dj = dj ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dj a = a ∧ bA 1 dj a = dj:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aY <;> intro i <;>
    simp only [bY,ba,bq,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma h6:fv zero = dj ∧ fv dj = zero:=by decide
private lemma cS {w:List aH} {a:aH} (h:aQ w a) :
    a = zero ∨ a = dj ∨ a ∈ w ∧ aG a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dj
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cL (u:Bool) (w:List aH) (z:aH):Prop :=
  ∃ d a b,aI u d ∧ a ∈ w ∧ b ∈ w ∧ aG a ∧ aG b ∧ a ≠ b ∧ z = bA d a b
private lemma fV {u w a b} (d:Nat) (hd:aI u d) (ha:aQ w a) (hb:aQ w b)
    (no:u = true → a ≠ dj ∧ b ≠ dj) :
    aQ w (bA d a b) ∨ cL u w (bA d a b):=by
  have rz:aQ w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aQ w dj:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=e8 a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=e8 b
  by_cases he:a = b
  · subst b
    left
    rcases aJ hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cS ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aJ hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aJ hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cS hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aJ hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aJ hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dy (a:aH):cw true a ≠ dj:=by
  intro h
  have:=iP a
  rw [h,bq] at this
  exact Bool.noConfusion this
theorem ej {u w a b} (d:Bool) (ha:cM u w a) (hb:cM u w b) :
    cM u w (bU d a b) ∨ cL u w (cw u (bU d a b)):=by
  cases u
  · have e:bU d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fV (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cM
    simp only [gE] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gF d a b
    unfold cM
    rw [eq]
    exact fV e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dy a,dy b⟩)
theorem bV {u w} {v:aH} (h:v = zero ∨ v = dj):cM u w v:=by
  refine Or.inr fun hp => ?_
  have:=fP hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c9 {u} (w:List aH) (i:Nat):cM u (w.map (cw u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem ia {w a} (h:cM true w a):cM true w (fv a):=by
  unfold cM
  rwa [gj]
def aT (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gQ (u:Bool) (w:List aH) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aT g = false) :
    cM u (w.map (cw u)) (gv w g) ∨ (aT g = false ∧ cL u (w.map (cw u)) (cw u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cM u (w.map (cw u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dj)) ∨
      cL u (w.map (cw u)) (cw u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dj))):=by
    have unit (v:aH):bU d v (if d then zero else dj) = v:=by
      apply aY
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bq,Bool.and_true];simp only [ite_true,bQ,ba,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bV (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (c9 w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact ej d (c9 w i) (c9 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,h6]))
    | cons i l=>exact ia (c9 w i)
private lemma ek {u az} {w:List aH} {z:aH} {k S c} (h:Live u az k S)
    (hz:aQ w z ∨ (c = 1 ∧ cL u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u az k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dw h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bA d a b)
        have ht:Live u az k (insert (bA d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bA d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma ig {u az} (gs:List Gate) (w:List aH)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aT g = false)
    (hp:aG az) (hout:az ∈ (bN gs w).map (cw u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aT g) ∧ Live u az k S ∧ ∀ a ∈ S,a ∈ w.map (cw u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{az},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gQ u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aQ (w.map (cw u)) (cw u (gv w g)) ∨
        ((if aT g then 0 else 1) = 1 ∧ cL u (w.map (cw u)) (cw u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=ek ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aT g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gL (i) (w:List aH) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma iT (i) (g:Gate) (w:List aH)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gL]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bq _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact ba _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fv zero) = !false
      rw [cq,ba]
    | cons a l=>exact cq _ _
private lemma ez (gs:List Gate) (i) (w:List aH)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,iT i g w (hg g (List.mem_cons_self ..))]
abbrev au (R:Type):=R → Bool
def eY {R} (a:au R):au R:=fun r => !(a r)
def aE {R} (isOr:Bool) (a b:au R):au R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dm {R} (d:Nat) (a b:au R):au R :=
  if d = 0 then aE false a b else if d = 1 then aE true a b else
    if d = 2 then aE false a (eY b) else aE false (eY a) b
def ah {R} (a:au R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:au R):Nat:=by
  classical exact if ah a then 1 else 0
noncomputable def dF {R} (xs:List (au R)):Nat:=(xs.map bM).sum
def D {R} (u:Bool) (iS:List (au R)) (v:au R):Prop :=
  v ∈ iS ∨ ah v ∨ (u = true ∧ eY v ∈ iS)
def d1 {R} (u:Bool) (iS xs:List (au R)) := ∀ a ∈ xs,D u iS a
def Reach {R} (u:Bool) (ad:List (au R)):Nat → List (au R) → Prop
  | 0,b=>b = ad
  | p + 1,c => ∃ (op:Bool) (X:List (au R)) (a b:au R),Reach u ad p X ∧ D u X a ∧
      D u X b ∧ c = aE op a b :: X
theorem Reach.start {R u} {ad:List (au R)}:Reach u ad 0 ad:=rfl
theorem Reach.two {R u} {ad:List (au R)} {p X a b} (op:Bool) (h:Reach u ad p X)
    (ha:D u X a) (hb:D u X b):Reach u ad (p + 1) (aE op a b :: X) :=
  ⟨op,X,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ad:List (au R)} {bg : ∀ p X,Reach u ad p X → Prop}
    (start:bg 0 ad Reach.start)
    (two : ∀ {p X a b} (op:Bool) (h:Reach u ad p X) (ha:D u X a)
      (hb:D u X b),bg p X h →
      bg (p + 1) (aE op a b :: X) (Reach.two op h ha hb))
    {p X} (h:Reach u ad p X):bg p X h:=by
  induction p generalizing X with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,X,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aF {α:Type} (mH:Bool) (x:α) (xs:List α):=if mH then x :: xs else xs
def Run {R} (u:Bool) (bw:au R):Nat → List (au R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:au R) (af:List (au R)),aI u op ∧ (a :: b :: af).Perm zs ∧
      Run u bw s (dm op a b :: aF ka a (aF kb b af))
theorem Run.stop {R u} {bw:au R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:au R} {s:Nat} {xs zs:List (au R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,af,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,af,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:au R} {s:Nat} {a b:au R} {af:List (au R)} (op:Nat) (hd:aI u op) (ka kb:Bool)
    (h:Run u bw s (dm op a b :: aF ka a (aF kb b af))):Run u bw (s + 1) (a :: b :: af) :=
  ⟨op,ka,kb,a,b,af,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:au R} {bg : ∀ s ws,Run u bw s ws → Prop}
    (stop:bg 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bg s xs h → bg s zs (Run.perm p h))
    (two : ∀ {s a b af} (op:Nat) (hd:aI u op) (ka kb:Bool) (h:Run u bw s (dm op a b :: aF ka a (aF kb b af))),
      bg s _ h → bg (s + 1) (a :: b :: af) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bg s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,af,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cl {R} (a:au R) (xs):dF (a :: xs) = bM a + dF xs:=by simp only [dF,List.map_cons,List.sum_cons]
theorem ed {R} (a:au R) (xs) (k:Bool):dF xs ≤ dF (aF k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:au R} (h:ah a):ah (eY a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cj {R} (a:au R):eY (eY a) = a:=by funext r;simp only [eY,Bool.not_not]
theorem e9 {R} (a:au R):bM (eY a) = bM a:=by
  have:ah (eY a) ↔ ah a:=⟨fun h=>cj a ▸ bO h,bO⟩
  by_cases h:ah a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ah (eY a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {X:List (au R)} {a} (hu:u = true) (h:D u X a):D u X (eY a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cj a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem d5 {R} {a b:au R} (op) (h:ah a) (g:ah b):ah (aE op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem d6 {R u} (op) {a b:au R} {X}
    (h:ah a ∨ ah b) (ha:D u X a) (hb:D u X b):D u X (aE op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aE,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aE,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aE,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aE,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aE,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aE,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aE,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aE,ite_true,Bool.or_true]⟩)
theorem bn {R u} {X v} (w:au R) (h:D u X v):D u (w :: X) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fx {R u} (ad:List (au R)) {p X a b} (op) (hp:Reach u ad p X)
    (ha:D u X a) (hb:D u X b) :
    ∃ q aq,Reach u ad q aq ∧ D u aq (aE op a b) ∧
      (∀ v,D u X v → D u aq v) ∧ q + bM a + bM b ≤ p + 1 + bM (aE op a b):=by
  classical
  by_cases c:ah a ∨ ah b
  · refine ⟨p,X,hp,d6 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ah a <;> by_cases cb:ah b
    · simp only [bM,ca,cb,d5 op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ah a:=fun h=>c (Or.inl h)
    have cb : ¬ah b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bn _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem dN {R u} {X:List (au R)} {d a b} (hd:aI u d) (ha:D u X a) (hb:D u X b) :
    ∃ op x y,dm d a b = aE op x y ∧ D u X x ∧ D u X y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aJ hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eY b,rfl,ha,bz hu hb,rfl,e9 b⟩
  · exact ⟨false,eY a,b,rfl,bz hu ha,hb,e9 a,rfl⟩
theorem fa {R u} (ad:List (au R)) {p X a b} (d) (hd:aI u d) (hp:Reach u ad p X)
    (ha:D u X a) (hb:D u X b) :
    ∃ q aq,Reach u ad q aq ∧ D u aq (dm d a b) ∧
      (∀ v,D u X v → D u aq v) ∧ q + bM a + bM b ≤ p + 1 + bM (dm d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dN hd ha hb
  rw [e,← cx,← cy]
  exact fx ad op hp hx hy
theorem dc {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aF k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem du {R u} {bw:au R} (nc : ¬ah bw) {s ws}
    (h:Run u bw s ws) (ad:List (au R)) {p X}
    (hp:Reach u ad p X) (hs:d1 u X ws) :
    ∃ q aq,Reach u ad q aq ∧ D u aq bw ∧ q + dF ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p X with
  | stop=>exact ⟨p,X,hp,hs _ (List.mem_cons_self ..),by simp only [dF,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gR:d1 u X _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gR
    exact ⟨q,W,hW,hv,by simpa only [dF,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b af op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fa ad op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:d1 u T (dm op a b :: aF ka a (aF kb b af)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases dc hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (dc hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dD:=ed a (aF kb b af) ka
    have hlen' := ed b af kb
    rw [cl] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cl,cl]
    omega
def ac (a:aH):au aR:=fun r=>bit r a
def bL (f:au aR):aH:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bj (f:au aR) (r:aR):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ci (v:aH):bL (ac v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bj (ac v) ⟨j,hj⟩
theorem d8 (f:au aR):ac (bL f) = f:=by funext r;exact bj f r
theorem iQ (a:aH):ac (fv a) = eY (ac a):=by funext r;exact cq _ _
theorem gk (d:Nat) (a b:aH):ac (bA d a b) = dm d (ac a) (ac b):=by
  funext r;simp only [ac,bY,dm];split_ifs <;> rfl
theorem fe {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aF d a l).map f = aF d (f a) (l.map f):=by cases d <;> rfl
theorem cH {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aF k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem da (k:Bool) (a:aH) (l:List aH) :
    (aF k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bZ (a b:aH) (U:Finset aH) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j = a then Or.inl ha else if hb:j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j = a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j = b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem fc {u} {T:aH} {k S} (h:Live u T k S) (v:List aH)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ac T) k (v.map ac):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let af:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aF kb b af
    let tail:=aF ka a mid
    have er:af.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ af:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ af:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:af.Nodup:=Finset.nodup_toList _
    have bm:=cH kb b af hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aF];rw [h];exact ar
      · dsimp only [mid,aF];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cH ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aF ka a (aF kb b af)).toFinset = U
      rw [da,da,er]
      exact bZ a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aF ka a (aF kb b af)).map ac) at progress
    rw [List.map_cons,fe,fe,gk] at progress
    have perm:(a :: b :: af).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gH (f:au aR):bL (eY f) = fv (bL f):=by
  rw [← ci (fv (bL f)),iQ,d8]
theorem fs (d:Bool) (f g:au aR):bL (aE d f g) = bU d (bL f) (bL g):=by
  apply aY;intro r;rw [bj,bQ,bj,bj];cases d <;> rfl
theorem cf {u} {X:List (au aR)} {a} (h:D u X a) :
    cM u ((X.map bL).map (cw u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aY fun i=>(bj _ i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(bj _ i).trans (bq i).symm)
  · have:=gH a
    refine Or.inl ?_
    rw [← gj,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dZ {u} {ad:List (au aR)} {p X}
    (h:Reach u ad p X) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (X.map bL).map (cw u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ad.map bL).map (cw u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p X a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fs] at sub
    have rep:=ej d (cf ha) (cf hb)
    obtain ⟨k',S',hk,run',sub'⟩:=ek (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aH):Bool := !(bit 0 a)
theorem gi {u} {w:List aH} (h:w.all aW = true):w.map (cw u) = w:=by
  have e:w.map (cw u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fM (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fQ {u} {ad:List aH} {p X T} (hp:aG T) (nT:aW T = true) (nR:ad.all aW = true)
    (h:Reach u (ad.map ac) p X) (hit:D u X (ac T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ad:=by
  have hm:=cf hit
  rw [ci] at hm
  unfold cM at hm
  rw [fM (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dZ h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ad.map ac).map bL = ad:=by simp only [List.map_map,Function.comp_def,ci,List.map_id']
  rw [e,gi nR] at hs
  exact hs
theorem bK {u T k S} (h:Live u T k S) {r s:aR}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bY,bY,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dh {u T k S} (h:Live u T k S) (ad:List aH) (a:aH)
    (sub : ∀ v ∈ S,v ∈ ad) (r s:aR) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ad,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cO {u T k S} (h:Live u T k S) (none:u = false) {r s:aR}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bY] at hp hn
      subst none
      rcases aJ hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def i3 (u:Bool) (ad:List aH) (T:aH) (L:Nat):Prop :=
  ∀ p X,Reach u (ad.map ac) p X → D u X (ac T) → L ≤ p
def ag (u:Bool) (T:aH) (cap:Nat) (S:Finset aH):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dk (T:aH) (ad:List aH) (a:aH):Prop :=
  ∃ r s:aR,bit r T ≠ bit s T ∧ ∀ v ∈ ad,v ≠ a → bit r v = bit s v
theorem dp {u ad T L} (hp:aG T) (nT:aW T = true) (nR:ad.all aW = true)
    (essential : ∀ a ∈ ad,dk T ad a)
    (noRun:ag u T L ad.toFinset):i3 u ad T (L + 1):=by
  intro p X h ha
  obtain ⟨k,S,hk,run,hs⟩:=fQ hp nT nR h ha
  have he:ad.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dh run ad a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aH} (hv:aG v) : ¬ah (ac v):=by
  rintro ⟨b,h⟩
  have hr:cM false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aY fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(congrFun h i).trans (bq i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aH:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def eV (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fU (w p:Nat):eV w p = w.testBit p:=by
  unfold eV
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eW (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat → Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem aw (r:aR) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aA (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cE (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem iO {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem ce (w p:Nat):eW w (Nat.pow 2 p) = w.testBit p:=by
  unfold eW
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aA,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aA,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [iO hnz];rfl
theorem gJ (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aY;intro r;rw [bY,aw,aw,aw]
  by_cases h0:o = 0
  · subst h0;exact aA a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cE,aA];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [iO h0,iO h1,iO h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cE,aA];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gM (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aI u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem jP:W bB = dj:=by
  apply aY;intro r;rw [aw,bq];revert r;decide +kernel
theorem i4 {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bh (R:List Nat):List aH:=R.map fun i=>W (xN i)
def go (u:Bool) (R:List Nat) (T L:Nat):Prop:=i3 u (bh R) (W T) L
def bo (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bh R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ku (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bh R).Nodup ∧ (bh R).all aW = true ∧
  (∀ a ∈ bh R,dk (W T) (bh R) a) ∧ aG (W T)
theorem bP {T R E} (h:bo T R E = true):ku T R:=by
  simp only [bo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bh R,dk (W T) (bh R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aw,aw];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aw,aw]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aw 0 T).trans h0;simp only [aW,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aw 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aW,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,ba,ba] at hd;exact hd rfl
      · intro hh;rw [hh,bq,bq] at hd;exact hd rfl
theorem kA {u T R E K} (hB:bo T R E = true) (h:ag u (W T) K (bh R).toFinset) :
    go u R T (K + 1):=by
  have b:=bP hB
  exact dp b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eo : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aH) (a b:aH) (d:Nat) (ka kb:Bool):List aH :=
  bA d a b :: aF ka a (aF kb b ((ws.erase a).erase b))
theorem ea {l:List aH} (h:l.Nodup) (a:aH):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gr {u} {T:aH} {cap:Nat} {ws:List aH} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aI u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aG (bA d a b) → (bc ws a b d ka kb).length ≤ cap →
      ag u T (cap - 1) (bc ws a b d ka kb).toFinset) :
    ag u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bA d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dw tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let af:=(ws.erase a).erase b
    have er:af.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show af = (ws.erase a).erase b by rfl,ea (hn.erase _) b,ea hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aF ka a (aF kb b af)).toFinset = U:=by
      rw [da,da,er,he,her]
      exact bZ a b U
    have rn:af.Nodup:=(hn.erase _).erase _
    have ar:a ∉ af:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ af:=(hn.erase a).not_mem_erase
    have nk:=cH kb b af rn br
    have ax:a ∉ aF kb b af:=by cases hkb:kb;exact ar;simp only [aF,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cH ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aF ka a (aF kb b af)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gz tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eR (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (af:List Nat) (a b z:Nat) (ka kb:Bool):List aH:=W z :: aF ka (W a) (aF kb (W b) (af.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bf (af:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: af else af) else bif kb then b :: af else af)
theorem dP (af:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bf af a b z ka kb).map W).toFinset = (bE af a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bf,bE,aF,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fC (af:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bf af a b z ka kb).length = (bE af a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bf,bE,aF,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fD {af:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bf af a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ af:=by
  cases ka <;> cases kb <;> simp only [bf,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gy {af:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE af a b z ka kb).Nodup) :
    ((bf af a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bf af a b z ka kb).map W).toFinset.card = (bE af a b z ka kb).length:=by
    rw [dP,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fC]
def l6:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>l6 xs n
theorem eQ : ∀ {l:List α} {n:Nat} {x:α},l6 l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eQ h)
def jQ:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && jQ (y :: l)
theorem gK {l:List Nat} (h:jQ l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [jQ,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [jQ,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gp {l:List Nat} (h:jQ l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gK h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>i4 (h2 x hx) (h2 y hy) e⟩
def cp (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ag u (W T) k (s.map W).toFinset
theorem fw (u T k):cp u T k []:=fun _ h=>by cases h
theorem d4 {u T k D1 D2} (h1:cp u T k D1) (h2:cp u T k D2):cp u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bk {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dj) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact jP))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem an {u R T E K W'} (hB:bo T R E = true) (hI:cp u T K W')
    (h:W'.contains (R.map xN) = true):go u R T (K + 1):=by
  apply kA hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bh,List.map_map,Function.comp_def] using this
def ab {R S:Type} (rows:S → R) (a:au R):au S:=fun r=>a (rows r)
theorem d9 {R S:Type} (rows:S → R) (k:Bool) (a:au R) (ws) :
    (aF k a ws).map (ab rows) = aF k (ab rows a) (ws.map (ab rows)):=by cases k <;> rfl
theorem cT {R S:Type} (rows:S → R) (d) (a b:au R) :
    ab rows (dm d a b) = dm d (ab rows a) (ab rows b):=by unfold dm;split_ifs <;> rfl
theorem eS {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (ab rows bw) s (ws.map (ab rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d9,cT] at ih ⊢;exact Run.two op hd ka kb ih
theorem dH {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ah (ab rows bw)) {ad:List (au S)} {p X L}
    (hp:Reach u ad p X) (hs:d1 u X (ws.map (ab rows)))
    (hl : ∀ q bs,Reach u ad q bs → D u bs (ab rows bw) → L ≤ q) :
    L + dF (ws.map (ab rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=du nc (eS rows h) ad hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ap:=Nat × Nat × List Nat × Bool
def cF (u:Bool) (R:List Nat) (T:Nat) (s:ap):Prop :=
  (∃ (f:aR → aR) (ad:List aH),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bh R,D u (ad.map ac) (ab f (ac a))) ∧
    ¬ah (ab f (ac (W T))) ∧
    ∀ p X,Reach u (ad.map ac) p X → D u X (ab f (ac (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fq (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fq d l)
def fE (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fE u (bif eR u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fb (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aR → aR) (v:Nat):au aR:=ab f (ac (W v))
def PS (u:Bool) (f:aR → aR) (X:List (au aR)) (P:List Nat):Prop := ∀ v ∈ P,D u X (RF f v)
theorem cD (f:aR → aR) (v:Nat) (r:aR):RF f v r = v.testBit (f r).val:=aw _ _
theorem dK {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aw] at h;rw [cD,cD]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eT {f:aR → aR}:RF f 0 = fun _=>false:=by funext r;rw [cD];exact Nat.zero_testBit _
theorem ib {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fT {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eY (RF f m):=by
  funext r;have h:=dom r;rw [aw] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cD,cD]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gO {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ah (RF f v):=by
      rw [← dK dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eT];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,ib dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem kv {u} {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {X P v} (hP:PS u f X P)
    (h:av u d P v = true):D u X (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dK dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eT];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,ib dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fT dom] at e
    have e' := bz hu e;rwa [cj] at e'
theorem h8 {u} {f:aR → aR} {ad X p P} (o a b:Nat) (ho:eR u o = true) (hr:Reach u ad p X) (hP:PS u f X P)
    (ha:D u X (RF f a)) (hb:D u X (RF f b)) :
    ∃ aq,Reach u ad (p + 1) aq ∧ PS u f aq P ∧ D u aq (RF f (nb o a b)) ∧ ∀ v,D u X v → D u aq v:=by
  obtain ⟨e,he,heq⟩:=gM u o ho
  have hn:RF f (nb o a b) = dm e (RF f a) (RF f b):=by unfold RF;rw [gJ,heq,gk,cT]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dN (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bn _ (hP v hv),?_,fun v hv=>bn _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fW {u} {f:aR → aR} {X P} (hP:PS u f X P) (i:Nat):D u X (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eT⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gA {u} {f:aR → aR} {ad} (cs:List (Nat × Nat × Nat)) {X p P} (hr:Reach u ad p X)
    (hP:PS u f X P) : ∃ aq,Reach u ad (p + cs.length) aq ∧ PS u f aq (fE u P cs):=by
  induction cs generalizing X p P with
  | nil=>exact ⟨X,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aq,Reach u ad (p + 1) aq ∧ PS u f aq (bif eR u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eR u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bn _ (hP v hv)⟩
      · obtain ⟨aq,h1,h2,h3,_⟩:=h8 c.1 _ _ ho hr hP (fW hP c.2.1) (fW hP c.2.2)
        refine ⟨aq,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aq,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bS:=Nat × Nat × Nat × List Nat
def cG (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cG u d m)
def cr (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cr u d P vs (Nat.add acc 1)
    else if avD u d P m then cr u d P vs acc
    else none
def dv (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ex (u:Bool) (k:Nat) (af:List Nat) (a b z:Nat) (ka kb:Bool) (c:bS):Bool :=
  match cr u c.1 c.2.2.2 af 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cV {u} {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {X P} (hP:PS u f X P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u X (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact kv dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cG u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dK dom v]
    unfold cG at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fT dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [cj] at out
    · exact got
theorem cW {u} {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {X P} (hP:PS u f X P) :
    ∀ (l:List Nat) (acc s0:Nat),cr u d P l acc = some s0 →
      (∀ v ∈ l,D u X (RF f v)) ∧ acc + fq d l = s0
  | [],acc,s0,h=>by
    simp only [cr,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fq,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cr at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cW dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cV dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fq d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cW dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cV dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fq d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem iX {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fq d l ≤ dF (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cl];exact Nat.add_le_add (gO dom v) ih
theorem ec {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (au aR)) :
    dv d ka a + dF l ≤ dF (aF ka (RF f a) l):=by
  cases ka
  · simp only [dv,aF,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gO dom a) _
theorem fY (f:aR → aR) (af:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE af a b z ka kb).map ac).map (ab f) =
      RF f z :: aF ka (RF f a) (aF kb (RF f b) (af.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aF,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def ie (u:Bool) (_R:List Nat) (T:Nat) (c:bS):Prop :=
  ∃ (f:aR → aR) (ad:List aH) (X:List (au aR)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ah (ab f (ac (W T))) ∧ Reach u (ad.map ac) c.2.2.1 X ∧ PS u f X c.2.2.2 ∧
    ∀ p X,Reach u (ad.map ac) p X → D u X (ab f (ac (W T))) → c.2.1 ≤ p
theorem gq {u R T c k af a b o ka kb} (hc:ie u R T c) (ho:eR u o = true)
    (nd:(bE af a b (nb o a b) ka kb).Nodup)
    (h:ex u k af a b (nb o a b) ka kb c = true) :
    ag u (W T) k (bE af a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ad,X,dom,nc,hr,hP,lo⟩:=hc
  unfold ex at h
  cases hr0:cr u c.1 c.2.2.2 af 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cW dom hP af 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (fq c.1 af + cn c.1 (nb o a b)) + (dv c.1 ka a + dv c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dv c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dv c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ad.map ac) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u X v → D u bank' v) ∧
        k + q < c.2.1 + ((fq c.1 af + cn c.1 (nb o a b)) + (dv c.1 ka a + dv c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aq,n1,n2,n3,n4⟩:=h8 o a b ho hr hP (cV dom hP ha') (cV dom hP hb')
        refine ⟨_,aq,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,X,hr,hP,cV dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:d1 u bank' (((bE af a b (nb o a b) ka kb).map ac).map (ab f)):=by
      rw [fY]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aF kb (RF f b) (af.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cV dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cV dom r2 (hka rfl)
        · exact kb' v hv
    have cZ:=dH f (fc run _ nd rfl) nc r1 supp lo
    rw [fY,cl] at cZ
    have m1:=ec dom ka a (aF kb (RF f b) (af.map (RF f)))
    have m2:=ec dom kb b (af.map (RF f))
    have m3:=iX dom af
    have m4:=gO dom (nb o a b)
    omega
def bd (u:Bool) (Z:List ap) (c:Nat × List (Nat × Nat × Nat)):bS :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fE u (fb s.1 s.2.2.1) c.2).map (cG u s.1))
theorem ey {u d} {f:aR → aR} {X P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f X P):PS u f X (P.map (cG u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cG
  dsimp only
  split
  · rename_i hn
    rw [fT dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem aD {u R T} {Z:List ap} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cF u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bd u Z),ie u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ad,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ad.map ac) (fb (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dK dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨X,b1,b2⟩:=gA q.2 (Reach.start (u:=u) (ad:=ad.map ac)) ps
  exact ⟨f,ad,X,dom,nc,by simpa only [bd,Nat.zero_add] using b1,
    by simpa only [bd] using ey dom b2,lo⟩
def bv (f:aR → aR) (a:aH):=bL fun r=>bit (f r) a
theorem aZ (f:aR → aR) (a:aH) (r:aR):bit r (bv f a) = bit (f r) a:=bj _ _
theorem fR (f:aR → aR) (d:Nat) (a b:aH):bv f (bA d a b) = bA d (bv f a) (bv f b):=by
  apply aY;intro r;simp only [aZ,bY]
theorem fS (f:aR → aR) (onto:Function.Surjective f):Function.Injective (bv f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem ds (f:aR → aR):bv f zero = zero ∧ bv f dj = dj:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dj ⟨j,hj⟩).trans ((bq _).trans (bq ⟨j,hj⟩).symm)
theorem fd {u T k S} (h:Live u T k S) (f:aR → aR) (onto:Function.Surjective f) :
    Live u (bv f T) k (S.image (bv f)):=by
  have inj:=fS f onto
  obtain ⟨fz,fo⟩:=ds f
  have pp (v) (p:aG v):aG (bv f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bv f (bA d a b) ∉ (insert a (insert b U)).image (bv f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fR] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def ij:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def ik:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def kx:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def di:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def co (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (kx i)) (Nat.land v (ij i) <<< di i)) (Nat.land v (ik i) >>> di i)
def gm (i:Nat) (r:aR):aR :=
  if (ij i).testBit r.val then Fin.ofNat 64 (r.val + di i) else
    if (ik i).testBit r.val then Fin.ofNat 64 (r.val - di i) else r
def en (i:Nat) (r:aR):Prop :=
  ((kx i).testBit r.val = true ∧ (gm i r).val = r.val ∧ (decide (di i ≤ r.val) && (ij i).testBit (r.val - di i)) = false ∧ (ik i).testBit (di i + r.val) = false) ∨
  ((kx i).testBit r.val = false ∧ di i ≤ r.val ∧ (gm i r).val = r.val - di i ∧ (ij i).testBit (r.val - di i) = true ∧ (ik i).testBit (di i + r.val) = false) ∨
  ((kx i).testBit r.val = false ∧ (gm i r).val = di i + r.val ∧ (decide (di i ≤ r.val) && (ij i).testBit (r.val - di i)) = false ∧ (ik i).testBit (di i + r.val) = true)
theorem cX : ∀ (i:Fin 5) (r:aR),en i.val r ∧ gm i.val (gm i.val r) = r:=by
  unfold en;decide +kernel
theorem dL (i:Nat) (hi:i < 5) (v:Nat):W (co i v) = bv (gm i) (W v):=by
  apply aY;intro r;rw [aw,aZ,aw]
  have e:(co i v).testBit r.val = (((v.testBit r.val && (kx i).testBit r.val) ||
      (decide (di i ≤ r.val) && (v.testBit (r.val - di i) && (ij i).testBit (r.val - di i)))) ||
      (v.testBit (di i + r.val) && (ik i).testBit (di i + r.val))):=by
    have s1:((Nat.land v (ij i) <<< di i).testBit r.val) =
        (decide (di i ≤ r.val) && (Nat.land v (ij i)).testBit (r.val - di i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (ij i))
    have s2:((Nat.land v (ik i) >>> di i).testBit r.val) =
        (Nat.land v (ik i)).testBit (di i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (ik i))
    unfold co;rw [bC,bC,s1,s2,aA,aA,aA]
  rw [e]
  rcases (cX ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gm i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (di i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gm i r).val = r.val - di i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gm i r).val = di i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (di i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>co i v) v
theorem ei : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (co i a) = W (co i b):=ei l hl' h
    rw [dL i hi a,dL i hi b] at e
    apply aY;intro r
    have e' := congrArg (bit (gm i r)) e
    rw [aZ,aZ,(cX ⟨i,hi⟩ r).2] at e'
    exact e'
def fr (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem fN {u T k} (l:List Nat) (hT:fr T l = true) (s:List Nat)
    (h:ag u (W T) k ((s.map (bH l)).map W).toFinset):ag u (W T) k (s.map W).toFinset:=by
  simp only [fr,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ag u (W (bH l T)) k ((s.map (bH l)).map W).toFinset),
      ag u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bH [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ag u (W (co i T)) k ((s.map (co i)).map W).toFinset:=by
        apply ih hl' (co i T) (s.map (co i))
        have e1:(s.map (co i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (co i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (gm i):=fun r=>⟨gm i r,(cX ⟨i,hi⟩ r).2⟩
      have r2:=fd run (gm i) onto
      rw [← dL i hi T] at r2
      apply hs' k' hk
      have e:((s.map (co i)).map W).toFinset = (s.map W).toFinset.image (bv (gm i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dL i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev l9:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gI:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:l9):gI :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def ky (T:Nat) (q:l9):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eV T q.1 && eV T q.2.2.2.1 && eV T q.2.2.2.2.2 &&
  !(eV T q.2.1) && !(eV T q.2.2.1) && !(eV T q.2.2.2.2.1)
theorem cN (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x ^^^ y) % 2 = (x + y) % 2:=by
        have hb:(x ^^^ y).testBit 0 = (x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have:(x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have:(x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc:(x + y) / 2 = x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem dM (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cN (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cd {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dM b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dA {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem es {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aA,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dB {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← es hv]
  rw [bI,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bJ {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq:m = 2 ^ K - 1:=by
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
def aV (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aV N m) (Nat.pow 2 N))
theorem dd (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aV N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aV,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dd N m x hx
    change x * (1 + aV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aV N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aV N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aV N m * x * 2 ^ N < 2 ^ N + aV N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aV N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aV N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aV N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem de (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aV N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aV N (m + 1)) = 2 ^ N * Nat.mul x (aV N m) + x:=by
      change x * (1 + aV N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aV N m)]
      rw [Nat.mul_comm (aV N m) x,Nat.mul_comm (x * aV N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact de N m x hx i' j (by omega) hj
def bu (bX be:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eW w m then bX else 0) (Nat.mul (bu bX be w ms) be)
theorem fk (N w:Nat) : ∀ P:List Nat,
    bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bu,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fk N w ps
    simp only [List.map_cons,bu,List.length_cons,Nat.succ_mul,ce]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fm (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bu,bC,ce]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have gR:i' * N + N + j - N = i' * N + j:=by omega
      rw [gR]
      exact fm N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ay (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eW w m then 1 else 0) (Nat.mul (ay w ms) 2)
theorem cC (w:Nat) : ∀ Q:List Nat,ay w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ay,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cC w qs
    simp only [List.map_cons,ay,List.length_cons,Nat.pow_succ,ce]
    change ((bif w.testBit q then 1 else 0) ||| (ay w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dz (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ay w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ay,bC,ce]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ay w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (ay w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ay w (qs.map (Nat.pow 2)) * 2 = ay w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1) = false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (ay w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ay w (qs.map (Nat.pow 2)) * 2 = ay w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dz w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dQ {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ag uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bJ hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j = idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=cO run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aw];exact hpi.2) (by rw [aw];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aw] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aw,aw,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aw,aw];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dq:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dq fuel mid (xs.take mid)) (dq fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dq 16 l.length l
def c8:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>l6 xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c8 l i else c8 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cP {eX:Index α} {i:Nat} {x:α} (h:c8 eX i = some x) :
    x ∈ Index.flatten eX:=by
  induction eX generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eQ h
    | inr mid =>
      simp only [c8] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bS × List l9 × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bS:=t.1
def Tabs.kws (t:Tabs):List l9:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eA (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bS) (_kwms:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (af:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c8 cuts i with
    | some c=>ex u k af a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match l6 perms (Nat.div d nl),c8 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bf af a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aM:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aM ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c6 (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bS) (aL:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aC:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aB) then some hs
  else match hs with
    | h :: hs' => if eA u k n0 n1 nl cuts aL perms nx (H ++ aC) a b z ka kb h then some hs' else none
    | []=>none
def aO (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bS) (aL:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cQ dI ak kz:Nat) (H aC hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ak kz
  match c6 u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z true true (Nat.lor m0 (Nat.lor cQ dI)) hs with
  | none=>none
  | some hs1 =>
  match c6 u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z true false (Nat.lor m0 cQ) hs1 with
  | none=>none
  | some hs2 =>
  match c6 u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z false true (Nat.lor m0 dI) hs2 with
  | none=>none
  | some hs3 =>
  c6 u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z false false m0 hs3
def bG (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bS) (aL:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ b ub vb dI ak:Nat) (H aC hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aO true aB k rlen n0 n1 nl cuts aL perms nx a b z0 cQ dI ak (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aC hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aO true aB k rlen n0 n1 nl cuts aL perms nx a b z1 cQ dI ak (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aC hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aO true aB k rlen n0 n1 nl cuts aL perms nx a b z2 cQ dI ak (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aC hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aO true aB k rlen n0 n1 nl cuts aL perms nx a b z3 cQ dI ak (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aC hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aO false aB k rlen n0 n1 nl cuts aL perms nx a b z0 cQ dI ak (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aC hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aO false aB k rlen n0 n1 nl cuts aL perms nx a b z1 cQ dI ak (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aC hs1
def fA (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bS) (aL:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dI) :: bs,_ :: aC,_ :: sfs,aP,hs =>
    let iV:=match sfs with | x :: _=>x | []=>0
    let ak:=Nat.lor aP iV
    match bG u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ b ub vb dI ak H aC hs with
    | none=>none
    | some hs' => fA u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ (b :: H) bs aC sfs (Nat.lor aP dI) hs'
  | _,_,_,_,hs=>some hs
def gw (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bS) (aL:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cQ) :: as,_ :: asWs,_ :: sfs,aP,hs =>
    match fA u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ H as asWs sfs aP hs with
    | none=>none
    | some hs' => gw u aB k rlen n0 n1 nl cuts aL perms nx s (a :: H) as asWs sfs (Nat.lor aP cQ) hs'
  | _,_,_,_,hs=>some hs
def kB (u:Bool) (bX be cu aB:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bu bX be w PM
  let vw:=Nat.mul (ay w QM) cu
  let vw' := bif u then vw else Nat.sub aB vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def iW (u:Bool) (T:Nat) (k n0 n1 nl bX be cu aB:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aL:Index gI)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(jQ s && !(mem1 T s)) then none
  else
    let cU:=s.map (kB u bX be cu aB PM QM)
    gw u aB k (s.length - 2) n0 n1 nl cuts aL perms nx s [] cU s (aM cU) 0 hs
def ck (u:Bool) (T k n0 n1 nl bX be cu aB:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aL:Index gI) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match iW u T k n0 n1 nl bX be cu aB PM QM cuts aL perms nx s hs with
    | none=>false
    | some hs' => ck u T k n0 n1 nl bX be cu aB PM QM cuts aL perms nx ss hs'
abbrev aS (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,ie u R T c) ∧ t.kws.all (ky T) = true ∧ t.perms.all (fr T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def d2 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (ky T) && t.perms.all (fr T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eV T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eV T n))
theorem aN {u R T t} (hc : ∀ c ∈ t.cuts,ie u R T c) (h:d2 T t = true):aS u R T t:=by
  simp only [d2,fU,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fB {u R T t k aq o af a b ja jb i} {ct:Index bS} {nx:Index (List Nat)} (ht:aS u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aq)
    (hn : ∀ s ∈ aq,ag u (W T) k (s.map W).toFinset)
    (ho4:eR u o = true) (nk:(bE af a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bf af a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eA u k t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx af a b (nb o a b) ja jb i = true) :
    ag u (W T) k (bE af a b (nb o a b) ja jb).toFinset:=by
  unfold eA at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:l6 t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aq.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c8 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aq.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dD,hall0⟩:=hi
        have hall : ∀ x ∈ bf af a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eQ hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fr,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dP]
        apply fN l hsym
        have gR:(((bf af a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bf af a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bH l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,ei l hlt5 he⟩
          exact hgen _ (gy nk)
        have hcard:(s.map W).toFinset.card ≤ (((bf af a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dD]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gR hcard]
        exact hn s (hnx ▸ cP hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c8 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gq (ht.1 q (hct ▸ cP hg)) ho4 nk hi
def cY (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def aj (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dR (u:Bool) (P Q:List Nat):aj u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aK {u P Q m1 m2 l1 l2} (h1:aj u P Q m1 l1) (h2:aj u P Q m2 l2) :
    aj u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bt {u P Q x} (hx:cY u P Q x):aj u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem iZ (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ay w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cY u P Q (w,bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ay w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fk N w P
  have hvw:vw < 2 ^ (M * N):=dd N M (ay w (Q.map (Nat.pow 2))) (cC w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dA
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fm N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [de N M (ay w (Q.map (Nat.pow 2))) (cC w Q) i j hi hj,dz w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dB hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aA,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cE,etu,etv']
    simp only [↓reduceIte]
theorem em (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cY u P Q x) →
    aj u P Q ((aM ws).headD 0) (ws.map Prod.fst)
  | [],_=>dR u P Q
  | x :: xs,hxs=>by
    have ih:=em u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bt (hxs x (List.mem_cons_self ..))
    unfold aM
    cases hs:aM xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bC,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aK hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aK hx ih
theorem dS {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    aj u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem eB {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    aj u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dA
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aA,dB hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cE,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bi (af:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((af ++ z :: aF ja a (aF jb b [])).map W).toFinset = (bE af a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aF,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c7 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aq:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aC hs hs' : List Nat} {extra:List Nat}
    (ht:aS u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aq) (hn : ∀ sx ∈ aq,ag u (W T0) k (sx.map W).toFinset)
    (ho4:eR u o = true) (nk:(bE (H ++ aC) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bf (H ++ aC) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aC).length) (hfit:(H ++ aC).length + (bl ja + bl jb) ≤ k)
    (hmc:aj u t.mts t.xts m ((H ++ aC) ++ extra))
    (hefin:(((H ++ aC) ++ extra).map W).toFinset = (bE (H ++ aC) a b (nb o a b) ja jb).toFinset)
    (hbr:c6 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
      H aC a b (nb o a b) ja jb m hs = some hs') :
    ag u (W T0) k (bE (H ++ aC) a b (nb o a b) ja jb).toFinset:=by
  unfold c6 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eA u k t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx (H ++ aC) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fB ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dQ ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem et {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aq:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cQ dI ak kz:Nat} {H aC hs hs' : List Nat}
    (ht:aS u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aq) (hn : ∀ sx ∈ aq,ag u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aI u o)
    (hperm:(a :: b :: (H ++ aC)).Perm s)
    (hfit:(H ++ aC).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:aj u t.mts t.xts ak (H ++ aC))
    (hka:aj u t.mts t.xts cQ [a]) (hkb:aj u t.mts t.xts dI [b])
    (hkz:aj u t.mts t.xts kz [nb o a b])
    (hchk:aO u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cQ dI ak kz H aC hs = some hs') :
    ag u (W T0) k (bE (H ++ aC) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eR u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eR,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aC)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (H ++ aC) a b z ja jb).Nodup:=by
    have n1:=cH jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aF jb (W b) ((H ++ aC).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aF,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cH ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aC)).map W:=by
      rcases dc hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases dc h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bf (H ++ aC) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fD hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aO at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ aC).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aB:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aq.length
  set cuts:=ct
  set aL:=bx (t.kws.map bF)
  set m0:=Nat.lor ak kz
  cases h1:c6 u aB k (s.length - 2) n0 n1 nl cuts aL t.perms nx H aC a b z true true (Nat.lor m0 (Nat.lor cQ dI)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c6 u aB k (s.length - 2) n0 n1 nl cuts aL t.perms nx H aC a b z true false (Nat.lor m0 cQ) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c6 u aB k (s.length - 2) n0 n1 nl cuts aL t.perms nx H aC a b z false true (Nat.lor m0 dI) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (aK hkR hkz) (bi (H ++ aC) a b z false false) hchk
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aK (aK hkR hkz) hkb;rwa [List.append_assoc] at h) (bi (H ++ aC) a b z false true) h3
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aK (aK hkR hkz) hka;rwa [List.append_assoc] at h) (bi (H ++ aC) a b z true false) h2
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aK (aK hkR hkz) (aK hka hkb);rwa [List.append_assoc] at h) (bi (H ++ aC) a b z true true) h1
theorem fn {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aq:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a ua va cQ b ub vb dI ak o:Nat} {ja jb:Bool}
    {H aC hs hs_out:List Nat}
    (ht:aS u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aq) (hn : ∀ sx ∈ aq,ag u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aI u o)
    (hperm:(a :: b :: (H ++ aC)).Perm s) (hfit:(H ++ aC).length + (bl ja + bl jb) ≤ k)
    (ha:cY u t.mts t.xts (a,ua,va,cQ)) (hb:cY u t.mts t.xts (b,ub,vb,dI))
    (hkR:aj u t.mts t.xts ak (H ++ aC))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dj)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cQ b ub vb dI ak H aC hs = some hs_out) :
    ag u (W T) k (bE (H ++ aC) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    et ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bt ha) (bt hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bG at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aO false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cQ dI ak (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aC hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dS (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aA,aA,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aA,aA];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dS (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aA,bC,aA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bC,bC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aO true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cQ dI ak (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aC hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aO true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cQ dI ak (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aC hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aO true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cQ dI ak (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aC hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eB (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aA,aA];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eB (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eB (u:=true) (z:=nb 2 a b) (@cd ua ub _ ha.1) (@cd va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cE,aA,cE,aA]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eB (u:=true) (z:=nb 3 a b) (@cd ub ua _ hb.1) (@cd vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cE,aA,cE,aA]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fX {u:Bool} {aB k rlen n0 n1 nl:Nat} {cuts:Index bS} {aL:Index gI}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cQ:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aP:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → aj u P Q aP H →
    fA u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ H ws wsWs (aM ws) aP hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ak:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      aj u P Q ak (pW ++ bW) ∧
      bG u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ w.1 w.2.1 w.2.2.1 w.2.2.2 ak pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aP hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cY u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=em u P Q tl htl
      unfold fA at hgo
      cases hst:aM tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aM l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aM;cases aM tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aM (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aM;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:aj u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aK hkP hsf_cov
        cases hpk_eq:bG u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aP sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aP sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : aj u P Q (Nat.lor aP hd.2.2.2) (hd.1 :: H):=by
              have hc:=aK (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aP = Nat.lor aP hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fA u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cQ (hd.1 :: H) tl tlWs (aM tl) (Nat.lor aP hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aP hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ak,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem ii {u:Bool} {aB k rlen n0 n1 nl:Nat} {cuts:Index bS} {aL:Index gI}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aP:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → aj u P Q aP H →
    gw u aB k rlen n0 n1 nl cuts aL perms nx s H ws wsWs (aM ws) aP hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ak:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        aj u P Q ak (pW ++ bW) ∧
        bG u aB k rlen n0 n1 nl cuts aL perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ak pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ak:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        aj u P Q ak (pW ++ bW) ∧
        bG u aB k rlen n0 n1 nl cuts aL perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ak pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aP hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cY u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gw at hgo
      cases hst:aM tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aM l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aM;cases aM tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aM (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aM;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fA u aB k rlen n0 n1 nl cuts aL perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aP hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fA u aB k rlen n0 n1 nl cuts aL perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aM tl) aP hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩:=fX tl tlWs H aP hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ak,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩:=fX tl tlWs H aP hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ak,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : aj u P Q (Nat.lor aP hd.2.2.2) (hd.1 :: H):=by
              have hc:=aK (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aP = Nat.lor aP hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gw u aB k rlen n0 n1 nl cuts aL perms nx s (hd.1 :: H) tl tlWs (aM tl) (Nat.lor aP hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aP hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ak,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ak,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem kt {u R T E t k aq s hs hs_out} {ct:Index bS} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:aS u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aq)
    (hn : ∀ sx ∈ aq,ag u (W T) k (sx.map W).toFinset)
    (h:iW u T k t.cuts.length (t.cuts.length + t.kws.length) aq.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    ag u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold iW at h
  dsimp only at h
  cases hpre:jQ s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gp ha
    have lt:=(gK ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=i4 (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cU:=s.map (kB u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cU.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cU,cY u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact iZ u t.mts t.xts (lt w hw)
    apply gr ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dD
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cU,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cU,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : gw u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cU s (aM cU) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=ii cU s [] 0 hs hs_out hfst.symm hwinfo (dR u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ak hs' hs_r o ja jb},
        cY u t.mts t.xts (p1,u1,v1,k1) → cY u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        aj u t.mts t.xts ak (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aq.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ak pW bW hs' = some hs_r →
        aI u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ag u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ak hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fn ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ak,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ak,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dD;unfold bc at h
        cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gJ d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bE;rw [gJ];ext v;cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dD;unfold bc at h
        cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gt hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gJ];exact (eZ hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dn d) c a) kb ka).toFinset:=by
        unfold bc bE;rw [gJ,eZ hd];ext v;cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem db {u R T E t k aq} {ct:Index bS} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:aS u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aq)
    (hn : ∀ sx ∈ aq,ag u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ck u T k t.cuts.length (t.cuts.length + t.kws.length) aq.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    cp u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ck at hl
    cases h1:iW u T k t.cuts.length (t.cuts.length + t.kws.length) aq.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact kt hB ht hct hnx hn h1
      · exact db hB ht hct hnx hn ss hs' hl st hst
def gN (t:Tabs) (n0 n1 bX M N be cu aB:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq be (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cu (aV t.xts.length t.mts.length) &&
  Nat.beq aB (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ep (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N be cu aB:Nat) (PM QM:List Nat) (cuts:Index bS) (aL:Index gI):Prop :=
  bo T R E = true ∧ aS u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  be = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cu = aV t.xts.length t.mts.length ∧
  aB = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aL = bx (t.kws.map bF)
theorem ai {u R T E t n0 n1 bX M N be cu aB PM QM cuts} (hB:bo T R E = true) (ht:aS u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gN t n0 n1 bX M N be cu aB PM QM = true) :
    ep u R T E t n0 n1 bX M N be cu aB PM QM cuts (bx (t.kws.map bF)):=by
  simp only [gN,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dE {u R T E t k aq Wpart n0 n1 nl bX M N be cu aB PM QM cuts aL} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ep u R T E t n0 n1 bX M N be cu aB PM QM cuts aL)
    (hI:cp u T k aq) (hnl:nl = aq.length) (hnx:(Index.flatten nx) = aq)
    (h:ck u T k n0 n1 nl bX be cu aB PM QM cuts aL t.perms nx Wpart hs = true) :
    cp u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact db hB ht ecuts hnx hI Wpart hs h
def i5 (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def iR (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def ao:List aH:=bh [0,1,2,3,4,5]
def ch (r:aR) (i:Fin 6):Bool:=bit r (ao.getD i.val zero)
theorem iY:List.ofFn (fun i:Fin 6=>ao.getD i.val zero) = ao:=rfl
theorem iU (r:aR):List.ofFn (ch r) = ao.map (bit r):=by rw [← iY,List.map_ofFn];rfl
theorem ic : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb : ∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem el (r:aR) (i:Fin 6):ch r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aw r (xN 0)).trans (eo 0 r)
  | ⟨1,_⟩=>exact (aw r (xN 1)).trans (eo 1 r)
  | ⟨2,_⟩=>exact (aw r (xN 2)).trans (eo 2 r)
  | ⟨3,_⟩=>exact (aw r (xN 3)).trans (eo 3 r)
  | ⟨4,_⟩=>exact (aw r (xN 4)).trans (eo 4 r)
  | ⟨5,_⟩=>exact (aw r (xN 5)).trans (eo 5 r)
theorem gG (r:aR):PEqualNP.MetaComplexity.tableIndex (ch r) = r.val:=by
  have he:ch r = fun i:Fin 6=>r.val.testBit i.val:=funext (el r)
  rw [he];exact ic r
theorem ft (T:Nat) : ∀ r:aR,bit r (W T) = i5 T (ch r):=by
  intro r;rw [aw];simp only [i5,gG]
theorem gn (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aR) :
    bit r ((bN C.gates ao).getD i zero) = (C.wires (List.ofFn (ch r))).getD i false:=by
  rw [← gL,ez _ _ _ (fun g hg=>(h g hg).1),iU];rfl
def gl (b0 b1 b2 b3 b4 b5:Bool):aR :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eU (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ch (gl b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [el]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1:(bif b1 then 2 else 0) = 2 * a1:=by cases b1 <;> rfl
  have h2:(bif b2 then 4 else 0) = 4 * a2:=by cases b2 <;> rfl
  have h3:(bif b3 then 8 else 0) = 8 * a3:=by cases b3 <;> rfl
  have h4:(bif b4 then 16 else 0) = 16 * a4:=by cases b4 <;> rfl
  have h5:(bif b5 then 32 else 0) = 32 * a5:=by cases b5 <;> rfl
  have c0:a0 ≤ 1:=by cases b0 <;> decide
  have c1:a1 ≤ 1:=by cases b1 <;> decide
  have c2:a2 ≤ 1:=by cases b2 <;> decide
  have c3:a3 ≤ 1:=by cases b3 <;> decide
  have c4:a4 ≤ 1:=by cases b4 <;> decide
  have c5:a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega];cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega];cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega];cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega];cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega];cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega];cases b5 <;> rfl
theorem fp (x:Fin 6 → Bool) :
    ch (gl (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eU]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fu {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates ao).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = i5 T x:=by
  have heq' : (bN C.gates ao).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fp x]
  change (C.wires (List.ofFn (ch (gl (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gn C h C.output (gl (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',ft]
theorem h9 {T_raw:Nat} {E} (hB:bo (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aT g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = i5 T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aT g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k ao.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates ao).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aR:=⟨j,hj⟩
    exact (gn C legal C.output r).trans ((computes (ch r)).trans (ft T_raw r).symm)
  have hnorm:cw u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aw 0 T_raw).trans hb0
      rw [ht,fM hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aw 0 T_raw).trans hb0
      rw [ht];unfold cw;simp only [hbw,Bool.true_and,ite_true]
      apply aY;intro r;rw [cq,aw,aw]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c9 (u:=u) (bN C.gates ao) C.output
  unfold cM at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=ig (u:=u) C.gates ao legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ao at sub
  rw [gi b.2.2.2.1] at sub
  have eq:S = ao.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dh run ao a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gP {u:Bool} {T L:Nat} {E} (hB:bo T [0,1,2,3,4,5] E = true) (low:go u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ao.toFinset:=by
  intro k small run
  have nd:ao.Nodup:=(bP hB).2.2.1
  have steps:=fc run ao nd rfl
  obtain ⟨q,X,built,hit,_⟩:=du (bT (bP hB).2.2.2.2.2) steps (ao.map ac) Reach.start (fun _ h=>Or.inl h)
  have cZ:=low q X built hit
  omega
theorem gu (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dD:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dD]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dD ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dD,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gu g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cm (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aT g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aT,h,Bool.true_eq_false] at this
private lemma dC (gs:List Gate) (h:gs.countP aT = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aT g = true ∧
      (∀ x ∈ pre,aT x = false) ∧ (∀ x ∈ post,aT x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aT g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq];rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP aT = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aT x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cK (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cI (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn];omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma dT {wa wb:List Bool} {va vb:Bool} (dD:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dD ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dD,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma cg (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval];decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false;exact absurd hq hwt;rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma ew (gs:List Gate) :
    gs.countP aT + gs.countP (fun q => !aT q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aT g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def jO (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dt {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (iR T) Tp = true)
    (hnm:jO T p0 p1 p2 p3 = true)
    (hB:bo Tp [0,1,2,3,4,5] E = true)
    (hf:go true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (i5 T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bo (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [jO,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aT:=by
    by_contra hlt2
    have hle1:C.gates.countP aT ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold i5;have:=ic ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aT) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aT g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cm C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cI p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aT = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dC C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aT,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bD pre (cm pre lgpre hpre) (x p0) (x p1) rfl (cI p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cm pre lgpre hpre) (x p1) (x p2) rfl (cI p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cm pre lgpre hpre) (x p2) (x p3) rfl (cI p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cK,cK];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cK,cK];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cg g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cg g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dT l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cm post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cg g hgop hpre01 hv1
        have hstep01:=dT l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cm post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ew C.gates
  have lt:C.gates.countP (fun q => !aT q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=h9 hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gP hB hf k (by omega) (hTpEq ▸ run)
def dO (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dO base n (Nat.div w base)
def gx (base l7:Nat) (l8:List Nat):List Nat :=
  l8.flatMap (dO base l7)
def eC (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cA (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eV (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eV c 0
def eD (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cA (eC m i) r then Nat.pow 2 i else 0)) 0) 64

def dx (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eC m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eV (xN i) (eD m r) == cA c r)) &&
  (List.range 64).all (fun r=>let q:=eD m r;eV d q && ((eV T q ^^ fl) == eV G r))
theorem aU {R T R' E' G d k vs m fl} (b:bo G R' E' = true) (lo:go true R' G k)
    (h:dx R T R' G d vs m fl = true):cF true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dx,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fU] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aR → aR:=fun r=>⟨eD m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aR):bit (f r) (W d) = true:=(aw _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bh R,D true ((bh R').map ac) (ab f (ac a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eC m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cA c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aw]
      exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bh R').map ac) (ac (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ab f (ac (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eV c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eV c 0)
        rw [aw,aw]
        exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_false,j,fU])
      rw [e]
      cases hp:eV c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:ab f (ac (W T)) = if fl then eY (ac (W G)) else ac (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aw]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aw _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eD m r.val) = !(bit r (W G))
      rw [aw,← hr,Bool.not_not]
  refine ⟨⟨f,bh R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← cj (ac (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p X hp ha
      change D true X (eY (ac (W G))) at ha
      have hh:=bz rfl ha
      rw [cj] at hh
      exact lo p X hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gx b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def fy (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let af:=Nat.div w base
    let gates:=(dO 256 count af).map fy
    (Nat.div head 8,gates) :: JC base fuel (Nat.div af (Nat.pow 256 count))
def d3 (dict:Index Nat) (cZ:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cZ then d3 dict cZ xs ((c8 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: d3 dict cZ xs ((row.take (Nat.sub x cZ)).reverse)
def F (dict:Index Nat) (cZ:Nat) (ws:List Nat):List (List Nat) :=
  d3 dict cZ ws []
abbrev L:=cp true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fw true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=d4 hd he
theorem S {T R E t n0 n1 bX M N be cu aB PM QM cuts aL k ks nl} {nx:Index (List Nat)}
    (hc:ep true R T E t n0 n1 bX M N be cu aB PM QM cuts aL)
    (hp:L T k ks) (hn:nl = ks.length) (hx:Index.flatten nx = ks)
    (d:List (List Nat)) (hs:List Nat)
    (h:ck true T k n0 n1 nl bX be cu aB PM QM cuts aL t.perms nx d hs = true) :
    L T (k + 1) d :=
  dE hs hc hp hn hx h
abbrev bR:=BinaryTree (Option Nat)
abbrev V (value:Nat):bR := .node (some value) .nil .nil
abbrev J (left right:bR):bR := .node none left right
def dl:Nat → Nat → List Nat → List bR → bR
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let af:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dl fuel af more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dl fuel af xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bR :=
  dl len shape (U b n ws) []
def d0:bR → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then d0 l (Nat.div w 2) else d0 r (Nat.div w 2)
def dr (eX:bR) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,af):=d0 eX w
      if Nat.beq v escape then Nat.mod af b :: dr eX escape b fuel (Nat.div af b)
      else v :: dr eX escape b fuel af
def Y (eX:bR) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dr eX escape b 512)
abbrev O R T (ss:List ap) := ∀ s ∈ ss,cF true R T s
theorem cv {R T}:O R T []:=fun _ h=>by cases h
theorem aX {R T s ss} (h:cF true R T s) (hs:O R T ss) :
    O R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem i0 {R T a b} (ha:O R T a) (hb:O R T b) :
    O R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bo T R E = true
abbrev Lo R T k:=go true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ep true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def al (z:List ap):Index (Nat × List (Nat × Nat × Nat)) → Index bS
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bd true z))
  | .node (.inr k) l r=>Index.branch k (al z l) (al z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ae (z b):Index.flatten (al z b) = (Index.flatten b).map (bd true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [al,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 168 18446744073709551616 32 [0x3030fcfc3030fcfc3030f0f03030f0f030303030303030302f222f222f222f222f002f002f002f0023230000232300002222aaaa2222aaaa22222222222222222200220022002200110011001100110010105050101050500fff00000fff00000f0f00000f0f00000f0c0c0c0f0c0c0c0f000f000f000f000cff0c0c0cff0c0c0cff00000cff00000ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c00000c0c00000aaa0aaa0aaa0aaa030300000303000000ff000000ff000000fcfcfc00fcfcfc00f300f000f300f000f0f0f000f0f0f000ef00aa00ef00aa00cf000000cf000000cccccc00cccccc00cc00cc00cc00cc000c0c0c000c0c0c,0x8cff00008cff00008c8c8c8c8c8c8c8c8c8c00008c8c00008a8a8a8a8a8a8a8a88aa88aa88aa88aa73735050737350507373000073730000735073507350735073007300730073005f005f005f005f005c5c5c5c5c5c5c5c555050505550505055005500550055005454545454545454545450505454505054505450545054505151505051515050515051505150515050ff000050ff00005050505050505050444444444444444440cc40cc40cc40cc4040cccc4040cccc3f3f0c0c3f3f0c0c3f3f00003f3f00003c3c3c3c3c3c3c3c33ff000033ff000033330000333300003330303033303030330033003300330030ff303030ff303030ff000030ff0000,0xccfcfcfcccfcfcfccccccccccccccccccccc0000cccc0000ccc0c0c0ccc0c0c0cc0c0c0ccc0c0c0ccc00cc00cc00cc00c300c300c300c300c0ccc0ccc0ccc0ccc0c0f0f0c0c0f0f0c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c000ccccc000ccccbbaabbaabbaabbaabababababababababa00ba00ba00ba00afffaaaaafffaaaaafafaaaaafafaaaaafaf0000afaf0000afaaafaaafaaafaaaf00af00af00af00aeffaeaeaeffaeaeaeaeaeaeaeaeaeaeacacacacacacacacacaca0a0acaca0a0aaaaaaaaaaaaaaaaaa00aa00aa00aa00a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a2a2a0a0a2a2a0a0a200a2a2a200a2a2a0a0a0a0a0a0a0a08cff8c8c8cff8c8c,0xf0f0f0f0f0f0f0f0f0f00000f0f00000f000f000f000f000efefccccefefccccefefaaaaefefaaaaefccefccefccefccefcc0000efcc0000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeecceecceecceeccee00ee00ee00ee00ecececececececece0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0ddccddccddccddccdd00dd00dd00dd00dcff5050dcff5050dcdcdcdcdcdcdcdcdcdc5050dcdc5050dcdc0000dcdc0000dc50dc50dc50dc50d0d0d0d0d0d0d0d0cfffcccccfffcccccfcfcccccfcfcccccfcf0000cfcf0000cfcccfcccfcccfcccfcc0000cfcc0000cf00cf00cf00cf00cf00cccccf00cccccf000000cf000000ceeeceeeceeeceeeccff0000ccff0000,0xffaaaaaaffaaaaaaff8cff8cff8cff8cff8c8c8cff8c8c8cff505050ff505050ff3cff3cff3cff3cff30f0f0ff30f0f0ff303030ff303030ff0cff0cff0cff0cff0c0c0cff0c0c0cff0c0000ff0c0000ff00ff00ff00ff00ff000000ff000000fcfff0f0fcfff0f0fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcccfcccfcccfcccfc00fc00fc00fc00faaafaaafaaafaaaf3fff0f0f3fff0f0f3f3f0f0f3f3f0f0f3f30000f3f30000f3f0f3f0f3f0f3f0f300f300f300f300f300f000f300f000f3000000f3000000f2f2f2f2f2f2f2f2f222f222f222f222f0ff0000f0ff0000f0fcfcfcf0fcfcfc,0xffffffff00000000ffff0000ffff0000fffcfcfcfffcfcfcfff0fff0fff0fff0fff0f0f0fff0f0f0ffccccccffccccccffcc0000ffcc0000ffc0c0c0ffc0c0c0]
def eE:=0x4a4a4a4a4a4a4a4a
def gT:List Nat:=[0,1,2]
def kD:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem gS:Bp eE gT kD:=by decide +kernel
def jS:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem il:O gT eE jS :=
  cv
def kC:=(BC [])
def mc:=al jS kC
def kE:Tabs:=((Index.flatten kC).map (bd true jS),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:aS true gT eE kE :=
  aN (aD il (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fF:Cf gT eE kD kE 0 3 5 mc:=ai gS kF (ae _ _) (by decide +kernel)
def mI:bR:=K 23 0x7c9868 256 512 [0x735e55522b1db87fa8a97847]
def im:=F Wd 168 (Y mI 184 256 [0x29f7c])
def md:=(B im)
def io:=F Wd 168 (Y mI 184 256 [0xa54dcc9bc8b])
def me:=(B io)
def kG:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:Lo gT eE 4:=by
  have f1:=S fF (nx:=B []) (nl:=0) (Z eE 0) rfl rfl
  have q1:L eE 1 im:=(f1 im (U 2 512 []) (by decide +kernel))
  have e1:2 = im.length:=by decide +kernel
  have f2:=S fF (nx:=md) q1 e1 rfl
  have q2:L eE 2 io:=(f2 io (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = io.length:=by decide +kernel
  have f3:=S fF (nx:=me) q2 e2 rfl
  have q3:L eE 3 kG:=(f3 kG (U 4 256 [0x27]) (by decide +kernel))
  exact an gS q3 (by decide +kernel)
def fG:=0x4e4e4e4e4e4e4e4e
def hL:List Nat:=[0,1,2]
def ld:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem iu:Bp fG hL ld:=by decide +kernel
def j2:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iv:O hL fG j2 :=
  cv
def lc:=(BC [])
def mi:=al j2 lc
def lg:Tabs:=((Index.flatten lc).map (bd true j2),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lh:aS true hL fG lg :=
  aN (aD iv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:Cf hL fG ld lg 0 4 4 mi:=ai iu lh (ae _ _) (by decide +kernel)
def li:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lf:Lo hL fG 3:=by
  have f2:=S j3 (nx:=B []) (nl:=0) (Z fG 1) rfl rfl
  have q2:L fG 2 li:=(f2 li (U 2 512 []) (by decide +kernel))
  exact an iu q2 (by decide +kernel)
def eO:=0xdededededededede
def hO:List Nat:=[0,1,2]
def lk:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem iw:Bp eO hO lk:=by decide +kernel
def j4:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ix:O hO eO j4 :=
  cv
def lj:=(BC [])
def mj:=al j4 lj
def lm:Tabs:=((Index.flatten lj).map (bd true j4),[],[[],[1,0,1]],[1,2,3,4,6,7],[0,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ln:aS true hO eO lm :=
  aN (aD ix (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fH:Cf hO eO lk lm 0 6 2 mj:=ai iw ln (ae _ _) (by decide +kernel)
def mK:bR:=K 13 0x1c94 256 512 [0x927f47185eb8a8]
def iy:=F Wd 168 ((U 256 64 [0x9218]).take 2)
def mk:=(B iy)
def iz:=F Wd 168 (Y mK 184 256 [0xfa871])
def ml:=(B iz)
def lp:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ll:Lo hO eO 4:=by
  have f1:=S fH (nx:=B []) (nl:=0) (Z eO 0) rfl rfl
  have q1:L eO 1 iy:=(f1 iy (U 2 512 []) (by decide +kernel))
  have e1:1 = iy.length:=by decide +kernel
  have f2:=S fH (nx:=mk) q1 e1 rfl
  have q2:L eO 2 iz:=(f2 iz (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = iz.length:=by decide +kernel
  have f3:=S fH (nx:=ml) q2 e2 rfl
  have q3:L eO 3 lp:=(f3 lp (U 4 256 [0x93]) (by decide +kernel))
  exact an iw q3 (by decide +kernel)
def fI:=0xd4d4d4d4d4d4d4d4
def hR:List Nat:=[0,1,2]
def lr:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem iA:Bp fI hR lr:=by decide +kernel
def j5:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:O hR fI j5 :=
  cv
def lq:=(BC [])
def mm:=al j5 lq
def lu:Tabs:=((Index.flatten lq).map (bd true j5),[],[],[2,4,6,7],[0,1,3,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lv:aS true hR fI lu :=
  aN (aD iB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j6:Cf hR fI lr lu 0 4 4 mm:=ai iA lv (ae _ _) (by decide +kernel)
def lw:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ls:Lo hR fI 4:=by
  have f3:=S j6 (nx:=B []) (nl:=0) (Z fI 2) rfl rfl
  have q3:L fI 3 lw:=(f3 lw (U 2 512 []) (by decide +kernel))
  exact an iA q3 (by decide +kernel)
def dG:=0xd4eed4eed4eed4ee
def gB:List Nat:=[0,1,2,3]
def ly:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
theorem j7:Bp dG gB ly:=by decide +kernel
def lC:List ap:=[(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def j8:List ap:=lC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iC:O gB dG j8 :=
  (show O gB dG lC from aX (aU (m:=0x6402) gS jR (by decide +kernel)) (aX (aU (m:=0x6042) iu lf (by decide +kernel)) (aX (aU (m:=0x6142) iw ll (by decide +kernel)) (aX (aU (m:=0x1642) iA ls (by decide +kernel)) (cv)))))
def lx:=(BC (JC 32 12 0x458a3c48a2421230a086388011c2881))
def mo:=al j8 lx
def lz:Tabs:=((Index.flatten lx).map (bd true j8),[],[[]],[1,2,3,5,6,7,10,12,14,15],[0,4,8,9,11,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lA:aS true gB dG lz :=
  aN (aD iC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dY:Cf gB dG ly lz 12 10 6 mo:=ai j7 lA (ae _ _) (by decide +kernel)
def mq:bR:=K 89 0x1d58b68b9326f932724e498 256 512 [0x95a87d6a33ab7f7811b8ac224683767471706e64535e52514c413c3b362c1c1b17168d8275611d0a8b18aaa947]
def mL:bR:=K 25 0x1c6d8a8 16 1024 [0x42c619570ab83]
def iD:=F Wd 168 ((U 256 64 [0x7d61a9825e46]).take 6)
def mr:=(B iD)
def iE:=F Wd 168 (Y mq 184 256 [0x3f38d3dcf3649c564f964b9e85c57229e4f3a3773126fe1d57f06ab9e8857904e9b9e892])
def mt:=(B iE)
def iF:=F Wd 168 (Y mq 184 256 [0x53dd742fdce4a533c237ee1b57ee0b57ee1357ee725c228efdc84b8449bf72295fb9cfc21f987f1e09ee8a7b91857ee1557ee0557f382604a7c02d37e87e7812,0xf941f8ae7941f8a79e79cf5873de59ed0e7a439ee0e7a839f1e7b0393dc029eefa])
def mu:=(B iF)
def iG:=F Wd 168 (Y mq 184 256 [0x1e1fb3cf7385fb846fdc0eafdc11dfb80d5fb8137ee14afdc02bf869])
def mv:=(B iG)
def lB:=F Wd 168 ((U 256 64 [0x957f5e47]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mn:Lo gB dG 7:=by
  have f2:=S dY (nx:=B []) (nl:=0) (Z dG 1) rfl rfl
  have q2:L dG 2 iD:=(f2 iD (U 2 512 []) (by decide +kernel))
  have e2:2 = iD.length:=by decide +kernel
  have f3:=S dY (nx:=mr) q2 e2 rfl
  have q3:L dG 3 iE:=(f3 iE (U 16 128 [0xdccd]) (by decide +kernel))
  have e3:15 = iE.length:=by decide +kernel
  have f4:=S dY (nx:=mt) q3 e3 rfl
  have q4:L dG 4 iF:=(f4 iF (U 32 102 [0xb00064a2c041cc9695866198ef31d27d182219895118328d06364dd218c84190c12084d8922228f423b8d7469c21186d0b4240a9411c0c41658620c18]) (by decide +kernel))
  have e4:40 = iF.length:=by decide +kernel
  have f5:=S dY (nx:=mu) q4 e4 rfl
  have q5:L dG 5 iG:=(f5 iG (Y mL 12 64 [0x5fe628a0348ff8cf52b03df145dbefb4b6d6f067df5166524cd8ccd9677fcdb2074ae39594d51d5a9b61753fa4d0e5501773616cf7ebfd7ffe8e5075c341a00,0xacdec80e007d2259e6bf1383635c9c837a8bfdae0cdad95b0b758d54a9b6c2dff0be25a7b8ffd4637b8e0cd26e5fe6c601e7fc67ac587fff714d75ee383345ad,0x2079796962cbffe17e31c1d2]) (by decide +kernel))
  have e5:11 = iG.length:=by decide +kernel
  have f6:=S dY (nx:=mv) q5 e5 rfl
  have q6:L dG 6 lB:=(f6 lB (U 32 102 [0x18320ed578882708628909380c7213682]) (by decide +kernel))
  exact an j7 q6 (by decide +kernel)
def eP:=0x1212121212121212
def hS:List Nat:=[0,1,2]
def lE:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem j9:Bp eP hS lE:=by decide +kernel
def kc:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:O hS eP kc :=
  cv
def lD:=(BC [])
def mx:=al kc lD
def lF:Tabs:=((Index.flatten lD).map (bd true kc),[],[[],[1,0,1]],[1,4],[0,2,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lG:aS true hS eP lF :=
  aN (aD iH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fJ:Cf hS eP lE lF 0 2 6 mx:=ai j9 lG (ae _ _) (by decide +kernel)
def mJ:bR:=K 17 0x1d264 256 512 [0x5e781da8927f4718b8]
def iI:=F Wd 168 (Y mJ 184 256 [0x26e9c])
def my:=(B iI)
def iJ:=F Wd 168 (Y mJ 184 256 [0x27abbc])
def mA:=(B iJ)
def lH:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mw:Lo hS eP 4:=by
  have f1:=S fJ (nx:=B []) (nl:=0) (Z eP 0) rfl rfl
  have q1:L eP 1 iI:=(f1 iI (U 2 512 []) (by decide +kernel))
  have e1:2 = iI.length:=by decide +kernel
  have f2:=S fJ (nx:=my) q1 e1 rfl
  have q2:L eP 2 iJ:=(f2 iJ (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = iJ.length:=by decide +kernel
  have f3:=S fJ (nx:=mA) q2 e2 rfl
  have q3:L eP 3 lH:=(f3 lH (U 4 256 [0x93]) (by decide +kernel))
  exact an j9 q3 (by decide +kernel)
def fi:=0x1022102210221022
def gC:List Nat:=[0,1,2,3]
def lJ:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,8,12),(3,1,9)]
theorem kf:Bp fi gC lJ:=by decide +kernel
def lN:List ap:=[(0x3333,4,[0,2,3],false)]
def kg:List ap:=lN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:O gC fi kg :=
  (show O gC fi lN from aX (aU (m:=0x6402) gS jR (by decide +kernel)) (cv))
def lI:=(BC (JC 16 5 0x4714412312110))
def mC:=al kg lI
def lK:Tabs:=((Index.flatten lI).map (bd true kg),[],[],[1,5,12],[0,2,3,4,6,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lL:aS true gC fi lK :=
  aN (aD iK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kh:Cf gC fi lJ lK 5 3 13 mC:=ai kf lL (ae _ _) (by decide +kernel)
def mM:bR:=K 9 0x1c4 256 512 [0x5e47b8957f]
def lM:=F Wd 168 (Y mM 184 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mB:Lo gC fi 5:=by
  have f4:=S kh (nx:=B []) (nl:=0) (Z fi 3) rfl rfl
  have q4:L fi 4 lM:=(f4 lM (U 8 170 [0x23000440]) (by decide +kernel))
  exact an kf q4 (by decide +kernel)
def fK:=0x7474747474747474
def hV:List Nat:=[0,1,2]
def lP:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem hU:Bp fK hV lP:=by decide +kernel
def kj:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:O hV fK kj :=
  cv
def lO:=(BC [])
def mD:=al kj lO
def lQ:Tabs:=((Index.flatten lO).map (bd true kj),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lR:aS true hV fK lQ :=
  aN (aD iL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kk:Cf hV fK lP lQ 0 4 4 mD:=ai hU lR (ae _ _) (by decide +kernel)
def lS:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ki:Lo hV fK 3:=by
  have f2:=S kk (nx:=B []) (nl:=0) (Z fK 1) rfl rfl
  have q2:L fK 2 lS:=(f2 lS (U 2 512 []) (by decide +kernel))
  exact an hU q2 (by decide +kernel)
def fj:=0x7444744474447444
def gD:List Nat:=[0,1,2,3]
def lU:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,8,12),(3,4,12)]
theorem kl:Bp fj gD lU:=by decide +kernel
def lY:List ap:=[(0xf0f0,3,[0,1,3],false)]
def km:List ap:=lY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:O gD fj km :=
  (show O gD fj lY from aX (aU (m:=0x6142) hU ki (by decide +kernel)) (cv))
def lT:=(BC (JC 16 1 0x0))
def mF:=al km lT
def lV:Tabs:=((Index.flatten lT).map (bd true km),[],[],[2,6,10,12,13,14],[0,1,3,4,5,7,8,9,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lW:aS true gD fj lV :=
  aN (aD iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:Cf gD fj lU lV 1 6 10 mF:=ai kl lW (ae _ _) (by decide +kernel)
def mN:bR:=K 9 0x1c4 256 512 [0x5e47b8957f]
def lX:=F Wd 168 (Y mN 184 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mE:Lo gD fj 4:=by
  have f3:=S kn (nx:=B []) (nl:=0) (Z fj 2) rfl rfl
  have q3:L fj 3 lX:=(f3 lX (U 2 512 [0x0]) (by decide +kernel))
  exact an kl q3 (by decide +kernel)
def fL:=0x5c5c5c5c5c5c5c5c
def hY:List Nat:=[0,1,2]
def l0:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem hX:Bp fL hY l0:=by decide +kernel
def kp:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:O hY fL kp :=
  cv
def lZ:=(BC [])
def mG:=al kp lZ
def l3:Tabs:=((Index.flatten lZ).map (bd true kp),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l4:aS true hY fL l3 :=
  aN (aD iN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:Cf hY fL l0 l3 0 4 4 mG:=ai hX l4 (ae _ _) (by decide +kernel)
def l5:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:Lo hY fL 3:=by
  have f2:=S kq (nx:=B []) (nl:=0) (Z fL 1) rfl rfl
  have q2:L fL 2 l5:=(f2 l5 (U 2 512 []) (by decide +kernel))
  exact an hX q2 (by decide +kernel)
def dU:=0xb8b8b8b8b8b8b8b8
def ff:List Nat:=[0,1,2]
def i7:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem gU:Bp dU ff i7:=by decide +kernel
def gV:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gW:O ff dU gV :=
  cv
def i6:=(BC [])
def kI:=al gV i6
def i8:Tabs:=((Index.flatten i6).map (bd true gV),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jT:aS true ff dU i8 :=
  aN (aD gW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ip:Cf ff dU i7 i8 0 4 4 kI:=ai gU jT (ae _ _) (by decide +kernel)
def i9:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Lo ff dU 3:=by
  have f2:=S ip (nx:=B []) (nl:=0) (Z dU 1) rfl rfl
  have q2:L dU 2 i9:=(f2 i9 (U 2 512 []) (by decide +kernel))
  exact an gU q2 (by decide +kernel)
def dV:=0xbf88bf88bf88bf88
def fg:List Nat:=[0,1,2,3]
def jd:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,10,14),(3,0,8)]
theorem gX:Bp dV fg jd:=by decide +kernel
def gY:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:O fg dV gY :=
  cv
def jc:=(BC [])
def kK:=al gY jc
def je:Tabs:=((Index.flatten jc).map (bd true gY),[],[],[3,7,8,9,10,11,12,13,15],[0,1,2,4,5,6,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:aS true fg dV je :=
  aN (aD gZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iq:Cf fg dV jd je 0 9 7 kK:=ai gX jU (ae _ _) (by decide +kernel)
def jf:=F Wd 168 ((U 256 64 [0x957f5e47]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:Lo fg dV 4:=by
  have f3:=S iq (nx:=B []) (nl:=0) (Z dV 2) rfl rfl
  have q3:L dV 3 jf:=(f3 jf (U 2 512 []) (by decide +kernel))
  exact an gX q3 (by decide +kernel)
def dW:=0xacacacacacacacac
def fh:List Nat:=[0,1,2]
def jh:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem fZ:Bp dW fh jh:=by decide +kernel
def g0:List ap:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g1:O fh dW g0 :=
  cv
def jg:=(BC [])
def kL:=al g0 jg
def jj:Tabs:=((Index.flatten jg).map (bd true g0),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:aS true fh dW jj :=
  aN (aD g1 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ir:Cf fh dW jh jj 0 4 4 kL:=ai fZ jV (ae _ _) (by decide +kernel)
def jk:=F Wd 168 ((U 128 73 [0x1fef47]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:Lo fh dW 3:=by
  have f2:=S ir (nx:=B []) (nl:=0) (Z dW 1) rfl rfl
  have q2:L dW 2 jk:=(f2 jk (U 2 512 []) (by decide +kernel))
  exact an fZ q2 (by decide +kernel)
def df:=0x105c105c105c105c
def ee:List Nat:=[0,1,2,3]
def jm:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
theorem g2:Bp df ee jm:=by decide +kernel
def jp:List ap:=[(0x5555,3,[1,2,3],false),(0xff,3,[0,1,2],false)]
def g3:List ap:=jp
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g4:O ee df g3 :=
  (show O ee df jp from aX (aU (m:=0x6420) iu lf (by decide +kernel)) (aX (aU (m:=0x642) hX ko (by decide +kernel)) (cv)))
def jl:=(BC (JC 16 2 0x80))
def kN:=al g3 jl
def jn:Tabs:=((Index.flatten jl).map (bd true g3),[],[[],[2,1,0,2,1,2]],[2,3,4,6,12],[0,1,5,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:aS true ee df jn :=
  aN (aD g4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem f0:Cf ee df jm jn 2 5 11 kN:=ai g2 jW (ae _ _) (by decide +kernel)
def ga:=F Wd 168 ((U 128 73 [0xff7a381]).take 4)
def kO:=(B ga)
def jo:=F Wd 168 ((U 256 64 [0x957f5e47]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:Lo ee df 5:=by
  have f3:=S f0 (nx:=B []) (nl:=0) (Z df 2) rfl rfl
  have q3:L df 3 ga:=(f3 ga (U 2 512 []) (by decide +kernel))
  have e3:1 = ga.length:=by decide +kernel
  have f4:=S f0 (nx:=kO) q3 e3 rfl
  have q4:L df 4 jo:=(f4 jo (U 4 256 [0x9c]) (by decide +kernel))
  exact an g2 q4 (by decide +kernel)
def cR:=0x535c535c535c535c
def ef:List Nat:=[0,1,2,3]
def jr:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem g5:Bp cR ef jr:=by decide +kernel
def ju:List ap:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],true),(0xff,3,[0,1,2],false),(0xff00,3,[0,1,2],true)]
def g6:List ap:=ju
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:O ef cR g6 :=
  (show O ef cR ju from aX (aU (m:=0x6420) iw ll (by decide +kernel)) (aX (aU (m:=0x6421) j9 mw (by decide +kernel)) (aX (aU (m:=0x6402) hU ki (by decide +kernel)) (aX (aU (m:=0x6412) gU kH (by decide +kernel)) (aX (aU (m:=0x642) hX ko (by decide +kernel)) (aX (aU (m:=0x1642) fZ ji (by decide +kernel)) (cv)))))))
def jq:=(BC (JC 64 15 0x284722288898114882452129149610211c1450488121040))
def kQ:=al g6 jq
def js:Tabs:=((Index.flatten jq).map (bd true g6),[],[[],[2,1,2]],[2,3,4,6,8,9,12,14],[0,1,5,7,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jX:aS true ef cR js :=
  aN (aD g7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eF:Cf ef cR jr js 15 8 8 kQ:=ai g5 jX (ae _ _) (by decide +kernel)
def kR:bR:=K 21 0x1f24c4 256 512 [0xb8a99211a8955e0ca47f47]
def mf:bR:=K 31 0x7c871c98 16 1024 [0xc832f07b6da9541e]
def gb:=F Wd 168 (Y kR 184 256 [0x26f1661f075])
def kS:=(B gb)
def gc:=F Wd 168 (Y kR 184 256 [0x9b4b385])
def kT:=(B gc)
def jt:=F Wd 168 ((U 256 64 [0x957f5e47]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Lo ef cR 6:=by
  have f3:=S eF (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 gb:=(f3 gb (U 16 128 [0x9ad]) (by decide +kernel))
  have e3:3 = gb.length:=by decide +kernel
  have f4:=S eF (nx:=kS) q3 e3 rfl
  have q4:L cR 4 gc:=(f4 gc (U 32 102 [0x5921140d037c1820984c]) (by decide +kernel))
  have e4:2 = gc.length:=by decide +kernel
  have f5:=S eF (nx:=kT) q4 e4 rfl
  have q5:L cR 5 jt:=(f5 jt (Y mf 15 32 [0xc5b0418372e5cf6a4f92a915555]) (by decide +kernel))
  exact an g5 q5 (by decide +kernel)
def cB:=0x5310531053105310
def eg:List Nat:=[0,1,2,3]
def jw:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem g8:Bp cB eg jw:=by decide +kernel
def jz:List ap:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],true)]
def g9:List ap:=jz
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hA:O eg cB g9 :=
  (show O eg cB jz from aX (aU (m:=0x6420) iA ls (by decide +kernel)) (aX (aU (m:=0x6402) hU ki (by decide +kernel)) (aX (aU (m:=0x1642) fZ ji (by decide +kernel)) (cv))))
def jv:=(BC (JC 32 3 0x4100))
def kV:=al g9 jv
def jx:Tabs:=((Index.flatten jv).map (bd true g9),[],[[]],[4,8,9,12,14],[0,1,2,3,5,6,7,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:aS true eg cB jx :=
  aN (aD hA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dJ:Cf eg cB jw jx 3 5 11 kV:=ai g8 jY (ae _ _) (by decide +kernel)
def kW:bR:=K 35 0x7e42b26c8 256 512 [0x7d641d11475e7f2cb84d3222a8aaa9928d95]
def gd:=F Wd 168 ((U 256 64 [0x958da9645e2c]).take 6)
def kX:=(B gd)
def ge:=F Wd 168 (Y kW 184 256 [0x95a3815557dbe2b8712d1fb9c39bf0e4f])
def kY:=(B ge)
def gf:=F Wd 168 (Y kW 184 256 [0x92ba2fedf15ce2b70715bdf8adcf])
def kZ:=(B gf)
def jy:=F Wd 168 ((U 256 64 [0x957f5e47]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kU:Lo eg cB 6:=by
  have f2:=S dJ (nx:=B []) (nl:=0) (Z cB 1) rfl rfl
  have q2:L cB 2 gd:=(f2 gd (U 2 512 []) (by decide +kernel))
  have e2:2 = gd.length:=by decide +kernel
  have f3:=S dJ (nx:=kX) q2 e2 rfl
  have q3:L cB 3 ge:=(f3 ge (U 8 170 [0x8e3]) (by decide +kernel))
  have e3:8 = ge.length:=by decide +kernel
  have f4:=S dJ (nx:=kY) q3 e3 rfl
  have q4:L cB 4 gf:=(f4 gf (U 16 128 [0x706195354600148230a]) (by decide +kernel))
  have e4:6 = gf.length:=by decide +kernel
  have f5:=S dJ (nx:=kZ) q4 e4 rfl
  have q5:L cB 5 jy:=(f5 jy (U 16 128 [0x32275121418100006000000000]) (by decide +kernel))
  exact an g8 q5 (by decide +kernel)
def cc:=0x53105c5c53105c5c
def dX:List Nat:=[0,1,2,3,4]
def jB:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,16,24),(4,2,18)]
theorem hD:Bp cc dX jB:=by decide +kernel
def jH:List ap:=[(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0x5050505,4,[1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xff,3,[0,1,2],false)]
def jI:List ap:=[(0xffff0000,6,[0,1,2,3],false)]
def hF:List ap:=(jH ++ jI)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:O dX cc hF :=
  (i0 (show O dX cc jH from aX (aU (m:=0x86420) j7 mn (by decide +kernel)) (aX (aU (m:=0x86421) kf mB (by decide +kernel)) (aX (aU (m:=0x86402) kl mE (by decide +kernel)) (aX (aU (m:=0x86412) gX kJ (by decide +kernel)) (aX (aU (m:=0x64020) gS jR (by decide +kernel)) (aX (aU (m:=0x80642) g2 kM (by decide +kernel)) (aX (aU (m:=0x81642) g5 kP (by decide +kernel)) (aX (aU (m:=0x642) hX ko (by decide +kernel)) (cv))))))))) (show O dX cc jI from aX (aU (m:=0x18642) g8 kU (by decide +kernel)) (cv)))
def jA:=(IC 144 (IC 64 (IC 32 (IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016b16810)) (BC (JC 128 16 0x435287060598142a1b2410a8708435016902ce05980b28164028e05180a281))) (IC 16 (BC (JC 128 16 0x676b04cad60a390d94711828761050ad60a288c143a0828e438504cc090c4c321b289220514440a1580121b1)) (BC (JC 128 16 0x216004868cc8884a321b221424684808411135822268050ac608898c122a1c22260048a86c88c8811089)))) (IC 32 (IC 16 (BC (JC 64 16 0x626809a18028c41099580287600a1980287430a1d002478485ac2614789121216808859c2214708858c2)) (BC (JC 128 16 0x876804d286ca311c1453102886104d026350d94432826b436486d6c99c4a041436b848e25018c71082))) (IC 16 (BC (JC 128 16 0x22210460848014722328c20050cc60a118c14133828e200501120b04462a083589)) (IC 16 (BC (JC 128 16 0x85420512420a2886141a2c283456446d60881ac1359002682246d009a08011034028d44648d05198919002)) (BC (JC 128 16 0x876984868b098c8412323c26021048b051e0a3b14221048a8cc88488122b1682104d6420a15881469082)))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x8d4684d04409ac881413282824505028d0a0519942b442816704c0d00a059014790828c210516420a2084138)) (BC (JC 128 16 0x8e47651c8f0a19a2140b5b26b62cec58088123a34220230444460a099013191028d22051c440904881472342))) (IC 16 (BC (JC 128 16 0x8b60051c800a0114142a0026b2304d0460a351e14691828d4765124608860c0b2326462c905a58b229)) (BC (JC 128 16 0x626304c0c609858014032828a600516c60a05ac14721826783068a0a150c14620028a630518860a2d941413582)))) (IC 32 (IC 16 (BC (JC 128 16 0x82440516460a1104142218281440506ca09a98b3416a6004cb05994b232b2656464c4ce09819c133b002)) (BC (JC 128 16 0x6b8314400a091c140a382816b8480d6c9854c622028a67050cd60a2d90147220268830c840a2c801441002))) (IC 16 (BC (JC 64 16 0x8f400a09a028f4309971816809ad9c28668ca198828f200a3c8c284610a15a328a640a2d9c268c6391c2)) (IC 16 (BC (JC 128 16 0x666804cad00a19a014234c2806804c2d00a0da0133b3428c45051e8e09a60c1b4b28369850ad00a390813331)) (BC (JC 128 2 0x1aa0c23402)))))))
def k3:=al hF jA
def jC:Tabs:=((Index.flatten jA).map (bd true hF),[],[[]],[2,3,4,6,10,11,12,14,20,24,25,28,30],[0,1,5,7,8,9,13,15,16,17,18,19,22,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jZ:aS true dX cc jC :=
  aN (aD hG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cJ:Cf dX cc jB jC 274 13 16 k3:=ai hD jZ (ae _ _) (by decide +kernel)
def d7:bR:=K 129 0x1f9d329b2724b9839b9321fc699392a18 256 512 [0x925d4a6e6867553e8584974e4428261e120502985694ad91248886aca647aa2c72655a4f35110f08ab7fa30ca27799806d662f228f894132131d1096a995b8a85e]
def j0:bR:=K 549 0x1fae4c8bc4ad0ef0c9cf9327264f24c9f263270f8b258ce5d12e4c9e7e483f235c9907c6f9327264f264e4c9f9319393279327264fe4c9c99393279327263c99389cda16a4 512 455 [0x8088a24c25d26682b0fc561b324093e8803ad4042f143b5aab4891995c9659a281edf6d9948e1669b4988c25f2dd509d48a35045c2d8f87a39198c04c2475b218aa54a99c86371a8d0621a7db8dacc73e13c28ac3b939320b11401340d061c54029390043e213d98c3b10863e9e0ec092a5489e45a15067a3ca40006b3493474b22d2c032617e11870151608c210b84c220f0680bfdfa0337189120642039f0f77b3d5e6ee7539dcce571385bcdd6d35da0cf66b3196c96330d80bd5c2d94ea651a51247036948a23c87c3a15037cbd1e4e870371a8ce653057ebb5d2851e8e4621d0c7d3c1d4e66f35180be5e2c95caa5429908823b1909c4a1c0c43608e96cb4578b94e26d02803f9f8ec742e9609845200a82efe77b60d84a249206c2e1682562aa25aac08af0404622f102878145082ab5c813]
def gg:=F Wd 168 (Y d7 184 256 [0x37ffaafa5cbe938972f373cbf5c972fe552770b9e5fd513f959c88b77f563d06b3a1c87b27c55135757e41959c15])
def k4:=(B gg)
def eG:=F Wd 168 (Y d7 184 256 [0xa79b72feac9fd6731ee9e2afc8c744f623bdbf8ae6905d3986b39f82a972ff41f1190878cc88f03623e2ff68f42f79af00989fc5feb5cbf5cd72feaccf48f08f,0x97facd15dc6ac7a3212f1991deccbc635fe3acc853d990858cc8ae6646accf4af198ec7311d9d0e46477b3711d66429ecc8ae6646b15445abd6b97eb99a37b5a,0x1bfe5b736f6dd9c3ecc840c6641fe35cbf2fd51939ec9e8e6f0aee1ac2ce744f42c583a43897fcf47f12e1fd78f4bfe5f19c4b90f8ae2163c1d65fbf5d3910f7,0xdfb8b5179c6dcb663516a867c8afae5])
def eH:=F Wd 168 (Y d7 184 256 [0xb8bc843c47f93b5a2bb979af3cb7ee2d45aa19f22beb96ff97eb91c3cac9c8caa5c87cd312fdc564e435ff2db90f9725c87cc711c5e44791a93c6b9dc2bcf235,0x37fcef335ff55ae7aadb9cf07d1e795838ac2f23bd1a6709188fa7f0b9e5cf45a5c1f3ee5b978b6e57f1b3583d7887fa97ee21aff97d1711e795838ac2f214f4,0xdd9cef334cfd5668b7e04])
def jD:=(eG ++ eH)
def k5:=(I 64 (B eG) (B eH))
def eI:=F Wd 168 (Y d7 184 256 [0x2cc8ef6bfc75ac8d5ac7639a47673f0551a1ddc8e83e236e23a0d88df10db90ff68f43af1d03c468777fcb5ff0edf10db97facd0eee46acee7afc47a3b91d00c,0xb5a1ace6686a95664761ccc8ec55f91a2350bc4688d4271191dec75e1aff0afeb31dfe41733fc959b78691a7b5912fd588e93e310556fe4726f05201fd691ace,0xb7d72d689bdad14f35dff2bcf1d838761790d5cf72ff59a232acd105ccd7e570f1ddc764e435a2feacd1ec9ecd1ef6b878ec9cf5ad1d74ecee3b1cc8bfd])
def eJ:=F Wd 168 (Y d7 184 256 [0x51a21f15c444286322d381a8854ce8a6234477b2fcbfd66882e6443face46877723ac7a34477b34417255191d872323b1546882ab34426e33b91decdf23d7e,0x8d49711a23bd9a223ccd7e5ad1b7b510fb5a32fd74e8ee4748f11a23bc3c8c8e90e2323a4188d7e7a3f88d1de0d721feb341fd78f468ef06b90ff6391a2351ac,0x2d699cab9ee43ecd10b18cd100f6443fa7b39ec1ddc86b45f97b3441ee33441d633441ce33441c63321ac8979be334416e6a8d11a95623446a5388d0e89e8d1,0x17736f6b473cd68b6635a2d78d689bdad14f35a2c1819afcb5a36f])
def eK:=F Wd 168 (Y d7 184 256 [0x87cc711a8ec20c311a6e223c8d43e105d88d33b5ff0edf0ee73115ff0edf0ee732e577fcad3395aee2b51d8569b8ad29cad43e159395a81c2d68be635a2f5835,0xfe3dd9c74dc43ecee42e633b90b78cd7e56319afc83d9dff0afea346de25e8ff9158effae41a6231dab95dff2b5dc56a330866bf2d6887d9a22aa5c8d3390cd1,0x179f72b52785b8f7ffb8ad45615c3d4e57f9395b745e5687772f16dcebda8b55a75ec58d772bf819f22beb9573dff2dfe43ff73beb8f7])
def eL:=F Wd 168 (Y d7 184 256 [0x168e783e8d7e5ad13786688079551afc84dc470f2b1dab95afcad29cac7689c8ef46bf212711bebfe59d78af3cae830775e1de7a2ba5c1df50e0ee830775eb91d,0x2d7e5699cef33473cc8bde6bc235f9de6b9de6b47aad])
def jE:=((eI ++ eJ) ++ (eK ++ eL))
def k6:=(I 128 (I 64 (B eI) (B eJ)) (I 64 (B eK) (B eL)))
def eM:=F Wd 168 (Y d7 184 256 [0x121ad17facd11ab344ad11dd3b344743ccd0ec733447673344752afc8d11d0bc4688e84e23fc86b215fd6646acc8ec7311d9ccc8ebf0551dc8ed1e8d0eee4748f,0x122abd8e47ce88e8a623441559afc95a26f0d443ed68807f59a2359c8d7e4759a2354aa345ad11d0ec4688e86e234477b35f95c3c77ced5c76bf1da538ef9da27,0x510fb3445559a234f66884cc668897ea8d11d27c4688e92e235f96b4dc43510fb5a215f1ad10afeb3446ba7468857f59a2350f23443fde3d1f3b5721ad10fb5a,0x16ae56bf2d68dbc33])
def eN:=F Wd 168 (Y d7 184 256 [0xb4a72b50f8564e56a070b5a26f6be7475ed68a79acb2635a2c1819afcb573dc76bf1da6721f66bf22aacd10b18cd100f66bf2be76ae42bfa8d15afc82e477235,0x5a3bc11a3bc1f46882aa34426e234477a351b859ff0edf22bfe1dbeb95f3b57fcad3395a90c2b43b5ff715a8ec2b51b856bf8cc2b4dc5])
def jF:=(eM ++ eN)
def k7:=(I 64 (B eM) (B eN))
def gh:=F Wd 168 (Y d7 184 256 [0x2c76ae56bf2d68bf635a2fb819a21f6688aab3442bfa8d11aa344774e8d11d0f234476391a23b391a23a954688ebf2323a15])
def k8:=(B gh)
def jG:=F Wd 168 ((U 256 64 [0xa6957f5e47]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k0:Lo dX cc 9:=by
  have f3:=S cJ (nx:=B []) (nl:=0) (Z cc 2) rfl rfl
  have q3:L cc 3 gg:=(f3 gg (U 2 512 []) (by decide +kernel))
  have e3:14 = gg.length:=by decide +kernel
  have f4:=S cJ (nx:=k4) q3 e3 rfl
  have q4:L cc 4 jD:=(A (f4 eG (U 512 56 [0x227178b47a3514464611d178b27e2f168a9162b138e47837138cc6c361e8c452248e894553f1d]) (by decide +kernel)) (f4 eH (U 512 56 [0x25a3f1f8fa58ef198e1dcee8f8e9de3b1c8d8ea3519]) (by decide +kernel)))
  have e4:111 = jD.length:=by decide +kernel
  have f5:=S cJ (nx:=k5) q4 e4 rfl
  have q5:L cc 5 jE:=(A (A (f5 eI (U 512 56 [0x55ac48e472391c8e9057abc88af57abd5eaf31240c4848ac4962b922400ef0800ac22ab03bc4e28773bb58ee77b81992c1f2e44c3e4f10188e2ad3ba7c025a,0x562b1591c17c75213c55a423647178bc5c1e170b8a8562b158ac572b8093335014ce3647230825f1f96c6c5f1e55cb0cd1a331923119503662e9f8bb64ef6f,0x57abd5eaf57abe3f1c3e00804833d9ecf67b3d80868380d0bc5c2f178785c2d168b45a2d1688290472391c8e2f171b0d86c361b0d82f178783c2f17ab158ac,0x9051436405450e421b3346e43240f108563e91904513322cca6a6490241412995990e21f1008442368f26804024f2653299178b88e472391c8e9057abc88af,0xbc1dd3f68bb9c4e373389c4ee7791494ee773b9dee9713ba28ee66331dcee1bae574720037564f600020c4003b1157644440fd48863a11d7245210d8987f45,0x713106ce3244849a46623b804eea0b55e4ee904fa813f69]) (by decide +kernel)) (f5 eJ (U 512 56 [0x9d4e046000cce66e9f0096936283f9fa58a0502808b2d999165f30974d140a0389c663364828120a093ca140624824120ac280acc420248a0ef77bc804e262,0x48241684a002d4ef3f585b8cc8a9e93a7e210da416a905a2c2da8a454f442e9563a558ac74959d4ac74b91c8ab3118956d58f270573b3747102809086c584c,0xf8803e22a387c4a2411088461f01054542a8fd0e85440f8083c350e86c3c1d0c8011f125999972475711c8eaea0ab95c475711c8eae31500dc8c372103661,0x9207a9c291448c3e020dd50337ea58d03633a506c3419a492a9a2026c4e9922a5880413fa493c3c4e2751a953dbd06c5822a307ea7460d8983e20000844220,0x1ea7d280021a78544221160803e2b]) (by decide +kernel))) (A (f5 eK (U 512 56 [0x25978b01f2e934b7380dd34b2582f07cbe4f104dc894c2c87aa34b1b92ea221240803e501007c441f24c9c3e1f1e088441f010a858200f8ac061ea80a45003,0x2752700b037430ee9f0096a86008240c3e0082412075b00806081f00a08f67cab804027b3e56ab001ad1eeb1573e8100021ab12842008c554001f000d06976,0xb024120776c4e6e517583558ed4582c2eb4cafa41206e4221235723b9c90884a0226b16ba5d7a7d7d331b96277b9455635b271dd60c73ba26ae4e33228ef56,0xd90c8af32110884427a588844222415eb057ac15eb0931b960afa7585209057abc8844572c08844222408890332ceded36b4e8dcd3583558ed4582c1a74d,0x2e2c10c802a86432241204f4b546c4664556ad8c150064009032282b222b34a8c955b38640165333c6e05a]) (by decide +kernel)) (f5 eL (U 512 56 [0x2a66ef2bbb9853222112653231002112098322dd72645cdb4884422110c8644fa7ee89f3bd4ac673332e16eb63308ccd7333192e45a0093e00d639990ccb7,0xd00001164806c3690480b0581b0ddf6f93dbd9dd2077bead12077c02592cb55adeef81bbf800177a25204961b56240fe484cde046234ea653477008053200,0x3e82c37802502efe1a]) (by decide +kernel))))
  have e5:222 = jE.length:=by decide +kernel
  have f6:=S cJ (nx:=k6) q5 e5 rfl
  have q6:L cc 6 jF:=(A (f6 eM (Y j0 274 512 [0x4288b5190cb8c2aa555c8c4d4666169e6e4b35d52705028ecce64a30dc8e48b372052228bb289b8cb8a30a5f8bc5722ccbdf32658bbbf127c877f968b10a0531,0x1bd4d1dea4ae3d034d348d5a69bd37abb9c3a6e5a16854150457c8a88e328ebbfda5ce66ccbf9efd9096e1dfe23bf8f69da63990a1665c8e42cc96673268d38ab,0x1878787878787871277b277e943f43c3c3ca9c3c3f1c71c71c71c71c24290a43c24290f1c71c71c485891227ac89c91f591bbd5eaf427bd12fa923007ac78f7a,0x3fd31fffffffffffffffffffffffffffebf3ac89f5ebd60199bf9d7bdefcf800f57d758f00c031cc633b3b3b3b3d8c6767bb3ded8fab3dfac85ca5f59338787,0x5cbb8e38e55573a86f5ebd664e56c37af7bd0d0d807adebaf5004018e00c7c19434343437a1b90ca1933842108421087591b97beb2d70842108f1e3cb1ff4973,0x9709b1f339c0808b0219cb56ad54d5d013ea2bdca48aa7d4e750502d40a72def56ca5ad923bd2d5bd601eb247d664e62e60df51df51df51e5edf4fa7d202e397,0xcf1cd59abb2ecaa529580a8c6c2c32161aecd4690b9db9d3354191557eefb86b5f7401a03e094ce59a9ec8aa32bc1acbd27a983a904899b304e7cc446bdee6,0x2fa3379044558ab977084d9e55a3437ffffd15a2c5199a7b0c52189133d6c0f026a697bd81607bd9f39fb251572d0186d05995e84d97461b4e8c2be0b6ba1913,0xd9b367bcec9acd34d3a329a4b6acf7589134962694e76c4b026a697bcc63509f03c0f026e04dde8931a1f31bb657a27ca9a46e88e74df396f9eba134aa955ef,0x1a694e9a4d52657b911baccb1f0bd9546a3b228cf01e5b702ab1e074d2d998130937b98e0b39fefb9bba5b9f331a93d8c6350dd9b367d93926daa76b96cc6359,0x1e6373b9cd669b2e1a84db5b5b5b5e37b46da1ab48913496242c4dd45df9e3a73bf44740d034089ef449152dc49f65f45d3597cb4e72a5fc71795e5f13796a6f1,0x680ccf2f2f318c4111548efb4ca64dde7dd6679f1b7931bc0cc633882248e9cd46618c315b2ab01c0701319cc10154d030d4d31cfd9a9a6ba18c6a2bdadada,0xd34be9799e9a9a9a9a9beef4d66c9313514a92ab0860ab0a61393535c244bc48912330663ccf455154579f8c8641088d7bdcc5f58430f59fb19c8aa2ae92ba9b,0x608e6a35aff0ad1c6346b55adcca69a692a5e20103ca9a69a5353535353535353535e9a9a9a9a9be10080c54d34d34d34be94d4d4d4da48a9f0804062a4a9a69,0x1933823e8fc210841f0ae39d37c17a356a01e8fffa2c58611cd5e35cd9b158b3d2e4e561c16e86a69354526dda98f23fd11e83d3ffff47f4672dff9e641839470,0x7beaf3aeb6bdd1d4a0b50136cd4c79dca1bd57f1ef63eaf53fe673b75e7c70ff79ef57b5c79a6699a7b346cd994ef94af3d4ebcff2cf49df9eabfc6a7f1ff2b,0x60171c71c70f7bdf0204080f8102040810204081c71c705c71c6978b03f585fa040816270204a9c1151610841f0f2f46ad5ac1fe4545f421e57ef33f39ab594b,0xdee44aebb2b2b79667eef9b61f5bebb15dce38e38e0b4bc71a5d2bcb8f6974be2e20408101f02a610d6478fc2282a17563562b56194a339d0202d03ce2e38e38,0x1a745e8e59a3a8fd646f8d6b43f18c6b3b325a5f994f36f61fe1b1b736319fe595df9e3bf7ef98ce3bf97fbdefcf8457eff69f49df2952ffcb7f155154c59fdd2,0x62644c3366cadd3b2ceb9cec55cbd52a481b72898421085c1cf5dc9ecd96f7716e6e0d1fff45f357986f0cc16b23bf35ae54fe8fe8ffffe8fe9d3060c5b8411,0x76add5212c8f1e11143aa4ff735bf8b36065c63b6aed572d5bdeadea9572a894b9325081538e7215bdea9ea529aab5584f5cbd55cdecdd3018a5194e59db83,0x28de9fffff8268b8861c696208596da35b68d895b0db25903435e1a67bc15055e0afec62bdc8063562bed8fec0c823815055d090857684f5d8a12ec6284bab,0x201647ffd173562baeeec8f26efee1082cd5ac18bfa3fa3fa379708239ab3a0d69d7868e49a39d33a7fffeb4183fd6a58f02edef00cca9957befae10bfbbdb,0x147ffd17becee6cf46f36f10df19860dc1cb9c03c4bbfb5ac6d6f6bf43c835bf451fd1ffffeeae1047022f4732d1627e8ff4f4e8ad8e6b4b5c389c4841f0c1b,0x714cba1747bc7d19bde477190c30e55cacb9e45d91c218f68fffa2e21875c5e25c748e8f7acf16559586368c8da35965a10c33861dd71c2e0e108509e29ecb83,0xfffff0fff8ff874823ffe8a2fd134618768fffa28c55e85a28fff9d915b40d6c7197bce39ab84334d1fff44e53968cc8b93]) (by decide +kernel)) (f6 eN (Y j0 274 512 [0xeb9a84a25d6b530b0eb1aa8ed5ab6c2c2a5294f539861861cab11fffe108411bf9f68c2108619c118a3cf346fd11e71df8421044ed9d676c71c702ced91676,0xdfe9b2552fbcb7efe0c95319531a12bdc88dd865316c22561d83d7baeb12895f586c2c2f50944baa6a6161d4b551db0f584a25596616159cc2cc398616618983,0x2f3d4350d290b0ae83d077507706868686f8c6db30563219fd8af72781a3a86810d8478fe3eec7dd327b56a7ccbb351a0619579843284342dfbf7f6ac37bd0d2,0x1f9c33f9f9f9f9f9f9f9f9f976bb5dbea6ed76ef1abaa5a6f9aa6e58f7bddb5329eec3e63218da76e710f87dccaecfc3352e9e84a8684db77eef4cb58c4d414c,0x16d6cd9b70db65529f05b6bddb6edad9b5ef6bb6f17bf3f3f3f3877f2edf368e3df36cda2cc2f09ef5b6b2ba4b0bc07bc615b5db6fe6d6861776c2f17bdf9f9f9,0xfba0dea92b6904c8ca963925495c5b25495712ae5bc4ab96ade035bc16aef56d79ad37956aaa71cb53f8f7eadc3f8a70f90240fad902159d6cdadad9b6fdb66d,0x421c63084217042e7fb7dafb5b2f6fb488899c95edf6f925ea79339124a4a4a4bd25252525252525252525252525b5b4a4adbe92b691d52d2c8f1db514baa4f,0x1d1a38afcf7fc7ab468f3a7bdea7abe2bce9d3a74f74e9d3a74e9d3af6374e9d3a74e99c99c95deabbc67e564c6233ea125249e60faa1a6767672a7b5169021,0x6d435f3e7c52bd506a550635d3f4fba9f74cdfcd1f3471dfcf3fe7c7beca2bdfd722f191ab17f657cf9e7be82334fb974e9d3a7ba74e74e5bce9cfd1a1fe8db,0x366cd9b3672aecd9b366cd9b366c94141790a0542dac8f1ca114a985ef214134c3d62800a094651a21886217442eca3887e7c7da33f032e9d28af755c894f01f,0x3977cfd25eef7ca4aa29ad59b254d34916929a69292c235434a562b8aada478abb15762aecb3c56accb27248bd93927b15245ec9c9311153491ed6796cd66cd9,0x5ce18e6b1f55122410f4c5e7caf78f3b917298912aa013ba715845a8694a5b4ae48e923a48ecc39209120862bdfd722f784d01ea480049b622a19fdb9f773ee,0x1ef7da4aa2b5d55c70948e38f3d4618b0c65b4cd347268e4d1d9969a384aef7da4626a3aa91958c256299f67fce38e3859314f71f1ae8d73e36363636349cfcc,0x21927caf7222eb183ac5ab7a674c53eca7c2ae855cf856158556ade7b5bea0515ee5e5a087ae100a5afb46615724fb89f766993fce6a5a058a5103ad64fb85e,0x75cfe5c7e5c7e5c738d014050173be2bdc8a40d45c16e391a6ad7bc56ada03d3149f2bdc96adf78c08f03460cb0c65b50f85dc2ee1768de6df0f0f0ad5b4119,0x35a77faaefc7592954bc26a5deb265a28bb22a8bedb32e265c4ca65cf332d55716f7ab7bcf6b79cca3efaaca9cde55ab780d6ef1c65f6ddf552fd39dfdabd83,0x6a4d4657195c6532e85996e733665d111112ff69209013f42be44520df3b73893eabdcb8c32d93d8bf3e3e7c7cf8f9fcf9f7e7bf178aa55997bf51febf517614,0xf29209010a88888488520dfb519464425b66fceef3bbceef3f9f44fce13232a50cded7b7ebf465fd31016b519554b956b6d4a7fe894aa5e1b52a88eafebf5fa2,0x159c410b38858820871c71c2714cfb3fe71c71c7b3ecfbdc71c8d7b8e391b1b1b1b1b1b1b1b1b1b1b1af8d8d8d8d8d6987a6292d2222222279d12a8c5aad72920,0x60fffffea5695f7fffffbea8fc8deb52b4aadfc18305d060fee82b2cb2d346f29979f13f0bafb4ca65f596f2f2fba34ca64d6d6f2f26791e0665932995967979,0x7d2cc4e4e4e6f5b273780e0735a59bdccce72e49c9e08b045841ac210f22a2be10843c8a8be7d55f9dbe0d5ab559151567356b0735596596ffffff2ffd4ad2af,0x127039381c9c9c9c9c9c9fc0703f89dcb972b01c0eb2cb2cb3d627272773e0381cd6666f7b3392772e49c9fd4c9fde27b1b]) (by decide +kernel)))
  have e6:108 = jF.length:=by decide +kernel
  have f7:=S cJ (nx:=k7) q6 e6 rfl
  have q7:L cc 7 gh:=(f7 gh (Y j0 274 512 [0x1293392bbd37bcadd2466258e50cd3cce71041045e5912d643888b3ef7bdef7bdec5dc55c69c65c78f1e3c61c78f1e3c78f1e3c7c6f7bdef7bdef78f1e3de3c7,0x1bd382505d062ae9134ca9ca5c798912f8eba697c89c8589132466903a69a6933e3edf2c7286f310410410410448d90410410410410411697277d13d131c66b3b,0x16b7bdee57f793c8fbdef7b95fde4f27af7bdcaef8eb9937c183060c183060c183317060c183060c18306cccbbe4ef908b34af5abdeb2c88ac4c889ce83060c1,0x2fefb8e1fdef7b357df71c79f1e7376f6ad5ab56ad5ab56ad666dab56ad5ab56ad5a807f4bd7e2fc1798bded61cd1c6dfacae6ce38fce7356ad5adedb59c36ae,0x2cecf3b6f8fb7bd4f7bc78f1e3c78f1e3de3c78f1e3c78f1e58dd91bdfdf9debfe3d56164f7dd9ef77b3928d3dec3d4e78f1e3c78e79167de38ef1c77bdef7bd,0x6ea9035505e0c183060c183060c140783060c183060c182c0cbb25ec948a9caef222b43222d45eeec183060c0ec1176cff19e7ce7adff3e3dececef57cf93c6a,0x68ed5437b366cd9b366cd9427b366cd9b366cd9b1cd15f4bd784bc2129f4471b6ab53a337a833debb66cd9b363b65ef7b95fd2592faf7bdcaea92c97d7bdef72,0x135187fc3fa93a8b99b841f317ffefa138429ce80fffe9adf237506fa638416a5bfff59ce7529ad4f6b7613b09def7bdefa1213ddef7bda2beaa1213ca91390b,0xd086d0d59d55bc3435efa1a17d0d86869a82e8684cf7bccfabb7d25bfa1bd0d7989f7a1bd0919e3de43cc68d1a3468d1a34f3468d1a3468d1a3468d38d1a34e,0x12bfaed76f15ef7bdfd76bb18af7bdef79db35699a90cbb76edd88b015de4456d6444c4bde9e9e9e9e9e9e9e9e9ae9e9e9e9e9e9e9e9e9e9e9dd4f4f4eea78cb,0x1ef7bdef7cdada69e3923357dd719b6515f4bd76dbb6919f3f71c66b8badb79a33deb972e5cb972e5cd39b972e5cb972e5cb972e5ce5ce6faef8dcb9739bdef7,0x6f7f6974be2bdef7bbdef7914c194bd95e195b191166e6e6e6e6e6e6e6bf37373737373735d9b9b9aecdcdcdcdcdeb6f7adb5d7daf3ecd5f7bdef7cdadbea2b,0x27aef7bdef7c5051e7bdef7be5cdf706f7bc00000000000001e0000000000007000001c000000002f7bdcaefd2e95e57bdef7bce5ce991774bde96948a095ea8,0x56d7dd71a9c71c72b4def14f54b1ca1beaedec30c30c30c31547536c30e61861cc398a8361861861861861863a51d28ef5fdef7bdebca0a1ed5fd27dca2e504f,0x32977275578e38e38e38e38e38e38e2ec71c5d8d45e38e38e38e38e31a6e2d72e6ee4e36d5d5bd5b6f76e64abb9770ad6e6ed6ad7cc9b8e3e58c8943a3b52d,0x9449dd194f9ca9dcdd59e38e38e38e38d49e38e38e38e38e37bdefdbdef78f7b874edfbdef4af7bdee5722795dd91177bded79f4af7bdee572289b2bb32229eb,0x63defdef7a51477565def7b5d7d]) (by decide +kernel))
  have e7:16 = gh.length:=by decide +kernel
  have f8:=S cJ (nx:=k8) q7 e7 rfl
  have q8:L cc 8 jG:=(f8 jG (U 512 56 [0x89190cc6490c822a663347a2864324763066334722e643246e2d138fc680000000000000000023200000000000000000000]) (by decide +kernel))
  exact an hD q8 (by decide +kernel)
def dg:=0x55331100553c150c
def eh:List Nat:=[0,1,2,3,4,5]
def jK:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,0,8),(4,4,20),(5,2,34)]
theorem hH:Bp dg eh jK:=by decide +kernel
def jN:List ap:=[(0xf0f0f0f0f0f0f0f,9,[0,1,3,4,5],false)]
def hJ:List ap:=jN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hK:O eh dg hJ :=
  (show O eh dg jN from aX (aU (m:=0xa86042) hD k0 (by decide +kernel)) (cv))
def jJ:=(IC 16 (BC (JC 16 16 0x8016014214112312212112018218116316214314010611)) (IC 16 (BC (JC 16 16 0x6a1691681871861851841671661651641471461451441831)) (BC (JC 16 9 0x8f18e18d18c18b18a18918816b1))))
def lb:=al hJ jJ
def jL:Tabs:=((Index.flatten jJ).map (bd true hJ),[],[],[2,3,8,10,12,18,19,20,21,30,40,44,48,49,53,58],[0,4,6,9,11,14,16,17,22,23,27,29,32,34,42,50])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:aS true eh dg jL :=
  aN (aD hK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem it:Cf eh dg jK jL 41 16 16 lb:=ai hH j1 (ae _ _) (by decide +kernel)
def mh:bR:=K 13 0x1c98 256 512 [0xa7a6957f5e47b8]
def mg:bR:=K 83 0x6e9939327c99393279264 64 682 [0x40a689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2]
def jM:=F Wd 168 (Y mh 184 256 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k9:Lo eh dg 10:=by
  have f9:=S it (nx:=B []) (nl:=0) (Z dg 8) rfl rfl
  have q9:L dg 9 jM:=(f9 jM (Y mg 41 64 [0x1375565179669271461ffffffffc1f9eb8ed96986e9aabfcaa5084cb18423bdef5284220800ffff1cb0c]) (by decide +kernel))
  exact an hH q9 (by decide +kernel)

def raw:Nat:=6139269410163791116
def wit:Circuit:=⟨[⟨.and,[3,0]⟩,⟨.or,[5,2]⟩,⟨.and,[7,1]⟩,⟨.not,[6]⟩,⟨.not,[8]⟩,⟨.and,[4,3]⟩,⟨.or,[11,10]⟩,⟨.or,[3,1]⟩,⟨.and,[7,4]⟩,⟨.or,[14,13]⟩,⟨.and,[15,9]⟩,⟨.and,[16,12]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (i5 raw) 12 :=
  ⟨wit,legal,by decide,fu legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (i5 raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dt (T:=raw) (Tp:=dg) (V:=12) (p0:=2) (p1:=6) (p2:=30) (p3:=31)
    (by decide +kernel) (by decide +kernel) hH k9 h hlt
end PEqualNP.Outside.V_meta_129018__k12

theorem PEqualNP.Outside.V_meta_129018__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6139269410163791116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6139269410163791116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129018__k12.upper, PEqualNP.Outside.V_meta_129018__k12.lower⟩
