import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129298__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 64
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a:Sig):Prop:=a ≠ zero ∧ a ≠ one
def allowed (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem AI {u d} (h:allowed u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b = bin (flipOp d) b a:=by
  rcases AI h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem CX {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases AI h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (target:Sig):Nat → Finset Sig → Prop
  | 0,S=>S = {target} ∧ proper target
  | k + 1,S => ∃ (U:Finset Sig) (a b:Sig) (d:Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target:Sig} (hp:proper target):Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
    (ha:proper a) (hb:proper b) (hab:a ≠ b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),Live u target k S → Prop}
    (stop:∀ (hp:proper target),motive 0 {target} (Live.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
      (ha:proper a) (hb:proper b) (hab:a ≠ b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:Live u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma BL {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma Cb {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma bit_zero (i):bit i zero = false:=by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i):bit i one = true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b:Sig):bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b:Sig} (h:∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u && bit 0 a then neg a else a
theorem Cd (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CP {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CQ {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact CP h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem Ai (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Ce (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,Ai,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute:List Gate → List Sig → List Sig
  | [],w=>w
  | g :: gs,w=>execute gs (w ++ [gv w g])
def AK (w:List Sig) (v:Sig):Prop:=v ∈ w ∨ ¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=AK w (nrm u v)
private lemma bin_laws (a:Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws:neg zero = one ∧ neg one = zero:=by decide
private lemma At {w:List Sig} {a:Sig} (h:AK w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:AK w a) (hb:AK w b)
    (no:u = true → a ≠ one ∧ b ≠ one) :
    AK w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz:AK w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:AK w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a = b
  · subst b
    left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases At ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases At hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem BN (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem By {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [Cd] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Ce d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BN a,BN b⟩)
theorem Ae {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CQ hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact Ae (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h:Repr true w a):Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v:Sig):prime d v (if d then zero else one) = v:=by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,Ai,bit_one,Bool.and_true]; simp only [ite_true,Ai,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (Ae (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact By d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact Ae (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma Bz {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:AK w z ∨ (c = 1 ∧ witness u w z)) (sub:∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=BL h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:Live u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,isNot g = false)
    (hp:proper target) (hout:target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':AK (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=Bz ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [Ai]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [Ai]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma Bo (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R:Type):=R → Bool
def inv {R} (a:Wire R):Wire R:=fun r => !(a r)
def combine {R} (isOr:Bool) (a b:Wire R):Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d:Nat) (a b:Wire R):Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a:Wire R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def cost {R} (a:Wire R):Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs:List (Wire R)):Nat:=(xs.map cost).sum
def AB {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,AB u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ AB u bank a ∧
      AB u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:AB u bank a)
      (hb:AB u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h:Reach u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h; exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def kept {α:Type} (save:Bool) (x:α) (xs:List α):=if save then x :: xs else xs
def Run {R} (u:Bool) (goal:Wire R):Nat → List (Wire R) → Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:Wire R) (rest:List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:Wire R}:Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)} (op:Nat) (hd:allowed u op) (ka kb:Bool)
    (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))):Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:Wire R} {motive:∀ s ws,Run u goal s ws → Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:allowed u op) (ka kb:Bool) (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem Ao {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem Bv {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AT {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AB u bank a):AB u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem Ba {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bc {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:AB u bank a) (hb:AB u bank b):AB u bank (combine op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [combine,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [combine,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [combine,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [combine,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [combine,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [combine,ite_true,Bool.or_true]⟩)
theorem AM {R u} {bank v} (w:Wire R) (h:AB u bank v):AB u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CK {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b) :
    ∃ q next,Reach u roots q next ∧ AB u next (combine op a b) ∧
      (∀ v,AB u bank v → AB u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,Bc op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,Ba op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AM _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem Bb {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AB u bank a) (hb:AB u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AB u bank x ∧ AB u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CD {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AB u bank a) (hb:AB u bank b) :
    ∃ q next,Reach u roots q next ∧ AB u next (comb d a b) ∧
      (∀ v,AB u bank v → AB u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bb hd ha hb
  rw [e,← cx,← cy]
  exact CK roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BK {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ AB u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=CD roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=Bv a (kept kb b rest) ka
    have hlen' := Bv b rest kb
    rw [Ao] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [Ao,Ao]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AU (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem Af (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AU (observe v) ⟨j,hj⟩
theorem Bh (f:Wire Row):observe (table f) = f:=by funext r; exact AU f r
theorem obs_neg (a:Sig):observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma Ab (a b:Sig) (U:Finset Sig) :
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
theorem list_run {u} {T:Sig} {k S} (h:Live u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (observe T) k (v.map observe):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=kept_nd ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact Ab a b U
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a :: b :: rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha':j = a then Or.inl ha' else if hb':j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem Ch (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bh]
theorem CH (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AU,Ai,AU,AU]; cases d <;> rfl
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AB u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AU _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AU _ i).trans (bit_one i).symm)
  · have:=Ch a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem BW {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,CH] at sub
    have rep:=By d (Ac ha) (Ac hb)
    obtain ⟨k',S',hk,run',sub'⟩:=Bz (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def AN (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all AN = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [AN,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem CR {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (h:Reach u (roots.map observe) p bank) (hit:AB u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AN,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BW h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,Af,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem AV {u T k S} (h:Live u T k S) {r s:Row}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem BD {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=AV h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem Ap {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases AI hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def Lower (u:Bool) (roots:List Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → AB u bank (observe T) → L ≤ p
def AG (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def BR (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem Az {u roots T L} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (essential:∀ a ∈ roots,BR T roots a)
    (noRun:AG u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CR hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact BD run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem Aa {v:Sig} (hv:proper v):¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p:Nat):tbF w p = w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def tbMask (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bit_W (r:Row) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i:Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i:Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i:Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem Ak (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
  unfold tbMask
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b:Nat):W (nb o a b) = bin o (W a) (W b):=by
  apply bit_ext; intro r; rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0:o = 0
  · subst h0; exact tb_land a b _
  by_cases h1:o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u:Bool) (o:Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full:W full = one:=by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat):Prop:=Lower u (rootsW R) (W T) L
def baseOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ AN (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all AN = true ∧
  (∀ a ∈ rootsW R,BR (W T) (rootsW R) a) ∧ proper (W T)
theorem Ah {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,BR (W T) (rootsW R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]; intro eq; simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [bit_W,bit_W]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [AN,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [AN,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:AG u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=Ah hB
  exact Az b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem Bt {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem CW {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      AG u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    AG u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=BL tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,Bt (hn.erase _) b,Bt hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact Ab a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc:=Cb tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem Bd (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem CM (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CN {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem Ca {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Bd,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CM]
def nth:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>nth xs n
theorem nth_mem:∀ {l:List α} {n:Nat} {x:α},nth l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def asc:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l:List Nat} (h:asc l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv]; exact h⟩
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
theorem CU {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CJ (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem BZ {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma AQ {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem AF {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AD {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bi {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AD rows) = kept k (AD rows a) (ws.map (AD rows)):=by cases k <;> rfl
theorem Au {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AD rows (comb d a b) = comb d (AD rows a) (AD rows b):=by unfold comb; split_ifs <;> rfl
theorem Br {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AD rows goal) s (ws.map (AD rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bi,Au] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AD rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AD rows)))
    (hl:∀ q bs,Reach u roots q bs → AB u bs (AD rows goal) → L ≤ q) :
    L + mass (ws.map (AD rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Br rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Ag (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AB u (roots.map observe) (AD f (observe a))) ∧
    ¬Constant (AD f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AB u bank (AD f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (sumc d l)
def mkPool (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=AD f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,AB u bank (RF f v)
theorem rf_apply (f:Row → Row) (v:Nat) (r:Row):RF f v r = v.testBit (f r).val:=bit_W _ _
theorem rf_land {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r; have h:=dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f:Row → Row}:RF f 0 = fun _=>false:=by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r; exact dom r
theorem rf_xor {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = inv (RF f m):=by
  funext r; have h:=dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:Constant (RF f v):=by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v = true):AB u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := AT hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AB u bank (RF f a)) (hb:AB u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AB u next (RF f (nb o a b)) ∧ ∀ v,AB u bank v → AB u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,Au]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bb (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AB u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem Cc {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>AM _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1,o2⟩
abbrev CutV:=Nat × Nat × Nat × List Nat
def cutNorm (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  bif u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cutNorm u d m)
def cutRest (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    bif Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else bif avD u d P m then cutRest u d P vs acc
    else none
def keepC (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def cutEval (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:CutV):Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    bif ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    bif kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    bif cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    AB u bank (RF f v):=by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm:cutNorm u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    cases hn:u && Nat.blt (Nat.xor d (Nat.land v d)) (Nat.land v d)
    · rw [hn,Bool.cond_false] at got
      exact got
    · rw [hn,Bool.cond_true,rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=AT hn.1 got
      rwa [inv_inv'] at out
theorem Ax {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,AB u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h; dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.cond_false] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.cond_false] at h; cases h
      · simp only [ha,Bool.cond_true] at h
        obtain ⟨ih1,ih2⟩:=Ax dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,Bool.cond_true] at h
      obtain ⟨ih1,ih2⟩:=Ax dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (l:List Nat) :
    sumc d l ≤ mass (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,Ao]; exact Nat.add_le_add (cn_ok dom v) ih
theorem Bu {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (AD f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AD f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AB u bank (AD f (observe (W T))) → c.2.1 ≤ p
theorem CV {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=Ax dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.cond_false] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.cond_false] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ AB u bank' (RF f (nb o a b)) ∧
        (∀ v,AB u bank v → AB u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.cond_false,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,Bool.cond_true,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AD f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),AB u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=BJ f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,Ao] at bound
    have m1:=Bu dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Bu dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem Bn {u d} {f:Row → Row} {bank P} (dom:∀ r,bit (f r) (W d) = true)
    (hP:PS u f bank P):PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  cases hn:u && Nat.blt (Nat.xor d x) x
  · exact hP x hx
  · rw [Bool.cond_true,rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact AT hn.1 (hP x hx)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,Ag u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true):∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=Cc q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bn dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AP (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AU _ _
theorem CS (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AP,bit_bin]
theorem CT (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AP,AP,hr] at he
  exact he
theorem BE (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AP f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AP f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CE {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CT f onto
  obtain ⟨fz,fo⟩:=BE f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CS] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def swapN (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def CC (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BF:∀ (i:Fin 5) (r:Row),CC i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold CC; decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,AP,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))):=by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (BF ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd:decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3]; simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd:decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3]; simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>swapN i v) v
theorem Bx:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=Bx l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AP,AP,(BF ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CO {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
    (h:AG u (W T) k ((s.map (permN l)).map W).toFinset):AG u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:AG u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      AG u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':AG u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2:permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(BF ⟨i,hi⟩ r).2⟩
      have r2:=CE run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def only (l:List Nat) (p n a:Nat):Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q:KwD):KwM :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwOK (T:Nat) (q:KwD):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
theorem Al (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2:=by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem BS (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=Al (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem Aj {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AX (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=BS b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem BP {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem Bk {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem BQ {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← Bk hv]
  rw [AX,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem AR {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq:m = 2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq; intro idx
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
def mkRep (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem BA (N:Nat):∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=BA N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem BB (N:Nat):∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge:¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact BB N m x hx i' j (by omega) hj
def packU (blkM pow2N:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w:Nat):∀ P:List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,Ak]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,packU,tb_lor,Ak]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i' * N + N + j - N = i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem Ar (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=Ar w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Ak]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem BO (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,Ak]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false:=by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact BO w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem BU {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    AG uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=AR hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j = idx:=by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=Ap run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=AV run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def An:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (An fuel mid (xs.take mid)) (An fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=An 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem As {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
    x ∈ Index.flatten tree:=by
  induction tree generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact nth_mem h
    | inr mid =>
      simp only [get16] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
theorem BV (xs:List α) (fuel n:Nat):Index.flatten (An fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [An]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List CutV:=t.1
def Tabs.kws (t:Tabs):List KwD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:Index CutV) (_kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c=>cutEval u k rest a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match nth perms (Nat.div d nl),get16 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (permN l w) s))
    | _,_=>false
def suffOr:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match suffOr ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def chkBr (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => bif hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | []=>none
def AL (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none=>none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none=>none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (bif Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    bif Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else AL false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def Am (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def Bj (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:Bj T t = true):TabsP u R T t:=by
  simp only [Bj,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem CL {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ s ∈ next,AG u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
    | none=>rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1:get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1,hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen,hall0⟩:=hi
        have hall:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0; exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
        have hlt5:∀ j ∈ l,j < 5:=by
          simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
        rw [← Bd]
        apply CO l hsym
        have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup:=by
          have hgen:∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,Bx l hlt5 he⟩
          exact hgen _ (Ca nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ As hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact CV (ht.1 q (hct ▸ As hg)) ho4 nk hi
def WInv (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem Be (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem AJ {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem AS {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length; set N:=Q.length
  set uw:=packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=packU_lt N w P
  have hvw:vw < 2 ^ (M * N):=BA N M (packVraw w (Q.map (Nat.pow 2))) (Ar w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact BP
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [BB N M (packVraw w (Q.map (Nat.pow 2))) (Ar w Q) i j hi hj,BO w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,BQ hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem CB (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Be u P Q
  | x :: xs,hxs=>by
    have ih:=CB u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=AS (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact AJ hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using AJ hx ih
theorem Bf {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem kz_cov {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ BP
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,BQ hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem AO (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    AG u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.cond_false] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact CL ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact BU ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem Bl {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:AL u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    AG u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub:W z ∈ (a :: b :: (prefWs ++ bsWs)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases CN hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold AL at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set kwms:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor kRest kz
  cases h1:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AO (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z true true) h1
theorem CF {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    AG u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    Bl ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (AS ha) (AS hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else AL false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hr0
          have hkz:=Bf (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hpk
          have hkz:=Bf (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (bif Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (bif Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Aj ua ub _ ha.1) (@Aj va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AX,AX,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Aj ub ua _ hb.1) (@Aj vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AX,AX,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=CB u P Q tl htl
      unfold goBK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=AJ hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ z ∈ tl,WInv u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    AG u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=Ah hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,Bool.cond_true] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.cond_false] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=CU ha
    have lt:=(asc_ok ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:winfo.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply CW ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ winfo,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (Be u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        AG u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact CF ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=CX hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem Ay {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    Am u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold Am at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact Ay hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:Index CutV) (kwms:Index KwM):Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem AE {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem BI {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx : (Index.flatten nx) = next)
    (h:Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact Ay hB ht ecuts hnx hI Wpart hs h
def fOf (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def AH:List Sig:=rootsW [0,1,2,3,4,5]
def sample (r:Row) (i:Fin 6):Bool:=bit r (AH.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 6=>AH.getD i.val zero) = AH:=rfl
theorem sampled (r:Row):List.ofFn (sample r) = AH.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
theorem ti_row:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb:∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem CA (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Cg (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (CA r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Cg]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,Bo _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem Bs (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [CA]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1:=by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2:=by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3:=by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4:=by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5:=by cases b5 <;> rfl
  have c0:a0 ≤ 1:=by cases b0 <;> decide
  have c1:a1 ≤ 1:=by cases b1 <;> decide
  have c2:a2 ≤ 1:=by cases b2 <;> decide
  have c3:a3 ≤ 1:=by cases b3 <;> decide
  have c4:a4 ≤ 1:=by cases b4 <;> decide
  have c5:a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem CG (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Bs]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CI {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CG x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k AH.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=Ah hB
  have goalEq : (execute C.gates AH).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r:Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm:nrm u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0]; exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr:full.testBit r.val = true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates AH) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates AH legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold AH at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S = AH.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact BD run AH a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k AH.toFinset:=by
  intro k small run
  have nd:AH.Nodup:=(Ah hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BK (Aa (Ah hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem CY (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem AY (gs:List Gate) (hgs:∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (hlen:a.length = b.length) (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact CY g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs:List Gate)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno:∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma BH (gs:List Gate) (h:gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:isNot g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq]; rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP isNot = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma Aw (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma Av (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma Bg {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
    (hle:∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Ad (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle:∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma Bm (gs:List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem BG {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
    (hnm:nm2OK T p0 p1 p2 p3 = true)
    (hB:baseOK Tp [0,1,2,3,4,5] E = true)
    (hf:LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP isNot:=by
    by_contra hlt2
    have hle1:C.gates.countP isNot ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno:∀ g ∈ C.gates,isNot g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        AY C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (Av p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=BH C.gates h1
      have lgpre:∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost:∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit:∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01:∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (Av p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (Av p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (Av p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [Aw,Aw]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [Aw,Aw]; simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=Ad g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=Ad g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=Bg l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply AY post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Bg l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AY post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=Bm C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def CZ (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def BM (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E' = true) (lo:LowN true R' G k)
    (h:BM R T R' G d vs m fl = true):Ag true R T (d,k,vs,fl):=by
  have bp:=Ah b
  simp only [BM,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:Row):bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs:∀ a ∈ rootsW R,AB true ((rootsW R').map observe) (AD f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=mapCode m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = mapValue c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad; cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:AB true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:AD f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp:tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact AT rfl av
  have e:AD f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [bit_W]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (bit_W _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (mapRow m r.val) = !(bit r (W G))
      rw [bit_W,← hr,Bool.not_not]
  refine ⟨⟨f,rootsW R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact Aa bp.2.2.2.2.2
    · intro hc
      apply Aa bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact AZ hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change AB true bank (inv (observe (W G))) at ha
      have hh:=AT rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem Bq {R T d k vs fl} (h:Ag true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,AB true dst (AD f a)) {a}
      (ha:AB true src a):AB true dst (AD f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AB true dst (inv (inv (AD f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,AB true dst (AD f a):=by
    intro q ws run
    induction run using Reach.ind with
    | start =>
      refine ⟨_,Reach.start,?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
      exact hs x hx
    | @two p bank a b op hr h1 h2 ih =>
      obtain ⟨dst,hd,hv⟩:=ih
      refine ⟨_,Reach.two op hd (liftAvailable hv h1) (liftAvailable hv h2),?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have eq:AD f (combine op a b) = combine op (AD f a) (AD f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact AM _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n:Nat) (ws:List Nat):List Nat:=CZ b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def Bw (dict:PackedIx) (i:Nat):Option Nat :=
  let (len,bits,width,words):=dict
  bif Nat.blt i len then
    (get16 words (Nat.div i width)).map fun word =>
      Nat.land (Nat.shiftRight word (Nat.mul bits (Nat.mod i width))) (Nat.sub (Nat.shiftLeft 1 bits) 1)
  else none
def AW (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=AW w
    let d:=AW (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,AW (Nat.div w 65536)]
      | _=>[a,d,AW (Nat.div w 65536),AW (Nat.div w 16777216)])
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map AW
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
def wireRows (dict:PackedIx) (bound:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    bif Nat.blt x bound then wireRows dict bound xs ((Bw dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=CJ true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=BZ hd he
def Aq:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (Aq l) (Aq r)
theorem BY (xs:Index α) : (Aq xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact BV xs 16 xs.length
    | inr n=>simp only [Aq,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:Am true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (Aq nx) d hs = true) :
    L T (k + 1) d :=
  BI hs hc hp hn ((BY nx).trans hx) h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code := .node (some value) .nil .nil
abbrev J (left right:Code):Code := .node none left right
def BT:Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.shiftRight w 1
    bif Nat.beq (Nat.land w 1) 0 then
      match xs with
      | x :: more=>BT fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>BT fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):Code :=
  BT len shape (U b n ws) []
def readCode:Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    bif Nat.beq (Nat.land w 1) 0 then readCode l (Nat.shiftRight w 1) else readCode r (Nat.shiftRight w 1)
def BX (tree:Code) (escape bits mask:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    bif Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      bif Nat.beq v escape then Nat.land rest mask :: BX tree escape bits mask fuel (Nat.shiftRight rest bits)
      else v :: BX tree escape bits mask fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (BX tree escape (Nat.log2 b) (Nat.sub b 1) 512)
def G (base:Nat) (pairs:Nat × PackedIx) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h]
    else match Bw pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
abbrev AA R T (ss:List SliceD) := ∀ s ∈ ss,Ag true R T s
theorem zNil {R T}:AA R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:Ag true R T s) (hs:AA R T ss) :
    AA R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha:AA R T a) (hb:AA R T b) :
    AA R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=baseOK T R E = true
abbrev Lo R T k:=LowN true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def cutIndex (z:List SliceD):Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCut true z))
  | .node (.inr k) l r=>Index.branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem AC (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 343 18446744073709551616 32 [0xfa00fa00fa00fa00f500f000f500f000f000f000f000f000ee00ee00ee00ee00ee00aa00ee00aa00cc00cc00cc00cc00c000c000c000c000af00aa00af00aa00af000000af000000aaaaaa00aaaaaa00aa00aa00aa00aa008a008a008a008a002200aa002200aa000ffff0000ffff0000f000a000f000a000f0000000f0000000e000e000e000e000c000c000c000c000a000a000a000a0000fff00000fff00000ffcc0000ffcc0000ffaa0000ffaa0000ff000000ff000000faf00000faf00000f3f00000f3f00000f0f00000f0f00000cfcc0000cfcc0000cccc0000cccc0000aaaa0000aaaa0000aa000000aa00000033000000330000000f0c00000f0c,0xf0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a000f0f0a000f0f00000f0f00000f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f000eee0eee0eee0eee0eee0aaa0eee0aaa0e0e0e0e0e0e0e0e0ccc0ccc0ccc0ccc0cae0cae0cae0cae0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0e0c0e0c0e0c0e0c0c0f0c0c0c0f0c0c0c0c0c0c0c0c0c0aff0a0a0aff0a0a0aaf0aaa0aaf0aaa0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a08080808080808080302030203020302020202020202020200ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff000000ff000000fc00fc00fc00fc00fc00f000fc00f0,0x50505050505050504f444f444f444f4444f444f444f444f444444444444444443f3c3f3c3f3c3f3c3f2a3f2a3f2a3f2a3f003f003f003f003e3e3e3e3e3e3e3e3c3c3c3c3c3c3c3c3333aaaa3333aaaa3333330033333300333322003333220033330000333300003330fff03330fff03330333033303330332233223322332233003300330033003232fafa3232fafa32323232323232323030f0f03030f0f030303030303030302a2a2a2a2a2a2a2a22feaafa22feaafa2222aaaa2222aaaa222222222222222220fca0f020fca0f020f0a0f020f0a0f02030a0f02030a0f02020a0a02020a0a00fff0ff00fff0ff00fff0aaa0fff0aaa0f3c0f3c0f3c0f3c,0x88cc88cc88cc88cc88aa00aa88aa00aa888c888c888c888c8888888888888888808080808080808077735550777355505f4c5f4c5f4c5f4c5d0c5d0c5d0c5d0c5c5c5c5c5c5c5c5c55ff55f055ff55f055ff50f055ff50f055ff00aa55ff00aa55f555f055f555f055f500f055f500f055f055f055f055f0555f5550555f555055555550555555505555550055555500555550505555505055550000555500005550fff05550fff0555055505550555055505050555050505544554455445544550055005500550054fc50f054fc50f054545454545454545454505054545050544450005444500050ff505050ff505050f050f050f050f05055505050555050,0xaaeeaaeeaaeeaaeeaaafaaaaaaafaaaaaaaafffaaaaafffaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa00aaaaaa00aaaaaa0000aaaa0000aaa0fff0aaa0fff0aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa00faf0aa00faf0aa00aa00aa00aa00a8fca8fca8fca8fca8fca0f0a8fca0f0a8a8a8a8a8a8a8a8a8a8a0a0a8a8a0a0a88ca000a88ca000a0ffa0a0a0ffa0a0a0f0a0f0a0f0a0f0a0afa0aaa0afa0aaa0afa0a0a0afa0a0a0aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0a2a0a2a0a2a0a2a0a0aaaaa0a0aaaaa0a0a2a2a0a0a2a2a0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a88f888f888f888f8,0xccfcccfcccfcccfcccfc00f0ccfc00f0cceecceecceecceeccee00aaccee00aaccccffccccccffcccccccccccccccccccccc0000cccc0000ccc4ccc4ccc4ccc4ccc0ccc0ccc0ccc0ccc05550ccc05550cc88cc88cc88cc88cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc00cc00cc00cc00c8fac8fac8fac8fac8c8c8c8c8c8c8c8c0eac0eac0eac0eac0ccc0ccc0ccc0ccc0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0c080c080c080c080bfaabfaabfaabfaabcbcbcbcbcbcbcbcb0b0b0b0b0b0b0b0afaeafaeafaeafaeafaaafaaafaaafaaaf8caf8caf8caf8caf0fae0caf0fae0caeeeaeeeaeeeaeeeaeaeaeaeaeaeaeaeaaffaaaaaaffaaaaaafaaafaaafaaafa,0xeeeeaaaaeeeeaaaaeeecaaa0eeecaaa0eeeaeeeaeeeaeeeaeee0eee0eee0eee0eee0aaa0eee0aaa0eeaaeeaaeeaaeeaaee0eee0eee0eee0eeceea0aaeceea0aaececececececececececa0a0ececa0a0eaeaeaeaeaeaeaeae0eea0aae0eea0aae0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0dddddd00dddddd00dddc5550dddc5550ddd05550ddd05550ddcc5500ddcc5500dd005500dd005500dcfcdcfcdcfcdcfcdcdc5050dcdc5050dc50dc50dc50dc50d5c0d5c0d5c0d5c0d0d0d0d0d0d0d0d0d0d05050d0d05050cfcecfcecfcecfcecfcccfcccfcccfcccfc0cfc0cfc0cfc0cf8acf8acf8acf8aceee0aaaceee0aaacece0a0acece0a0accfeccfeccfeccfe,0xf5f5a0a0f5f5a0a0f5f0f5f0f5f0f5f0f5f05500f5f05500f5c4f500f5c4f500f555f550f555f550f555f000f555f000f3f0fff0f3f0fff0f3f0f3f0f3f0f3f0f2f2fafaf2f2fafaf2f2f2f2f2f2f2f2f0fff0fcf0fff0fcf0fff0faf0fff0faf0fff0f0f0fff0f0f0ffc0ccf0ffc0ccf0ffa0aaf0ffa0aaf0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fff0f0f0fff0f0f0fafaf0f0fafaf0f0f3f0f0f0f3f0f0f0f0f0f0f0f0f0f0f0a200f0f0a200f0f00000f0f00000f0d0f050f0d0f050f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0a0f0a0f0a0f0a0f050f050f050f050f030f030f030f030f00ff000f00ff000f000f000f000f000eeeeeeeeeeeeeeee,0xff0aff0aff0aff0aff02ff0aff02ff0aff00fff0ff00fff0ff00ff00ff00ff00ff00cc00ff00cc00ff005500ff005500ff000000ff000000fefefefefefefefefeeefaaafeeefaaafcfefcfefcfefcfefcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcf4fcf4fcf4fcf4fcf0fcf0fcf0fcf0fcecfcecfcecfcecfcdcfcdcfcdcfcdcfcccfcccfcccfcccfcccf000fcccf000fcc0f000fcc0f000fca8fca8fca8fca8fc54fc54fc54fc54fc30fc30fc30fc30fc0cfc0cfc0cfc0cfafafafafafafafafafaf0f0fafaf0f0fafaaaaafafaaaaafaf0faf0faf0faf0faaafaaafaaafaaaf8f8f8f8f8f8f8f8f5f5f5f0f5f5f5f0f5f5f500f5f5f500f5f5f0f0f5f5f0f0,0xfff5fff0fff5fff0fff50000fff50000fff0fffafff0fffafff0fff0fff0fff0fff0fcf0fff0fcf0fff0f0f0fff0f0f0fff0ccc0fff0ccc0fff0aaa0fff0aaa0fff05550fff05550fff00000fff00000ffeeffeeffeeffeeffdcff50ffdcff50ffd0ff50ffd0ff50ffccffccffccffccffccff00ffccff00ffc8ffc8ffc8ffc8ffc0ffc0ffc0ffc0ffaeffaeffaeffaeffaaffaaffaaffaaffa0ffa0ffa0ffa0ff8cff8cff8cff8cff88ff88ff88ff88ff55ff50ff55ff50ff55ff00ff55ff00ff50ff50ff50ff50ff500000ff500000ff44ff44ff44ff44ff30ff30ff30ff30ff22ffaaff22ffaaff0fff00ff0fff00ff0eff0eff0eff0eff0cff0cff0cff0c,0xffffffff00000000fffffff0fffffff0ffffffccffffffccffffff00ffffff00fffffcfcfffffcfcfffffaf0fffffaf0fffff0f0fffff0f0ffffeeccffffeeccffffccccffffccccffffaaaaffffaaaaffffaa00ffffaa00ffff8800ffff8800ffff5500ffff5500ffff3330ffff3330ffff3300ffff3300ffff0f0cffff0f0cffff0f00ffff0f00ffff000affff000affff0000ffff0000fffcfffcfffcfffcfffcfff0fffcfff0fffafffafffafffafffaaaaafffaaaaa]
def n0T:=0x1818181818181818
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 2 6 n0X:=AE n0B n0tp (AC _ _) (by decide +kernel)
def n0w:Code:=K 41 0x1cb9327c4c8 512 455 [0xbaaba6decd75423d065f2692c9447ac380f829b3d6610eb]
def n0d2:=F Wd 343 (Y n0w 359 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n0x2:=(B n0d2)
def n0d3:=F Wd 343 (Y n0w 359 512 [0x11122deb3dc59e999e82cf5e67ba])
def n0x3:=(B n0d3)
def n0d4:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 5:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  have e2:8 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3:L n0T 3 n0d3:=(f3 n0d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = n0d3.length:=by decide +kernel
  have f4:=S n0cfg (nx:=n0x3) q3 e3 rfl
  have q4:L n0T 4 n0d4:=(f4 n0d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AF n0B q4 (by decide +kernel)
def n1T:=0x1a1a1a1a1a1a1a1a
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 3 5 n1X:=AE n1B n1tp (AC _ _) (by decide +kernel)
def n1w:Code:=K 23 0x7c9868 512 455 [0x6aae958a82e12eceebabd61c09b]
def n1d1:=F Wd 343 (Y n1w 359 512 [0x2ff1c])
def n1x1:=(B n1d1)
def n1d2:=F Wd 343 (Y n1w 359 512 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AF n1B q3 (by decide +kernel)
def n2T:=0x8e8e8e8e8e8e8e8e
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 4 4 n2X:=AE n2B n2tp (AC _ _) (by decide +kernel)
def n2d3:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 2 512 []) (by decide +kernel))
  exact AF n2B q3 (by decide +kernel)
def n3T:=0x2e2e2e2e2e2e2e2e
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=AE n3B n3tp (AC _ _) (by decide +kernel)
def n3d2:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact AF n3B q2 (by decide +kernel)
def n4T:=0x606060606060606
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 2 6 n4X:=AE n4B n4tp (AC _ _) (by decide +kernel)
def n4w:Code:=K 17 0x1d264 512 455 [0xeb840b6af155d26c5367]
def n4d1:=F Wd 343 (Y n4w 359 512 [0x26e9c])
def n4x1:=(B n4d1)
def n4d2:=F Wd 343 (Y n4w 359 512 [0x27abf4])
def n4x2:=(B n4d2)
def n4d3:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AF n4B q3 (by decide +kernel)
def n5T:=0x22e022e022e022e
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x4271) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n4B n4L (by decide +kernel)) (zNil)))))
def n5C:=(BC (JC 32 4 0xc4100))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 4 5 11 n5X:=AE n5B n5tp (AC _ _) (by decide +kernel)
def n5w:Code:=K 23 0x7391c4 512 455 [0x75c703567ad4f1751510d5d3647]
def n5d2:=F Wd 343 ((U 256 64 [0xeb4721]).take 3)
def n5x2:=(B n5d2)
def n5d3:=F Wd 343 (Y n5w 359 512 [0x5f70b98c9f1d])
def n5x3:=(B n5d3)
def n5d4:=F Wd 343 (Y n5w 359 512 [0x12babee627c84f99d])
def n5x4:=(B n5d4)
def n5d5:=F Wd 343 (Y n5w 359 512 [0x17cc])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 6:=by
  have f2:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 1) rfl rfl
  have q2:L n5T 2 n5d2:=(f2 n5d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3:3 = n5d3.length:=by decide +kernel
  have f4:=S n5cfg (nx:=n5x3) q3 e3 rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4:4 = n5d4.length:=by decide +kernel
  have f5:=S n5cfg (nx:=n5x4) q4 e4 rfl
  have q5:L n5T 5 n5d5:=(f5 n5d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact AF n5B q5 (by decide +kernel)
def n6T:=0x2e002e002e002e
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 0 4 12 n6X:=AE n6B n6tp (AC _ _) (by decide +kernel)
def n6w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n6d3:=F Wd 343 (Y n6w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 2 512 []) (by decide +kernel))
  exact AF n6B q3 (by decide +kernel)
def n7T:=0x2ee02ee02ee02ee
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 0 7 9 n7X:=AE n7B n7tp (AC _ _) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n7d3:=F Wd 343 (Y n7w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact AF n7B q3 (by decide +kernel)
def n8T:=0x1a001a001a001a
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x6402) n4B n4L (by decide +kernel)) (zNil))
def n8C:=(BC (JC 16 5 0x4614514214110))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 5 3 13 n8X:=AE n8B n8tp (AC _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n8d4:=F Wd 343 (Y n8w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4:L n8T 4 n8d4:=(f4 n8d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact AF n8B q4 (by decide +kernel)
def n9T:=0x1e1e1e1e1e1e1e1e
def n9R:List Nat:=[0,1,2]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 4 4 n9X:=AE n9B n9tp (AC _ _) (by decide +kernel)
def n9w:Code:=K 13 0x1b18 512 455 [0x3aece47abae936e0]
def n9d1:=F Wd 343 ((U 256 64 [0xebe0]).take 2)
def n9x1:=(B n9d1)
def n9d2:=F Wd 343 (Y n9w 359 512 [0x70e23e5])
def n9x2:=(B n9d2)
def n9d3:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f1:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 0) rfl rfl
  have q1:L n9T 1 n9d1:=(f1 n9d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n9d1.length:=by decide +kernel
  have f2:=S n9cfg (nx:=n9x1) q1 e1 rfl
  have q2:L n9T 2 n9d2:=(f2 n9d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n9d2.length:=by decide +kernel
  have f3:=S n9cfg (nx:=n9x2) q2 e2 rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n9B q3 (by decide +kernel)
def n10T:=0x1ee01ee01ee01ee
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 5 0x4714412312110))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 5 7 9 n10X:=AE n10B n10tp (AC _ _) (by decide +kernel)
def n10w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n10d4:=F Wd 343 (Y n10w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact AF n10B q4 (by decide +kernel)
def n11T:=0x3dc03dc03dc03dc
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n1B n1L (by decide +kernel)) (zNil)))))
def n11C:=(BC (JC 32 7 0x23a70c288a4448208))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 7 7 9 n11X:=AE n11B n11tp (AC _ _) (by decide +kernel)
def n11w:Code:=K 23 0x7c8e44 512 455 [0xabd9eb33c4dc3dc2370eaea38eb]
def n11h:Code:=K 15 0x7990 8 1365 [0xeae8c8]
def n11d3:=F Wd 343 ((U 512 56 [0x8e43dd69b]).take 4)
def n11x3:=(B n11d3)
def n11d4:=F Wd 343 (Y n11w 359 512 [0x278bc34bfc175fc165])
def n11x4:=(B n11d4)
def n11d5:=F Wd 343 (Y n11w 359 512 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 6:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4:4 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5:L n11T 5 n11d5:=(f5 n11d5 (Y n11h 7 16 [0x31eff5f3eaaaaa700710]) (by decide +kernel))
  exact AF n11B q5 (by decide +kernel)
def n12T:=0x3ee03ee03ee03ee
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n12Z:List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  (show AA n12R n12T n12z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil)))
def n12C:=(BC (JC 16 4 0x47144108))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 4 8 8 n12X:=AE n12B n12tp (AC _ _) (by decide +kernel)
def n12w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n12d4:=F Wd 343 (Y n12w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 5:=by
  have f4:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 3) rfl rfl
  have q4:L n12T 4 n12d4:=(f4 n12d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact AF n12B q4 (by decide +kernel)
def n13T:=0x25e025e025e025e
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n4B n4L (by decide +kernel)) (zNil))))))
def n13C:=(BC (JC 64 6 0x80851418008))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 6 6 10 n13X:=AE n13B n13tp (AC _ _) (by decide +kernel)
def n13w:Code:=K 21 0x1ce498 512 455 [0x3ad3767ac420435714c55751c]
def n13d3:=F Wd 343 (Y n13w 359 512 [0x4cc67765])
def n13x3:=(B n13d3)
def n13d4:=F Wd 343 (Y n13w 359 512 [0x137695e9c9d31])
def n13x4:=(B n13d4)
def n13d5:=F Wd 343 (Y n13w 359 512 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f3:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 2) rfl rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4:3 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact AF n13B q5 (by decide +kernel)
def n14T:=0x1616161616161616
def n14R:List Nat:=[0,1,2]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 0 3 5 n14X:=AE n14B n14tp (AC _ _) (by decide +kernel)
def n14w:Code:=K 63 0x7694ad19b9327898 512 455 [0x75b81aaac8a9f094baac0a6cf188455d3759642a54483409ecbe471a09ab4d74795c5103]
def n14d1:=F Wd 343 (Y n14w 359 512 [0xcebcd16c03])
def n14x1:=(B n14d1)
def n14d2:=F Wd 343 (Y n14w 359 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n14x2:=(B n14d2)
def n14d3:=F Wd 343 (Y n14w 359 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n14x3:=(B n14d3)
def n14d4:=F Wd 343 (Y n14w 359 512 [0x7eeadea8f7ab1])
def n14x4:=(B n14d4)
def n14d5:=F Wd 343 ((U 256 64 [0xebba9b]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 6:=by
  have f1:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 0) rfl rfl
  have q1:L n14T 1 n14d1:=(f1 n14d1 (U 2 512 []) (by decide +kernel))
  have e1:3 = n14d1.length:=by decide +kernel
  have f2:=S n14cfg (nx:=n14x1) q1 e1 rfl
  have q2:L n14T 2 n14d2:=(f2 n14d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2:17 = n14d2.length:=by decide +kernel
  have f3:=S n14cfg (nx:=n14x2) q2 e2 rfl
  have q3:L n14T 3 n14d3:=(f3 n14d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3:25 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4:3 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5:L n14T 5 n14d5:=(f5 n14d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact AF n14B q5 (by decide +kernel)
def n15T:=0x246024602460246
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 5 0x4714412312110))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 5 4 12 n15X:=AE n15B n15tp (AC _ _) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n15d4:=F Wd 343 (Y n15w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AF n15B q4 (by decide +kernel)
def n16T:=0x7f007f007f007f0
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x6241) n1B n1L (by decide +kernel)) (zNil))
def n16C:=(BC (JC 16 5 0x4714412312110))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 5 7 9 n16X:=AE n16B n16tp (AC _ _) (by decide +kernel)
def n16w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n16d4:=F Wd 343 (Y n16w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4:L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n16B q4 (by decide +kernel)
def n17T:=0x3ce03ce03ce03ce
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil)))
def n17C:=(BC (JC 16 4 0x23121108))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 4 7 9 n17X:=AE n17B n17tp (AC _ _) (by decide +kernel)
def n17w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n17d4:=F Wd 343 (Y n17w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 5:=by
  have f4:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 3) rfl rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact AF n17B q4 (by decide +kernel)
def n18T:=0x35a035a035a035a
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n14B n14L (by decide +kernel)) (zNil))))))
def n18C:=(BC (JC 64 7 0x11e14584841840418))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 7 6 10 n18X:=AE n18B n18tp (AC _ _) (by decide +kernel)
def n18w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n18d5:=F Wd 343 (Y n18w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 6:=by
  have f5:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 4) rfl rfl
  have q5:L n18T 5 n18d5:=(f5 n18d5 (U 8 170 [0x30a092611092124d2090249]) (by decide +kernel))
  exact AF n18B q5 (by decide +kernel)
def n19T:=0x2fddaa002fddaa
def n19R:List Nat:=[0,1,2,3,4]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,16,20),(3,0,8),(4,0,16)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0x11111111,4,[3,2,4],false),(0xaaaaaaaa,4,[4,1,2,3],true),(0x33333333,6,[2,0,4,3],false),(0xcccccccc,5,[0,3,2,4],false),(0xf0f0f0f,6,[1,4,0,3],true),(0xf0f0f0f0,6,[3,1,0,4],false),(0xff00ff,4,[2,4,1,0],true),(0xf0f,4,[0,1,3],true)]
def n19z1:List SliceD:=[(0xa0a0a0a0,3,[3,1,4],false),(0xaa55aa55,5,[0,4,1,2],false),(0xaaaa5555,5,[1,2,3,0],false),(0xc0c0c0c,4,[4,0,3],true),(0x30303030,4,[0,4,3],false),(0xcc33cc33,5,[2,1,0,4],true),(0xcc00cc,3,[0,4,2],false),(0xf0f0,4,[0,1,3],true)]
def n19z2:List SliceD:=[(0xa050a05,4,[4,1,0],false)]
def n19Z:List SliceD:=(n19z0 ++ (n19z1 ++ n19z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (zAppend (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x62400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x29751) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x68204) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x49026) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x83147) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x50278) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6043) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n19R n19T n19z1 from zCons (mkMap (m:=0x63141) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x42872) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x27014) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46102) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x94246) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x40612) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n19R n19T n19z2 from zCons (mkMap (m:=0x26056) n1B n1L (by decide +kernel)) (zNil))))
def n19C:=(IC 16 (BC (JC 128 16 0x4752c46489cb09945b241c60a1238003101808)) (BC (JC 256 12 0x6b1178477947396869112028806921424958)))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[1,3,5,7,8,10,11,12,14,15,16,17,18,19,21],[0,2,4,6,9,13,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 28 15 17 n19X:=AE n19B n19tp (AC _ _) (by decide +kernel)
def n19w:Code:=K 43 0x7709b4c9724 512 455 [0x288230511d751c75a6ea767ae56eb558a555da2672a8269b2d]
def n19h:Code:=K 57 0x1fe4c911db27244 32 819 [0x16ad25183ccd4143c00d9bce26e5a8faba444]
def n19d4:=F Wd 343 (Y n19w 359 512 [0x1f4f1a7a57dcf4adb])
def n19x4:=(B n19d4)
def n19d5:=F Wd 343 (Y n19w 359 512 [0x217a4f4d7a75121d2e0a62d7a72e7a4f773d279b])
def n19x5:=(B n19d5)
def n19d6:=F Wd 343 (Y n19w 359 512 [0x1d150f970527a7a4f313d3973d2788])
def n19x6:=(B n19d6)
def n19d7:=F Wd 343 (Y n19w 359 512 [0x1f49e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 8:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 32 102 [0x222]) (by decide +kernel))
  have e4:3 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5:L n19T 5 n19d5:=(f5 n19d5 (U 32 102 [0x12738b81dd000026b4406318c1700028965114a0294426c41e2f44917122]) (by decide +kernel))
  have e5:7 = n19d5.length:=by decide +kernel
  have f6:=S n19cfg (nx:=n19x5) q5 e5 rfl
  have q6:L n19T 6 n19d6:=(f6 n19d6 (Y n19h 28 64 [0x13f9cba840556d7cdd582d776aaa6236d514f8a1d79d56f778de7e5f17ef8bf7cfc74080d080f9aec6773f73bbbbf74e8e3b95dda576facaeed2bb3e5dbdbd85b,0xdda4ad59f1a28924946e84dc338ff08fa1e3ff499d35b3d8a99129cba8400aa10b203d955c3523f0fe2c]) (by decide +kernel))
  have e6:6 = n19d6.length:=by decide +kernel
  have f7:=S n19cfg (nx:=n19x6) q6 e6 rfl
  have q7:L n19T 7 n19d7:=(f7 n19d7 (Y n19h 28 64 [0x538709abf493fa3dfd5f9eb870e1c387042030f187cc20780e9f7530]) (by decide +kernel))
  exact AF n19B q7 (by decide +kernel)
def n20T:=0x3ea03ea03ea03ea
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n20C:=(BC (JC 64 10 0x4705141430504121060418200))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 10 7 9 n20X:=AE n20B n20tp (AC _ _) (by decide +kernel)
def n20w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n20d5:=F Wd 343 (Y n20w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 6:=by
  have f5:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 4) rfl rfl
  have q5:L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact AF n20B q5 (by decide +kernel)
def n21T:=0x37e037e037e037e
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,4,[3,0,2],true),(0xf0f,4,[3,0,1],true),(0xff,5,[1,2,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,6,[0,1,3],false),(0xaa55,4,[1,2,0],false)]
def n21z1:List SliceD:=[(0xc3c3,4,[0,3,1],false)]
def n21Z:List SliceD:=(n21z0 ++ n21z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (zAppend (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n9B n9L (by decide +kernel)) (zNil))))))))) (show AA n21R n21T n21z1 from zCons (mkMap (m:=0x4662) n9B n9L (by decide +kernel)) (zNil)))
def n21C:=(IC 32 (IC 16 (BC (JC 64 16 0x464486923a515143c507140858916ac086121060610008)) (BC (JC 64 16 0x4122a9048724121a9069a1851aa21c5061e08d945650a923448592145851b2))) (IC 16 (BC (JC 128 16 0x69232446c488090902a206240a5098b0a3aa424154d446888909090222021444304810a3a1)) (IC 16 (BC (JC 128 16 0x6345548aa489491a12146648a42c9148551091b221235501a489134919a4242ca84888a09181)) (BC (JC 64 5 0x11b16345c90e94385171)))))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[1]],[1,2,3,4,5,6,8,9],[0,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 69 8 8 n21X:=AE n21B n21tp (AC _ _) (by decide +kernel)
def n21w:Code:=K 129 0x1df93272625ca4c7e8e4c8f1455b27264 512 455 [0x11c8c45a18c661afd68a747994b4511c8ca116756565c0210a83a495ca1d5d36eb97cb2555b903bd6eaf418d0381a8ac2d6b3c991f071585d4b6b42d89c41c85b2c13480311789c280f]
def n21h:Code:=K 139 0x735f9327264f1327926297e68c5c1791ac8 128 585 [0x1000245d3970ddab464c15aa529d31f3c7480b88fdf335cb141a2e506b66288da108182c51824c88869100a5a4a03c5e601934670a8f2c383c282f5da5]
def n21d2:=F Wd 343 ((U 512 56 [0x4b616acabad47021]).take 7)
def n21x2:=(B n21d2)
def n21d3:=F Wd 343 (Y n21w 359 512 [0x7f436c7a3360c2edfd1368f98bfa2d77b288363b1765adef65e06f8b40dece8bb4a15b05d143165f994a24e28a63dbe323b7bee70d3fe8ba3])
def n21x3:=(B n21d3)
def n21d4_0:=F Wd 343 (Y n21w 359 512 [0xb16ac7b518a5ccce8edecb9c1dbf413efb84343a821fd185cc2e2ed3edd0830b2ec5a973138b989b2e4805ccc0176e84187904c147a23e6403798a00de54b723,0x1adef30765576983f0ed0e3714b9886af37b1da1731d1768a5cc942b7b454ede61731537bca96ca399f2a50acb956060d8e61731501b1086309a68037aa7a0c9f,0x41f35c5cc2e206f4787fdb16bbd8b5edef315015ec7624d769f2bb595bcc53cd7bda29debdec5ab6f63985cc5])
def n21d4_1:=F Wd 343 (Y n21w 359 512 [0x95f73c651c9eca1ee777363b175bdb8c9dec762f6ae60ef7f762beed3ed09ae7fa20d1f41aee8486bf0f7b87f467cb72b9f2d9ae7c9ee7ceee7cb02b84d76ae5,0x3fa272eafbbce3c46b9c7bd9])
def n21d4:=(n21d4_0 ++ n21d4_1)
def n21x4:=(I 64 (B n21d4_0) (B n21d4_1))
def n21d5:=F Wd 343 (Y n21w 359 512 [0xc2e628ade62a76c730aae66d438ef71b31706f7bb18ac7bcc58edec67c6cc52e62e7076c43b19f3c73e57b5c2e64ecb985976327cc2d4b993e62e0a3d6b98b23,0x2f1f3ddde00e1d50e21f7bfed8cda87577bb1e39f2bb84d732b8bb4e3985aed5cc54a57bd8c5edec7871b30bb19b5cc595b57314d15ef6315b7b543e62e6f639,0xc76336398eb63985eb5da60de070e6b5d4f7e])
def n21x5:=(B n21d5)
def n21d6:=F Wd 343 (Y n21w 359 512 [0xc7336a7a3c3b19f3c70b985aef31656f31706f3143b7985cc5a3])
def n21x6:=(B n21d6)
def n21d7:=F Wd 343 ((U 512 56 [0x8e3ad749b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 8:=by
  have f2:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 1) rfl rfl
  have q2:L n21T 2 n21d2:=(f2 n21d2 (U 8 170 [0x5]) (by decide +kernel))
  have e2:2 = n21d2.length:=by decide +kernel
  have f3:=S n21cfg (nx:=n21x2) q2 e2 rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 128 73 [0xa451228c082820a163050a162c545157c60a16305]) (by decide +kernel))
  have e3:22 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(A (f4 n21d4_0 (Y n21h 69 128 [0x3dc8bd2d781f13948b1508623c10c6acda811508422d66b14781162b1a8b478311e1ca98991adb146831568943ec20e454e2084469c8d4cd2284e6bb35d4b9a,0xc6835a37e043e7550fad687f0f0d3b6b4a7a9f95be1d72a9f3acf825b24d3a7e756183f1b9572c36720e477072a56dceeb9563b0536dd994cb726bf6ecba6545,0x1cd58a0f2a54af5e]) (by decide +kernel)) (f4 n21d4_1 (U 128 73 [0x1082240224a09262c4891201367915e58b46273125322448da46451110409b369690285468ed23ae0b6050a08282ae04156020010000081d5b20400f003c99a,0x48912368911264d384]) (by decide +kernel)))
  have e4:91 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (Y n21h 69 256 [0x151a2b28d53a13e569ebd084218bb7068503d3e509eb84ecbdb2fd83bc0084444c0111888aa4c912547223635aa84da126391adc224a73fd69ba2de31d4570a5,0x2af684210b18dc569d341eb76160f7f918e104b95e4060ca5ab2dd19be36c446ec6c64b4744bc9629e422162b0a2222bbb2d46c446c4294844c02c2111155090,0x5ad4e1b446b864fbbdb6f58c998c7f8c42059a3fb2e9ffe1fc937dfe2cdec54d6b5a7d9bb6db6dd24932b4a13d7bbbbbbbb318cc631118a08210a5211156952d,0xd635ad7f44387000017cf8ffd1a2f3e3e63a8ae14acd749932d78a6feb7565bfe6b7f5c6e68af518b1515da2bf27e9d13eb7b15f982bb97261a7a2718b7318db,0x16dd614df3b2cddc96eac94d55dcdcc19b6dc6dbb1b649ba8df63a22eec6db78135c9d36dd83660e51a8da5bfbbdd836db49a19ead40b2b5af9de955b75acd40,0x785f661c0c210e00fedb52e9ffe1ef96bd5bae798f9173207af118aef29e5d4fd282739d249fcc9480030e728000bc7193f48b9de67eeb84db75b5ee36ecdcdc,0xff45fcf14a4fa56818f1e2896027fb87ffe06769bf321284f5d75c1bfdb80217d13b86c9d5d5f6759abe56caae55bb59b30fc6dfe60fcf68c57f89f8dda4f97,0x2fb4c63291ffc53a7ffc62f5e8503f5aec6a027837981a34e2accbbd7af56e9ef5eb46b9385eef3f8c7a7e918a222462f5ef8af7784a1666249e2e5051e7fe4e,0x3fba545c47c8fbbefffdb3dd6f8f7775f377dafff012280475fffffef68ad73d3d00095fa2e566d054a4517a97293fec737192ed2db2645e06569ebd8cbb1065,0x2ef37599ad67e05ad6cad6a893fcf960a6639f7f0b78c510218c5f2be4bf45ce033a663d7b18a2f4e76fcccd5b9206e1fa222227fffffc9c9debd05059f81642,0x55a8b24dce52c545868ccc5bef2a31ad72a97a31b2cb2b2b59570dd3ab6dd5f2b2f3acd5f2b657e2ab6a1456b2b595]) (by decide +kernel))
  have e5:57 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6:L n21T 6 n21d6:=(f6 n21d6 (Y n21h 69 256 [0xfe9ffa4bffffdefbffccccccccc048f274954a7d3096c2da976a65b33333332ff23493244e2b69f4b7bb595eec34f76c57ba9b3dd6da6eed06a6fddd42efdddd,0xb73ff75bfe9ffa0ffb6f7f011624ffacdfa7fffe023c8d2d4af00892ab49e20fff9ffba5ff70bfffd06fefa15fffcccccfffffff52bf999999695a551942fff9,0x518cedb78fbb65deb69b36db6dcecdb6db7db4444ffffff6993f9ffbb5ff4fffe0a95244f73440a8889ffefef7ff7c8998a7cfffffb1dfbdd659ebdd649eb7ff,0xb6e0db659cc556549e673a6318b91eaab93ff152bd9ce5744444fda64fe29d24cfb38d16c16e06df6b349bcde52d3927c181b263b8c8a9ba18da9cdb96dadcdb,0x51fa799e24a3a666666667f9fe4659bd9ce576c36b8377b59e999999e67329e9bbb836ddeb5c9b6da39999959b6df73333212bce3344db6d3e96e5b6d71b73d3,0xa7d32bb376b4ccccb4dbe53333272d4fb3ddff5e97e]) (by decide +kernel))
  have e6:11 = n21d6.length:=by decide +kernel
  have f7:=S n21cfg (nx:=n21x6) q6 e6 rfl
  have q7:L n21T 7 n21d7:=(f7 n21d7 (U 128 73 [0x252b2102479c129c899282468b3e6840e1eb54366e5c9]) (by decide +kernel))
  exact AF n21B q7 (by decide +kernel)
def n22T:=0x36c036c036c036c
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x2605) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x563) n9B n9L (by decide +kernel)) (zNil))))))
def n22C:=(BC (JC 64 8 0x462504923248420018))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 8 6 10 n22X:=AE n22B n22tp (AC _ _) (by decide +kernel)
def n22w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n22d6:=F Wd 343 (Y n22w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 7:=by
  have f6:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 5) rfl rfl
  have q6:L n22T 6 n22d6:=(f6 n22d6 (U 8 170 [0x1c24f3a0350c864021661]) (by decide +kernel))
  exact AF n22B q6 (by decide +kernel)
def n23T:=0x22e5ffa022e5ffa
def n23R:List Nat:=[0,1,2,3,4]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x55555555,5,[2,3,1,4],false),(0x33333333,6,[4,2,3,0],true),(0xcccccccc,8,[0,2,3,4],false),(0xf0f0f0f,6,[3,1,4,0],true),(0xf0f0f0f0,4,[3,0,1,4],false),(0xff00ff,6,[2,1,4,0],true),(0xff00ff00,4,[2,0,1,4],false),(0x3333,5,[2,3,0],true)]
def n23z1:List SliceD:=[(0xffff0000,6,[0,1,2,3],false),(0x44444444,4,[2,3,4],false),(0x88888888,4,[3,4,2],true),(0xa5a5a5a5,7,[1,0,4,3],false),(0x5050505,4,[3,1,4],false),(0xaa55aa55,7,[1,0,4,2],false),(0x550055,4,[2,1,4],false),(0xaaaa0000,4,[2,3,1],true)]
def n23z2:List SliceD:=[(0xc0c0c0c,4,[4,0,3],true),(0x30303030,3,[4,0,3],true),(0xcc00cc,4,[4,0,2],true),(0x33003300,3,[4,0,2],true),(0xcccc3333,8,[0,2,3,1],false),(0xcccc,5,[2,3,0],true),(0xf00ff00f,6,[1,0,4,2],false),(0xf0f0000,3,[0,1,3],false)]
def n23z3:List SliceD:=[(0xff0000,3,[0,1,2],false),(0x21212121,4,[0,4,3],false),(0x84848484,6,[0,3,4],false),(0xa500a5,4,[1,4,0],true),(0xa5a50000,4,[0,1,3],false),(0x88448844,6,[0,2,4],false),(0xa050a05,4,[1,4,0],true),(0xaa550000,4,[0,1,2],false)]
def n23z4:List SliceD:=[(0x22221111,5,[2,3,0],true),(0xa0a0505,4,[0,1,3],true),(0xaa0055,4,[0,1,2],true),(0xc300c3,3,[0,1,4],false),(0x44441111,4,[2,3,1],false),(0x50055005,4,[2,1,4],false),(0x30033003,4,[0,4,2],false)]
def n23Z:List SliceD:=((n23z0 ++ n23z1) ++ (n23z2 ++ (n23z3 ++ n23z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (zAppend (zAppend (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x84270) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x27508) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x72058) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x83165) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x70258) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x81365) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x4207) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n23R n23T n23z1 from zCons (mkMap (m:=0x18642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x42711) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68424) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x62050) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64824) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x60250) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x14271) n2B n2L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n23R n23T n23z2 from zCons (mkMap (m:=0x27014) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27104) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20714) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x21704) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68834) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x16042) n3B n3L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n23R n23T n23z3 from zCons (mkMap (m:=0x10642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46202) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64212) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x50636) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x16242) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x62412) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x56036) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x12642) n4B n4L (by decide +kernel)) (zNil))))))))) (show AA n23R n23T n23z4 from zCons (mkMap (m:=0x74207) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x36053) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x30653) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60442) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64260) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x62250) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46602) n1B n1L (by decide +kernel)) (zNil)))))))))))
def n23C:=(IC 80 (IC 32 (IC 16 (BC (JC 256 16 0x2111a8787018604050089830c02000b888)) (BC (JC 256 16 0x4471610948d04761446168019080451110386841112858))) (IC 16 (BC (JC 256 16 0x216802654122418d442a8d441a660944296b0123814059441920114039620920a16409)) (IC 16 (BC (JC 256 16 0x65433a21d120098b21124146124539413945211243194520a24019452012f0210140441a4771)) (BC (JC 512 16 0x84113a48c02ca843a212490ba48472d2414520b4025f0806974238e509428e69))))) (IC 32 (IC 16 (BC (JC 512 16 0x2284b0a20498822d0426245222111229098422c00980210e50012c8704335029005330)) (BC (JC 512 16 0x455090aa5151145284450a20248502a062460930a3049891424c28a124494b511429891024d04202))) (IC 16 (BC (JC 512 16 0x69221d3502515842488c2126a231d10900e882228c8120211d100e48212443963049100519424291)) (IC 16 (BC (JC 512 16 0x8c45108088cc28f29454409352c48642d0b16c2c1102288801a4498b59080a3d14844691)) (BC (JC 512 13 0x44a9472ca30448c72c28c3a2338b0a38ea0514252080450941a2849ad624042aa))))))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,12,14,17,18,19,21,25],[0,2,13,15,16,20,22,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 157 17 15 n23X:=AE n23B n23tp (AC _ _) (by decide +kernel)
def n23w:Code:=K 129 0x1f7c44d710fce4c7209be1e4c9c51d590 512 455 [0x1584b1324f084ecc61d5ba6cd83afaa0bcd2ab9a24e106ce4f1bcce3510576aa712f84229594dcf2cf1c351b2b8e1a14b5acd067a206e220a8305540a9c5eaf5a6f921eeef65b0974eb]
def n23h:Code:=K 315 0x79e3e3793272640df7c99327264f9327139327c914ce928b9ee22e4c9f1315531cc6bb1a8ecb250 256 512 [0x9d1732072b4d182d8c848281807f7e7d7c6b676562615d3c6a0b19010d0e3b3a3938302e27129794908e8a897b7371635a5856554c4a46403d36312c86857978726866605f5b5954514424432329224f35111e2892426950161c47140a48491b219b9c93882f1583706d645e5c574e413f8d8b773326877a520f3e9998251f0903020c0406051a2a766c744b539a6f20376e34139695918f7545101d08]
def n23d2:=F Wd 343 ((U 512 56 [0x4d9a02a]).take 3)
def n23x2:=(B n23d2)
def n23d3:=F Wd 343 (Y n23w 359 512 [0x3bc82a796f33ec2de41872fd5e77f152d9fd9ffaed1abed1d6c3f99e6f5299ebf7939546897eaf130b793e7a4e4d5f8a96cfe9ff5cff49453e1a2aca])
def n23x3:=(B n23d3)
def n23d4_0:=F Wd 343 (Y n23w 359 512 [0xfdc9d73d2728a2b127152d73fadde6ba7f796b9b0ff728defe6b9d7ee52bdfbae8d727fa4a263bd5fef8358668b582f6627a4d3e928ba533db2cba2fe4ea94ca,0xb475fa2733d4c6252d1d4ac25be167deb1a425212fdc757bc9ccc4efdccffef2bdbbfab0fb5e355ffdc0ff782407ef0248cc2784c23094d74520896f835cd87,0x1af835cb46afb5e355fde67b5cbec53fbccf6feaf0d8a9e4feb4d720c3fe5a39bd4a5a3afde51581ff81cde1729c737be939694f4255c1d5ba533d5e89ccf6d7,0x3bcaf3bfde5b35dae4153fee67c347ee67d9f72bed5f])
def n23d4_1:=F Wd 343 (Y n23w 359 512 [0x1df02a782733ffbe9e2c27859aa2fdc1bbcb567f7c0187])
def n23d4:=(n23d4_0 ++ n23d4_1)
def n23x4:=(I 64 (B n23d4_0) (B n23d4_1))
def n23d5_0:=F Wd 343 (Y n23w 359 512 [0x1161dac1d6541b12611654181262c3cab945822848498456efdb48bf5f728a945d26115bbf6d22fd0384a5a3aff03a85ff38eafbf96915ebee5152bf915f4baca,0x1278587fbc0eb9e96ee53fbe0d78587ff75cf1cd746b93afdca7d25135e74377c0ebf60ea5efdee3c7435e0b313d27a0428ddf1de3cc113afde3b33972784cfb,0x1c18e3f782f87ef05e0fdccc78ddfc71e1e6f3835e740b5cb4d786a8ff72bf8fd582fde3a2c7ef1d0641fb5f8576613c79845127877aa4412728a4212728a411,0x2f4f6b5faded6bf6307dafc1cc3f73859f785abef71e3a219f78eb5af])
def n23d5_1:=F Wd 343 (Y n23w 359 512 [0xf1cb476b6916e2bf44f03a99849e9e14c624d2f2d2fdc856efdcb4bf453127859f7858ddf03a94849afc149c24f0ef5bbce3abde4e57b5af918b5fab377c744c,0x13fdce437fdcafe4d7c757d272d29f449c8453b0960753a093c114e624eb846b9076b08b7156e93c114e0255f0e396916bd2d3c365a3aff03aa9e89d7691b5f0,0xaf85bbe0bc16fee1cde5a43fdcb48defdcb48d9c0e6f5272d2365d6075fbc9c5609f78587fbc10dffaf81d42e4f03aa4049e08a8a12739151224f0b0eaa273ac,0x335da6b96ac6bc1bc2d7836c5af06c0b5cee6f85a9af06a0b5e1aa6bc018ddf0])
def n23d5_2:=F Wd 343 (Y n23w 359 512 [0x17381abee6823dafc219f72cbb5ca462e1ae5c42d7153c73fbc6971fbcd7693ee67b7795fc77c9879bfa87c548f975fbb9be9fccff1e3cfc1e6f9f221bbcb475,0x2f4f161396acfbc2c6d8fde163507ee758d2139395e77ee67ff75f8eb77dc78153dad7ec60fb5f8eb987ef4f167dafc2d5f])
def n23d5:=(n23d5_0 ++ (n23d5_1 ++ n23d5_2))
def n23x5:=(I 64 (B n23d5_0) (I 64 (B n23d5_1) (B n23d5_2)))
def n23d6_0:=F Wd 343 (Y n23w 359 512 [0xe08a3e1fb075957289e07981312782284449cb48bf782285fee722befde08bf45d275f045068939691b381d7ef0450bfdce457dfce08af5f7211795fc114baca,0x845370ff03abd7de0799f79147c3f7914783cb93c2c3fde0750d893c1143024dde1142e24f0b0ff735c7bd1708d723f7c3de3a0ebf7821b47f81d5ebef03ccfb,0x5e09f728d781d5289c84512893908a23126ef1ee3e23de460451513c3de3a0ea9e93c0ea1f12782287849e161fef40078f45d1af1de6f871e161daf04508afde,0x2f63035e0d35e0c713fde3a1bbba7381d7ef03befde07aecc2781e610c49e08a411278228b04b7])
def n23d6_1:=F Wd 343 (Y n23w 359 512 [0x7053e8fd139d0e08a691278e83a99049e08a62127a2e114c024d7e075ae93c0ea5212781d49c24e773774dd581d7ef03a97af793c747de167f71ee771eb783cc,0x939c14fa24f0453a893c114e824f04539093908add273822d7a4e7045368939691b3873068ebf7822abf81d5f5e89ce08a6b1272ef1eebe1c72d235ce075fb9,0x3822fde4d2f827fbadd3af8235ba7381d42e4f0f78e83aa3849e08a8c1278ea8b12781d5544f45c22a1c49e161ffdd723dcd7c8d73b9bba6bf03abe93c0ea7e1,0x5ce1c7835635e16a6bc218d782f85af05e09fee705c0fdce08a11fb9c11bdfb9c10dea4dd39])
def n23d6_2:=F Wd 343 (Y n23w 359 512 [0x3c853c8c0d79fc2e916f75d6ec7b4bcf1cd7693ee57f1bbf8fd43f791f35f737c778f4fe35fadfc7a0a3c79fc3c79f23c7b19c79181ad7e0e616b9e6f83475,0xf1bbe4c3c73221e398f8f1cfc47b9e88fa28ba714ea7c323dba73fa3dba733711fdd74d2eeb79afb8f40878f40478f3fc78f3f478f32fc79e83c6ead17e3cf11,0x5ce0d783567de163484e4d7e3ad7a78fbc219f73281])
def n23d6:=(n23d6_0 ++ (n23d6_1 ++ n23d6_2))
def n23x6:=(I 64 (B n23d6_0) (I 64 (B n23d6_1) (B n23d6_2)))
def n23d7_0:=F Wd 343 (Y n23w 359 512 [0xe075fbc115ebef0451572e4f0450b09391f0a1ed4047bbb74e7046bc0ebf7822bd7de08a3a1fb08b2afbc11455ca2738229749ce08a0d1273822b289ce08a031,0x93d19108d781d6ba4f03abde4f03fde075984f0519893c115289e08a2512782288c49cba6eac3deb7845fbc115f7ef045ae8a89e08a1f12850f776e9bab046b,0x96ee9ce08a97126e9ce08a17279151624f0455513c1150a24e771eb7f2143ddde08d781d5f49e0a7f1278229b449ce1c78348dc0ebf7822bebd1374e7045fa,0x17ade1af069af0b0ff7822847ef04500fde089c1527822a6449e08a981])
def n23d7_1:=F Wd 343 (Y n23w 359 512 [0x23da808f776e9a5e47b9d08f735f71ceb7f1e838f1e830f1e828f1e820f1e800f1e7f0f1e8bf1e4671e770f1e76886b7560e916b9e6ef0693fb8f73b8f1d075,0x2f0b0e4ddfc6971fdd])
def n23d7:=(n23d7_0 ++ n23d7_1)
def n23x7:=(I 64 (B n23d7_0) (B n23d7_1))
def n23d8:=F Wd 343 (Y n23w 359 512 [0x1a80badd8f73b8f5bc35e0e916bc1a4fbc0ea4f0454b893c115f49e08af44f045ae93c114544f045e5c9e08bca2782281849e08a031])
def n23x8:=(B n23d8)
def n23d9:=F Wd 343 (Y n23w 359 512 [0x2f045])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 10:=by
  have f2:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 1) rfl rfl
  have q2:L n23T 2 n23d2:=(f2 n23d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n23d2.length:=by decide +kernel
  have f3:=S n23cfg (nx:=n23x2) q2 e2 rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 256 64 [0x5f9d4b629d9d]) (by decide +kernel))
  have e3:18 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4:L n23T 4 n23d4:=(A (f4 n23d4_0 (U 256 64 [0x175a4509e83a84b5fa71d06061a1a00001a1a1a00a35c14005ca3b57fa2a21a2fa21aa09f019f014b012f60ac012f9ea0839e019e01a10000009d000101a601,0xab0101a90101011a1aae000175aaae9d010175ad2f01a808a85c50a1140032692f1aadaba3aaa0a99fac2fa601a5014ba5750101]) (by decide +kernel)) (f4 n23d4_1 (U 256 64 [0xae0000000069ad602bad1a14001da25fadac5f]) (by decide +kernel)))
  have e4:71 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5:L n23T 5 n23d5:=(A (f5 n23d5_0 (Y n23h 157 512 [0x114a52942297f9ac8a9a484908425a44445ffeda142a07e7aa81f9eaed52eed5efa4fb506279ffffa7dcfd3ae7ffe7e66cb76439b1363ba79e229d7367afb33,0x1f6d1355b9b454aed1c75553b45a24ab471d598e66a07533e914afa4d219bb7648e909177ea3750bfa91cc85fe6451ba89cb56b2ffff25abffff928dd42e464,0x999bb58bac9e94ae97eb07593d3d9ff999ab5cd58e6666ab73d21bb37666ab75198432cb6ebaa9ce89a5fb67aa9dddb45ddaa1d58ea6776ae71d14ebaa1ed6b,0x3ffffebb7a7d294f68b47e94052f5c3bfdff5c0e55d3fa162d37f0b97f62042308a1846941088743bf5c9097a308c228694846908d3b8ffb8fcdd9acdcccd64,0x97f822fffa52844285ca911117f965965e591117a244444bc7a1528d1689508811115280872bfe5fe597e585bbd15572eba780bd0b952222a16596445fffd3d1,0x8a79792edcbffe94a534529fffffffe5fe5a5a7f97b170397443cacdea59645fe596597e58d22ffa0fffffe4fff2d284bc72a125294ffff74ba17db921]) (by decide +kernel)) (A (f5 n23d5_1 (Y n23h 157 512 [0x7d7cffe3fcb2f62bf7f2d7ee613ffcbd7ae7fe52ff97ff9315d3ae1ffd0921f2ff428488a56bff0813fcbfd8ae5f7fd1a28dd72f0eb4a405d55561eb350294,0xd294623d0c8b45a34a2329e894a27ba19d10962ebcea5a94c2753398e8b09c182ff6abb09d86ea573a2192bed47d27dacd182feb59e90f49ed8cec57ee5057,0x1590d94e18b162c4c325cba5b21d92e38ad9cfcf9d45d77eb63b9a136b3c31faebee445ea2f588ffb91355145960228b362bb15cd4ee6d17a5188e868668f5,0x3f5d01f9653f062ebe5a9ace84204552dd662ebe868652f69bc69c7b81d98e0dbafe5d1d61154b1eda4fa4a5655ee7efd52ecb7590cd96e188643c39d8eeca7,0x1f3fe51ffffff6d3bad7ec27fa2339d50fd75fff66b0736bbd11bceaa7]) (by decide +kernel)) (f5 n23d5_2 (Y n23h 157 512 [0x91911101ba4461172e7c59ce192e6cd7081208ecf75ebc59c05bbb7dda0e58a385e887d96582ccb2cb1ea3854d9ae668f53360399b6dcda0e7455b9b44ce8de7,0x7dff979875b993adcc93cf115923588c44cdd9f777447ddbb590d9ceae7590d9aead7f59bfab1fffffdfffff9fc45a0ed168faedfe8e27f6bbfb3dccdb8eba7,0x3fffff84bd8b71ca9e87d3ee7eda788fb333224affb61d88f1136db9d186fff460bd1b2f436e39999b6dd4674a38ddb2ee37ff226bb99d11c2e5b59cf5aaed47,0x40f271397d2ae172febfff256956f3ac5feba57ffffdc4ff5fd3cba5fb28b28ea1dfad7cffe5ffff2f]) (by decide +kernel))))
  have e5:164 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6:L n23T 6 n23d6:=(A (f6 n23d6_0 (Y n23h 157 512 [0x1f2ffff51397ffffffffeffa85ca88fea07ff2ff1fe3c618ea17626af508d067636269d750398dd7dbb7fba7dfbb38ac708ccb499417e4ebe7777f76ff1543f71,0x3c488f774b5f89dfdfd3d0e7ed4ebd2df887027533e77fd5eafe5e3af238c42fd4fb8cce18867ea273f322644cd3ee69e73ee8899999d28f99fbf67f270d73,0xf7a2eba528a9722029433a54dd4a434a172a444542cb22c888b2948b6bd2222663d0bee4fe44d17222cb8ff1ee63eeceeefefe6e1c7ddddc488ffcbd54cfca57,0x3c37ff2a7cc8d528cc0ee52a940596582cb00b2c02e85d0b9a96654b2cb7d382e85ca911150b2c8b2222ca522daf4888a9fe5e44d1722f2cbdb2c8b1eb3eec3,0x4ba45ba4445f5ff96dd4bc8bcaeea1abd791af7611153d1222a50811345a24445a444584c8888a854a72a1016a2cb5160b1c470582ccba1aa971172d4a2a1415,0xff96dd4bc8bf4956e4088802044ad72d2275e916991111ff97917a8bdb6c88f154f80866e1e661f767e162b861e66696eee661e7130b0b1de0c54b9004408b2,0x1a002858a51017f97a244444ae7a152942a50a852d2ff35937e44d2722f2ca8465986ceb87dd9a78666a367533ee3067a4ac7200811022256be91748b74888beb,0x1a50e84ea6667c4ccd54e24e65983f674f73a213ad35feba6e5c81695c81539cfd969df159a358be80c7cbe21a5294325294a25289ee866c694a4d68649ae51cb,0x1275a83fd74a911508a5a5fe6b2f0b902f22f528c86467532cf746b3fe0662894ceaacee567e117b22232322c1e9457395088a5fe6b2f2f23351999d2d66b073,0x73b0d6b2ff321111916ceb5725a392c9c89d6465fe7fe5e45e5902fff5bbacdd5e47ffe08005ba45a465fe7fe5e45ea205dc642d61e771f767e16362b0bfca95,0x96a22f3ff2f2e26fe667dddddc7f7bb88dd9dd3d9dcef34f33315c4866b4333324f331de1e66696eee0cccccc3ce2616163bc187998f225ac6ccceeefc6c3ee,0xae9f49ef49ed72fa4f7a4f7a476eddaf9ddbb5c3bb76eddbb76eddbb76eddbb57576eddbb76eddbb76eddbba5172e869cafb2cd7ae65a94665af1ca52cf4cb,0x968488be42daee485ff99b05d46666666799c7dd9e019b7e660d94a5294a571a9599c7dd9e0294dfa8f14c666a33335f3a8ccccd7ae610d8ccd98295d3cebb7,0xf216df965b5dc90bf2cb2ffcb242fffdb2cb2c7272315f929bbbb6b743a4cf72dd2cb6ff9391acfc9bf41ffc83fe887952424424942cb2ffcb242ca52cbdaf4b,0x155a4d4160b0582c16aa58552cb9a82d45a1519743552cb2f4b46d90ec97b6bb166beff9654f42d8763c628ffe5953d0d10f2a48488492852965ed7a5968488b,0xb4df9391a8f4e4e46f93dacf4e4fa53cbf2fff92828b276439694b6bb6d96946ebc3ad29697a5fde8c671fbe294ffa14b4a529da7dc3a0f09d287ffcaaaaaa1,0x1fff47fdb4fedffefffffe0dffe94fe4fff2fe9e4cb72f2eed3fc8bd1359ad09ae86b6cd7edc7a1afe94a5294a1742cd744342eed2d0e8684d072a50b2fd1e4e4,0xfefd3cbe9f4]) (by decide +kernel)) (A (f6 n23d6_1 (Y n23h 157 512 [0xcd76b425a12e85d0b550abfb5eff94bfe5fffecb72f63fedffb79fffffdc0e5fff847ff62cd7653ff9654f43ed87fdfdf2fa7f8ff6dbfffefffffd07f27ff8,0xd3f06ff4dddddddd4346c3d3402c0dd0ad7dd1a2a2fba34ba5d2c005a12d09742e85b6db7b580876b028868cd7a045555555555c0baaaaaaaaaab75d55576b,0xcd55554cccd47c273335532cc1f9799ffb89fcfccb0eb0ea509f4f297d68eb376f3fdf5cbf4f2d3d5cf4c23fd1b6fca5a375e1eb4bbbd2fcf46b3b55ff7e8d47,0xffb1723ffb99fdcaffa7fe07f9797ffffff8f2c7fb8dffc0ffffdf1e7e3cbd5ffffffe7fed97ffe52ff97bfffff62e172a7fffffe12ffff42666e17355355333,0x176bff97f1625d090ffcc9c91ff2f722e44b5ebfefbb9b41aebbdd7fec672ff099a94a335052b30ccfb8fc2bd43b3b952e76acb9b15f50e446b522983b1ff2,0x5bfdce66122eddbb5752f6ef7773c82f1639177500897eaa6777bac92e7776ba8ddd8f33d3d2b879772ee22671accbb3772aeb2489bf1fc91f7efd923fddaee7,0x1e3c69478ba1a21a52949ad26af27a6c9350582e944a0a20f74339d0408f07a7a84336652bbb9d79d54aa212c16580596109684b05cd4b36a596582cce40e589,0x311995926231178bc4623327272eddccc2dfba35939997bcc6a7fefdf99d28850a1a3c5d0d18cd58cd58b162c4160ba510a162c612f0a7621886218b162c7db1,0x5598a3ee3f0af531e4c990c8d86cace51f71f81ec0f14eef87d4ba1deeea477b3bb76eddbb76ecdde913779af4779bf7673770778efb7eeb3dd3aee1ac77c9f7,0x12299bd0b952222cb2222008b4c8888bcffcbc8bd45fbe5f2ffff7e3978ff7224e47f5eac7ffffd52a5294ad519a959ca3ee3f0af50ec54a94fa75053299586a,0x46eb9f737ebe71c35503bf5ccf6f5f685fce85080d168a1803a1439b742a3c2a343177ff342610cb3332cb19e73351a13335538b39966fe74255bd71ee446b5,0x44226666a3c27089e13d307443cabade0f4f52cb2d4aff2e02e52967a6596a2233ff3f2e30ffffdc3eb80381fe090b2cba6d777775aea45f5f20fff2424fe27b,0x1a7f97b1e20a9e8688795242442597fe5920059e9965a88947fe7e649fffff4282bc87ea5294a3352b30cfb8fc2bfb14ca335001508ad540183d5685422c77dd,0x162c612ec58b1f32b3147dc7e07f18685bc29c66ba7b3ba047c91e908af57abc15da10e5e20f8b72a10b2c8bfcb83b94a59e9965a88947fe7e5c69fffd42f057,0x84222a11119588b917929b26c9a2e45917549c5eceeee9ce63ffddf3dcd8ef9da8aa5774e3be9f7f9a58738ee6c77cefdff767435e18e3b98e6ba4419f46eff7,0x248592160cf5444a3ff31c9867e4983f21f26133303ff91be42ffff91acfc9bbc8393fc119117f9ff97b222322232449c8b04d272a1154dc8022d322222f3ff2,0x23fe32e4b5fc2e576d88ad63fe0ee5a47f803b61e36feccd7ee0db9a3d1396b0bc71f5d30c5dc0f67a784aa2251ff9fb242499b99999b58b3fffffb648d96d77,0x1d2c6dfdf1]) (by decide +kernel)) (f6 n23d6_2 (Y n23h 157 512 [0x9992a4a92befdfbffffc2787e74f8650f87de2f1138eb9d1dafff435cbd2984fd96f49fbc6dfcce3aea3333351999a2d66aa6ab387390b99d0d7ae6583074c51,0x7ffffd8c79c7f97e87ffcfe9e5eafa7ffa3ff367ffffffa53cffdbf2fffcbfff3fa7979fd0bfffd1fffffffa50ffcbf2ffc88bfca6ae4b56cbfa89cfe38f1133,0x4d734735f97d3e8e3726dbf9fd3cbd5eafff47ffffffe943ff2fcbfffd3ff2eff97abd5fbe4afabfc7ffffffff81ba3fcc7fefffe9fffbf7fe5e5e5feebff2f,0x4cc1552d9e4aea05415583f2dd55541555559cb999aa9aa82b350582dbaeab455550665ff25794a1cbfcbcfd9ad46b5aa8cccd784f6490b82c166b6e39ae9407,0x3227e3237e3c4cf8f1529471d751f125adc8eab25755c2bc9ddc2fcb7e2c4160ba510a166b928eff1f2ffff8e397ffffffffffbb9ffe0aec648e5a17f7ebff84,0x1ffff2fff9dbffb193b953dfcee07f64bff9699499f4cccc952230011111961200c1e822d3dd1a64cf7dd05fa7fe52ff97fb1fff632571fe5b79fd90fffc41f13,0x654fdcb274f4ba5fffbbfbfe7a7bba5dbbe33eee333221a8e886ab2186a711f8e3c47fdffbf3232f588ca5ddef2a78d6658f2ba70d7fca5fff6fcbffff097b1f,0x11e3f743b0ef8fbbb8f984fc7c7efbfba947bcffbfcde6fdd2bb7333e3e95b9ca5d82e666726666b21fb3f7e74a27e671d7387b999c999caf9cdd99cd2bc7d11e,0xe1b19b7662a665efa9ece3d93641e3ccc319f1f2bb38f959ddcaffeefef1dcdd9d39c66a5661a95c7c6a50f57a94394da651ece9e909eb75633ee54bdaa94add,0x3fc7cdd9caed58bf770ffeefef1dc63b7775c66dd98ad6bb38f7478f0d87bbc66cacc54eb8f8c0903e81e3d9983719b3719eab314a5728c6f1ee8f1f226ee86,0x1c77cef8cf8e1e2b8f8f8f1913f18838f1e3831e6ba656f237e33e3878ae3e351ca8f8f11e3e643733b76edd99aa550fcc7b3bbb8bdef47eeea9254ffdc79d297,0x2cddd9dd5278efee6fbc77371f71eceeee9cee3ffdde3b9b1df3be3ee3d9dddd39dc7ffbbf7b9b1df3be3ee39ae9963c91c421faa4e2f677774e731ffeef9ee6,0xb59f747266173306666b3270d89610cc77ad619e6619e8c353d2933e902041d877bbdc7ddcdd9dddd39c7fdf8ef8f9e47b9bb3bbba73a047fbfbb9b1df3be3ee,0x543d99976451ad6aa3333c2ac273a75ae1c266b3c26f27d90e70e745510a9d4f49bbd0e943d33d3333c2784c033ddb3bfdacc5fed4f93098060f468d3a937418,0x7e80ff59afe86bddfae78e00ff05d36bbbbbad7522faf907f8242424d2424f24ff65297fdd6551e15ae152ddd5d97296b6e73573f29db97911672f4a2142a33,0x1fddff297fcbfffe7ee5ec49447fcf9cbc0ff3c763ee67ffff6ffffffdb0ffe53f72f2ee97fc8a95c510c071f5d2a6b35b66b]) (by decide +kernel))))
  have e6:180 = n23d6.length:=by decide +kernel
  have f7:=S n23cfg (nx:=n23x6) q6 e6 rfl
  have q7:L n23T 7 n23d7:=(A (f7 n23d7_0 (Y n23h 157 512 [0x7b8ac78eb3353dd2293f8fb8afbe3f3c626f3c4cf899a94a3951f1e209ea09eb1accc860ceddbb773b138ccfde7cf2dc7457e9693d664cf748a4f998afb9f99,0x3de48f4f37363be7742763dd447e3dc3ba8ef9dfb7ee8b3ff7457fba793afc7b4fb8e619f7294a351ba8f8fa89f8fec463b118a7df8ed49aa174f3d51ea4ea07,0x4156666713194f85858ac198d980e6366275f8f714bdd9dddca87ce63ffddea57ee53be569f94cec7b7ba90f9dfc7eefefe9e8a3f7549ca47eceeee9ce811ffe,0x155b828cccccbd72f5cbd72f5cbd72f5eb5ad4ea75ad69eb1225eb97ae5eb997ae65eb97ae5eb997af533b999ac32a59b99accc9c59be16163366488330a5cc,0x43330666d660912080261adac1a5a5a6ac1999f8e1b676664ca99591376667599add2009806299ceeab39ebfbf49fcfbf992f4b1e619ce5bb26664145d60a2eb,0x24b272a040810888a84b072573e96b17d2e44ddd25a97a5e964ad72d6afa452ddac89a40eddae94b74b0d1489481e9849b2bb528bb9364b55a973202b9f43306,0x10da66c18da4d55832959b8657359accc9d64e4e49dd48b308b30b48e0cc6c6c9c9c76eddb1ce38af31bb076366662b9cefdbf667e164e1692132bbb455ba1,0x1c2c2c566ee6e6b6777666426821f23a5baaf7d0c1b595baaf6bec88dd9bdadb9a67bba7dc7f227bf5299b066a4099908010f910402c5f4060ccca6653061ec7,0x44e0c9772eddcbb764ee4a72715ab9cc1938ae66726670b0b265de6e6666e2b1f32758130b33e470b4b096eb8331b1b3730b98d98331b30bb99a7999879327,0x33211d7ba509ad6b533325666669119999999a599999d6cc56660ccda6660ccd2ccd2cccdb330666666c4f3e2d1e6667532775d2169164e4598525252ee5de91,0x1dd96333335026ba8769004b013338fb78d640c3cccce266190b5735ad66649e630df8998585938bf7c297301566662b0b0b359b85ccdcc07327335bba9dd999,0x990d82e745a9150ebef4a61325e3d18aec07229e96994a2b84b0e136cb09461c9b2ddbd34b6984b533264322f5cc86439399999d666a4e6588f31a997bf64665,0x26aa60d8c1e1e6b3599ac9cc9c3c9ccfbd48b30b0b27332665ef5cdcd660cc198d9999385859a6cc03308c8c866664a92a4ae12c27efdfb2222c264c27c24bd7,0x3998f5c232c25f3e64e8cb99b99b9939853ccd3cccc3c2c2cd66e19e1e6974e6667266a333f67ec8f1ea6466c173275393339939a57cee660f019c9e1999f133,0x2030351771d4faa0799b9a9dd999c9c905ac1063b9166102043468183244c8992008b3b9bb38064cb64cce364301378d23006cc3cccc3c5dbe1e64e1e1e67bc2,0x775c4d2974a055ad2b315ba5a7596b5ad1999b5e21920048c0331a8bac84be94c787a7adda9377754add556e331f355ad296efd5d7a5bbba333fbaf10f900e46,0x7333599acd69166162b3357377359833066366664e4d1f0b0b34d980666eeeb54ad5662b75baeb2d2dddde26eeb767543b072a7727ba7c0f6018f47ad68da9b5,0xa81c03254a97c9abaa71b21809bc650c0a6cc0559852e71cccccc5666ae7118916616e66b3575ad603985ecdec9cccc5739dfc7eccfc2c9c8abe669599adcdcc,0x125d12d52b7559b8adb03ef1097474b4adcd5039bb92a2e15538d90c04de3286053666ab7140a940db9d58cd7c502094091661020414ad0ac18a1a1a200b4a6cd,0x199683ea66427b09ed9ee135ad6a6665999a2ecda6666696666666662b336b33699983334b3306666d99833333366ab7140a940dbdd58ce7c5020928122cc25d1,0x5b6cb294a5d2c1d6c3e94b5aa1bb52faae856a5e1a2912e42f4c25b7adb6d965d174592cea55c964b3a9d4cccc95b6db6db6db6db6db6db6db6dbd6b5a999999,0x1af3b71da8edb81db2eea12eed10d1aef408db6db6de35db6db6db6cbb6d94a5ddacb6fbed6d87d297897d56b97917dc5396d57db0b96dd7d6b396db6db81dbd,0xb6df97f4f7ca6b5fc27d67fc26db7ede1fd9bfe9efe132ed7b594bb5ed65b83af1dbcedb72b6db6db79576db6db6dc2edb652ed6df7dacb8e7553e41f10eda7,0x5aafba3934f4f4f4f78eb5ddd395bf5df774f0e9b6def269d2de32fbad9ee829994be7e53fc26e57f3f6db6dfb7edb7f87dbf294dc8e74713d1c6f43ff3f6db,0x77467a30d4f74720e40c1aa4dddd52b74addf2beb55a568d3f5beb428f5a57baeebadd7af75ddd33d3333c2784c01967e4743f21f261300c1e8d1b526ee8d3e4,0x436d8007d400d800295f75e0f33ad6a5defa9b2aee71654595247a4709d23939248f6bb4c78f162d333338af1e2fad4ebb57b4af2fe7f76bfb8afbb2bfdda33d,0x3a0d8d983300dadada6d3069ab066666d0d031264801219ce1d86eeeeeeeea6cac800680000000001a44000004880000001a00d0030002b56000c001abaa00,0x8913539390c1a655ad28e64e4e4489b3cc6a0c1afdfb3599dc5d7aef677ab966a59a966a59a85738d3b8b13879bcd4a5289a941414144d4a0a59a82089d00f37,0x1962c5ecec5889a89ac6b3c6430699d6a6624f1176238519f988623574c7294f8c74ae58f7f9f98cffbf7fc78ccbddf5252ceeeccea66764d91eafb26c80b335,0x16db6db6db6db6db6db6db6dbddddddddb93cbe1e400340000000d0000af70000dd10000006006803400f73801800500360001b0002eea7df4a56333ad6a5eefa,0x124324c26f37d380b997a5e97a784bc3ba48d672e0afa594b84f4c1dc26535aa1c27d874384f74db24c271a7c2d9a91c25977745dd2eb575743468d0d0d0d15b,0x9ee1b1994ccf4ccd59866646eb2d333d19e8ccccf5ecc19f744c90ce02e60d8ccd8ccd986c1ccccccd47a33355306c66d4cd09999a1c27027c27efdfb4249007,0x1d6b4edde95e9dbbd3bd3bd69deeee80009000000d00000001999999998333333333333330881999999998ccf4667a33333d7b3067dd132433066c667bb17336c,0x16629b18363d331e998c1b1c9b1b6cc6198d9994cea07823c0df5ad6a665627b589ee04eb13dac4f6b135ad6b4ef4ec69d8d3bd3b77a76ef4ef4ef4ef4ef5cfa,0x109ad6b53332f4766666d333333334b33333ad98accdaccda6660ccc199a5999b6660cccccda33d1999c9c9840866509ad6b473271ab19b333331b34b1b3304,0xf4ce3bc77ae77ced8cf1916567538ef265dceb9df6a5dfcfbfeed5ddd42a34421e150eb1a1a3448900057bb3a9573ec0990275ad6a666666753211d611d7077,0x1999999081020486b84d6b5a99996666666d333334b333331599b5998333699983334b3336ccc19999994eea1787bc39e6753a99999d1863849d1093a32dcd107,0x1000000000019999999999999a14433333333332ab33333331774b33a9d4cccb16201ea01eb33c6430676eddbb633af27d6e6ded696d664cf74fcfbf99d6b5a99,0x59b599b599b59983336b3336ccc199999b7777777666677777775ad6a666599b59b59999b59999999983336b336b330666d666d6666d9983333330000004ccc8,0x40000000dddddddd9999000d00000000680180120090030024360001b034000002400048000006eeeeeeecccceeeeeeeb5ad4cccb336b33336b33336b3333306,0x42b54140a82994156b701521b57d40014db6000a56854880050000000000dddddddd9999000d00000000680340120060030002b901b0000d8000d02400000048,0x3a16bba2d8fba30e86db6db6db6db6dbd6db2e81ba0eba06ee85abee8dcbee8b4bee882beb6db6db6e076f5b6db6d4a52b54ad52fde2aea014ad0a01400014ca,0xfbf6a35ad5466bc2784dbc2d9ae98f864cf85b37abec871d73a2a885474a1e9b3de9b4c266b6dbd29ef1b735eeeeeeeedd1d80f1c78db9740dd0740ddd0b87d,0xfeeefeeefb1df77d6bbfbfbf4fa6a91f0065dfe4afee67f6ff7dbfffff0340d1a377468dfc3bbedd7dd1ea3351999e156138f3ad70e129e9e994d6b8558709fb,0x1ddddd]) (by decide +kernel)) (f7 n23d7_1 (Y n23h 157 1024 [0xfad5d372f82be52f984f85e07fc2db7e56db6dbf535dbfc2dfe1f6fdb6fca5055277054ace3960eecbb68fa75ba91fdf42dd0a7c3ff87ce176cd976db6dbf,0xfb32e5e963979caffef03ff9ecec78a52fc58e9dcea47f7d0d7431d6a5939136ceb5c2b33ffa04f87cde735dd507471fca0a82a52fe82bbe52ad7cc97321d2a7,0x176dd54e475549dd54128058b86d5c2cae10175537dcd870750aa5f074a27e3be52a50ec4b8931c384bf8fb15aad7d6bf8491e75ae1c3158ab139dfdbf4a9fdb,0x4cd466666697ba8cd37330660ce4cca667a666a333f67eccd96b33599a3ae78a265355060ce4cce4cd1736060e6950400410015d5cc174a5d1d70616b0598755,0x677777dcdd766ea0816eeece8d4b0d0c543946e983a5aeae55cabaab57647dd91f68f3d91f7647dd91957ed5fb93dde52f793bde52e799341e655cd919f7266a,0x3a3fd6f8267a07b4c749eba4d457e93ed3de3d71f49b370213cc1fd784f1edf0e6fffbbf4cdb5b581b70e6336ee63f6dfd33dd99ddd93d3d9d6c8c319b3a7acc,0x1f1edf0e6ffe15ee9f9696969612dc399a5bb99bda7c133d03da7bd27ae9357da3ed3de3d71f68f778175f983faf75f8f6f8737ffddfa67bbadd036e1cc67aee,0x12f14bea2fabcbe3dbe1cdff97b8be5528aa2cdd347503a5db87320cfc4eee2794be653e9327d17b677a675d323a657f7e9e99e997edfa59ba1509e11207fd784,0xf6eef262f3aed59d5ed481d6d47848dfc78f1edf0e6fc7db5e1d6d7c68d13226406e1cd206b876a7c0f5294ad76ab78aad702ade951795c52f186fc47f1f945,0x100bba56eddde2d49ae319e35519fb51a97b78b3c623cbfcfd20714782f8f1e3dbe1cdff97b8be34689120370e6903874f81fabbba2f6eef1748b74cabed69807,0xcb3742aebf75a48ffaf75f8f6f8737ffddf2d2d2d2c25b87334b77337b4feeee81a00d00300246eeeccccb000090001a000006c00d80001a0000012000001200,0xb6b6b6b0d6e1ccdaddccdedbfbbba0300340120091bbbb3332c000240006800001b00360000003409000000004800003575aba2f6cef4c8e9957d33d3d3ae9e9,0x7b7aef5e9e9e91dcddc3ba7bba73ba67bbbba67b5dc77afff77ff778e1dd3cd33d3ddd3bbba3b777b777a777a777b7b77a7a59bb77f77f5e13c7b7c39bffeefd,0x1eed6bf4ebf297b8a7afc7bbb78f1cc0d4c99acd773dac047a7a5ed4354b5ded43563e943b1f625625f7fefd8a76e783948e9e3a1cec6543792d1db775a1d037,0x1ffeeffeefeb2a387220fd393da2f6f1de294bae3a90d7795f6b45ee3c52eb5dae0d7b5a2bafdd65f1edf0e6ff5eebf75ff3afbcbae3a0763b70e6d6b5ad06ba,0x1e39acd5e3a33605f8f4f2be32a528d2f751c578fbff62938ff1e294bf12510aa1578b1e33c6430699d6b626c4ee3cc7b793c76ee9ececd77777725cf9c8c4,0xf497bb7bb7b8bddda7dc5e3c673f6776af6b8fbbbb8f77772b57457bfb85277f1ffeeffe3e1fba77ba66795cc952fc781f107ca0bf1501f8e9f132f14edccd7,0x1ed1aeece903c6f8f6f8737e599ffdde000000330003b80f03fb897bbb4f93d7e3c673f676304fdddddc983e7457bfb85277f1ffeef3e5fba77b90f7c6e1f9047,0x153dcbba0ebbba5cbec04fab6bea9ce56db6db6db6db6db381db6cb67dd525d5eecab95730a8d095bc2a21510a8f62468d1224089215c8000ed03b466e689ced,0x4bba52ee95797315d507]) (by decide +kernel)))
  have e7:90 = n23d7.length:=by decide +kernel
  have f8:=S n23cfg (nx:=n23x7) q7 e7 rfl
  have q8:L n23T 8 n23d8:=(f8 n23d8 (Y n23h 157 512 [0x197be83ad77d0741ddd03bb3a94ebc8213741074509a928490614741d05b5b5b5b5b7eadf5d6041dd5d02d3d7d02cae41671bc82d4ead821016a8fd4108db1416,0x191119caf2ad9b09f56fa846db575581dd04156083a0cab95720fbdd041f65f659f7ee7777767676767676410775410767ce083a50669d5b07d83b51fa83edbd,0x332979572d879572a17d2a5f4a379543ca89f52aa7533cdb5096d42295edaeada84d4db5092a47653bb6acc4d4c4d6ab4b4b04608c59880b03310ac37acc4d2b,0x16cb94a5563eaac5f555cab9d556ad5ab573293dca4f6ae7949ee527bd59f7ee55af2b079d5957bccbf1e655cca49f725560c82acb31556ad5ab96fdfd67ebedb,0xab0d8822ac03aa082094a50412eaab1d6efaa5282094a5294a5294a50412eaa85d6cfaab377ebad5d68e5294a52941041565295cce5295b294a52b6594394a5,0x1286c14143601042cdf7580eaf7655cab9854685fbc2a21510a8f62468d122558892ac2b90002e8201d28953eaab56ac3d5e82ead5ab0ad5cc89db563ea2a3f5,0xb511f4ad95ab96fdfd5bebedb61115b1774a5dd2c1dd5aec6762b94174311ca5282828282830a3a082e852388eb87f3861b80014bbaa528a1394a1594a1d0e5,0x3a5657a56763e959bd2b175b604165a3e996fa572ae74ae59aeae4ed7d9dafb64b9dae8ed7dea7dfb961bb329db4da6572ad95b31e4237b62ab05815656d5d2b,0x16dbaedb11ca0b7dc12c65d4af36791bafddfeedc764bb6bd75e3bd9db4ed977745dd9d4b4de4a1374a5d1426a4a124ba0b02d47dd6d6d6d6d6d62977574ad467,0x1f72ebedb6f2eba75fbd4fbf73f595dbab6fdd455fd7db72c579703cea7533332ae574f2e9795732eb3ee4a082528209610eae76f3b6dea3512c61db9bbb6be7,0x349729641064bec1f652fb2fb2cfbf72596fd97db725906634f2e27999992cc15e5d6f2592cfb9d5d6ae95cab957a572e17d556acaac19055967555e95ab9975,0x105dd50b2797a38d59883eecc25e5daf2220893044686e3c111044411fa86c7d4360411123468912ad5856044956cc79000282094a50641560ab9572529754a59,0x18ab715fac55b8aeac562baaae2b1556c674ebbc5da6ec2760b8889f77a3bc1da4ed17d5553a99e8ef277d557047803bb5d9aeae2b158ac556afbb3c7280741,0x1282828282500807416a3e853b8923880b86538fa8fa805503829e705e6e5773addf5698faaad5ab88bab793abd5d5d5d5d556adc2faaad5c562b158ab79e2bf5,0xfd4ac77d0741d6b3eeeeeeaa1f64afb037d57bf5d2820eae1c104023541077418938208042b041dd0614eb0778bb81ea20fd4360114ea0b60100e86fb820ea08,0x2083ab97041d0775410774104a082083a0ab0616eade4eaea20fd416f41da7505b0410774107ea5fa97ea5]) (by decide +kernel))
  have e8:16 = n23d8.length:=by decide +kernel
  have f9:=S n23cfg (nx:=n23x8) q8 e8 rfl
  have q9:L n23T 9 n23d9:=(f9 n23d9 (U 256 64 [0xa1aebcb8b19eaca8b0a0aaa715151515a6151515151515151515a39daba5b29fb9b4a2afa9a415151515]) (by decide +kernel))
  exact AF n23B q9 (by decide +kernel)
def n24T:=0x35e035e035e035e
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n4B n4L (by decide +kernel)) (zNil))))))))
def n24C:=(IC 16 (BC (JC 64 16 0x22251506a2105851a2238486141c488306280102344851)) (BC (JC 64 9 0x189122220517141a5051724541c884945a4859)))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 25 7 9 n24X:=AE n24B n24tp (AC _ _) (by decide +kernel)
def n24w:Code:=K 45 0x1e2f261f21a8 512 455 [0x55e5b1c75d066508289405b5b4d8843e15b3d622b3cad56686ba]
def n24h:Code:=K 51 0x7c70fc9932624 32 819 [0x1012bcc01e2b49c5893da4e5dd4483722]
def n24d3:=F Wd 343 (Y n24w 359 512 [0xe3afc743eeab3d0d887ef7a1e])
def n24x3:=(B n24d3)
def n24d4:=F Wd 343 (Y n24w 359 512 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n24x4:=(B n24d4)
def n24d5:=F Wd 343 (Y n24w 359 512 [0xb55b1d1aa3b340fba2e])
def n24x5:=(B n24d5)
def n24d6:=F Wd 343 ((U 512 56 [0x8e3ad749b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 7:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3:6 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4:15 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5:L n24T 5 n24d5:=(f5 n24d5 (Y n24h 25 64 [0x4100071c0826f0be134635f1618ddf59e29b76c2731be4fe4a40f9f06aca1a554c4f8aa2ee50ce528dfabf03ce294a5077bbdddddecddb7353dcdde66f333333,0x32f52d204d07c25b867a3a6e8551]) (by decide +kernel))
  have e5:5 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6:L n24T 6 n24d6:=(f6 n24d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact AF n24B q6 (by decide +kernel)
def n25T:=0xf72fc000f72fc
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[4,2,0,3],false),(0xf0f0f0f,5,[1,4,0,3],false),(0x550055,4,[4,1,2],true),(0xff00ff00,4,[2,0,1,4],false),(0xffff,6,[1,0,3,2],true)]
def n25z1:List SliceD:=[(0x11111111,4,[2,3,4],false),(0x22222222,4,[2,3,4],false),(0x44444444,3,[3,2,4],false),(0xa5a5a5a5,6,[0,1,4,3],false),(0xa0a0a0a,4,[1,4,3],false),(0xaa55aa55,7,[1,2,0,4],false),(0xaa00aa,4,[4,1,2],true),(0xaaaa,4,[3,2,1],true)]
def n25z2:List SliceD:=[(0xc3c3c3c3,7,[0,1,3,4],false),(0x3030303,4,[4,0,3],false),(0xf0f00f0f,5,[1,0,3,2],false),(0xf0f,4,[1,0,3],false),(0xff00,3,[2,0,1],false),(0xa5a5,3,[0,1,3],false),(0xa050a05,4,[1,4,0],false),(0x82828282,6,[1,3,4],false)]
def n25z3:List SliceD:=[(0xc300c300,4,[0,1,4],false),(0xc3c3,4,[0,3,1],true),(0x88228822,4,[2,4,1],false),(0x50055005,4,[4,1,2],true),(0xf00f,4,[1,0,2],true),(0xa0a00a0a,4,[1,3,2],false)]
def n25Z:List SliceD:=((n25z0 ++ n25z1) ++ (n25z2 ++ n25z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (zAppend (zAppend (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x86420) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x86403) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x38516) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x48027) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x20740) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x7825) n13B n13L (by decide +kernel)) (zNil))))))))) (show AA n25R n25T n25z1 from zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x68242) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x20741) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2471) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n25R n25T n25z2 from zCons (mkMap (m:=0x86442) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x26005) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86825) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6025) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46026) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x64221) n14B n14L (by decide +kernel)) (zNil))))))))) (show AA n25R n25T n25z3 from zCons (mkMap (m:=0x61442) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x5663) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x46261) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x27740) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6635) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64621) n4B n4L (by decide +kernel)) (zNil)))))))))
def n25C:=(IC 48 (IC 16 (BC (JC 256 16 0x4509108838b8084078702800201850a030)) (IC 16 (BC (JC 256 16 0x45690a6821228f450a8d450ad88d443a61450ac069450a21682221296b214499a8682198)) (BC (JC 256 16 0x232947e12161d023414845294789470144394489214145014081620145610a)))) (IC 16 (BC (JC 256 16 0x80212141b945712389472121894799e8586040443a44403a61462a6b212241e9)) (IC 16 (BC (JC 256 16 0x21b16b11681143b9c86109e04339691121716569462923b96169684109)) (BC (JC 256 15 0x6a1187690a83690a6909906509456965450a222123716209403987610a8a21222399)))))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[]],[2,3,4,5,6,7,9,12,13,14,16,17,18,19],[0,1,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 95 14 18 n25X:=AE n25B n25tp (AC _ _) (by decide +kernel)
def n25w:Code:=K 129 0x1eb8e4c99f24c29b76327264f89316744 512 455 [0x14eaccc86f5ba95228ef8499849e394dd60180802006a2249dbd62b4ca255d751c9e3c9d400a5c7634ec4d250a23f1f0ec3a0b0481c055da3292a7509c8f60aebad2480c03aa59eb91b]
def n25h:Code:=K 191 0x7bf13a3920f3e2519bd118bd7264bc99389f264e2724c670 128 585 [0x62a5a548ad853a49e03d748a1b2202408522a94c65ad47213455f131866f5aad10a262c8cc001f22c57a9424c578ec5b970d9a3362a101f2576e5ba33e74d991dfae3a5ecd58504f1c3729baf581c15f1034206]
def n25d2:=F Wd 343 ((U 512 56 [0x46d4806]).take 3)
def n25x2:=(B n25d2)
def n25d3:=F Wd 343 (Y n25w 359 512 [0xd9f8f53e3d053e3d35f8f12fc6a6bf1f549fd36a91e2833408653fac3a2466a86723d0aff4879cfe325fe9dff1216021170])
def n25x3:=(B n25d3)
def n25d4:=F Wd 343 (Y n25w 359 512 [0xc1679f1c5fd94d99cf8137f391e0ae3d057f82bfe8879cfe9bf94fe9e3f16bfe80bfe956d7fabfe0afe0442ff6e94bc06eff90897f1067c268fa0d84eda2e073,0x9ab2fc602fc78293663ba5f8f5067ee8bba0994fd1f4dcf8f57fba77fb8aff54eff7aa2ee2c553c5ea82bfd2f7438744f8f21e7c7a2e81108a7c7a62a7c717e3,0x1f1e0a7c7a5d9f8efe3])
def n25x4:=(B n25d4)
def n25d5_0:=F Wd 343 (Y n25w 359 512 [0x1854dc162e82879cdd077f29fd6b987ec7e026d7fa5eeb1704285feda25fe9b33e13741d81509ba885d8867b9cdd040f6137505e5374da25fe9be0739ba0ed6a,0x60a095370136bfba5ee8285dd37074523ba0aee828c54fdd36bba0f297741401e4760afecbfd828679ba0ec5c84fd97b050bfb3160ed9cce7f4bfe83bf9cfe9b,0x1bfdc14592babd9c04ae0aff00eeb17558b3ba0aee838744fdd108848eebdc10afeebdccc42f742843c8ee8254426ea0a1953f74bdd0774a9b898ed7741152ee,0xfdd5fc7aff40])
def n25d5_1:=F Wd 343 (Y n25w 359 512 [0x23bae3bb172a89dc7705067d8f8fb2c7dd3c7dc5aff758e3dc05d8f713bfdc47bfdca77fbbaaff74aa2c95c47bfd927a4a1051ea7b8b62e53c5dd50773f7048,0x7c7a48ee0963babf8f167053d0])
def n25d5:=(n25d5_0 ++ n25d5_1)
def n25x5:=(I 64 (B n25d5_0) (B n25d5_1))
def n25d6_0:=F Wd 343 (Y n25w 359 512 [0x3b5d828679fba5fdcae83b339ba0a1153741dfce6e83b854dd27b89c1d82a7f4bdd61daee828e1375a6d77442ee9b67b9cdd27bcfb171383613741794fdd3673,0x1a9ee93de7d8b89e2e0a0a26ec5d050879a4e5741d95509b05d683b654fdd8b89cb92ba0ee0f349cae83b254fdd2fee5741da29b05e7d076079fba5e954ff741,0x36553da1a09fee9392bce9eeab63ee0314ae278b88f8b9dc84bdd18a85ee8bb407734ae822a9bad052a84de7d07953f745dc15eeb14a02507c03])
def n25d6_1:=F Wd 343 (Y n25w 359 512 [0x8eebdcaa83261071fee3eeb1f79f5fee02ff7138b2575af4aeb15542030838f031ee83b])
def n25d6:=(n25d6_0 ++ n25d6_1)
def n25x6:=(I 64 (B n25d6_0) (B n25d6_1))
def n25d7:=F Wd 343 (Y n25w 359 512 [0x1fba2e9404a0fa9ee93de7d8b89cbdd1c280ee6e8289ba0ee0f3741db3cdd0768a9ba0ec153741df09ba6ee73741b0])
def n25x7:=(B n25d7)
def n25d8:=F Wd 343 (Y n25w 359 512 [0x6e83b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 9:=by
  have f2:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 1) rfl rfl
  have q2:L n25T 2 n25d2:=(f2 n25d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n25d2.length:=by decide +kernel
  have f3:=S n25cfg (nx:=n25x2) q2 e2 rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 128 73 [0xbebafdf]) (by decide +kernel))
  have e3:17 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 128 73 [0x6fd19f1092ab0b13dd876e0d8075ead198b665c0811304549e91204adf659f515020416504040ebc9931932d8c9e1c0070015a04b1ecc04b5fc2caf81be07101,0x4081023c68aee03b008127bc095df941012bb40812c57764]) (by decide +kernel))
  have e4:48 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5:L n25T 5 n25d5:=(A (f5 n25d5_0 (Y n25h 95 256 [0xbd26cc8122eafa6356db6db5896bab6fbdb5f7d5b0a6de8f6fed0e6de16dddeef77777c2ae1c2de1c269dcee776c09b6b76da2b4545455f41bafa0df5685ab62,0x16d4de9513b362439b526d29b6db674edaf57ab22d7b77a308b5634d2b56b4ca837614ca98962e2b674f154c7b7645991f171715b645ed36ce9bddb66d6eb75d,0x155d13677c38b8a69aea9534d35fd1a69ad9a69ddd13e20f3614f6d9cd3db66e0166f67b6d2faa674b92356edc536cef56e64ffef7fbd5eea2dc9c12a09177751,0xe5762e29aae55efb2a52ed9d773b9dbbaa8aa94a8a8b777550ebaea2bbb6644e114cade5d634ee8376ee9893c26766e8641646d0a82bb26e114bab75baaabaa,0x1874ed230691556a2ecb6dc845d2469155e93da4339dd2dfa3f471389bb6000db1de52b95555542a755554a50eba757675501d758c7639dd75dd2ddb6d9e52b8d,0x16e353834edaafa5db6c5c5360d6db3c6e794aed1ca256db0e6eeb32a33136096db452d31db6cda99ad990b4df4b129575b6db6ad22db36d22aab9ab2fc9ef77,0x3776e0536ce9e2b6cd]) (by decide +kernel)) (f5 n25d5_1 (Y n25h 95 256 [0x10d46257fffeba9b8e6b923756d9a6b1b5a82476d4a0538a695b36c4d8edcc6e011dbfa6c4da13b77853bf844c0bdf93eaf7c5a5bb372169a263b6d1c85b8dcae,0x5ed148d66b35e16cabb256312aea8d71a99bb0003a2d7042d1c6273e3c7216e456db6ac426d86e353875bddb07450eb6c7c7cf1b8f8edea214623b1b36f4dd,0x27da2d39a]) (by decide +kernel)))
  have e5:92 = n25d5.length:=by decide +kernel
  have f6:=S n25cfg (nx:=n25x5) q5 e5 rfl
  have q6:L n25T 6 n25d6:=(A (f6 n25d6_0 (Y n25h 95 256 [0x767b6c0e39e78639f67b76da9bef31d66b6db6db36db555603624c639c973cf0c7c725f7d1efbefbbdf76db7e1f7fec2bd815c73b4ddff62ae3e6febf4ebf7ef,0xcb4e796e15db4ada5c328e1c2c8b0e178576d2b4adcb70e1969ac3be163309d985b6db6db61b74ddbcf1d8638c67ebcdb1268a0679e6c6b6a6ef6db3cf736dbd,0xba03b32aa5d75b3ecee764d66db6db6de16db4adf1ca2d9dcb5b654eef28ca2d8c6ceeeedb6deeab64585b2a7859e5a4a77c3e139e5a73cb494e7c2de139ce7,0x75d7b7b6f6f6db6f6f6deddad5b75d75d6b75d75d75d75d75d75d75d75d5b6db6db9363636db6d499b5a346da202dd75bada9375eef76b4abdd554a508bad295,0x199732d868ffcf8142dfb9ccfb724fdb6dbc387fdccb6be9a3f7e73bc0a16fdcdb6d86db6c0996db46c36c4915bff1ef6fdb99d3026d4d89a16baebaebaebab72,0x58a39be3b5effba3ff81bfef71cbaa96e7fe5b9977538d35cb9ff49a15227f9f33ee99050ccb72eccb6dc8743973e332ec9cf324df4cd9889996bb6e89b9a6db,0x8630d7a540bfc72951ffcd55d55d55911dded3d23bba777bba02ddf105b8756e03a16e16e001e200003a000b7ba2fdfb6d9d3764cd35b79e13c6b6dbffd5d4a,0x352d4ad7d51a69329fe9fe990a1c77ffa96377e48cc2ec8d357d757abd4d769a6bda34da85fe6f19a6d825cd7aeade34dc0221dceebae0adc05b80570dccbaa,0x3ff24b3eeede3b5f7dfec67fa6a7d7fcfb8cd57d58bc1266bffaaebed1835b458f50a73b18991fe9aff3d74f73ee84142fbe9963faa94ef529dffd8d46f1bbea,0xffffa7ffef0bebf85f4a653328c61d2485d7995d70b10975d18c326034994993ff85c850e6318542afd7f5684beabea6dcdbaeb9b7845aebabd4f5abbeecd6cd,0x3ffbf7b3e7ffc2fe8de37cfe9178ff49ff4f0bfffbf7cfcc6fa2d1c4fe1f9ff825ec66769bb9fffffeffec55c7fcdfd7ea97efdecf9ffff0ba1c5eddf569edf4,0x101d8d41d39f472cefb20bd55d55d01d7635075d3ab8f9df55297d7748277dde9dbaab01d9f1975dd8e777137cebbebb3f0c71ee3f3e17f5c618e7e3c7cfa785f,0x3b6ceed68a4c76db6db37052898027c67c40b5a54c216800788f11b1e6d60b8f8f8fed921ebaec8277dcee3fa0018e78f58f861efba457b87beef71f655d55d,0xe3e3cea25cdbf7dcf0f6452befb72ac97be9fd3fb2e5cb9732dc812265d6f4c9c4c86cdb224012e5ccbea99744bd3a66767f6ce9db6d9ef9e990f77be0a7d9ed,0x321b9003aec890db75baab9a4d5c171d5555d28b2aaf38acc2c7775a748c20d6cebddeef4a5d6d8e7cf678dc7c7db6dadd12ee6db6db691200804eca2744b2c7,0x13fbeeb95ee1efb20bdf4fb6f74b96da93b34956006caaef3ca5d38b53377742bddd6c4916e14b266d369b6353a8be3e2eddd16ee8b2e6665cc3299744e993b7c,0x1ff7bbfffff9fcc1fd33f8e73bc27b4e235b6e116cab6b4aaa4aded1ae793376d89592eba44b3a8977386c7a574fa9b580005ae2a650b401e20639e7d63e1863e,0xff85f0bfff810b81fdffefefdefdfcfbf795e8ffdffe6f03fbffdfdfa5ccccb987532a89d3276c190dcccb96e665b91332eb7a64f21b0644cf8ca281efdfcbf2,0x32747ffdf9bbe7d91093cff6e6de82b0b321594c8285ff65520a3d3d3fc0214282150e0be85c850b72dccb6db61bf7e76db05a1cfd780f665efe7fd13fd9e8cf,0x15d7b04bd2a4390e000200f7efe7d8fffffe7f307f7ffbfa67f4ffd12735c90c67bf3b6734baf5f5ebf11c65cb7332932928dfcf9e58d8328667d9d332aa491ff,0x204a4a00ba4b5d76fcfe7]) (by decide +kernel)) (f6 n25d6_1 (Y n25h 95 256 [0x57f9f3b60ca199f673733efe6257fa7fbff907f7ffbfb399fdec9ff1ecd75ff67fb3f5dffb2ecdf7eff91200c7140a9e7b89dfbfb8d8ab8fb6b46ad21c870040,0x38dc6ef3fbdbfffe9ffec67ff1ffbf37ffd35d7cffb2ecdf6ffc8db1c6df1b6d76db6db6020b6db7349b38cb9949999733328dc89bbb733ce328adcc820cb999,0x4d6deadf1bb73145e6e793f4aed76fbffff1ffee49ffbffff7ed8dfd7febfb3e7eff147f3c7470bff66db76d9b6ddffc2aac4d8adb9b5a8dd6bd6a6bb4dd388d,0x80f87e7186c00000e627b347ff725efdfbfff714bff56d4f9fbfc51fdfb37bfd9ecf63ff37eb17affffaebaeffdfb2ecdf31bffae4dd136f8dbad4db6dc9eadb,0x1f7df580c061b0e052b6c956aaadf10770988c47b5472564a7ba44b6e89586c2a7b44761f1b60703f7df5f38c3600]) (by decide +kernel)))
  have e6:78 = n25d6.length:=by decide +kernel
  have f7:=S n25cfg (nx:=n25x6) q6 e6 rfl
  have q7:L n25T 7 n25d7:=(f7 n25d7 (Y n25h 95 256 [0x3972f38c5f8c898cc99cca7cbc3d38f0fc6547e1f87cb5b96b4f5a761d8739ce7e0ca38bafc0bb1a1cca7cb94e0ec482e76147cb63cab43d0c0bde7bcf4fe9fd,0xfaec4001b02f40e2ebf0e95111111111a122338c634a5d8ce318c622220457e2e11e1b4226d08b3a36a22204581162e881112692222221d1118889ea2202889c,0xa202011c692bb49f149444ad3a224cd162224f23ea224d8828893c0c30daebb01b5a61e5cb972b0d85ee95a92ec004301b00000003286034604b2680ec0944c0,0x1401117644c754e698180008c62000100000392002008001c004f20022278807004aa007a0003d12e5b445d184449446c62ec6264222235c2e0b368996e411101,0x615422f63d432f4fe9fd000b8b1f530003eb4efebce850a11e07d69df979d08c0a1c10e42321c876ffdc03e7d01e00403e5d04fad1fee1e37be0074402e8ba04,0x5022222318c5d8c0004444443a311100008000002222227a811100009446a04acea3112b920dca3944a04aca8f20a2d1c1e21026e7874725605ed628a5ed8d88,0x15f9ec6502fe307b193abc3188c462310e73fb0f4abcefcbcfec3a27a79ce8745d856b1fb758fdbbed87581def83fee4ccdac7fd98001111111102271111744,0x4020a02011cf6c4e857f1cb9673cb64da6ee9d927ceaf460991f5a7a75ec0f1e79071e17ced896e6e0eb1e6e0ef7c1fe46457bb9b89988581c0ec3fc65da94c2,0x1e7d6ee4b6a744a78e5ad3a352d125b424a44bb000092111b3265429c4e054023ccea93b032658102b11b1a1e20bb1f1041f6419e46497a3c478ccc72895e2014,0x16f4e087d0af132b9972f1e13ca4fa05e8ce318bb38e6993899ce7f3eb729cfc39dfd7d69e9d7d69d7fad3d2af5ce0ef7c1ff7732ecbcd11e6e45adcdcdcd11f,0x82010084445d70bd125c2fc5d7e739ce7113888bae9489745d73b2812e7671762ebf1f5326d3118c4079eae0f3d5f8bf17e7151e2a3c8c4a8a2fc4e2a3c61ce7,0x1e48288f223c5c07ce4f243e06f69f124d12945daebb744268d48825068f342a4eb45e5cb972b1320285984bd8831041f6419e464d7a1e5194160c44cc6a008,0xd6e5cae297d552a65ccb978f497a94bf1a52ebe5e3aa5ea12fc88f223ccbccbce447911]) (by decide +kernel))
  have e7:16 = n25d7.length:=by decide +kernel
  have f8:=S n25cfg (nx:=n25x7) q7 e7 rfl
  have q8:L n25T 8 n25d8:=(f8 n25d8 (U 128 73 [0x662da30661d833263d59c6601dbb58cca3b48e7e3b40e197c50a163050b142f30a162858a1c2858e]) (by decide +kernel))
  exact AF n25B q8 (by decide +kernel)
def n26T:=0x3de03de03de03de
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[0,2,1],true)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n4B n4L (by decide +kernel)) (zNil))))))
def n26C:=(BC (JC 64 5 0x18400808))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 5 8 8 n26X:=AE n26B n26tp (AC _ _) (by decide +kernel)
def n26w:Code:=K 9 0x1c4 512 455 [0xba4dd9e38eb]
def n26d5:=F Wd 343 (Y n26w 359 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 6:=by
  have f5:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 4) rfl rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 8 170 [0x92492648e40490441024c2]) (by decide +kernel))
  exact AF n26B q5 (by decide +kernel)
def n27T:=0x36a036a036a036a
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,2,0],true),(0xc3c3,4,[0,3,1],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x536) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n9B n9L (by decide +kernel)) (zNil)))))))))
def n27C:=(IC 16 (BC (JC 64 16 0x4264881692209081456480141a50594541680a18c20408)) (IC 16 (BC (JC 64 16 0x22e51909a42a48b123c48794145691506a40059d042604509a88c221048480220c5041)) (BC (JC 64 8 0x47058910246a7820210919945a5190aa))))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[],[1]],[1,3,5,6,8,9],[0,2,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 40 6 10 n27X:=AE n27B n27tp (AC _ _) (by decide +kernel)
def n27w:Code:=K 129 0x1d7e264e4c724aa75d0bc985e4764e4c8 512 455 [0x11cab8d861278439dcae16ab2588c355208fe33ae48166b21bad45aeb96d66b532ac4542a1c854f2b69b2e164723810876192f5d2dcce1a702b032dd69b2962a551a44f05e2e968a167]
def n27h:Code:=K 81 0x1fd87e248527ed05b2710 64 682 [0x1c5521cf52381e6624cc4090c51910402db9e695d2022a47da5d634e858128]
def n27d2:=F Wd 343 ((U 512 56 [0x4be5b0cabcbe189b]).take 7)
def n27x2:=(B n27d2)
def n27d3:=F Wd 343 (Y n27w 359 512 [0x229e14fb58a6cb06114df1629bd3ce70ec536e9e4917ec8a9d8a6ddec33ee7387dc922ac56a7173643958a6195cd94ac5cfb70b17b77b70e6])
def n27x3:=(B n27d3)
def n27d4_0:=F Wd 343 (Y n27w 359 512 [0xd75944766b9f6bd3ec3ee66b179d95d3e843a7d07d3647da94ac5cfb3bdab85f1c221b8fd9dec7d9e3bd8c7dec8ef2cb81f41f7b34bbdac53591f41d8ef670e6,0x37ecac85fb292173ecef65442e6c477b229cae7ce9f2acae7c4195f584a23bf657e77e988fad0a49dcfb1f3b067de9fb39df67281dcc33ece9b2baca71a569ac,0x3e988fbb0f1c0fb0f81f58f9e7651f7b061c21a7da3ed338fe9c477b3a157ecaa8583ed14efdad64efd9450b1591f64538])
def n27d4_1:=F Wd 343 (Y n27w 359 512 [0x19f61dcfb18ee7d8ad05cfb70a619f674fb0d173ec5582fd88a9d8bdbbc241114c33000c21a560f0f2563eb7011f5b208fb308fa338fe9c7d69ce04610d3ef8a,0xa606114c4530cf1f8cf257a7d69cb9f7a7d9e2c1])
def n27d4:=(n27d4_0 ++ n27d4_1)
def n27x4:=(I 64 (B n27d4_0) (B n27d4_1))
def n27d5_0:=F Wd 343 (Y n27w 359 512 [0xfb19f61eb395deca700efd95a57ecab35cfb3bdac5309c89f1bdcc6ef00587d718247d89f0577b28be0ef681f7b294ac5fb2b8583e1f6b3bd88ef603ef658e6,0xc5803bd8ae077b44427227ec3ecce47da3455fb28a77ecac9dfb591f6229c5a6f61f5672bcafd88a72bf2acae7d8657e9891f115decaf223bf63eca49dcfb381,0x1f5b40973ec8773ec45fb14c0bf120453023086064692806e3f0cfb58a6f4c4ef63ecf1dec87dec63ef73b28fbd])
def n27d5_1:=F Wd 343 (Y n27w 359 512 [0x411a7c67dac])
def n27d5:=(n27d5_0 ++ n27d5_1)
def n27x5:=(I 64 (B n27d5_0) (B n27d5_1))
def n27d6:=F Wd 343 (Y n27w 359 512 [0x19f658234f87dac7d313bd947dec455fb29c5fb2bcafd94477eca077ecab17ece6])
def n27x6:=(B n27d6)
def n27d7:=F Wd 343 ((U 512 56 [0x8e3ad749b]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 8:=by
  have f2:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 1) rfl rfl
  have q2:L n27T 2 n27d2:=(f2 n27d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n27d2.length:=by decide +kernel
  have f3:=S n27cfg (nx:=n27x2) q2 e2 rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 64 85 [0x71d14476694471d11d1618211229451a11a116511c771b44745165e]) (by decide +kernel))
  have e3:21 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4:L n27T 4 n27d4:=(A (f4 n27d4_0 (U 64 85 [0x10423dc0eb22b71b06aea2468a8b06205d71e78000d74f769e8f75c7517dd25555d7dd75c7433d1a293df21248f3cf75d2167dc44320f81ba0f80f8030d1468,0xc02442004111441d44bd1c9204410206ee91b81c481460c0b7a46d1112d2cd63d6b0800109a611608184188102003adba80]) (by decide +kernel)) (f4 n27d4_1 (U 128 73 [0x35061cc0806e84806e00186660408b164488b162c88b5ca5e3b64711024470e01641810104045ba083578002040b116445852244a000a445b90a450b80b14895,0x3a9ce43860c466ac9845c416e1cc3c301c4112224891767440610d0a153a26589124488922e0d092245c9a12e84b6100c190243c434102089110b553c76d441a]) (by decide +kernel)))
  have e4:97 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(A (f5 n27d5_0 (Y n27h 40 256 [0x118df78bc79f7280d077df79e7b3366cd9b3669e69bdfca42d1e7df79dde78d4331e79f7f33c7a3233cf4d19e72a1ddf7dca42b1f7e4479e281ddebebebcbf5f3,0xbda701c955aed551d876d362d4a0371ccb6b6ce9afb970fbcfbf263f24458efbefbeef968f97be66e2f2f7df2c1f78c1e7de2b1f7df7df2f1e7dc6f37befcc63,0x2ee00f3cdc774e701f5a561f896b88f4b5362d553e2a155714b56bd53664cd5b6a7756d6edb3a6e814daadadb55b7be9dae78556b6c53efe521d0f6d555b5b6d,0x34d9927ddfffebfafebffffffeffbb1feed6a8f3564b769210582288821895addad9599334010448d7924a26d776a95349735f5ee7239d87c3b9ce741f93266e,0xbbbbd8f8facf5eda9f52faa515ebdb53eaef4be4b2dd56d55b674d4678f470ffe742407b9c7f2049ee7c287b9cf61f6ab6995a1bf96890668a19e192b4611b30,0x1b548bb2ae66678124bf971c65013cfe925777692577765e249f381e7a704f73e6792fc39c7a00f69a6184dcc8c631dd8c76b256adb05e2eee66dab14fac7d677,0x57c9da31ab6dddb4755b6ed18edab65aa31a5eb916d55b4d35ed5a1cd2f55b5bb69a6a10eae2e051bb2d684e571d60a5b4af62b7c5bb785d532f885ae796d544,0x1a6935edb7aadaddb5deccd4921a510d8aee30956992b85e2fdf46017e9255f7af96ed656b08f6fe867c2ecab00a6535dd4cc66677656d56af5ccb6b6e67b2ccd,0x463ad45d35db776aae65b5b776da6240977ece5b336b294e55676d6eda2636d36934dfffeb216b6ab75ed6ab6d301fcb3355ad29b585ccd716dbd742daddb731,0xaaada5cbc92497925f36ab565fed777fd556db7dbcccccd43318d0a31912e2218ec01bcb8ccd97010474ce5ddd8ec75a4ba6bb7746646fe086807777777ecc5b,0x17affadfebfaebbbbbbdddddfdfadaa732f2c4d47e882d1ddad65161d8761aaada4a3a3bfa19dc86fc6666b01a10e430ea54669e64899472e332fb6ed769d310,0x97575757534d2267124f8802a07a0b9d39bd5079ef2139b3271b60c75e3d031b8f7d0f72a04bc8eea41b90e430f83b9c79f7776eeef77765c924924927f5ddfe,0x177772e49249]) (by decide +kernel)) (f5 n27d5_1 (Y n27h 40 256 [0x25c66e72f7d4071ee7718ee21e20739d0039ceee481c5c9249ee7b924b9dcee3dcf61bdf713083914441ce7775007b8f3f1ce739cfa1ee]) (by decide +kernel)))
  have e5:67 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(f6 n27d6 (Y n27h 40 256 [0x37524a25d9d9a6eeb9706e3ba493d45e538157282bce4361cc0af342bea55253619176ccc2d2bbd9d79a4c49d76b1bc77280b076c0a42b0a8692739ce739ce73,0x126d93666925eeeeeeddddeeeed10b777777bbbb432be452be7bbbbb552d5abbb9ceecdb206eeeeeeecf4b45e53f15b492ba781488c801f08d777752af77578b,0xab5dd4b0a8ccca2919ad776a9536798a813aeeeeeeeefe1e098258e4924924924b9320126c929a125125a424a18e6250922aaaaa99924924a24935c9abe13644,0x9992492492492512eeee93d74a00552795250a420ef758cb777a6a3d7777778c04cae09aa54d9bcdd9c72ef510bb5c916871549e556baa85a4e90169584531ea,0x15d14824933992e493324cc93324cca476249d5bd97776ad238124924924a85a4981586f6817437949153577769248a3b8b84d049d049724d92664292492451,0x125987391a87831006819446a24715a4929e14e89de8621d24924e923f1248a48a9a72c0bda8601e342f9f0bd248ccd92499c0bbc9463a2492b217361807810f8,0xce734609a91df0ad1e24]) (by decide +kernel))
  have e6:13 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7:L n27T 7 n27d7:=(f7 n27d7 (U 128 73 [0x15b680f1c2966bdbaa62b96a80cd19067219e865819806]) (by decide +kernel))
  exact AF n27B q7 (by decide +kernel)
def n28T:=0x3c5fcc003c5fcc
def n28R:List Nat:=[0,1,2,3,4]
def n28E:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,0,8),(4,4,20)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x55555555,6,[2,3,1,4],true),(0xaaaaaaaa,8,[1,2,4,3],false),(0xf0f0f0f0,6,[1,0,4,3],false),(0x22222222,5,[2,4,3],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x94360) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x68421) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x68124) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x46201) n0B n0L (by decide +kernel)) (zNil)))))
def n28C:=(IC 16 (BC (JC 32 16 0x694b425192889664b2250d2829634b12585246944300)) (BC (JC 16 2 0x6a96b9)))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[2,3,6,7,8,9,10,11,12,14,18,19,20,21],[0,1,4,5,13,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 18 14 18 n28X:=AE n28B n28tp (AC _ _) (by decide +kernel)
def n28w:Code:=K 11 0x724 512 455 [0x238eb5d26ecf44]
def n28h:Code:=K 37 0x1bc9867264 32 819 [0x54941cc428c029460f7358b]
def n28d8:=F Wd 343 (Y n28w 359 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 9:=by
  have f8:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 7) rfl rfl
  have q8:L n28T 8 n28d8:=(f8 n28d8 (Y n28h 18 32 [0x1650984850405ebbdb9bae52eaebce3e3ece3eceff]) (by decide +kernel))
  exact AF n28B q8 (by decide +kernel)
def n29T:=0xbba4baa4bb8cb88c
def n29R:List Nat:=[0,1,2,3,4,5]
def n29E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,8,24),(5,3,35)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0xf0f0f0f0f0f0f0f,8,[0,5,4,3,1],false),(0xffff0000ffff,10,[1,5,2,3,0],true),(0xffff0000ffff0000,9,[5,2,1,0,3],true),(0xcccccccc33333333,9,[4,0,2,1,3],false),(0xffff00000000,8,[1,2,3,0],true),(0xffff000000000000,7,[1,2,3,0],true)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x5790b2) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x40863a) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x21a478) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x93b794) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x106438) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x116438) n24B n24L (by decide +kernel)) (zNil)))))))
def n29C:=(IC 16 (BC (JC 64 16 0x422504984263898f263498c262c98926089832604980240a20)) (BC (JC 32 8 0x6b4b4a710634b125852c09)))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[2,3,7,11,12,13,15,18,19,23,24,25,27,28,29,31,34,37,39,41,43,44,45,47,50,53,55,56,57,59,60,61,63],[0,1,4,5,6,8,9,10,14,16,17,20,21,22,26,30,32,33,35,36,38,40,42,46,48,49,51,52,54,58,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 24 33 31 n29X:=AE n29B n29tp (AC _ _) (by decide +kernel)
def n29w:Code:=K 13 0x1c98 512 455 [0x55a891c75ae93767]
def n29h:Code:=K 49 0x1da645e4c9c98 32 819 [0x2a62f69ca21041ee6b16a4a0e629075]
def n29d10:=F Wd 343 (Y n29w 359 512 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 11:=by
  have f10:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 9) rfl rfl
  have q10:L n29T 10 n29d10:=(f10 n29d10 (Y n29h 24 32 [0x2ab2d6d6aefafb797f3e00353b64e30fcee59e94ca5b452413f0c7a08c10]) (by decide +kernel))
  exact AF n29B q10 (by decide +kernel)
def U0:=0x115e155e11dc1ddc
theorem B0:baseOK U0 n29R [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,10,26),(5,1,33)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n29R U0 11 :=
  Bq (show Ag true n29R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m:=0xca8652) n29B n29L (by decide +kernel))

def raw:Nat:=17195282833483227683
def wit:Circuit:=⟨[⟨.and,[5,0]⟩,⟨.or,[3,2]⟩,⟨.and,[7,0]⟩,⟨.or,[7,6]⟩,⟨.not,[9]⟩,⟨.or,[4,2]⟩,⟨.and,[3,1]⟩,⟨.not,[1]⟩,⟨.or,[13,6]⟩,⟨.or,[10,8]⟩,⟨.and,[12,11]⟩,⟨.and,[15,14]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CI legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=4) (p2:=5) (p3:=7)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_129298__k13

theorem PEqualNP.Outside.V_meta_129298__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195282833483227683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195282833483227683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129298__k13.upper, PEqualNP.Outside.V_meta_129298__k13.lower⟩
